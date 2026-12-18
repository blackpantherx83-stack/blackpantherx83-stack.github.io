package com.voidscry.app.guardian

import android.content.Context
import android.content.Intent
import android.net.ConnectivityManager
import android.net.TetheringInterface
import android.net.TetheringManager
import android.net.VpnService
import android.os.Build
import android.os.ParcelFileDescriptor
import android.os.Process
import android.os.SystemClock
import com.voidscry.app.data.GuardianStore
import com.voidscry.app.rules.AutonomyStage4Defaults
import com.voidscry.app.rules.DecisionKind
import com.voidscry.app.rules.DecisionRecord
import com.voidscry.app.rules.DecisionRecordStore
import com.voidscry.app.rules.INVALID_UID
import com.voidscry.app.rules.LearningParameters
import com.voidscry.app.rules.LearningParametersStore
import com.voidscry.app.rules.LearningTelemetryStore
import com.voidscry.app.rules.NeverBlockList
import com.voidscry.app.rules.ProtectionRule
import com.voidscry.app.rules.RateLimitBucket
import com.voidscry.app.rules.RuleEngine
import com.voidscry.app.rules.RuleEvaluationContext
import com.voidscry.app.rules.RuleInput
import com.voidscry.app.rules.RuleSetStore
import com.voidscry.app.rules.RuleTally
import com.voidscry.app.rules.SafeMode
import com.voidscry.app.rules.SafeModeStore
import com.voidscry.app.rules.ShadowMode
import com.voidscry.app.rules.ShadowTallySnapshot
import java.io.FileInputStream
import java.io.FileOutputStream
import java.io.OutputStream
import java.net.DatagramPacket
import java.net.DatagramSocket
import java.net.InetAddress
import java.net.InetSocketAddress
import java.net.Socket
import java.net.SocketTimeoutException
import java.util.Collections
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.Executor
import java.util.concurrent.RejectedExecutionException
import java.util.concurrent.SynchronousQueue
import java.util.concurrent.RejectedExecutionHandler
import java.util.concurrent.Semaphore
import java.util.concurrent.ThreadPoolExecutor
import java.util.concurrent.TimeUnit
import java.util.concurrent.atomic.AtomicInteger
import java.util.concurrent.atomic.AtomicLong
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.Job
import kotlinx.coroutines.SupervisorJob
import kotlinx.coroutines.delay
import kotlinx.coroutines.flow.first
import kotlinx.coroutines.isActive
import kotlinx.coroutines.launch
import kotlinx.coroutines.runBlocking
import kotlin.random.Random

/**
 * The DNS Moat (build G3): the first body layer of Heather's protection.
 * A local VPN filter. It answers blocked lookups with NXDOMAIN and
 * forwards everything else to a public resolver.
 *
 * DESIGN (G3.9 full tunnel): the Builder sets the tunnel address
 * (10.223.0.2/32), names that same address as the VPN's DNS server,
 * and adds default routes (0.0.0.0/0 and ::/0). The narrow design
 * is dead: the 0.4.8 verdict proved it starves — with every
 * encrypted-DNS bypass off, zero DNS ever entered the tunnel, so
 * Android only delivers an app's DNS to the VPN when the VPN
 * carries its traffic. Everything that is not DNS is forwarded
 * back out through protect()ed sockets, untouched — never read,
 * never logged, never stored. Only DNS question names and (Stage
 * 4a) the first segment's TLS ClientHello header are ever
 * examined (for the blocklist match and the SNI check), and only
 * counts leave the pump. Forwarded traffic is not "dropped": the
 * drops buckets count only packets the moat actually discarded.
 *
 * Nov 13 autonomy (Stage 4a): the SNI check reads ONLY the
 * server_name extension of the first in-order data segment of a
 * new TCP flow to port 443 — headers/metadata only, never bodies,
 * never retained, never persisted. Payload bytes are never read
 * anywhere else; the check fails soft to "unknown" on ECH,
 * garbled, or truncated input, and unknown never blocks. See
 * TlsSniParser and observeTcpFlow.
 *
 * G3.3 note: the tunnel address moved from 10.0.0.2 to 10.223.0.2
 * because 10.0.0.x is a common home-router subnet — an address
 * collision there is one more way DNS could miss the tunnel
 * entirely. 10.223.0.2 is far from the subnets home routers use.
 *
 * Honest limits, stated plainly: the moat filters system DNS. An
 * app that does its own encrypted DNS (DNS-over-HTTPS inside the
 * app) bypasses it, and no local filter can stop that without
 * intercepting the app's traffic — which this design refuses to
 * do. Allowed queries are forwarded to the upstream resolver; that
 * is what DNS itself does, so the resolver sees the queried name —
 * nothing else about the device ever leaves it.
 *
 * This is not a foreground service: Android shows its own VPN key
 * indicator while the moat is up, so no notification channel is made.
 */
class DnsMoatService : VpnService() {

    private val scope = CoroutineScope(SupervisorJob() + Dispatchers.IO)
    private lateinit var store: GuardianStore
    private var tun: ParcelFileDescriptor? = null
    private var worker: Thread? = null
    private var heartbeatJob: Job? = null
    // 0.4.40: the TCP idle-reap sweep (see sweepIdleTcp). Cancelled
    // with the heartbeat on teardown and re-created on re-establish.
    private var sweepJob: Job? = null
    // 0.4.40: true only while a bypass-list re-establish is in
    // flight — the restore counter must not count a re-establish
    // as a restoration. Touched only on the main thread, inside
    // onStartCommand, so no synchronization is needed.
    private var reestablishing = false

    /** 0.4.39: shared empty payload for bare ACK/FIN/RST/SYN-ACK — no per-packet allocation. */
    private val NO_PAYLOAD = ByteArray(0)

    @Volatile
    private var running = false

    /**
     * Nov 13 review (solid floor, F5-moat): the pump run's
     * generation, bumped on every establish. A pump thread that
     * outlives its run (the teardown join waits only 1s) must
     * never kill the NEXT run: onPumpDied ignores a call from a
     * superseded generation. Touched only on the main thread
     * (onStartCommand) except for the volatile read in
     * onPumpDied.
     */
    @Volatile
    private var pumpGeneration = 0

    /**
     * G3.3 diagnostic: how many tunnel packets the pump actually saw
     * this run. Count only — never names or contents (the moat must
     * not record browsing). Reported in the log when the moat lowers,
     * so a starved pump (0 after browsing with the moat up) is
     * distinguishable from a pump that saw packets but classified
     * nothing. If this stays 0 after moat-up browsing, the phone is
     * not delivering DNS into the tunnel at all.
     */
    @Volatile
    private var packetsSeen = 0

    /**
     * G3.5 diagnostic: why tunnel packets died before classification.
     * Counts only — never names or contents. Each guard in
     * handlePacket bumps exactly one bucket, so one moat-up run names
     * the exact check eating real queries (0.4.4 proved packets arrive
     * but none classify: 4 seen, 0 blocked). Reported on destroy with
     * packetsSeen, so the Watch card can show both numbers together.
     *
     * G3.6: the 0.4.5 verdict was "non-IP 3, everything else 0" — every
     * packet the tunnel saw was not IPv4. The old single non-IP bucket
     * could not say whether those were IPv6 or something else, so it
     * is split: dropNonIpV6 counts EVERY IPv6 packet that arrives
     * (before handling — a v6 packet that then fails a later check
     * also appears in that check's bucket), dropNonIpOther counts
     * every packet that is neither IPv4 nor IPv6. Reading the card:
     * v6 > 0 with parse/forward/blocks engaging means IPv6 DNS is
     * flowing and handled; v6 > 0 with only non-UDP rising means
     * IPv6 noise (interface multicast, ICMPv6) and no IPv6 DNS;
     * v6 == 0 with other > 0 means the packets were never IP at all.
     */
    @Volatile
    private var dropNonIpV6 = 0

    @Volatile
    private var dropNonIpOther = 0

    @Volatile
    private var dropNonUdp = 0

    @Volatile
    private var dropWrongPort = 0

    @Volatile
    private var dropParseFail = 0

    /** 0.4.39: atomic — incremented from the DNS offload threads as well as the pump thread. */
    private val dropForwardFail = java.util.concurrent.atomic.AtomicInteger(0)

    /**
     * G3.13 diagnostic: the TCP relay stage, as counts only — never
     * names or contents. 0.4.12 proved the pump reads (690, then 330
     * packets across two runs) yet browsing still failed, and the
     * browser's error changed from DNS_PROBE to "refused" — so DNS
     * now resolves and the failure sits in TCP: upstream connects
     * attempted, succeeded, failed (protect/connect, which is what
     * makes the proxy answer RST — Chrome's "refused"), and RSTs
     * actually sent. Reported on destroy with the other counters.
     */
    @Volatile
    private var tcpConn = 0

    @Volatile
    private var tcpOk = 0

    @Volatile
    private var tcpFail = 0

    @Volatile
    private var tcpRst = 0

    /**
     * G3.14 diagnostic: split tcpFail by cause, plus SYN retransmits.
     * 0.4.13 proved 122/122 connects fail but not WHY: a protect()
     * failure, a refused/unreachable connect, a connect timeout, a
     * socket closed mid-connect (the SYN-retransmit handler closing
     * an in-flight attempt), and any other error all count as one
     * "fail" today. These buckets separate them; resend counts SYNs
     * arriving for a tuple that already has a TCB. Counts only —
     * never names or contents. Reported on destroy with the rest.
     */
    @Volatile
    private var tcpFailProtect = 0

    @Volatile
    private var tcpFailRefused = 0

    @Volatile
    private var tcpFailTimeout = 0

    @Volatile
    private var tcpFailClosed = 0

    @Volatile
    private var tcpFailOther = 0

    @Volatile
    private var tcpSynResend = 0

    /**
     * 0.4.51 diagnostics (Moat M6, m4, m11, Leaks H4, Leaks M2).
     * Counts only — never names or contents. All four are
     * reported in the destroy log with the rest, so a run names
     * what the silent-drop caps and the fail-soft paths actually
     * did; the Watch card surfaces the pool count today, and the
     * rest are proposed card additions (see the fix log).
     * Pump-thread-only except [tcpWriteFail] and
     * [dnsPoolDropped], which are atomic because their writers
     * run on pool threads.
     */
    /** 0.4.51 (Moat M6): UDP flows alive at a teardown — closed with no signal, none exists. */
    @Volatile
    private var udpTeardownUnnotified = 0

    /** 0.4.51 (Moat m4): SYNs dropped by the SYN gate (0.4.53: past the token bucket). */
    @Volatile
    private var synGateTrips = 0

    /** 0.4.51 (Moat m14): IPv6 Fragment/AH/ESP packets dropped as unhandled (not "non-UDP"). */
    @Volatile
    private var dropV6Unhandled = 0

    /** 0.4.51 (Leaks H4): port-443 flows whose first segment was SNI-checked. */
    @Volatile
    private var sniSeen443 = 0

    /** 0.4.51 (Leaks H4): port-443 flows where no SNI was ever obtained, first segment or reassembly. */
    @Volatile
    private var sniNull443 = 0

    /** 0.4.51 (Moat m11): tunnel writes that failed inside sendTcp's swallowed catch. */
    private val tcpWriteFail = AtomicInteger(0)

    /** 0.4.51 (Leaks M2): DNS forwards dropped by dnsPool saturation, separate from resolver failures. */
    private val dnsPoolDropped = AtomicInteger(0)

    /** 0.4.51 (Moat m17): the first upstream failure per run is logged once, then never again this run. */
    @Volatile
    private var forwardFailLogged = false

    /**
     * 0.4.51 diagnostics (Leaks C5, Moat m4, game transport).
     * Counts only — never names or contents. Reported in the
     * destroy log; the structured values persist via
     * GuardianStore (setMoatV6Bytes / setMoatUidFlows /
     * setMoatLastDrop) so the Watch card can show them after
     * the run ends.
     */
    /** 0.4.51 (Leaks C5): IPv6 bytes seen this run (the v6 packet count already rides MOAT_DROPS). */
    @Volatile
    private var v6Bytes = 0L

    /** 0.4.51 (game transport): TCP/UDP flows created this run, by transport as the moat saw them. */
    @Volatile
    private var tcpFlowsCreated = 0

    @Volatile
    private var udpFlowsCreated = 0

    /**
     * 0.4.51 (Moat m4): flows created per UID, by transport,
     * plus SYN-gate drops per UID — the accounting the audit's
     * "one app's storm starves all others" needs. UID
     * attribution rides resolveFlowUid / resolveUdpOwnerUid
     * (ConnectivityManager.getConnectionOwnerUid on the
     * tunnel-visible tuple) — the SAME still-to-prove as the
     * attribution cache: whether the tunnel-visible tuple
     * matches the kernel connection table is UNVERIFIED on
     * device (NEEDS-DEVICE). A UID the lookup cannot resolve
     * (INVALID_UID) is never counted here — unknown traffic
     * stays unknown instead of landing on a wrong owner.
     * Bounded like perAppCounts (no new UID past
     * PerAppTrackerReport.MAX_APPS entries); UIDs only, never
     * names. Pump-thread-only writes (SYN branch, UDP
     * admission, SYN-gate drop).
     */
    private val tcpFlowsByUid = ConcurrentHashMap<Int, AtomicInteger>()
    private val udpFlowsByUid = ConcurrentHashMap<Int, AtomicInteger>()
    private val synGateDropsByUid = ConcurrentHashMap<Int, AtomicInteger>()

    /**
     * 0.4.53 freeze fix: the SYN gate is a token bucket sized for
     * app bursts (see SynTokenBucket), replacing the flat 20/s
     * fixed window plus its post-raise burst allowance. An app
     * open bursts dozens of connections at once; past 20 in a
     * second the old gate dropped SYNs silently and the app sat
     * frozen in TCP retransmit backoff while the rest of the
     * phone was fine — Cheri's Dec 13 report exactly. The bucket
     * admits the burst and still caps a stuck app's retransmit
     * storm at the refill rate. Pump-thread-only, like the
     * counters above — forwardTcp runs only on the pump thread,
     * so no synchronization is needed. The clock is monotonic
     * (elapsedRealtime): a wall-clock jump must never mint or
     * burn tokens. Refilled at every establish (raise or
     * restore — the reconnect storm is identical).
     */
    private val synGate = SynTokenBucket(SYN_BUCKET_CAPACITY, SYN_REFILL_PER_SEC)

    /**
     * 0.4.53 freeze fix: positive-answer DNS cache (see
     * DnsResponseCache). Consulted only after every block check
     * passed, stored only after the CNAME checks passed, so it
     * can never resurrect a blocked name. Thread-safe inside;
     * dnsPool threads store, the pump thread reads.
     */
    private val dnsCache = DnsResponseCache(DNS_CACHE_MAX_ENTRIES)

    /** 0.4.53: DNS answers served from cache this run. Atomic — written on the pump, read at destroy. */
    private val dnsCacheHits = AtomicInteger(0)

    // 0.4.59: DNS decision cache — normalized name -> verdict
    // bits (DECISION_* below). Every query used to walk up to
    // seven suffix-matching sets (static, knowledge, learned
    // blocked/allowed, malware, ads, content-allow), each
    // allocating substring labels, ALL on the single pump
    // thread that every other packet waits behind. A Maps or
    // TikTok DNS burst stalled bulk data behind repeated walks
    // of the same names. The verdict for a name only changes
    // when a list refreshes, so refreshes clear the cache and
    // the next query re-walks once. Bounded: cleared whole past
    // the cap (a burst of distinct names just re-walks).
    // Sightings/authored-rule observation still run per query —
    // only the list verdicts are memoized.
    private val dnsDecisionCache = ConcurrentHashMap<String, Int>()

    // 0.4.59: bumped whenever the raw-IP denylist reloads. A
    // flow remembers the generation it was last checked against
    // (TcpState/UdpFlow.ipBlockGen); the per-packet check is
    // skipped only while the generation is unchanged, so a
    // newly-listed IP still kills an existing flow on its next
    // packet after a refresh — the 0.4.49 semantics, without
    // formatting a hostAddress string per packet to get them.
    @Volatile
    private var ipBlockGeneration = 0

    // 0.4.59: pump-thread fast-path flow cache. Bulk traffic is
    // long runs of packets for ONE flow; the pump compares the
    // packet tuple against the last flow's stored addresses and,
    // on a match, skips the address copies, InetAddress builds,
    // hostAddress string formatting and hash-map key building
    // every packet used to pay. Pump-thread-only (forwardTcp/
    // forwardUdp run only there), so plain vars are safe. A
    // stale entry is harmless: closed flows are checked under
    // the tcb lock exactly as the map path checks them, and a
    // tuple match on a recreated flow IS that flow.
    private var lastTcpFlow: TcpState? = null
    private var lastUdpFlow: UdpFlow? = null

    /** 0.4.53: UDP flows evicted (oldest-idle) to admit a new flow at the cap. Pump-thread-only. */
    @Volatile
    private var udpEvictions = 0

    /** 0.4.53: new UDP flows dropped at the cap because no live flow was idle enough to evict. Pump-thread-only. */
    @Volatile
    private var udpCapDrops = 0

    /**
     * 0.4.53: admission refusals by cause, split out of the
     * aggregate poolDropped so a run names which ceiling bit:
     * reader-permit refusals (TCP connect path + UDP submit) and
     * io-permit refusals (connect submit). Atomic — writers run
     * on pump and ioPool threads.
     */
    private val readerRefusals = AtomicInteger(0)
    private val ioRefusals = AtomicInteger(0)

    /**
     * 0.4.54 (freeze investigation item 6): the shared byte
     * budget behind every flow's client→server write queue (see
     * FlowWriteQueue). One budget for the whole moat, so queued
     * upload bytes are hard-bounded across all flows together,
     * not per flow. Survives re-establish like the pools: flow
     * queues release into it on close, so it returns to zero
     * whenever no flow holds queued bytes.
     */
    private val writeBudget = WriteBudget(WRITE_BUDGET_MAX_BYTES)

    /**
     * 0.4.54: client→server segments dropped because the flow's
     * write queue (or the shared budget) was full. The segment is
     * dropped WITHOUT advancing clientSeq, so the client
     * retransmits after the queue drains — this counter names how
     * often upload backpressure actually bit. Atomic — written on
     * the pump, read at destroy.
     */
    private val writerQueueDrops = AtomicInteger(0)

    /**
     * G3.7 diagnostic, refined in G3.8: the upper-layer protocol
     * of the IPv6 packets this run, as a count per value — count
     * only, never names or contents. G3.7 recorded the FIRST
     * next-header ("0=2,58=1"); G3.8 records the FINAL protocol
     * after walking the extension chain, so the card answers what
     * the traffic really is: 17 means DNS arrived (and is then
     * handled), 58 means confirmed ICMPv6 noise. Reported on
     * destroy as "58=3,17=1" (sorted by protocol value).
     */
    private val v6Next =
        java.util.Collections.synchronizedMap(HashMap<Int, Int>())
    private val loggedThisRun =
        java.util.Collections.synchronizedSet(HashSet<String>())

    /**
     * Learning filter (0.4.21) — moat-side cache of the brain's
     * verdicts. Loaded at pump start and refreshed every tenth
     * heartbeat (the guardian-check cadence), never per query:
     * the packet path must never touch the disk. Volatile reads
     * are enough — a stale cache for one cadence only delays a
     * learned block or a candidate, it never misroutes traffic.
     * The sightings map is in-memory only (a process death resets
     * it; candidates already queued persist in the store).
     */
    @Volatile
    private var learnedBlockedCache: Set<String> = emptySet()

    @Volatile
    private var learnedAllowedCache: Set<String> = emptySet()

    /**
     * Heather's knowledge (0.4.42) — moat-side cache of the fetched
     * domain file. Loaded at pump start and refreshed on the same
     * cadence as the learned caches, never per query: the packet
     * path must never touch the disk. Consulted in addition to the
     * static ThreatIntel list — fetched domains only ADD blocks,
     * never remove one.
     */
    @Volatile
    private var knowledgeCache: Set<String> = emptySet()

    /**
     * 0.4.49 — antivirus + anti-malware: moat-side caches of
     * the malware feed and the quarantine set. Loaded at pump
     * start and refreshed on the same cadence as the learned
     * caches (~5 min), never per query — the packet path must
     * never touch the disk. The malware domains only ADD
     * blocks, like the fetched knowledge; the quarantine set
     * is what the per-app kill-switch enforces. Both are
     * empty on a fresh install (the feed ships empty), so the
     * common path costs nothing: every kill-switch check is
     * gated on the quarantine set being non-empty first.
     */
    @Volatile
    private var malwareDomainCache: Set<String> = emptySet()

    /**
     * 0.4.52 — ads + pop-up blocker: moat-side cache of the
     * curated ad-server list. Loaded at pump start and
     * refreshed on the same cadence as the malware cache,
     * never per query. The set is a hash set (see
     * AdsFeed.decodeEntriesBlob), and matching is the
     * label-stripping hash lookup in [isAdDomain] — never
     * the linear scan. Empty on a fresh install (the list
     * ships empty and arrives through the knowledge file).
     */
    @Volatile
    private var adsDomainCache: Set<String> = emptySet()

    @Volatile
    private var quarantineCache: Set<String> = emptySet()

    /**
     * 0.4.49 — above-par #5: the raw-IP denylist (see
     * [IpBlocklist]), canonical address strings. Empty on a
     * fresh install (the feed ships empty), so the common path
     * costs nothing: every IP check is gated on the set being
     * non-empty first. Reloaded with the malware caches
     * (see [refreshMalwareCaches]).
     */
    @Volatile
    private var ipBlockCache: Set<String> = emptySet()

    /**
     * 0.4.49 — antivirus + anti-malware: the behavior watch's
     * per-UID baselines (see [AppBehaviorWatch]). In-memory
     * only, keyed by UID — never a name, never persisted
     * except as the encrypted blob the refresh beat writes
     * (see [flushBehaviorBaselines]) and the pump start
     * reloads (see [refreshBehaviorBaselines]), so a moat
     * restart does not reset the 24-hour establishment clock.
     * The pump thread is the only mutator; the heartbeat
     * thread only reads for the flush. [behaviorAnomalyLogged]
     * dedups the anomaly record to once per UID per moat run
     * — a signal that persists across windows records once,
     * and the card's 24-hour freshness keeps it visible.
     */
    private val behaviorBaselines =
        ConcurrentHashMap<Int, AppBehaviorWatch.Baseline>()
    private val behaviorAnomalyLogged = ConcurrentHashMap.newKeySet<Int>()

    /**
     * 0.4.49 — above-par #6: the per-app tracker report's
     * in-memory counts (UID → blocked trackers today, see
     * [PerAppTrackerReport]). UIDs only — names are resolved
     * at display time, never here. The day rolls over on the
     * next block after midnight (see [notePerAppBlocked]);
     * the flush beat persists the blob (see
     * [flushPerAppTrackerCounts]) and the pump start reloads
     * it (see [refreshPerAppTrackerCounts]), so a moat
     * restart keeps today's counts.
     */
    private val perAppCounts = ConcurrentHashMap<Int, AtomicInteger>()

    @Volatile
    private var perAppDayEpoch: Long = 0L

    @Volatile
    private var perAppDirty = false

    /**
     * 0.4.49 — antivirus + anti-malware: UID → package names,
     * a small bounded LRU (see [UID_PACKAGE_CACHE_MAX]).
     * Only consulted when the quarantine set is non-empty, so
     * the common path costs nothing. PackageManager lookups
     * are the moat's first (the rule path is UID-only by
     * design); the result names packages in memory only —
     * never persisted, never logged.
     */
    private val uidPackageCache: MutableMap<Int, List<String>> =
        Collections.synchronizedMap(
            object : LinkedHashMap<Int, List<String>>(64, 0.75f, true) {
                override fun removeEldestEntry(
                    eldest: MutableMap.MutableEntry<Int, List<String>>
                ): Boolean = size > UID_PACKAGE_CACHE_MAX
            }
        )

    /** Name to unsure-hold expiry millis, from the store. */
    @Volatile
    private var unsureHeldCache: Map<String, Long> = emptyMap()

    private val sightingsLock = Any()
    private val sightings = HashMap<String, Int>()

    /**
     * Nov 13 autonomy (Stage 2): authored-rule enforcement state.
     * [ruleCache] is the active rule set's rules, loaded at pump
     * start and refreshed on the learned-cache cadence (~5 min),
     * never per query — the packet path must never touch the
     * disk. A stale cache for one cadence only delays a new
     * rule, it never misroutes traffic. [ruleTallies] holds one
     * in-memory tally per matched rule id (bounded by the
     * rule-set cap); the Stage 2 ruleSightingCounts map held
     * HONEST threshold counts — see noteSighting and
     * ShadowMode's KDoc for exactly what the counts meant
     * (process-run counts since the last reset, including
     * CNAME sightings, NOT windowed, NOT persistent). The
     * sightings map is guarded by [sightingsLock]; tallies are
     * atomic (pump + offload threads update them).
     * No per-packet store writes, ever: tallies flush in batches
     * (see flushRuleTallies), the 0.4.45 lesson applied.
     *
     * Nov 13 autonomy (Stage 4a): the paragraph above describes
     * Stage 2 state. The ruleSightingCounts map is GONE —
     * replaced by [windowedSightings] (per-name sighting timestamps within
     * the widest threshold window, capped, in-memory only; see
     * WindowedSightings). New state: [sightingWindowMinutes]
     * (the widest threshold window in the cache, recomputed on
     * refresh), [learningParams] (bounded tuned parameters,
     * refreshed on the same cadence), [dgaSightingCounts]
     * (suspicious-name sightings for the DGA enqueue threshold,
     * guarded by [sightingsLock], same reset precedent),
     * [ruleEvasionCounts] (per-rule SNI-evasion signals, flushed
     * with the tallies), [rateLimitDroppedSegments] (segments
     * the RATE_LIMIT bucket dropped — diagnostic count only),
     * [dgaSuspiciousSeen] / [dgaEnqueued] (DGA evidence counts —
     * diagnostics; no card seam exists this stage).
     */
    @Volatile
    private var ruleCache: List<ProtectionRule> = emptyList()
    private val ruleTallies = ConcurrentHashMap<String, RuleTally>()
    // Nov 13 autonomy (Stage 4a): windowed threshold counting —
    // per-name sighting timestamps, capped, in-memory only. The
    // windowed count replaces the Stage 2 process-run totals.
    private val windowedSightings = WindowedSightings(
        AutonomyStage4Defaults.MAX_WINDOWED_NAMES,
        AutonomyStage4Defaults.MAX_TIMESTAMPS_PER_NAME,
        AutonomyStage4Defaults.MAX_SIGHTING_WINDOW_MINUTES
    )
    @Volatile
    private var sightingWindowMinutes: Int =
        AutonomyStage4Defaults.DEFAULT_SIGHTING_WINDOW_MINUTES
    @Volatile
    private var learningParams: LearningParameters = LearningParameters.DEFAULTS
    private val dgaSightingCounts = HashMap<String, Int>()
    private val ruleEvasionCounts = ConcurrentHashMap<String, AtomicLong>()
    private val rateLimitDroppedSegments = AtomicLong(0)
    private val dgaSuspiciousSeen = AtomicLong(0)
    private val dgaEnqueued = AtomicLong(0)

    /**
     * G3.9 full-tunnel state. All outbound sockets MUST be
     * protect()ed, or their traffic loops back into the tunnel.
     * tunOutLock serializes every write into the tunnel: the pump
     * thread and all forwarder threads share one output stream.
     * Payloads are never read or logged anywhere here — relay and
     * proxy move bytes, nothing more.
     */
    private val tunOutLock = Any()
    /** 0.4.57: per-thread sendTcp buffer (see sendTcp). */
    private val sendBuffer = ThreadLocal<ByteArray>()
    /** 0.4.59: per-thread writer coalescing buffer (see drainWriter). */
    private val writeBuffer = ThreadLocal<ByteArray>()
    /**
     * 0.4.29 armor: bounded forwarder pool. Every SYN spawns a
     * tcpConnect thread and every UDP flow a reader holding a
     * 16 KB buffer — unbounded, on a 4 GB phone, that is an OOM
     * vector under adversarial or pathological traffic (a port
     * scan, a misbehaving app). Past 32 concurrent threads, new
     * work is dropped and counted instead of killing the
     * process: dropping a packet under extreme load
     * (fail-open for DNS) is strictly better than an OOM death.
     * The count rides the card's Moat drops line as the 7th
     * number.
     * 0.4.31 correction: the 0.4.29 construction used
     * corePoolSize 0 with a LinkedBlockingQueue(256). With a
     * zero core size, the executor parks every task behind a
     * single worker thread until 256 tasks pile up — it never
     * fans out to 32, so every TCP connect and UDP relay ran
     * one at a time (a UDP reader can block 600s in receive),
     * and a reconnect storm after a moat raise stalled every
     * app on "connecting." SynchronousQueue has zero capacity,
     * so every task spawns its own thread immediately up to
     * the 32 cap, and only past 32 does the handler drop and
     * count — which is what this armor always meant.
     */
    /**
     * 0.4.56 (keyboard-lag trim): every moat pool thread gets a
     * bounded 512 KB stack (writer keeps its 256 KB) and
     * background scheduling priority. Default Android worker
     * stacks are ~1 MB virtual each; with reader+writer+io+dns
     * pools capped at 432 threads, stack pages alone tax a 4 GB
     * phone and the resident footprint pushes the keyboard
     * process out of memory between uses — slow pop-up
     * everywhere. Pool work is socket copy/parse with shallow
     * call chains, so 512 KB is ample. Background priority
     * means foreground UI (keyboard, scrolling) wins CPU
     * contention; blocking decisions are unchanged, only
     * scheduling yields. The pump thread keeps default
     * priority — it is the latency-critical path.
     */
    // 0.4.58: reader/writer are the data path. At background
    // priority (0.4.56) they starved while a foreground app
    // hogged CPU — TikTok video-making lagged moat-up: the
    // writer fell behind, the 256K queue filled, segments
    // dropped, retransmits stalled the upload. Data-path
    // pools run at normal priority; connect/DNS stay
    // background so UI still wins those.
    // 0.4.59: Java thread priority is nearly a no-op on Android
    // (it maps to a narrow nice range and the scheduler mostly
    // ignores it); Process.setThreadPriority is the lever that
    // actually schedules. Data-path pools (reader/writer) run at
    // THREAD_PRIORITY_DISPLAY so relay work finishes fast and
    // stops contending with the foreground app sooner; control
    // pools (io/dns/race) stay BACKGROUND so UI wins those.
    // Same classification as 0.4.58, now with a priority the OS
    // honours.
    private fun moatThreadFactory(
        name: String,
        stackBytes: Long = 512 * 1024,
        priority: Int = Thread.MIN_PRIORITY + 2,
        androidPriority: Int = Process.THREAD_PRIORITY_BACKGROUND
    ) =
        java.util.concurrent.ThreadFactory { runnable ->
            Thread(null, {
                try {
                    Process.setThreadPriority(androidPriority)
                } catch (ignored: Exception) {
                }
                runnable.run()
            }, name, stackBytes).apply {
                isDaemon = true
                this.priority = priority
            }
        }

    private val poolDropped = AtomicInteger(0)
    private val ioPool = ThreadPoolExecutor(
        0, MAX_IO_THREADS, 30L, TimeUnit.SECONDS,
        SynchronousQueue(),
        moatThreadFactory("voidscry-io"),
        RejectedExecutionHandler { _, _ -> poolDropped.incrementAndGet() }
    )
    /**
     * 0.4.51: ioPool admission permits — one per tcpConnect
     * task. ioPool's rejection handler only drops and counts,
     * so execute() never throws: a saturated submit used to
     * leave the TCB orphaned (no SYN-ACK, no RST, no cleanup)
     * until a retransmit or the sweep (Dec 6, #3). A permit
     * is taken before the submit and released when tcpConnect
     * returns, so a submit that cannot run is known at the
     * submit site and the TCB is RST'd + removed at once
     * instead of hanging. The count matches MAX_IO_THREADS
     * exactly, so a held permit always means a thread is
     * free to take the task — execute cannot reject under
     * a permit (the handler stays as belt-and-braces).
     */
    private val ioPermits = Semaphore(MAX_IO_THREADS)
    /**
     * 0.4.49 (M4): DNS forwards' own pool. The sweep found
     * the real flaw: DNS forwards and TCP connects SHARED
     * ioPool, so a burst of one starved the other — a
     * reconnect storm after a moat raise could eat all 32
     * threads with TCP connects (each holding a thread while
     * it dials), and DNS forwards behind them dropped. The
     * sweep's first suggestion — a bounded queue on ioPool —
     * was NOT taken: the 0.4.31 correction above proves a
     * queue with corePoolSize 0 parks every task behind a
     * single worker until the queue fills, which is exactly
     * the bug 0.4.31 fixed. The split keeps the proven
     * SynchronousQueue shape (every task spawns its own
     * thread immediately up to the cap, then drop-and-count)
     * and removes the sharing: 16 threads for DNS (a busy
     * phone resolves a few dozen names a second; a forward
     * is usually <100ms, so 16 threads is a large margin,
     * and a slow resolver degrades DNS alone, never TCP),
     * 32 for TCP connects. Drop-and-count stays as last
     * resort on both pools, in the same counter.
     */
    private val dnsPool = ThreadPoolExecutor(
        0, 16, 30L, TimeUnit.SECONDS,
        SynchronousQueue(),
        moatThreadFactory("voidscry-dns"),
        // 0.4.51 (Leaks M2): a DNS forward dropped by pool
        // saturation is counted separately from a resolver
        // failure (dropForwardFail) — a dropped answer can push
        // an app to its own DoH, so saturation-driven bypass
        // must be visible on its own. poolDropped still counts
        // it too, so the card's total is unchanged.
        RejectedExecutionHandler { _, _ ->
            poolDropped.incrementAndGet()
            dnsPoolDropped.incrementAndGet()
        }
    )
    /**
     * 0.4.53 freeze fix: the upstream-race pool. forward() races
     * both resolvers in parallel (see raceFirstAnswer) instead of
     * trying them sequentially at 3s each — one slow resolver on a
     * lossy cellular link taxed every lookup. Each forward holds
     * one dnsPool thread while its two race tasks run here, so
     * this pool is sized at twice dnsPool; past that, a resolver
     * simply does not race (the other still answers, and if both
     * are rejected forward() falls back to the sequential path on
     * the calling thread). Same SynchronousQueue shape as the
     * other pools; threads idle out after 60s.
     */
    private val dnsRacePool = ThreadPoolExecutor(
        0, MAX_DNS_RACE_THREADS, 30L, TimeUnit.SECONDS,
        SynchronousQueue(),
        moatThreadFactory("voidscry-dns-race")
    )
    /**
     * 0.4.41: the readers' own pool. The relay readers
     * (udpRelayReader, tcpRelayReader) are LONG-LIVED — they block
     * in socket receive for the whole life of a flow. The bounded
     * ioPool drops work past 32 threads, and a dropped reader
     * left a flow with an open socket and nobody reading it: a
     * permanently dead connection (UDP reaping lives in the
     * reader's finally, so it was never reaped; TCP kept
     * relaying client→server and refreshing lastActivity, so
     * the sweep never reaped it either — server→client data
     * simply never arrived). A cached pool never rejects, so a
     * reader always starts. Thread count is bounded by flow
     * count — one thread per live flow, each mapping to a real
     * open socket the system already accounts for — and flows
     * are reaped (UDP idle, TCP gated sweep), so threads do not
     * accumulate.
     * 0.4.45: the cached pool was unbounded — one thread per live
     * flow with no ceiling, so a flow storm grew threads without
     * limit on a 4 GB phone (Nov 9 diagnosis #3). The pool is
     * now bounded like ioPool (SynchronousQueue, drop-and-count
     * past the cap). No rejection handler: the default abort
     * policy throws RejectedExecutionException, and the two
     * submit sites catch it and clean up the dropped reader at
     * once — closing its socket and removing its flow — so a
     * rejection can never leave the 0.4.41 zombie behind. The
     * drop is counted in poolDropped by the catching site.
     * Threads idle out after 60s; a reused service instance keeps
     * a working pool.
     */
    private val readerPool = ThreadPoolExecutor(
        0, MAX_READER_THREADS, 30L, TimeUnit.SECONDS,
        SynchronousQueue(),
        moatThreadFactory(
            "voidscry-reader", 256 * 1024, Thread.NORM_PRIORITY,
            Process.THREAD_PRIORITY_DISPLAY
        )
    )
    /**
     * 0.4.51: reader permits — one per live relay reader.
     * readerPool is bounded at MAX_READER_THREADS, but the
     * flow caps admit 256 TCP + 128 UDP flows, so tcpConnect
     * used to SYN-ACK first and only then discover no reader
     * thread was left: SYN-ACK-then-RST, an instant
     * ECONNRESET for the client (Dec 6, #2). A permit is
     * taken before the SYN-ACK and released when the reader
     * task ends, so admission is decided before the client
     * is told the connection is up. UDP readers take the
     * same permits at their submit site — the pool is
     * shared, so the accounting must be too, or a TCP
     * reservation could over-count free readers.
     */
    private val readerPermits = Semaphore(MAX_READER_THREADS)
    /**
     * 0.4.54 (freeze investigation item 6): the client→server
     * writer pool. forwardTcp used to write upload bytes inline
     * on the single pump thread; a full send buffer (slow server,
     * congested uplink — Cheri's TikTok video-making lag, Dec 13
     * evening) blocked the pump and stalled EVERY app behind one
     * flow's socket. Now the pump only copies the segment into
     * the flow's bounded FlowWriteQueue and a writer thread here
     * performs the blocking write. One drainer per flow at a
     * time (the queue's drain role); a drain task exits when its
     * queue empties, so threads exist only for flows actually
     * uploading. The cap matches MAX_READER_THREADS: a flow with
     * pending writes holds a reader permit, so live writers can
     * never outnumber readers and the SynchronousQueue submit
     * cannot reject in practice — the submit site still handles
     * rejection by handing the drain role back (chunks stay
     * queued, next segment retries), never by dropping data.
     * Small explicit stacks: a writer only copies bytes to a
     * socket, and 160 default stacks would tax the 4 GB phone
     * for nothing. Threads idle out after 60s like the others.
     */
    private val writerPool = ThreadPoolExecutor(
        0, MAX_WRITER_THREADS, 30L, TimeUnit.SECONDS,
        SynchronousQueue(),
        moatThreadFactory(
            "voidscry-writer", 256 * 1024, Thread.NORM_PRIORITY,
            Process.THREAD_PRIORITY_DISPLAY
        )
    )
    // 0.4.45: batched block counts (Nov 9 diagnosis #4). A
    // blocked lookup used to mean a full DataStore edit on the
    // packet path — hundreds a day. Counts now accumulate in
    // memory and flush every 60s or every 50 blocks (see
    // flushPendingBlocksAsync). A flush that fails loses at most
    // one batch; the counts are diagnostics, not money.
    private val pendingMoatBlocks = AtomicInteger(0)
    private val pendingLearnedBlocks = AtomicInteger(0)
    // 0.4.49 — antivirus + anti-malware: batched malware-block
    // count, same shape as the moat/learned counts above.
    private val pendingMalwareBlocks = AtomicInteger(0)
    // 0.4.52 — ads + pop-up blocker: batched ads-block
    // count, same shape as the moat/learned/malware counts
    // above. Counted at the DNS leg (and the CNAME leg, a
    // distinct name) only — the SNI legs block the same
    // lookup without counting again, so one blocked lookup
    // is never two ads blocks.
    private val pendingAdsBlocks = AtomicInteger(0)

    /** 0.4.45: counts one blocked lookup in memory; flushes when
     * the batch reaches BLOCK_FLUSH_COUNT. */
    private fun noteBlocked() {
        if (pendingMoatBlocks.incrementAndGet() >= BLOCK_FLUSH_COUNT) {
            flushPendingBlocksAsync()
        }
    }

    /** 0.4.45: counts one learned-rule block in memory; flushes
     * when the batch reaches BLOCK_FLUSH_COUNT. */
    private fun noteLearnedBlocked() {
        if (pendingLearnedBlocks.incrementAndGet() >= BLOCK_FLUSH_COUNT) {
            flushPendingBlocksAsync()
        }
    }

    /** 0.4.49 — antivirus + anti-malware: counts one malware
     * block in memory (a feed-domain block, a fleet malware
     * rule, or a kill-switch cut); flushes when the batch
     * reaches BLOCK_FLUSH_COUNT. The card reads the malware
     * count separately from the moat count — the owner sees
     * what Heather stopped as malware, not just as traffic.
     */
    private fun noteMalwareBlocked() {
        if (pendingMalwareBlocks.incrementAndGet() >= BLOCK_FLUSH_COUNT) {
            flushPendingBlocksAsync()
        }
    }

    /** 0.4.52 — ads + pop-up blocker: counts one ads block
     * in memory (an ad-server domain blocked at the DNS or
     * CNAME leg); flushes when the batch reaches
     * BLOCK_FLUSH_COUNT. The card reads the ads count
     * separately from the moat count — the owner sees what
     * Heather stripped as ads, not just as traffic.
     */
    private fun noteAdsBlocked() {
        if (pendingAdsBlocks.incrementAndGet() >= BLOCK_FLUSH_COUNT) {
            flushPendingBlocksAsync()
        }
    }

    /** 0.4.45: drains all four pending counters into one guarded
     * store edit each. getAndSet(0) takes the batch atomically,
     * so counts arriving during the edit land in the next batch.
     * A failed edit drops at most the drained batch. */
    private fun flushPendingBlocksAsync() {
        val moatCount = pendingMoatBlocks.getAndSet(0)
        val learnedCount = pendingLearnedBlocks.getAndSet(0)
        val malwareCount = pendingMalwareBlocks.getAndSet(0)
        val adsCount = pendingAdsBlocks.getAndSet(0)
        if (moatCount > 0) {
            scope.guardedStoreCounter(store, "moat-blocks") {
                addMoatBlocks(moatCount)
            }
        }
        if (learnedCount > 0) {
            scope.guardedStoreCounter(store, "learned-blocks") {
                addLearnedBlocks(learnedCount)
            }
        }
        if (malwareCount > 0) {
            scope.guardedStoreCounter(store, "malware-blocks") {
                addMalwareBlocks(malwareCount)
            }
        }
        if (adsCount > 0) {
            scope.guardedStoreCounter(store, "ads-blocks") {
                addAdsBlocks(adsCount)
            }
        }
    }

    /**
     * Nov 13 autonomy (Stage 2): drains the rule tallies into
     * the encrypted rule set in one guarded batch (see
     * [flushRuleTallies]). Same cadence as the block flush
     * (60s); a failed flush drops at most one batch of shadow
     * telemetry — the rules themselves are untouched.
     */
    private fun flushRuleTalliesAsync() {
        scope.guardedStoreCounter(store, "rule-tallies") {
            flushRuleTallies(this)
        }
    }

    private val udpFlows = ConcurrentHashMap<String, UdpFlow>()
    private val tcpFlows = ConcurrentHashMap<String, TcpState>()
    private val ipId = AtomicInteger(0)

    override fun onCreate() {
        super.onCreate()
        store = GuardianStore(applicationContext)
        // 0.4.51 (Leaks H8): watch for tethering start/stop
        // while the moat runs — see registerTetheringCallback.
        registerTetheringCallback()
    }

    /**
     * 0.4.51 (Leaks H8): the tethering observer. Android routes
     * tethered clients' traffic OUTSIDE the phone's VPN, so a
     * hotspot shares an unfiltered connection while the phone
     * looks protected. The public signal is TetheringManager
     * (API 31+): registerTetheringEventCallback delivers the
     * CURRENT tethered-interface set immediately on registration
     * and on every change after — so tethering already active
     * before a raise IS observed (no blind spot there, on a
     * runtime that has the callback method). An empty set means
     * no tethered interface; non-empty means the hotspot (or
     * USB/Bluetooth tether) is up. The state is recorded into
     * the store (GuardianStore.tetheringActive) for the Watch
     * card to warn on. Registration needs ACCESS_NETWORK_STATE
     * only (already declared); starting or stopping tethering
     * itself needs a privileged permission this app never asks
     * for. Below API 31 the manager does not exist and nothing
     * is observed (the value stays whatever it was). Never
     * throws: a registration failure leaves the value alone.
     */
    private var tetheringCallback: TetheringManager.TetheringEventCallback? = null

    private fun registerTetheringCallback() {
        if (Build.VERSION.SDK_INT < Build.VERSION_CODES.S) return
        try {
            val manager = getSystemService(TetheringManager::class.java) ?: return
            // Object form, not a SAM lambda: the interface's
            // only method is a default method, so the interface
            // has no abstract method for a lambda to implement.
            val callback = object : TetheringManager.TetheringEventCallback {
                override fun onTetheredInterfacesChanged(
                    interfaces: Set<TetheringInterface>
                ) {
                    recordTethering(interfaces.isNotEmpty())
                }
            }
            manager.registerTetheringEventCallback(
                Executor { command -> command.run() },
                callback
            )
            tetheringCallback = callback
        } catch (t: Throwable) {
            tetheringCallback = null
        }
    }

    private fun unregisterTetheringCallback() {
        if (Build.VERSION.SDK_INT < Build.VERSION_CODES.S) return
        val callback = tetheringCallback ?: return
        tetheringCallback = null
        try {
            val manager = getSystemService(TetheringManager::class.java) ?: return
            manager.unregisterTetheringEventCallback(callback)
        } catch (ignored: Exception) {
        }
    }

    private fun recordTethering(active: Boolean) {
        scope.launch {
            try {
                store.setTetheringActive(active)
            } catch (ignored: Exception) {
            }
        }
    }

    override fun onStartCommand(intent: Intent?, flags: Int, startId: Int): Int {
        if (intent?.action == ACTION_STOP) {
            // G3.2 fix — explicit teardown. The G3 "Lower" path only
            // called stopService, which can leave the tunnel up while
            // the framework holds its VPN binding: the Watch said
            // "standing by" but the VPN icon stayed and DNS stayed
            // broken (Oct 24). stopSelf below lets onDestroy finish
            // (heartbeat cleared, "lowered" logged) — and onDestroy
            // is what drops the VPN at the system level.
            // 0.4.51 (Moat M1): do NOT close the tun here.
            // onDestroy RSTs every live TCP client BEFORE closing
            // the tun (see rstAllTcpClients) — closing it here
            // first made onDestroy's RSTs write to a dead fd and
            // die silently in sendTcp's swallowed catch, so live
            // sessions hung until each app's own timeout (the Pop
            // Slots symptom, on the deliberate-lower path).
            // Safe when not running: stopSelf ends it.
            running = false
            heartbeatJob?.cancel()
            // 0.4.29 crash recorder: the owner lowered the moat —
            // an orderly shutdown, not a death.
            scope.guardedStoreWrite(store, "moat-lowered-clean") { setCleanExit(true) }
            stopSelf()
            return START_NOT_STICKY
        }
        // 0.4.40: bypass-list change while the moat is up. The
        // disallowed list is fixed at establish() time, so the
        // tunnel must be rebuilt for a new list to take effect.
        // This branch runs BEFORE the running check below: the
        // teardown clears `running`, so the establish path after
        // it runs fresh. When the moat is down there is nothing
        // to rebuild — the next raise reads the fresh list.
        if (intent?.action == ACTION_REESTABLISH) {
            if (!running) return START_NOT_STICKY
            reestablishing = true
            teardownForReestablish()
            // Fall through to the establish path below.
        }
        if (intent?.action == InstallScanReceiver.ACTION_RELOAD_MALWARE_CACHES) {
            // 0.4.51 (Leaks H1): a quarantine just changed (new
            // MALWARE verdict, or the owner's Allow veto) — reload
            // the malware caches now instead of waiting for the
            // next heartbeat beat. Only when running: the sender
            // already gates on a fresh heartbeat, and a poke that
            // arrives while the service is down must not raise
            // the moat (see InstallScanReceiver.pokeMoatForMalwareReload).
            if (!running) return START_NOT_STICKY
            scope.launch {
                refreshMalwareCaches()
                refreshAdsCache()
                sweepQuarantinedFlows()
            }
            return START_STICKY
        }
        if (running) return START_STICKY
        // 0.4.40: per-app bypass — read the owner's list before
        // building the tunnel. A blocking read on the main thread
        // is safe here: the store is already loaded in memory
        // (the UI reads it every open), and a failure falls back
        // to an empty list — never break the raise over this.
        val bypass = try {
            runBlocking { store.getBypassApps() }
        } catch (ignored: Exception) {
            emptySet()
        }
        val builder = Builder()
            .setSession("VØID-SCRY DNS Moat")
            // 0.4.59: TUN MTU 10000 (was unset = 1500 default).
            // The tunnel terminates on this phone — nothing is
            // encapsulated — so a large MTU is safe here (the
            // NetGuard precedent) and cuts packets-per-byte ~6x
            // on bulk flows: every packet crosses the single pump
            // thread with parse + queue + ACK work, so packet
            // COUNT, not bytes, is the CPU tax that made TikTok
            // recording/editing and Maps lag moat-up on 4 GB.
            // MAX_PACKET (32767) already bounds the pump buffer
            // above this. UDP apps keep their own datagram sizes;
            // QUIC probes its own path MTU and stays small.
            .setMtu(TUN_MTU)
                // G3.12: the fd from establish() is NON-BLOCKING by
                // default. Without setBlocking(true), the first read
                // with no queued packet returns empty, and the pump
                // loop below breaks on empty — so the pump read the
                // few bring-up packets queued at establish() time and
                // then died forever, while the service, heartbeat and
                // key icon all stayed alive. That is the frozen
                // counter on every build (2/3/4 housekeeping packets,
                // zero app traffic, phone acting offline on Wi-Fi AND
                // 5G). WireGuard's Android app sets blocking(true)
                // explicitly; Rethink's reader is native code built
                // for non-blocking fds. We do neither — until now.
                .setBlocking(true)
                .addAddress(InetAddress.getByName(TUN_ADDRESS), 32)
                // 0.4.51 (Leaks C5): the IPv6 tunnel address
                // (ULA fd00::2/128) alongside the IPv4 one. The
                // ::/0 route below already existed, but with no
                // v6 address the OS had nothing to deliver v6
                // packets to. Whether v6 actually flows is still
                // NEEDS-DEVICE — read the Watch card's v6
                // counters on an IPv6 network (see the fix log).
                .addAddress(InetAddress.getByName(TUN_ADDRESS_V6), 128)
                // G3.11: DNS must NOT be the tunnel's own address.
                // With addDnsServer(TUN_ADDRESS), every moat-up test
                // showed the same signature: DNS blackholed, pump
                // frozen at housekeeping only, phone acting offline
                // on Wi-Fi AND 5G while a store VPN routes fine on
                // the same phone. The lookups are addressed to an
                // address the phone itself owns, and they never
                // reached the pump; with nothing resolving, nothing
                // else even tries, which is why the counter froze.
                // Pointing DNS at 1.1.1.1 instead makes lookups
                // travel INTO the tunnel like any other traffic,
                // where the filter still catches every UDP/53 packet
                // (blocked -> NXDOMAIN, allowed -> forwarded).
                .addDnsServer(InetAddress.getByName("1.1.1.1"))
                // G3.9: full tunnel. The 0.4.8 verdict proved the
                // /32-only design starves: with every encrypted-DNS
                // bypass off, zero DNS ever entered the tunnel.
                // Android delivers an app's DNS to the VPN only when
                // the VPN carries its traffic, so the default routes
                // are what make DNS arrive at all. Non-DNS traffic
                // is forwarded back out untouched (see forwardUdp
                // and TcpState) — never read, never logged.
                .addRoute("0.0.0.0", 0)
                .addRoute("::", 0)
                .addRoute(InetAddress.getByName(TUN_ADDRESS), 32)
                // 0.4.51 (Leaks C5): the v6 tunnel address's own
                // route, mirroring the v4 one above.
                .addRoute(InetAddress.getByName(TUN_ADDRESS_V6), 128)
        // 0.4.40: per-app bypass — each chosen package's traffic
        // skips the tunnel entirely (Android routes it around the
        // VPN). One call per package, each guarded: a package
        // that cannot be disallowed (uninstalled since the list
        // was saved, or a system package) is skipped, never fatal.
        // An empty list changes nothing — fail-closed by default.
        for (pkg in bypass) {
            try {
                builder.addDisallowedApplication(pkg)
            } catch (ignored: Exception) {
                // 0.4.51 (Leaks H7): a package the moat could not
                // disallow (uninstalled since the list was saved,
                // or a system package) is recorded, not swallowed
                // — the owner is told the toggle did not take
                // effect instead of believing it did.
                scope.guardedStoreWrite(store, "bypass-apply-failed") {
                    setBypassApplyFailed(pkg, System.currentTimeMillis())
                }
            }
        }
        val pfd = try {
            builder.establish()
        } catch (e: Exception) {
            null
        }
        if (pfd == null) {
            // G4.23: a failed raise must NEVER clear the owner's intent.
            // establish() can return null transiently (update transition,
            // system busy), not only on revoked permission — and the old
            // code cleared moatEnabled here, which silently killed every
            // auto-retry (BootReceiver and Rejuvenate both require the
            // flag) and left the moat down until the owner tapped raise
            // by hand. Intent is the owner's alone: only her toggle and
            // her consent-decline clear it. The card stays truthful
            // without the clear, because moatRunning requires a fresh
            // heartbeat as well as the flag — a dead tunnel shows
            // "standing by" with a Raise button, and the next
            // restart/revive retries the raise.
            // 0.4.24: guarded — an uncaught store throw here used
            // to escape the SupervisorJob and kill the process.
            scope.guardedStoreWrite(store, "moat-raise-failed") {
                log("DNS Moat could not be raised — tunnel could not be established. Your raise setting is kept, so it will try again.")
            }
            stopSelf()
            return START_NOT_STICKY
        }
        tun = pfd
        running = true
        // 0.4.53: refill the SYN token bucket — see the SYN gate
        // in forwardTcp. Refilled at every establish (raise or
        // restore — the reconnect storm is identical), on the
        // monotonic clock.
        synGate.reset(SystemClock.elapsedRealtime())
        // 0.4.40: a re-establish is not a restoration — capture and
        // clear the flag here so the restore counter below skips.
        // (Cleared here, not in the pfd==null branch: a failed
        // re-establish leaves the service stopping, so the flag
        // can never leak into a later raise.)
        val wasReestablish = reestablishing
        reestablishing = false
        loggedThisRun.clear()
        v6Next.clear()
        // Nov 13 review (solid floor, F7-moat): a restart after
        // a pump death can reach here with live flow sockets
        // still in the maps. 0.4.51 (Moat m2): onPumpDied now
        // closes them itself, so on this path the maps are
        // already empty — this block is the backstop for paths
        // that skipped onPumpDied (a stale pump stopped by the
        // generation guard, which returns before touching the
        // flows). Clearing without closing used to leak the
        // sockets' fds; closeAllFlowSockets closes first,
        // exactly as onDestroy/teardownForReestablish do.
        closeAllFlowSockets()
        // 0.4.29 crash recorder: moat-up transition for the
        // run-state snapshot.
        noteMoatUp()
        // 0.4.39: a fresh tunnel invalidates any armed leak
        // suspicion — a crash loop must not accumulate two
        // sightings across restarts and raise a phantom flag.
        // A genuine leak re-arms and fires within this run.
        scope.launch {
            try {
                store.setLeakSuspect(0L)
            } catch (ignored: Exception) {
            }
        }
        // 0.4.24: guarded — see the raise-failed branch above.
        scope.guardedStoreWrite(store, "moat-raised") {
            log("DNS Moat raised.")
            // 0.4.51 (Leaks C7): the honest limit, in the log —
            // connections already open before this raise stay
            // OUTSIDE the moat until those apps reconnect. The
            // tunnel only ever sees new connections; nothing in
            // code can pull an existing kernel socket into it.
            // (The Watch card should say the same, in her words —
            // see the fix log's UI patch.)
            log("Connections already open before this raise stay outside the moat until those apps reconnect.")
            // 0.4.29 crash recorder: guarded duty resumed — a later
            // process kill is a death, not a clean exit.
            setCleanExit(false)
            // Weekly proof report (0.4.34): the tunnel lived this
            // week, so the week counts as protected.
            setReportMoatUpThisWeek()
        }
        heartbeatJob = scope.launch {
            var beats = 0
            // 0.4.49 (M1): retry a failed persist on the next beat
            // — see GuardianService's heartbeat loop for why.
            var retryPersist = false
            while (isActive) {
                beats++
                // 0.4.45: batched heartbeat (Nov 9 diagnosis #4) —
                // the heartbeat is persisted every 3rd beat (90s),
                // not every beat. The stored value only has to stay
                // inside the freshness windows the Watch reads
                // (RUNNING_FRESH_MS 150s, MOAT_FRESH_MS 180s). A
                // persist failure is still reported, but only the
                // first per run.
                // 0.4.49 (M1): every 3rd beat, was every 4th
                // (120s) — one missed persist at 120s pushed the
                // age to ~240s, past the 150s bar (false "moat
                // down" cascade: card, SelfCheck, ThreatWatch,
                // and a wasted Rejuvenate restore).
                if (beats % HEARTBEAT_PERSIST_BEATS == 1 || retryPersist) {
                    retryPersist = false
                    // 0.4.24: guarded — a transient disk failure on
                    // the heartbeat must not kill the service; only
                    // the first failure per run hits the Watch log.
                    // 0.4.30: Throwable, not Exception — an Error
                    // escaping here used to kill the process silently.
                    try {
                        store.markMoatHeartbeat(System.currentTimeMillis())
                    } catch (e: Throwable) {
                        if (e is kotlinx.coroutines.CancellationException) throw e
                        retryPersist = true
                        reportStoreFailure(store, "moat-heartbeat", e, everyTime = false)
                    }
                }
                // 0.4.45: batched block counts — flush every 2nd
                // beat (60s), plus the 50-block flush in noteBlocked.
                if (beats % BLOCK_FLUSH_BEATS == 0) {
                    flushPendingBlocksAsync()
                    // 0.4.49 — above-par #6: the per-app tracker
                    // counts flush on the same beat (only when
                    // dirty — the blob is small and the beat is
                    // cheap, but a quiet day writes nothing).
                    flushPerAppTrackerCounts()
                    // Nov 13 autonomy (Stage 2): shadow tallies
                    // flush on the same beat — one batch, no
                    // per-packet writes.
                    flushRuleTalliesAsync()
                }
                // Learning filter (0.4.21): refresh the learned
                // caches on the guardian-check cadence (every
                // tenth beat, ~5 minutes) — never per query.
                // 0.4.42: the fetched-knowledge cache refreshes
                // on the same cadence.
                if (beats % LEARN_REFRESH_BEATS == 0) {
                    refreshLearnedCaches()
                    refreshKnowledgeCache()
                    // 0.4.49 — antivirus + anti-malware: the
                    // malware feed + quarantine caches refresh
                    // on the same cadence, so a new verdict or
                    // a new feed entry reaches the moat within
                    // ~5 min. The behavior baselines flush with
                    // them (the encrypted blob), and live flows
                    // belonging to newly-quarantined apps are
                    // cut by the sweep — see below.
                    refreshMalwareCaches()
                    refreshAdsCache()
                    flushBehaviorBaselines()
                    sweepQuarantinedFlows()
                    // Nov 13 autonomy (Stage 2): the authored-rule
                    // cache refreshes on the same cadence — a new
                    // activation reaches the moat within ~5 min.
                    refreshRuleCache()
                    // Nov 13 autonomy (Stage 4a): the bounded
                    // tuned parameters refresh on the same cadence.
                    refreshLearningParameters()
                }
                delay(HEARTBEAT_MS)
            }
        }
        // 0.4.40: TCP idle reap — every 60s, close flows idle over
        // 2 minutes (see sweepIdleTcp). Same scope as the heartbeat:
        // cancelled on teardown, re-created on re-establish.
        sweepJob = scope.launch {
            while (isActive) {
                delay(TCP_SWEEP_MS)
                sweepIdleTcp()
            }
        }
        // G4.20: count ANY unclean moat return, not just the ones
        // Rejuvenate's stale-heartbeat trigger catches. On this
        // phone the moat comes back via Android's START_STICKY
        // restart within seconds of a system kill — long before the
        // 180s staleness window — so the 0.4.19 counter never moved
        // even though the moat returned. The clean-stop flag is the
        // witness: onDestroy (owner lower, clean teardown) sets it
        // true, and a kill never runs onDestroy, so a start that
        // finds intent + no pending restore + an unclean previous
        // run IS a restoration, whichever path brought it back.
        // Pending means Rejuvenate's own path owns the count: skip
        // entirely, never double-count. Clean means an owner raise
        // or clean restart: skip the count, but mark the new run
        // unclean until its own onDestroy. Async so onStartCommand
        // never blocks; failures are swallowed, never thrown.
        // 0.4.40: a bypass-list re-establish is not a restoration
        // — the tunnel was rebuilt by the owner's toggle, not
        // recovered from a death — so the whole launch is skipped
        // when this start came from ACTION_REESTABLISH.
        if (!wasReestablish) {
            scope.launch {
                try {
                    val enabled = store.moatEnabled.first()
                    val pending = store.moatRestorePending.first()
                    val clean = store.moatCleanStop.first()
                    if (!pending) {
                        if (enabled && !clean) {
                            store.markMoatRestored()
                            store.log("Heather restored the moat.")
                        }
                        store.setMoatCleanStop(false)
                    }
                } catch (ignored: Exception) {
                }
            }
        }
        // The generation is captured here, on the main thread, so a
        // pump thread that starts late still carries its own run's
        // number — see pumpGeneration.
        val generation = ++pumpGeneration
        worker = Thread({
            // 0.4.59: the pump is the single thread every packet
            // crosses; DISPLAY priority lets it drain a burst and
            // get out of the foreground app's way instead of
            // smearing contention across the whole burst.
            try {
                Process.setThreadPriority(Process.THREAD_PRIORITY_DISPLAY)
            } catch (ignored: Exception) {
            }
            pump(pfd, generation)
        }, "dns-moat").apply { start() }
        return START_STICKY
    }

    /**
     * Nov 13 review (solid floor, F5-moat): the system revoked
     * the VPN — another VPN took over, or the owner disconnected
     * it in Settings. Same honesty as a pump death: stop the
     * heartbeat so the card stops claiming protection, drop the
     * tunnel, and leave the stored heartbeat to go stale so
     * Rejuvenate's cadence retries the raise. stopSelf() is
     * deliberately not called, for the same reason as in
     * onPumpDied: onDestroy would clear the heartbeat and blind
     * the retry. The log fires only when the moat was actually
     * up — a revoke arriving after the moat already died stays
     * silent. Never throws.
     */
    override fun onRevoke() {
        val wasRunning = running
        running = false
        heartbeatJob?.cancel()
        sweepJob?.cancel()
        // 0.4.51: RST every live TCP client BEFORE the tunnel
        // closes — see rstAllTcpClients. Same gap as
        // onPumpDied: a revoke used to close the tun under live
        // sessions with no warning (Dec 6, #1). The tun is
        // still open, so the RSTs reach the clients.
        rstAllTcpClients()
        try {
            tun?.close()
        } catch (ignored: Exception) {
        }
        // 0.4.51 (Moat M2): close the flow sockets now — the old
        // code left them for the revive to reap, and byte-carrying
        // TCP readers then looped forever on the 300s re-arm,
        // holding a reader permit + thread + fd until a revive
        // capped at 6/hour. Closing a socket unblocks its reader,
        // which exits and releases its permit (see tcpRelayReader's
        // closed check on the timeout path). No re-raise is
        // attempted here: a revoke means another VPN took over or
        // the owner disconnected it in Settings, so the moat must
        // not yank the tunnel back — Rejuvenate's cadence retries
        // the raise (see the fix log).
        closeAllFlowSockets()
        // 0.4.51 (Moat m19): clear the per-run sets for symmetry
        // with onStartCommand — a later raise in the same service
        // instance reuses them otherwise, so "blocked X" log lines
        // stay deduped across runs and the v6 histogram mixes runs.
        // The drop counters are NOT cleared: they are
        // per-service-lifetime and reported once in onDestroy.
        loggedThisRun.clear()
        v6Next.clear()
        if (wasRunning) {
            scope.guardedStoreWrite(store, "moat-revoked") {
                log(
                    "DNS Moat was disconnected by the system — " +
                        "the moat will try to come back on its own."
                )
            }
        }
        super.onRevoke()
    }

    /**
     * 0.4.50: RST every live TCP client before the tunnel
     * closes. The teardown used to close the tun first and the
     * flows after — and a RST written to a closed tun dies
     * silently inside sendTcp's swallowed catch, so the client
     * never learns the connection is gone: a game hangs on a
     * dead session until its own timeout instead of
     * reconnecting at once (the Pop Slots symptom, Dec 5).
     * This runs while the tun is still open, before
     * tun.close(), in all four teardown paths: onDestroy,
     * teardownForReestablish, onRevoke (0.4.51), and
     * onPumpDied (0.4.51). Same pattern as the idle sweep
     * (sweepIdleTcp): mark closed under the tcb lock, then
     * RST, one flow at a time so a bad flow can't stop the
     * rest. Orderly restores only — a process kill never runs
     * onDestroy, so a killed moat still drops sessions
     * silently; nothing can fix that from inside the service.
     * 0.4.51 (Moat M6): RST is TCP-only — UDP/QUIC sessions
     * get no in-protocol signal at all (none exists), so the
     * live UDP count at each teardown is recorded in
     * [udpTeardownUnnotified] and reported in the destroy log.
     * Whether the pre-connect RST's sequence number is
     * honoured by the peer stack is UNVERIFIED — it needs an
     * on-device packet capture, not a code read.
     */
    private fun rstAllTcpClients() {
        // 0.4.51 (Moat M6): UDP flows are closed without any
        // notice to the client — record how many, per teardown.
        udpTeardownUnnotified += udpFlows.size
        // 0.4.51 (B7): the RST loop lives in teardownWithRst
        // (top-level, internal for tests). The closeTun step is
        // a no-op here: rstAllTcpClients never closed the
        // tunnel — each call site closes it after the RSTs, in
        // its own try/catch. The ordering the tests pin (RSTs
        // before closeTun) is exactly the order the call sites
        // keep: rstAllTcpClients() first, tun?.close() after.
        teardownWithRst(tcpFlows, ::sendTcpRst) {}
    }

    /**
     * 0.4.51 (Moat M2): closes every live flow socket and clears
     * both flow maps — the shared teardown step that onDestroy,
     * teardownForReestablish, onPumpDied, and onRevoke all need.
     * Closing a socket unblocks its reader thread, which then
     * exits on its own and releases its reader permit in its
     * finally (see tcpRelayReader / udpRelayReader). The same
     * block used to be copied in three places; the fourth copy
     * (onPumpDied/onRevoke) is why it is a helper now. Callers
     * RST first where a signal is owed — this helper only
     * closes. Never throws.
     */
    private fun closeAllFlowSockets() {
        try {
            udpFlows.values.forEach { flow ->
                try { flow.socket.close() } catch (ignored: Exception) {}
            }
            udpFlows.clear()
            tcpFlows.values.forEach { tcb ->
                synchronized(tcb) { tcb.closed = true }
                // 0.4.54: return queued upload bytes to the
                // shared budget; socket close unblocks writers.
                tcb.writeQueue.clear()
                try { tcb.socket?.close() } catch (ignored: Exception) {}
            }
            tcpFlows.clear()
        } catch (ignored: Exception) {
        }
    }

    override fun onDestroy() {
        running = false
        // 0.4.51 (Leaks H8): stop watching tethering with the
        // service — the callback holds this service, and the
        // stored value is only meaningful while the moat runs.
        unregisterTetheringCallback()
        // 0.4.28: remember whether a tunnel ever lived in this run. A
        // failed establish() stops the service with tun still null —
        // and that run must NOT clear the heartbeat or mark a clean
        // stop. Rejuvenate retries only on a stale NONZERO heartbeat;
        // wiping it here blinds the retry, breaking the "will try
        // again" promise on the raise-failed log line. The owner's
        // raise intent already survives (0.4.23); this keeps the
        // retry alive with it.
        val hadTunnel = tun != null
        heartbeatJob?.cancel()
        // 0.4.40: the idle-reap sweep stops with the service.
        sweepJob?.cancel()
        // 0.4.50: RST every live TCP client BEFORE the tunnel
        // closes — see rstAllTcpClients. A RST written after
        // tun.close() dies silently in sendTcp's swallowed
        // catch, and the client hangs on a dead session until
        // its own timeout instead of reconnecting at once.
        rstAllTcpClients()
        // Closing the tunnel unblocks the worker thread's read.
        try {
            tun?.close()
        } catch (ignored: Exception) {
        }
        try {
            worker?.join(PUMP_JOIN_TIMEOUT_MS)
        } catch (ignored: Exception) {
        }
        tun = null
        worker = null
        // Tear down the forwarders: closing their sockets unblocks
        // their reader threads, which then exit on their own. The
        // pools themselves are left alone (bounded pool threads
        // idle out) so a reused service instance keeps working pools.
        // (0.4.50: the RSTs already went out in rstAllTcpClients
        // above, while the tun was still open; the flows were
        // marked closed there, so the readers below exit without
        // sending a second RST.)
        closeAllFlowSockets()
        val seen = packetsSeen
        val v6 = dropNonIpV6
        val other = dropNonIpOther
        val nonUdp = dropNonUdp
        val wrongPort = dropWrongPort
        val parseFail = dropParseFail
        val forwardFail = dropForwardFail.get()
        val tcpHist = "$tcpConn,$tcpOk,$tcpFail,$tcpRst"
        val tcpFailHist =
            "$tcpFailProtect,$tcpFailRefused,$tcpFailTimeout,$tcpFailClosed,$tcpFailOther,$tcpSynResend"
        // 0.4.29: the bounded pool's drop count rides the drops
        // line as the 7th number.
        val dropped = poolDropped.get()
        val nextHist = synchronized(v6Next) {
            v6Next.entries.sortedBy { it.key }
                .joinToString(",") { "${it.key}=${it.value}" }
        }
        // 0.4.24: guarded — a store throw during teardown must
        // not kill the process either.
        // 0.4.29 crash recorder: onDestroy only runs on an orderly
        // teardown (a kill never runs it) — this stop was clean.
        scope.guardedStoreWrite(store, "moat-stopped") {
            setCleanExit(true)
            if (hadTunnel) {
                clearMoatHeartbeat()
                // G4.20: this teardown ran, so the stop was clean. The
                // next start is an owner raise, not a restoration —
                // unless a later run dies without reaching here.
                setMoatCleanStop(true)
            }
            // 0.4.28: else establish() never succeeded this run — leave
            // the stale heartbeat and the clean-stop flag alone, so
            // Rejuvenate's cadence sees a stale nonzero heartbeat and
            // retries the raise. The raise-failed branch in
            // onStartCommand already told the Watch card.
            // 0.4.45: batched counts — flush what's pending so a
            // clean lower doesn't drop the batch. NOTE: this runs
            // inside guardedStoreWrite, which is launch{} (see
            // StoreGuard.kt), so the flush is async like the
            // others — a process kill in the teardown window can
            // still lose one diagnostic batch (Nov 13 correction
            // to the 0.4.45 record).
            val pendingMoat = pendingMoatBlocks.getAndSet(0)
            val pendingLearned = pendingLearnedBlocks.getAndSet(0)
            if (pendingMoat > 0) addMoatBlocks(pendingMoat)
            if (pendingLearned > 0) addLearnedBlocks(pendingLearned)
            // 0.4.52: the malware batch was never flushed here
            // (0.4.49 added the counter without a destroy flush,
            // so a clean lower could drop up to one batch) — and
            // the new ads batch would have inherited the same gap.
            // Both flush with the moat/learned batches above, so
            // a clean lower drops nothing.
            val pendingMalware = pendingMalwareBlocks.getAndSet(0)
            val pendingAds = pendingAdsBlocks.getAndSet(0)
            if (pendingMalware > 0) addMalwareBlocks(pendingMalware)
            if (pendingAds > 0) addAdsBlocks(pendingAds)
            // Nov 13 autonomy (Stage 2): flush what's pending in
            // the rule tallies too, so a clean lower doesn't drop
            // the shadow batch. Best-effort inside this guarded
            // block, like the counters above.
            flushRuleTallies(this)
            setMoatPackets(seen)
            setMoatDrops(v6, other, nonUdp, wrongPort, parseFail, forwardFail, dropped)
            setMoatV6Next(nextHist)
            setMoatTcp(tcpHist)
            setMoatTcpFail(tcpFailHist)
            // 0.4.51 (Leaks C5, Moat m4, game transport): the
            // new structured counters persist here, once per
            // run, so the Watch card can show them after the
            // run ends (see the fix log's UI patches).
            setMoatV6Bytes(v6Bytes)
            val uidSnapshot = uidFlowsSnapshot()
            setMoatUidFlows(uidSnapshot)
            log("DNS Moat pump saw $seen packets this run.")
            // 0.4.51 diagnostics: the new counters, logged only
            // when non-zero — they are the numbers the fix log
            // says to read off the phone after a drop. The
            // setMoatDrops 7-number string is NOT extended here
            // (the UI parses it by position).
            val writeFail = tcpWriteFail.get()
            if (writeFail > 0) log("TCP writes failed this run: $writeFail.")
            val dnsDropped = dnsPoolDropped.get()
            if (dnsDropped > 0) log("DNS queries dropped at the pool this run: $dnsDropped.")
            if (synGateTrips > 0) log("SYN-gate trips this run: $synGateTrips.")
            // 0.4.53 freeze-fix counters: which ceiling bit, and
            // whether the cache carried the lookups. Same
            // non-zero-only shape as the counters above.
            val cacheHits = dnsCacheHits.get()
            if (cacheHits > 0) log("DNS answers served from cache this run: $cacheHits.")
            if (udpEvictions > 0) log("UDP flows evicted oldest-idle at the cap this run: $udpEvictions.")
            if (udpCapDrops > 0) log("UDP flows dropped at the cap (none idle enough to evict) this run: $udpCapDrops.")
            val readerRefused = readerRefusals.get()
            if (readerRefused > 0) log("Reader-permit refusals this run: $readerRefused.")
            val ioRefused = ioRefusals.get()
            if (ioRefused > 0) log("Connect-permit refusals this run: $ioRefused.")
            // 0.4.54: upload backpressure — segments dropped at a
            // full write queue (that flow stalled, moat did not).
            val queueDrops = writerQueueDrops.get()
            if (queueDrops > 0) log("Upload segments dropped at full write queues this run: $queueDrops.")
            if (sniSeen443 > 0) {
                log("Port-443 flows with an SNI parse attempted: $sniSeen443; still unknown after reassembly: $sniNull443.")
            }
            if (udpTeardownUnnotified > 0) log("UDP flows closed unnotified by teardowns this run: $udpTeardownUnnotified.")
            if (dropV6Unhandled > 0) log("IPv6 fragment/IPsec packets dropped this run: $dropV6Unhandled.")
            // 0.4.51 (Leaks C5): v6 packets + bytes together —
            // the pair is the proof v6 really flowed (see the
            // C5 fix log: read these on an IPv6 network).
            if (v6Bytes > 0) log("IPv6 traffic this run: $v6 packets, $v6Bytes bytes.")
            // 0.4.51 (game transport): flows by transport as
            // the moat saw them — the numbers the Pop Slots /
            // Pirates question needs (which transport had live
            // flows when the drop hit is in the drop snapshot,
            // see onPumpDied).
            if (tcpFlowsCreated > 0 || udpFlowsCreated > 0) {
                log("Flows created this run: $tcpFlowsCreated TCP, $udpFlowsCreated UDP.")
            }
            // 0.4.51 (Moat m4): per-UID flow counts. UIDs only,
            // never names — the card resolves them at display
            // time, like the per-app tracker report.
            if (uidSnapshot.isNotEmpty()) {
                log("Flows by app this run (uid=TCP,UDP,gated): $uidSnapshot.")
            }
            log("DNS Moat lowered.")
        }
        // 0.4.29 crash recorder: the moat is down by owner choice
        // (this teardown ran) — part of the run-state snapshot.
        noteMoatDown()
        super.onDestroy()
    }

    /**
     * 0.4.29 crash recorder: moat up/down transitions feed the
     * run-state snapshot ("where was she when it died").
     * Fire-and-forget and guarded — a note must never break the
     * transition it notes.
     */
    private fun noteMoatUp() {
        scope.guardedStoreWrite(store, "run-state") { updateRunStateField("moat", "up") }
    }

    private fun noteMoatDown() {
        scope.guardedStoreWrite(store, "run-state") { updateRunStateField("moat", "down") }
    }

    /**
     * 0.4.40: in-place tunnel teardown for a bypass-list
     * re-establish. Mirrors the teardown in onDestroy, minus the
     * parts that belong to a real stop: no heartbeat clearing, no
     * clean-stop flag, no counter reporting, no stopSelf — the
     * establish path right after it re-creates everything. The
     * pump thread exits when the fd closes under it (an Exception
     * on read breaks its loop cleanly); the flow sockets are
     * closed so their reader threads exit the same way. Counters
     * keep accumulating across the rebuild — they are per service
     * lifetime, reported once in onDestroy.
     */
    private fun teardownForReestablish() {
        running = false
        heartbeatJob?.cancel()
        sweepJob?.cancel()
        // 0.4.50: RST every live TCP client BEFORE the tunnel
        // closes — see rstAllTcpClients. Same reason as in
        // onDestroy: a RST written after tun.close() dies
        // silently, and the client hangs on a dead session
        // until its own timeout instead of reconnecting at
        // once. This is the in-place rebuild path, so it fires
        // on every bypass-list re-establish, not just a stop.
        rstAllTcpClients()
        try {
            tun?.close()
        } catch (ignored: Exception) {
        }
        try {
            worker?.join(PUMP_JOIN_TIMEOUT_MS)
        } catch (ignored: Exception) {
        }
        tun = null
        worker = null
        closeAllFlowSockets()
    }

    /**
     * 0.4.40: TCP idle reap. UDP flows are reaped after 600s idle
     * (10 minutes, 0.4.41),
     * but TCP flows lingered forever unless closed cleanly — a game
     * or social app that holds connections open without closing
     * them left a TCB, a socket, and buffers behind for the whole
     * moat run, squeezing a 4 GB phone. Every 60s this closes
     * flows idle over 2 minutes: RST so the client learns at once
     * instead of hanging on a dead connection, then socket close
     * and removal (the same pattern as closeTcb, plus the RST).
     * 0.4.41: gated on flow count — a game holding quiet sessions
     * open (lobby, matchmaking, menus) is normal, not a leak,
     * and reaping one RSTs a live session the game still wants
     * (the game reported "no internet" and did not reconnect).
     * The reap now only fires when more than MAX_TCP_FLOWS flows
     * are alive, i.e. under real memory pressure — the protection
     * it was built for, without ever firing during normal play.
     * A failure anywhere in the sweep is swallowed — a sweep must
     * never kill the service. Runs on the service scope, never on
     * the packet pump.
     */
    private fun sweepIdleTcp() {
        // 0.4.41: normal play never reaps — see the doc above.
        if (tcpFlows.size <= MAX_TCP_FLOWS) return
        try {
            val now = System.currentTimeMillis()
            // Nov 13 autonomy (Stage 6, R1): the count is read
            // once — the gate above already passed, so every
            // flow in this sweep is judged against the same
            // pressure reading, exactly as before.
            val flowCount = tcpFlows.size
            for ((key, tcb) in tcpFlows) {
                try {
                    // Nov 13 autonomy (Stage 6, R1): the reap
                    // decision is the pure predicate below —
                    // pressure gate AND idle past the limit.
                    // 0.4.51 (Moat M3): the limit depends on
                    // byte history. A flow that has carried
                    // bytes in either direction (the R1
                    // read-timeout exemption) gets the 15-minute
                    // exempt limit; a zero-byte flow keeps the
                    // 120s limit. The old code reaped exempt,
                    // alive game sessions after 120s of silence
                    // whenever the phone passed 256 live flows
                    // — the 0.4.41 lesson, repeated. Exemption
                    // from the socket timeout is still not
                    // exemption from the sweep: the sweep is the
                    // only reaper for exempt flows, so the limit
                    // is longer, not immunity.
                    val idleLimitMs =
                        if (tcpReadTimeoutExempt(
                                tcb.bytesClientToServer, tcb.bytesServerToClient
                            )
                        ) {
                            TCP_IDLE_EXEMPT_MS
                        } else {
                            TCP_IDLE_MS
                        }
                    if (!tcpIdleSweepShouldReap(
                            flowCount, MAX_TCP_FLOWS,
                            now - tcb.lastActivity, idleLimitMs
                        )
                    ) continue
                    synchronized(tcb) {
                        if (!tcb.closed) {
                            tcb.closed = true
                            sendTcpRst(tcb)
                        }
                    }
                    tcb.writeQueue.clear()
                    try { tcb.socket?.close() } catch (ignored: Exception) {}
                    tcpFlows.remove(key, tcb)
                } catch (ignored: Exception) {
                }
            }
        } catch (ignored: Exception) {
        }
    }

    // NOTE: onBind is intentionally NOT overridden. VpnService's own
    // binder is how the system attaches to the tunnel; returning null
    // here would break the VPN entirely.

    /**
     * Learning filter (0.4.21) helpers. The block check is static
     * OR fetched knowledge (0.4.42) OR learnedBlocked, in that
     * order: the static list outranks a learned LEGITIMATE verdict,
     * which is never consulted here at all — allowed names simply
     * do not block. A name blocked by learning alone (not static)
     * is what the card's separate learned count counts; a name
     * blocked by fetched knowledge alone counts as neither.
     */
    private fun normalizeLearnedName(raw: String): String {
        // 0.4.57 efficiency: DNS/SNI names arrive already
        // normalized almost always; trim/trimEnd/lowercase each
        // allocate, and this runs several times per query.
        // Fast path returns the input untouched (zero alloc).
        var clean = raw.isNotEmpty() && raw.first() > ' ' &&
            raw.last() > ' ' && !raw.endsWith(".")
        if (clean) {
            for (c in raw) if (c in 'A'..'Z') { clean = false; break }
        }
        return if (clean) raw else raw.trim().trimEnd('.').lowercase()
    }

    /**
     * 0.4.55 — content-CDN hard allow: fbcdn.net is Facebook's
     * photo/video CDN. Older static/knowledge lists suffix-
     * blocked it, so Facebook text loaded but media never did
     * ("not loading all the way", Dec 15). Stored knowledge
     * merges append-only and learned entries persist, so
     * removing it from the lists alone cannot unblock phones
     * that already merged it — this override wins over every
     * block source below. Tracker names (facebook.net,
     * analytics.facebook.com, an.facebook.com) stay blocked.
     */
    private fun isContentCdnAllowed(name: String): Boolean =
        decisionBits(name) and DECISION_CONTENT_ALLOWED != 0

    /**
     * 0.4.59: the memoized list verdicts for one name (see
     * dnsDecisionCache). Computed once per name per list
     * generation; every helper below reads bits instead of
     * re-walking the sets. Semantics are exactly the helpers'
     * old bodies — the bits are those walks, cached.
     */
    private fun decisionBits(rawName: String): Int {
        val name = normalizeLearnedName(rawName)
        if (name.isEmpty()) return 0
        dnsDecisionCache[name]?.let { return it }
        var bits = 0
        if (contentCdnAllowedRaw(name)) bits = bits or DECISION_CONTENT_ALLOWED
        if (DnsMoat.isBlocked(name)) bits = bits or DECISION_STATIC
        if (DnsMoat.isInSet(name, knowledgeCache)) bits = bits or DECISION_KNOWLEDGE
        if (DnsMoat.isInSet(name, learnedBlockedCache)) {
            bits = bits or DECISION_LEARNED_BLOCKED
        }
        if (DnsMoat.isInSet(name, learnedAllowedCache)) {
            bits = bits or DECISION_LEARNED_ALLOWED
        }
        if (DnsMoat.isInSet(name, malwareDomainCache)) bits = bits or DECISION_MALWARE
        if (AdsFeed.matchesAdDomain(name, adsDomainCache)) bits = bits or DECISION_ADS
        if (dnsDecisionCache.size >= DECISION_CACHE_MAX) dnsDecisionCache.clear()
        dnsDecisionCache[name] = bits
        return bits
    }

    private fun contentCdnAllowedRaw(name: String): Boolean {
        // 0.4.57 full-compat audit: Dec 14 ads expansion imported
        // TikTok first-party API hosts (imapi-sg.isnssdk.com DMs,
        // i/hotapi-va.isnssdk.com register/settings) and TikTok
        // degraded moat-up. Allowlist covers content/API families
        // of major apps; ads hosts stay blocked (exceptions
        // first). Static array — no per-call allocation.
        // 0.4.59: the suffix test no longer builds ".$allowed"
        // strings (27 allocations per call, several calls per
        // query): endsWith + the dot check is the same test.
        if (name.startsWith("pangolin")) return false
        if (name == "ads-interfaces.sc-cdn.net") return false
        if (name.endsWith("-ad.byteoversea.com")) return false
        if (name == "p3-ad-sign.byteimg.com") return false
        for (allowed in CONTENT_CDN_ALLOWED) {
            if (name == allowed) return true
            if (name.length > allowed.length && name.endsWith(allowed) &&
                name[name.length - allowed.length - 1] == '.'
            ) {
                return true
            }
        }
        return false
    }

    private fun isBlockedAny(rawName: String): Boolean {
        val bits = decisionBits(rawName)
        if (bits and DECISION_CONTENT_ALLOWED != 0) return false
        return bits and (DECISION_STATIC or DECISION_KNOWLEDGE or
            DECISION_LEARNED_BLOCKED) != 0
    }

    private fun isLearnedOnly(rawName: String): Boolean {
        val bits = decisionBits(rawName)
        return bits and DECISION_STATIC == 0 &&
            bits and DECISION_LEARNED_BLOCKED != 0
    }

    /** Reloads the learned caches from the store. Never throws. */
    private suspend fun refreshLearnedCaches() {
        try {
            learnedBlockedCache = store.learnedBlocked.first()
            learnedAllowedCache = store.learnedAllowed.first()
            unsureHeldCache = store.learnedUnsure.first()
            dnsDecisionCache.clear() // 0.4.59: verdicts changed
        } catch (ignored: Exception) {
        }
    }

    /** Reloads the fetched-knowledge cache from the store. Never throws. */
    private suspend fun refreshKnowledgeCache() {
        try {
            knowledgeCache = store.knowledgeDomains.first()
            dnsDecisionCache.clear() // 0.4.59: verdicts changed
        } catch (ignored: Exception) {
        }
    }

    /**
     * 0.4.49 — antivirus + anti-malware: reloads the malware
     * feed domains and the quarantine set from the store.
     * Never throws. A failed read leaves the previous caches
     * in place — a stale feed is safer than an empty one.
     * 0.4.49 — above-par #5: the raw-IP denylist rides the
     * same refresh.
     */
    /**
     * 0.4.52 — ads + pop-up blocker: reloads the curated
     * ads list from the store. Never throws. A failed read
     * leaves the previous cache in place — a stale list is
     * safer than an empty one.
     */
    private suspend fun refreshAdsCache() {
        try {
            adsDomainCache = AdsFeed.decodeEntriesBlob(store.getAdsEntriesRaw())
            dnsDecisionCache.clear() // 0.4.59: verdicts changed
        } catch (ignored: Exception) {
        }
    }

    private suspend fun refreshMalwareCaches() {
        try {
            malwareDomainCache = MalwareFeed.malwareDomainNames(
                MalwareFeed.decodeEntriesBlob(store.getMalwareEntriesRaw())
            )
            dnsDecisionCache.clear() // 0.4.59: verdicts changed
        } catch (ignored: Exception) {
        }
        try {
            quarantineCache = MalwareQuarantine.packageNames(
                MalwareQuarantine.decodeEntriesBlob(store.getQuarantineRaw())
            )
        } catch (ignored: Exception) {
        }
        try {
            ipBlockCache = IpBlocklist.decodeEntriesBlob(store.getIpEntriesRaw())
            ipBlockGeneration++ // 0.4.59: flows recheck next packet
        } catch (ignored: Exception) {
        }
    }

    /**
     * 0.4.49 — above-par #5: true when the destination IP is
     * on the raw-IP denylist. Port 53 is never blocked —
     * DNS queries to the upstream resolver are the moat's own
     * plumbing (see [IpBlocklist]). A single HashSet lookup;
     * the feed entries were canonicalized at parse time with
     * [IpBlocklist.normalizeIp], which renders the same
     * RFC 5952 compressed form Android's getHostAddress
     * produces for the destination, so no extra parse happens
     * here. Only consulted when the list is non-empty.
     */
    private fun isBlockedIp(dstIpHostAddress: String?, dstPort: Int): Boolean {
        if (ipBlockCache.isEmpty()) return false
        if (dstPort == 53) return false
        return ipBlockCache.contains(dstIpHostAddress)
    }

    /** 0.4.49 — antivirus + anti-malware: reloads the behavior baselines from the encrypted store. Never throws. */
    private suspend fun refreshBehaviorBaselines() {
        try {
            val loaded = AppBehaviorWatch.decodeBaselinesBlob(store.getBehaviorBaselinesRaw())
            behaviorBaselines.clear()
            behaviorBaselines.putAll(loaded)
        } catch (ignored: Exception) {
        }
    }

    /**
     * 0.4.49 — antivirus + anti-malware: persists the behavior
     * baselines blob (encrypted). Never throws except
     * cancellation, which is rethrown (the file's convention).
     */
    private suspend fun flushBehaviorBaselines() {
        try {
            store.setBehaviorBaselinesRaw(AppBehaviorWatch.encodeBaselines(behaviorBaselines))
        } catch (e: Exception) {
            if (e is kotlinx.coroutines.CancellationException) throw e
        }
    }

    /**
     * 0.4.49 — above-par #6: records one blocked tracker for
     * the owning UID. The day rolls over on the first block
     * after midnight — yesterday's counts are cleared, never
     * carried into today. Unknown UIDs (< 0) record nothing.
     * Thread-safe: the packet path is multi-threaded, so the
     * day check + increment hold the map lock.
     */
    private fun notePerAppBlocked(uid: Int) {
        if (uid < 0) return
        val day = PerAppTrackerReport.dayEpoch(System.currentTimeMillis())
        synchronized(perAppCounts) {
            if (day != perAppDayEpoch) {
                perAppCounts.clear()
                perAppDayEpoch = day
            }
            if (!perAppCounts.containsKey(uid) &&
                perAppCounts.size >= PerAppTrackerReport.MAX_APPS
            ) {
                return
            }
            perAppCounts.getOrPut(uid) { AtomicInteger(0) }.incrementAndGet()
        }
        perAppDirty = true
    }

    /**
     * 0.4.49 — above-par #6: persists the per-app tracker
     * counts blob (encrypted, UID→count only — never names).
     * Runs on the 60s block-flush beat, only when dirty. A
     * failed write stays dirty and retries next beat.
     */
    private suspend fun flushPerAppTrackerCounts() {
        if (!perAppDirty) return
        perAppDirty = false
        val day = synchronized(perAppCounts) {
            val counts = perAppCounts.entries.associate { it.key to it.value.get() }
            PerAppTrackerReport.DayCounts(perAppDayEpoch, counts)
        }
        try {
            store.setPerAppTrackerCountsRaw(PerAppTrackerReport.encode(day))
        } catch (e: Exception) {
            if (e is kotlinx.coroutines.CancellationException) throw e
            perAppDirty = true
        }
    }

    /**
     * 0.4.49 — above-par #6: reloads today's per-app tracker
     * counts from the encrypted store (pump start). Never
     * throws. Yesterday's blob loads as-is; the first block
     * of the new day resets it (see [notePerAppBlocked]) and
     * the ViewModel filters by today at display time.
     */
    private suspend fun refreshPerAppTrackerCounts() {
        try {
            val loaded = PerAppTrackerReport.decode(store.getPerAppTrackerCountsRaw())
            synchronized(perAppCounts) {
                perAppCounts.clear()
                perAppDayEpoch = loaded.dayEpoch
                for ((uid, count) in loaded.counts) {
                    perAppCounts[uid] = AtomicInteger(count)
                }
            }
            perAppDirty = false
        } catch (ignored: Exception) {
        }
    }

    /** 0.4.49 — antivirus + anti-malware: true when [rawName] is a known-malicious domain in the feed. Never throws. */
    private fun isMalwareDomain(rawName: String): Boolean =
        decisionBits(rawName) and DECISION_MALWARE != 0

    /**
     * 0.4.52 — ads + pop-up blocker: true when [rawName] is
     * a curated ad-server domain, or a subdomain of one.
     * Hash lookup (see [AdsFeed.matchesAdDomain]) — never
     * the linear scan, so a ~3,500-entry list costs no more
     * per query than a short one.
     */
    private fun isAdDomain(rawName: String): Boolean {
        val bits = decisionBits(rawName)
        if (bits and DECISION_CONTENT_ALLOWED != 0) return false
        return bits and DECISION_ADS != 0
    }

    /**
     * 0.4.49 — antivirus + anti-malware: the package names
     * owning [uid], through the small bounded LRU above. Only
     * consulted when the quarantine set is non-empty, so the
     * common path costs nothing. A lookup failure yields an
     * empty list — fail-open, never a block on what cannot be
     * read. Names live in memory only — never persisted,
     * never logged. Never throws.
     */
    private fun packagesForUid(uid: Int): List<String> {
        if (uid < 0) return emptyList()
        val cached = uidPackageCache[uid]
        if (cached != null) return cached
        val names = try {
            packageManager.getPackagesForUid(uid)?.toList() ?: emptyList()
        } catch (t: Throwable) {
            emptyList()
        }
        uidPackageCache[uid] = names
        return names
    }

    /** 0.4.49 — antivirus + anti-malware: true when [uid] owns any quarantined package. Empty quarantine = false at once. Never throws. */
    private fun isQuarantinedUid(uid: Int): Boolean {
        return try {
            val quarantined = quarantineCache
            if (quarantined.isEmpty() || uid < 0) return false
            MalwareQuarantine.uidIsQuarantined(packagesForUid(uid), quarantined)
        } catch (t: Throwable) {
            false
        }
    }

    /**
     * 0.4.49 — antivirus + anti-malware: the UID owning a UDP
     * flow's tuple, via the kernel table (API 29+). INVALID_UID
     * on any failure — never a block on what cannot be read.
     * STILL-TO-PROVE (on-device): whether the tunnel-visible
     * tuple matches the kernel table for UDP the way the TCP
     * path's still-to-prove notes (see resolveFlowUid) — an
     * unconnected UDP socket may yield no owner, and the
     * kill-switch then silently misses that flow. New TCP
     * flows and DNS-over-TCP are still cut; the UDP leg is
     * defense in depth, not the whole enforcement.
     */
    private fun resolveUdpOwnerUid(
        srcAddr: ByteArray,
        srcPort: Int,
        dstAddr: ByteArray,
        dstPort: Int
    ): Int {
        if (Build.VERSION.SDK_INT < Build.VERSION_CODES.Q) return INVALID_UID
        return try {
            val cm = getSystemService(ConnectivityManager::class.java) ?: return INVALID_UID
            val local = InetSocketAddress(InetAddress.getByAddress(srcAddr), srcPort)
            val remote = InetSocketAddress(InetAddress.getByAddress(dstAddr), dstPort)
            val uid = cm.getConnectionOwnerUid(PROTOCOL_UDP, local, remote)
            if (uid < 0) INVALID_UID else uid
        } catch (t: Throwable) {
            INVALID_UID
        }
    }

    /**
     * 0.4.49 — antivirus + anti-malware: true when the DNS
     * query in [packet] comes from a quarantined app
     * (kill-switch, DNS leg). Only consulted when the
     * quarantine set is non-empty; the UID resolve is one
     * system call per query in that state only, and a failure
     * fails open. Never throws.
     */
    private fun isQuarantinedDnsQuery(
        packet: ByteArray,
        isV6: Boolean,
        udpStart: Int
    ): Boolean {
        return try {
            if (quarantineCache.isEmpty()) return false
            val srcAddr = packet.copyOfRange(if (isV6) 8 else 12, if (isV6) 24 else 16)
            val dstAddr = packet.copyOfRange(if (isV6) 24 else 16, if (isV6) 40 else 20)
            val srcPort = DnsMoat.u16(packet, udpStart)
            val dstPort = DnsMoat.u16(packet, udpStart + 2)
            val uid = resolveUdpOwnerUid(srcAddr, srcPort, dstAddr, dstPort)
            if (uid < 0) return false
            isQuarantinedUid(uid)
        } catch (t: Throwable) {
            false
        }
    }

    /**
     * 0.4.49 — antivirus + anti-malware: one behavior
     * observation for [uid] and [sniName] at [nowMillis].
     * The watch is warn-only by design — a signal never
     * blocks, never quarantines. A signal records once per
     * UID per moat run (verdict time in the store, for
     * ThreatWatch's finding) with a generic log line; the
     * card's 24-hour freshness keeps it visible. SNI only —
     * the DNS path has no UID. Never throws.
     */
    private fun noteBehavior(uid: Int, sniName: String, nowMillis: Long) {
        try {
            if (uid < 0 || sniName.isBlank()) return
            val observation = AppBehaviorWatch.observe(
                baseline = behaviorBaselines[uid],
                uid = uid,
                domain = sniName,
                nowMillis = nowMillis,
                isTrackerDomain = { name -> isBlockedAny(name) || isMalwareDomain(name) }
            )
            behaviorBaselines[observation.baseline.uid] = observation.baseline
            if (behaviorBaselines.size > AppBehaviorWatch.Params().maxApps) {
                val pruned = AppBehaviorWatch.prune(
                    behaviorBaselines, AppBehaviorWatch.Params().maxApps
                )
                behaviorBaselines.clear()
                behaviorBaselines.putAll(pruned)
            }
            if (observation.signal != AppBehaviorWatch.Signal.NONE &&
                behaviorAnomalyLogged.add(uid)
            ) {
                scope.guardedStoreCounter(store, "behavior-anomaly") {
                    setBehaviorAnomalyAt(nowMillis)
                }
                scope.guardedStoreWrite(store, "behavior-anomaly-log") {
                    log("An app you trust started talking to new trackers — Heather is watching it.")
                }
            }
        } catch (ignored: Exception) {
        }
    }

    /**
     * 0.4.49 — antivirus + anti-malware: closes live flows
     * belonging to quarantined apps — the kill-switch for
     * connections that opened BEFORE the quarantine landed.
     * New flows are cut at creation (see forwardUdp and
     * observeTcpFlow); this sweep catches the ones already
     * open, within one refresh beat (~5 min) of the verdict.
     * TCP flows are RST + closed (the idle-sweep pattern);
     * UDP flows are closed and removed (their tuples come from
     * the stored reply envelopes, 0.4.51 Moat m16). Runs on the
     * refresh beat, never on the packet pump. A failure
     * anywhere is swallowed — a sweep must never kill the
     * service. The UID resolves are bounded by the live flow
     * counts, and the function returns at once when the
     * quarantine set is empty (the common path costs
     * nothing).
     */
    private fun sweepQuarantinedFlows() {
        if (quarantineCache.isEmpty()) return
        try {
            for ((key, tcb) in tcpFlows) {
                try {
                    val uid = resolveFlowUid(tcb)
                    if (uid < 0 || !isQuarantinedUid(uid)) continue
                    synchronized(tcb) {
                        if (!tcb.closed) {
                            tcb.closed = true
                            sendTcpRst(tcb)
                        }
                    }
                    tcb.writeQueue.clear()
                    try { tcb.socket?.close() } catch (ignored: Exception) {}
                    tcpFlows.remove(key, tcb)
                    noteMalwareBlocked()
                } catch (ignored: Exception) {
                }
            }
            for ((key, flow) in udpFlows) {
                try {
                    // 0.4.51 (Moat m16): the tuple comes straight
                    // from the stored reply envelope — no packet
                    // to parse anymore.
                    val target = flow.replyTarget
                    val uid = resolveUdpOwnerUid(
                        target.srcAddr, target.srcPort, target.dstAddr, target.dstPort
                    )
                    if (uid < 0 || !isQuarantinedUid(uid)) continue
                    udpFlows.remove(key, flow)
                    try { flow.socket.close() } catch (ignored: Exception) {}
                    noteMalwareBlocked()
                } catch (ignored: Exception) {
                }
            }
        } catch (ignored: Exception) {
        }
    }

    /** Nov 13 autonomy (Stage 2): reloads the authored-rule cache from the store. Never throws. */
    private suspend fun refreshRuleCache() {
        try {
            val rules = RuleSetStore.loadActiveRuleSet(store)?.rules ?: emptyList()
            // Nov 13 autonomy (Stage 4b): safe-mode gating —
            // the cache is what the moat enforces, so the rung
            // is applied HERE, at the one refresh point.
            // MINIMAL drops every authored rule (static +
            // knowledge + learned enforcement is outside the
            // cache and unaffected — the phone is never left
            // unguarded); SHADOW_ONLY demotes ACTIVE rules to
            // observing copies (would-blocks still tallied,
            // nothing enforced). The sighting window is
            // computed from the ORIGINAL rules: a demoted
            // rule's threshold window still bounds counting,
            // and the window is harmless when the cache is
            // empty. A rung-load failure reads FULL (fail-soft
            // in SafeModeStore), so the cache is unchanged.
            // SHADOW_ONLY + anomaly records, stated plainly:
            // demoted copies tally would-blocks on allowed
            // names like any observing rule, so anomaly
            // records can still land while degraded. That is
            // observation, not enforcement, and the pipeline
            // gate (not the moat) decides what happens next.
            val rung = SafeModeStore.load(store).rung
            ruleCache = SafeMode.applyToCache(rules, rung)
            // Nov 13 autonomy (Stage 4a): the sighting window is
            // the widest threshold window in the active set (see
            // WindowedSightings' one-number limit note).
            sightingWindowMinutes = computeSightingWindow(rules)
        } catch (ignored: Exception) {
        }
    }

    /**
     * Nov 13 autonomy (Stage 4a): the widest threshold window
     * among [rules] (minutes), defaulting to the Stage 4a
     * default when no rule carries a threshold, clamped to the
     * windowed counter's bounds. Pure over the cache snapshot.
     * Never throws.
     */
    private fun computeSightingWindow(rules: List<ProtectionRule>): Int {
        return try {
            var widest = AutonomyStage4Defaults.DEFAULT_SIGHTING_WINDOW_MINUTES
            for (rule in rules) {
                val window = rule.threshold?.windowMinutes
                if (window != null && window > widest) widest = window
            }
            widest.coerceIn(1, AutonomyStage4Defaults.MAX_SIGHTING_WINDOW_MINUTES)
        } catch (t: Throwable) {
            AutonomyStage4Defaults.DEFAULT_SIGHTING_WINDOW_MINUTES
        }
    }

    /**
     * Nov 13 autonomy (Stage 4a): refreshes the bounded tuned
     * parameters from the encrypted store (defaults when
     * unreadable). Same cadence as the rule cache (~5 min) —
     * the packet path reads the volatile snapshot, never the
     * store. Never throws.
     */
    private suspend fun refreshLearningParameters() {
        try {
            learningParams = LearningParametersStore.load(store)
        } catch (ignored: Exception) {
        }
    }

    /**
     * Nov 13 autonomy (Stage 2): the authored-rule observation
     * hook. Callers guarantee the name PASSED [isBlockedAny] —
     * this function never runs for blocked traffic, so the
     * static/knowledge/learned precedence is preserved exactly
     * (see RuleEngine's precedence note): authored rules decide
     * ONLY traffic nothing else decided. Returns true when an
     * ACTIVE rule blocks the traffic AND [enforce] is true; the
     * caller then answers NXDOMAIN exactly like any other block.
     * SHADOW/PROBATION rules only count would-blocks, never
     * block. FLAG/LOG_ONLY never block. RATE_LIMIT decisions on
     * this path are counted and recorded, never enforced: a
     * single datagram cannot be throttled — throttling it would
     * be a block by another name. The TCP relay path enforces
     * RATE_LIMIT (see observeTcpFlow).
     *
     * Inputs, honestly: dnsName + queryType + wall time + the
     * honest WINDOWED sighting count (see noteSighting). SNI,
     * destination IP, port, and UID are all absent (null /
     * INVALID_UID) — the DNS path has no honest values for them
     * (the query's destination is the resolver, its port is 53).
     * Stage 4a supplies them on the TCP path (observeTcpFlow);
     * the DNS path still has none. Never-block names never reach the
     * engine (checked here first, and layer 1 inside the
     * engine); learned-allowed names suppress authored
     * BLOCK/RATE_LIMIT decisions, and a would-block that
     * coincides with a learned-allowed match is tallied as an
     * anomaly — the evidence promotion must NOT see.
     *
     * TikTok hard rule: no per-packet I/O, minimal allocation
     * (early return when the cache is empty — zero allocation
     * on the common path), pure bounded evaluation. Never
     * throws: any failure returns false (fail-open on the
     * RULE, protection unchanged).
     */
    private fun observeDnsName(rawName: String, queryType: Int?, enforce: Boolean): Boolean {
        return try {
            val rules = ruleCache
            if (rules.isEmpty()) return false
            val name = normalizeLearnedName(rawName)
            if (name.isEmpty()) return false
            // Layer 1: never-block names generate no telemetry
            // at all — silence is the point.
            if (NeverBlockList.matches(name)) return false
            // Nov 13 autonomy (Stage 4a): honest WINDOWED
            // sighting count INCLUDING this query — timestamps
            // within the widest threshold window, read before
            // noteSighting notes this sighting (callers observe
            // before they sight — see the call sites). One clock
            // read serves both the count and the input.
            val nowMillis = System.currentTimeMillis()
            val sightingCount = windowedSightings.count(name, sightingWindowMinutes, nowMillis) + 1
            val context = RuleEvaluationContext(
                neverBlockMatch = false,
                learnedAllowedMatch = DnsMoat.isInSet(name, learnedAllowedCache)
            )
            // Nov 13 autonomy (Stage 4b): per-rule threshold
            // windows — a memoized provider closing over this
            // counter + name + packet time, built ONLY when a
            // cached rule carries a threshold (zero extra work
            // otherwise). Each window is counted once per
            // evaluation; the +1 includes this query, matching
            // the single-number count's semantics.
            val sightingCountProvider: ((Int) -> Int)? =
                if (rules.any { it.threshold != null }) {
                    val counts = HashMap<Int, Int>()
                    // NOTE (Dec 1 CI fix): the lambda MUST be bound
                    // to a named val first. As a bare last
                    // expression of this block, Kotlin parsed it as
                    // a trailing lambda of the HashMap() call above
                    // (no such constructor; `counts` unresolved;
                    // the branch typed Unit) and the build failed.
                    val provider: (Int) -> Int = { windowMinutes ->
                        counts.getOrPut(windowMinutes) {
                            windowedSightings.count(name, windowMinutes, nowMillis) + 1
                        }
                    }
                    provider
                } else {
                    null
                }
            val input = RuleInput(
                dnsName = name,
                queryType = queryType,
                timestampMillis = nowMillis,
                sightingCount = sightingCount,
                sightingCountProvider = sightingCountProvider
            )
            val evaluation = RuleEngine.evaluate(input, rules, context)
            for (id in evaluation.matchedRuleIds) {
                tallyFor(id).noteMatch()
            }
            for (id in evaluation.wouldBlockRuleIds) {
                val tally = tallyFor(id)
                tally.noteWouldBlock()
                if (context.learnedAllowedMatch) tally.noteWouldBlockOnAllowed()
            }
            for (id in evaluation.disabledRuleIds) {
                tallyFor(id).noteError()
            }
            val rateLimitedBy = evaluation.rateLimitedByRuleId
            if (rateLimitedBy != null) tallyFor(rateLimitedBy).noteRateLimit()
            // 0.4.49 — antivirus + anti-malware: a fleet malware
            // rule (id "malware:...") that blocks traffic counts
            // as a malware block on the card, not a moat block —
            // the threat came from the fleet feed, and the owner
            // sees it under "Malware blocked". Observation-only
            // calls (enforce = false) never count.
            if (enforce && evaluation.blocksTraffic &&
                evaluation.matchedRuleIds.any { MalwareFeed.isMalwareRuleId(it) }
            ) {
                noteMalwareBlocked()
            }
            enforce && evaluation.blocksTraffic
        } catch (ignored: Throwable) {
            false
        }
    }

    private fun tallyFor(ruleId: String): RuleTally =
        ruleTallies.getOrPut(ruleId) { RuleTally() }

    /**
     * Nov 13 autonomy (Stage 2): drains the in-memory tallies
     * into the encrypted rule set (batched, like the block
     * counts). The merge keeps the set version — a telemetry
     * flush, not an activation — so a concurrent activation
     * makes the save fail version-check and the batch drops,
     * safely. Anomaly and rate-limit observations become
     * decision records even when the counter flush fails: the
     * evidence must survive a lost batch. Tallies for rule ids
     * no longer in the set are pruned. Never throws except
     * cancellation, which is rethrown (the file's convention).
     */
    private suspend fun flushRuleTallies(guardianStore: GuardianStore) {
        // Nov 13 autonomy (Stage 4a): drain evasion signals into
        // the encrypted telemetry blob FIRST, in its own guarded
        // block — an evasion-flush failure must never lose the
        // tallies below, and evasion signals exist independently
        // of tallies.
        try {
            drainEvasionCounts(guardianStore)
        } catch (e: Exception) {
            if (e is kotlinx.coroutines.CancellationException) throw e
        }
        if (ruleTallies.isEmpty()) return
        val snapshots = HashMap<String, ShadowTallySnapshot>()
        for ((id, tally) in ruleTallies) {
            val snap = tally.snapshotAndReset()
            if (!snap.isEmpty()) snapshots[id] = snap
        }
        if (snapshots.isEmpty()) return
        val now = System.currentTimeMillis()
        var setVersion = 0
        try {
            val current = RuleSetStore.loadActiveRuleSet(guardianStore)
            if (current != null) {
                setVersion = current.setVersion
                val merged = ShadowMode.mergeTallies(current, snapshots)
                RuleSetStore.saveActiveRuleSet(guardianStore, merged)
                val liveIds = current.rules.map { it.id }.toSet()
                ruleTallies.keys.retainAll(liveIds)
                // Nov 13 autonomy (Stage 4a): evasion keys prune
                // with the tallies — dead ids accumulate nothing.
                ruleEvasionCounts.keys.retainAll(liveIds)
            }
        } catch (e: Exception) {
            if (e is kotlinx.coroutines.CancellationException) throw e
        }
        // 0.4.49 (M3): collect every anomaly/rate-limit record
        // first, then append them in ONE store edit. The old
        // loop called appendRecord once per record — each a
        // full-file decrypt + re-encrypt of the whole decision
        // blob, up to ~400 edits per flush at the 200-rule
        // charter cap. A failed batch drops at most the batch;
        // a lost record is a lost diagnostic, never fatal.
        val records = ArrayList<DecisionRecord>()
        for ((id, snap) in snapshots) {
            if (snap.wouldBlockOnAllowed > 0L || snap.errors > 0L) {
                records.add(
                    DecisionRecord(
                        atMillis = now,
                        kind = DecisionKind.SHADOW_ANOMALY,
                        ruleId = id,
                        setVersion = setVersion,
                        shadowMatches = snap.matches,
                        shadowWouldBlocks = snap.wouldBlocks,
                        wouldBlockOnAllowed = snap.wouldBlockOnAllowed,
                        detail = "Shadow observation: ${snap.wouldBlockOnAllowed} " +
                            "would-block(s) of an allowed name, ${snap.errors} " +
                            "evaluation error(s)."
                    )
                )
            }
            if (snap.rateLimitDecisions > 0L) {
                records.add(
                    DecisionRecord(
                        atMillis = now,
                        kind = DecisionKind.RATE_LIMIT_OBSERVED,
                        ruleId = id,
                        setVersion = setVersion,
                        rateLimitDecisions = snap.rateLimitDecisions,
                        detail = "The engine decided RATE_LIMIT ${snap.rateLimitDecisions} " +
                            "time(s) this window; matching TCP flows are throttled " +
                            "by the relay, DNS datagrams are counted only."
                    )
                )
            }
        }
        if (records.isNotEmpty()) {
            try {
                DecisionRecordStore.appendRecords(guardianStore, records)
            } catch (e: Exception) {
                if (e is kotlinx.coroutines.CancellationException) throw e
            }
        }
    }

    /**
     * Nov 13 autonomy (Stage 4a): drains the in-memory evasion
     * counters into the encrypted telemetry blob (saturating
     * merge — the blob's cap is enforced there). Counters are
     * taken atomically (getAndSet(0)), so signals arriving
     * during the merge land in the next batch. Never throws
     * except cancellation, which is rethrown.
     */
    private suspend fun drainEvasionCounts(guardianStore: GuardianStore) {
        if (ruleEvasionCounts.isEmpty()) return
        val drained = HashMap<String, Long>()
        for ((id, counter) in ruleEvasionCounts) {
            val count = counter.getAndSet(0)
            if (count > 0L) drained[id] = count
        }
        if (drained.isEmpty()) return
        LearningTelemetryStore.mergeEvasionCounts(guardianStore, drained)
    }

    /**
     * Learning filter (0.4.21) candidate collection. Called for
     * every name the filter path handles that is not blocked:
     * query names that pass the block check, and CNAME targets
     * from a reply that did not block. Names in the static list,
     * in either learned set, or inside an unexpired unsure hold
     * are never candidates again. Anything else counts in
     * memory; only the threshold crossing (the tuned sighting
     * threshold, default 3 sightings) writes to the store —
     * never a per-query disk write. Every sighted name is also
     * noted in the windowed counter (see WindowedSightings) and
     * scored by the DNS pre-check for DGA evidence (see
     * notePreCheckEvidence) — both in-memory, both bounded.
     * Never throws: a candidate failure must never break the
     * packet path.
     */
    private fun noteSighting(rawName: String) {
        try {
            val name = normalizeLearnedName(rawName)
            if (name.isEmpty()) return
            // 0.4.57: allowlisted content/API names never become
            // judging candidates (fbcdn/isnssdk lesson).
            // 0.4.59: one memoized verdict read instead of four
            // suffix walks (same four tests, same order).
            val bits = decisionBits(name)
            if (bits and DECISION_CONTENT_ALLOWED != 0) return
            if (bits and DECISION_STATIC != 0) return
            if (bits and DECISION_LEARNED_BLOCKED != 0) return
            if (bits and DECISION_LEARNED_ALLOWED != 0) return
            // 0.4.45 audit (Nov 22): never-block names never become
            // judging candidates. Otherwise a TRACKER verdict could
            // land one in learnedBlocked, and isBlockedAny — which
            // never consults NeverBlockList — would then block it
            // (tiktok.com included). See LearningFilter.drainJudging.
            if (NeverBlockList.matches(name)) return
            val heldUntil = unsureHeldCache[name]
            if (heldUntil != null && heldUntil > System.currentTimeMillis()) return
            var crossed = false
            synchronized(sightingsLock) {
                if (sightings.size > MAX_SIGHTINGS) {
                    // 0.4.51 (Moat m13): evict an arbitrary half
                    // instead of wiping every in-progress count —
                    // one burst of distinct names used to reset all
                    // thresholds at once, including the DGA
                    // counters. HashMap iteration order is the
                    // eviction order (arbitrary, not oldest); the
                    // cap still bounds the maps, and no count is
                    // ever a block by itself.
                    val sightIt = sightings.keys.iterator()
                    var sightRemoved = 0
                    while (sightIt.hasNext() && sightRemoved < MAX_SIGHTINGS / 2) {
                        sightIt.next()
                        sightIt.remove()
                        sightRemoved++
                    }
                    // Nov 13 autonomy (Stage 4a): the DGA
                    // counters evict with the sightings map —
                    // same reset event, same precedent.
                    val dgaIt = dgaSightingCounts.keys.iterator()
                    var dgaRemoved = 0
                    while (dgaIt.hasNext() && dgaRemoved < MAX_SIGHTINGS / 2) {
                        dgaIt.next()
                        dgaIt.remove()
                        dgaRemoved++
                    }
                }
                val count = (sightings[name] ?: 0) + 1
                // Nov 13 autonomy (Stage 4a): the TUNED
                // threshold from the bounded parameter snapshot
                // (default 3, the SIGHTING_THRESHOLD value;
                // bounds 1..10, compiled, never exceeded).
                if (count >= learningParams.sightingThreshold) {
                    sightings.remove(name)
                    crossed = true
                } else {
                    sightings[name] = count
                }
            }
            // Nov 13 autonomy (Stage 4a): the windowed threshold
            // count for authored rules — per-name timestamps
            // within the widest threshold window (replacing the
            // Stage 2 process-run totals). Same population (the
            // early returns above apply), no time-window
            // approximation anymore. Then the DGA pre-check
            // evidence for the same name.
            windowedSightings.note(name, System.currentTimeMillis())
            notePreCheckEvidence(name)
            if (crossed) {
                scope.launch {
                    try {
                        store.enqueueCandidate(name)
                    } catch (ignored: Exception) {
                    }
                }
            }
        } catch (ignored: Exception) {
        }
    }

    /**
     * Nov 13 autonomy (Stage 4a): DNS pre-check evidence. Runs
     * for every sighted name (DNS names and SNI names alike):
     * lexical/entropy scoring (DnsPreCheck). Never-block names
     * are skipped — they generate no telemetry at all. A
     * suspicious name counts in memory; at the tuned enqueue
     * threshold it joins the candidate queue for the writer —
     * EVIDENCE ONLY, never a block. No persisted scan state:
     * counts reset per run, like the sightings maps.
     * [enqueueCandidate] dedups, so a double-enqueue across the
     * candidate and DGA paths is harmless. Never throws.
     */
    private fun notePreCheckEvidence(name: String) {
        try {
            if (NeverBlockList.matches(name)) return
            val now = System.currentTimeMillis()
            // First-seen means "this sighting is the only one in
            // the window" — noteSighting noted it just before
            // this call, so a count of 1 is first-seen.
            val isFirstSeen = windowedSightings.count(name, sightingWindowMinutes, now) <= 1
            val result = DnsPreCheck.assess(name, isFirstSeen)
            if (!result.suspicious) return
            dgaSuspiciousSeen.incrementAndGet()
            var crossed = false
            synchronized(sightingsLock) {
                if (dgaSightingCounts.size > MAX_SIGHTINGS) {
                    // 0.4.51 (Moat m13): evict an arbitrary half,
                    // not the whole map — see noteSighting.
                    val dgaIt = dgaSightingCounts.keys.iterator()
                    var dgaRemoved = 0
                    while (dgaIt.hasNext() && dgaRemoved < MAX_SIGHTINGS / 2) {
                        dgaIt.next()
                        dgaIt.remove()
                        dgaRemoved++
                    }
                }
                val count = (dgaSightingCounts[name] ?: 0) + 1
                if (count >= learningParams.scanEnqueueThreshold) {
                    dgaSightingCounts.remove(name)
                    crossed = true
                } else {
                    dgaSightingCounts[name] = count
                }
            }
            if (crossed) {
                dgaEnqueued.incrementAndGet()
                scope.launch {
                    try {
                        store.enqueueCandidate(name)
                    } catch (ignored: Exception) {
                    }
                }
            }
        } catch (ignored: Exception) {
        }
    }

    private fun pump(pfd: ParcelFileDescriptor, generation: Int) {
        val input = FileInputStream(pfd.fileDescriptor)
        val rawOutput = FileOutputStream(pfd.fileDescriptor)
        // Every tunnel write, from any thread, goes through this
        // wrapper so packets never interleave on the fd.
        val output = object : OutputStream() {
            override fun write(b: Int) {
                synchronized(tunOutLock) { rawOutput.write(b) }
            }

            override fun write(b: ByteArray, off: Int, len: Int) {
                synchronized(tunOutLock) { rawOutput.write(b, off, len) }
            }
        }
        val buffer = ByteArray(MAX_PACKET)
        // Learning filter (0.4.21): load the learned caches before
        // the first packet is handled, so a learned block applies
        // from the first query of the run. This is the worker
        // thread, so a blocking store read is safe here.
        // 0.4.42: the fetched-knowledge cache loads with them.
        // Nov 13 autonomy (Stage 2): the authored-rule cache loads
        // with them too, for the same reason.
        try {
            runBlocking {
                refreshLearnedCaches()
                refreshKnowledgeCache()
                // 0.4.49 — antivirus + anti-malware: the malware
                // feed + quarantine caches load with them, and
                // the behavior baselines reload, so the first
                // packet of the run already sees the feed and a
                // moat restart does not reset the watch's
                // 24-hour establishment clock.
                refreshMalwareCaches()
                refreshAdsCache()
                refreshBehaviorBaselines()
                // 0.4.49 — above-par #6: today's per-app tracker
                // counts reload with them, so a moat restart
                // keeps the day's report.
                refreshPerAppTrackerCounts()
                refreshRuleCache()
                // Nov 13 autonomy (Stage 4a): the bounded tuned
                // parameters load with the caches, so the first
                // packet of the run already sees tuned values.
                refreshLearningParameters()
            }
        } catch (ignored: Exception) {
        }
        // 0.4.29 pump honesty: an unexpected Throwable escaping
        // the pump thread (an Error the per-packet catch can't
        // swallow) must stop the heartbeat — never leave the card
        // claiming protection that isn't there.
        try {
        while (running) {
            val len = try {
                input.read(buffer)
            } catch (t: Throwable) {
                // 0.4.29: the normal teardown path (the fd closed
                // under us) arrives as an Exception — break quietly.
                // Anything else (an Error) is not a teardown: let it
                // reach the pump-death handler below.
                if (t is Exception) break
                throw t
            }
            if (len <= 0) break
            packetsSeen++
            if (packetsSeen == 1) {
                // 0.4.24: guarded — see the raise-failed branch.
                scope.guardedStoreWrite(store, "moat-first-packet") {
                    log("DNS Moat pump received its first packet.")
                }
            }
            // 0.4.51 (Moat m15): the copy is deliberate — one
            // allocation per tunnel packet. It used to be what
            // made keeping UdpFlow.request safe; since 0.4.51
            // the handlers retain no packet bytes at all
            // (UdpFlow keeps the extracted envelope, TcpState
            // keeps address copies, the DNS closure keeps the
            // envelope + the copied query bytes), so the copy
            // 0.4.57: length threaded through handlers instead;
            // async paths keep only their own copies/envelopes,
            // so the per-packet copy is gone (allocation-free
            // pump path on a 4 GB phone). Was belt-and-braces
            // closure — kept deliberately, not removed on a
            // code read alone. The payload slice inside
            // forwardTcp still avoids copies.
            try {
                handlePacket(buffer, len, output)
            } catch (t: Throwable) {
                // 0.4.29: a malformed packet must never kill the
                // pump — drop it, as before. But an Error (e.g. an
                // OOM on a full phone) is not a malformed packet:
                // rethrow it so the pump-death handler stops the
                // heartbeat instead of letting the card claim
                // protection that isn't there.
                if (t is Error) throw t
            }
        }
        } catch (t: Throwable) {
            // 0.4.29 pump honesty: the pump thread died unexpectedly.
            onPumpDied(t, generation)
        }
        // Nov 13 review (solid floor, F5-moat): a quiet loop exit
        // is a pump death too. The loop breaks without throwing
        // when the fd closes under it from outside or a read
        // returns empty — and the old code then left `running`
        // true and the heartbeat beating, with the card claiming
        // protection over a dead pump. Normal teardown sets
        // running=false before closing the fd, so it never trips
        // this; a throw above already ran onPumpDied, which
        // clears running, so this never double-fires.
        if (running) {
            onPumpDied(Exception("pump loop ended"), generation)
        }
    }

    /**
     * 0.4.29 pump honesty: the pump thread died with something the
     * per-packet armor couldn't swallow (an Error — e.g. OOM under
     * memory pressure). The old behavior left the 30s heartbeat
     * beating and the Watch card saying "all clear" while zero
     * packets were filtered: the card lied. Now: stop the
     * heartbeat, drop the tunnel (fail-open — a dead pump with a
     * live tunnel blackholes the whole phone), log plainly, and
     * leave the STORED heartbeat alone so it goes stale — that is
     * exactly what Rejuvenate's cadence retries on (0.4.28).
     * stopSelf() is deliberately not called: onDestroy would clear
     * the heartbeat for a live tunnel and blind that retry. Never
     * throws. The generation guard: a pump from a superseded run
     * (see pumpGeneration) reports nothing — its run is already
     * gone, and touching the new run's heartbeat or tunnel would
     * kill protection that is alive.
     */
    private fun onPumpDied(t: Throwable, generation: Int) {
        if (generation != pumpGeneration) return
        running = false
        // 0.4.51 (game transport): the drop-time snapshot —
        // captured BEFORE rstAllTcpClients / closeAllFlowSockets
        // empty the maps, so the numbers are the ones the drop
        // actually saw. poolDropped and tcpSynResend are the
        // counters the game-drop question needs at the drop
        // moment (the destroy log only ever shows the run's
        // end); liveTcp/liveUdp say which transport had live
        // flows when the moat died; createdTcp/createdUdp say
        // what the run had opened. Persisted (setMoatLastDrop)
        // so the Watch card can show the last drop's numbers
        // after the fact, and logged in plain words.
        val dropPool = poolDropped.get()
        val dropResend = tcpSynResend
        val dropLiveTcp = tcpFlows.size
        val dropLiveUdp = udpFlows.size
        val dropCreatedTcp = tcpFlowsCreated
        val dropCreatedUdp = udpFlowsCreated
        val dropSnapshot =
            "$dropPool,$dropResend,$dropLiveTcp,$dropLiveUdp,$dropCreatedTcp,$dropCreatedUdp"
        heartbeatJob?.cancel()
        // Nov 13 review (solid floor, F7-moat): the sweep dies
        // with the pump too — the old code left it running, and
        // every pump death + revive stacked another sweep
        // coroutine. A re-establish re-creates it.
        sweepJob?.cancel()
        // 0.4.51: RST every live TCP client BEFORE the tunnel
        // closes — see rstAllTcpClients. onPumpDied is the path
        // that fires on every flap, and 0.4.50's RST never ran
        // here: the tun closed under live sessions with no
        // warning, so games hung on dead sessions until their
        // own timeout (Dec 6, #1). The tun is still open, so
        // the RSTs reach the clients.
        rstAllTcpClients()
        try {
            tun?.close()
        } catch (ignored: Exception) {
        }
        // 0.4.51 (Moat M2): close the flow sockets now — the old
        // code left them for the revive to reap, and byte-carrying
        // TCP readers then looped forever on the 300s re-arm,
        // holding a reader permit + thread + fd until a revive
        // capped at 6/hour. Closing a socket unblocks its reader,
        // which exits and releases its permit (see tcpRelayReader's
        // closed check on the timeout path). The revive's clearing
        // block in onStartCommand is now only the backstop for
        // paths that skipped this handler (a stale pump stopped by
        // the generation guard above); on this path the maps are
        // already empty when the revive runs.
        closeAllFlowSockets()
        // 0.4.51 (Leaks C1): restore immediately, here, instead
        // of waiting for the guardian's ~5-minute cadence to
        // notice the stale heartbeat — the service is already
        // alive at this point, so the only wait is a 2-second
        // settle (an owner's Lower tap writes moatEnabled=false
        // just after sending ACTION_STOP; the settle lets that
        // write land so a pump death racing her tap cannot
        // re-raise a moat she just lowered). The attempt is
        // bounded by the same backoff + 6/hour cap as the
        // cadence path (tryRestoreAttempt): a moat that will not
        // come back cannot spin here, and a capped window
        // escalates loudly (see Rejuvenate). Consent is
        // re-checked first — without it nothing is attempted.
        // No stopSelf, no heartbeat clear: onDestroy would blind
        // the retry, exactly as before.
        scope.launch {
            try {
                delay(2000L)
                if (!store.isMoatEnabled()) return@launch
                if (VpnService.prepare(applicationContext) != null) return@launch
                when (store.tryRestoreAttempt(System.currentTimeMillis())) {
                    GuardianStore.RestoreAttempt.GO -> {
                        store.setMoatRestorePending(true)
                        start(applicationContext)
                    }
                    GuardianStore.RestoreAttempt.CAPPED_FIRST -> {
                        Rejuvenate.noteRestoreCapReached(applicationContext, store)
                    }
                    GuardianStore.RestoreAttempt.CAPPED,
                    GuardianStore.RestoreAttempt.BACKOFF -> {
                        // The guardian cadence retries — nothing
                        // to do here, and nothing to log every flap.
                    }
                }
            } catch (ignored: Exception) {
            }
        }
        scope.guardedStoreWrite(store, "moat-pump-died") {
            log(
                "DNS Moat pump stopped unexpectedly " +
                    "(${t.javaClass.simpleName}) — the moat will try to come back on its own."
            )
            // 0.4.51 (game transport): the drop-time snapshot,
            // persisted + logged — see the capture above.
            setMoatLastDrop(dropSnapshot)
            log(
                "At the drop: pool dropped $dropPool, SYN resends $dropResend, " +
                    "live flows $dropLiveTcp TCP / $dropLiveUdp UDP, " +
                    "created this run $dropCreatedTcp TCP / $dropCreatedUdp UDP."
            )
        }
    }

    /**
     * One packet from the tunnel, dispatched on IP version, then on
     * protocol (G3.9 full tunnel). IPv4 and IPv6 DNS are both
     * handled the same way from the DNS payload on (parse,
     * blocklist, forward); only the outer wrapper differs. Anything
     * that is not IP at all is counted as "other" and dropped: the
     * 0.4.5 verdict (non-IP 3, everything else 0) could not say
     * whether the tunnel's packets were IPv6 or garbage, and this
     * split answers that.
     */
    private fun handlePacket(packet: ByteArray, packetLen: Int, output: OutputStream) {
        if (packetLen == 0) {
            dropParseFail++
            return
        }
        when (packet[0].toInt() ushr 4) {
            4 -> handlePacketV4(packet, packetLen, output)
            6 -> {
                // Counted on arrival, before handling: a v6 packet
                // that then fails a later check also appears there.
                dropNonIpV6++
                // 0.4.51 (Leaks C5): v6 bytes, alongside the v6
                // packet count above — the pair answers whether
                // v6 traffic really flows once the v6 tunnel
                // address lands.
                v6Bytes += packetLen
                handlePacketV6(packet, packetLen, output)
            }
            else -> {
                dropNonIpOther++
                return
            }
        }
    }

    /**
     * IPv4 packets from the tunnel, dispatched on protocol (G3.9
     * full tunnel). UDP/53 is DNS and takes the filter path;
     * other UDP is relayed untouched; TCP is proxied (see
     * TcpState); anything else (ICMP and friends) is dropped
     * and counted. Forwarded packets are NOT drops: the drops
     * buckets count only packets the moat actually discarded.
     * 0.4.51 (Leaks M3): the drop is fail-closed (nothing
     * leaks), but it means another app's IPsec VPN data plane
     * cannot work through the moat at all — documented
     * breakage, no leak fix.
     */
    private fun handlePacketV4(packet: ByteArray, packetLen: Int, output: OutputStream) {
        if (packetLen < IP_HEADER_MIN + UDP_HEADER_LEN) {
            dropParseFail++
            return
        }
        val ipHeaderLen = (packet[0].toInt() and 0x0F) * 4
        if (ipHeaderLen < IP_HEADER_MIN || packetLen < ipHeaderLen + UDP_HEADER_LEN) {
            dropParseFail++
            return
        }
        when (packet[9].toInt() and 0xFF) {
            PROTOCOL_UDP -> {
                val dstPort = DnsMoat.u16(packet, ipHeaderLen + 2)
                if (dstPort == DNS_PORT) {
                    handleDnsV4(packet, packetLen, output, ipHeaderLen)
                } else {
                    forwardUdp(packet, packetLen, output, false, ipHeaderLen)
                }
            }
            PROTOCOL_TCP -> forwardTcp(packet, packetLen, output, false, ipHeaderLen)
            else -> dropNonUdp++
        }
    }

    /**
     * 0.4.51 (Moat m20): the ONE DNS decision flow, shared by
     * [handleDnsV4] and [handleDnsV6] — the two were ~200-line
     * near-duplicates differing only in the response wrapper
     * (v4 vs v6) and the isV6 flag. The flow is identical: the
     * UDP length bound, the query parse, the quarantine leg,
     * the blocklist/malware leg, the authored-rule observation,
     * the sighting, then the off-pump upstream forward with
     * TXID/question validation, the CNAME walk (unparseable
     * replies DROPPED, Leaks M1), and the block-or-forward
     * answer. [udpStart] is the UDP offset (the IP header
     * length for v4, the walked offset for v6). buildResponse
     * wraps a DNS payload in the right outer packet from the
     * request's own bytes; the synchronous NXDOMAIN answers
     * write bare (as the old v4/v6 paths did — a failed tun
     * write there reaches the pump's per-packet catch), while
     * the dnsPool closure keeps its own try/catch around the
     * write, exactly as before. Behaviour-preserving: no
     * decision, count, or log line changed — only the
     * duplication is gone.
     */
    private fun handleDns(
        packet: ByteArray,
        packetLen: Int,
        output: OutputStream,
        isV6: Boolean,
        udpStart: Int
    ) {
        // Bound the DNS payload by the UDP length field, not the raw
        // packet size, so trailing padding never reaches the resolver.
        val udpLen = DnsMoat.u16(packet, udpStart + 4)
        if (udpLen < UDP_HEADER_LEN) {
            dropParseFail++
            return
        }
        val dnsEnd = minOf(packetLen, udpStart + udpLen)

        val dnsStart = udpStart + UDP_HEADER_LEN
        val dns = packet.copyOfRange(dnsStart, dnsEnd)
        val query = DnsMoat.parseQuery(dns) ?: run {
            dropParseFail++
            return
        }
        // The response wrapper, from this packet's own bytes:
        // the envelope is extracted synchronously here (small
        // copies), so the dnsPool closure below needs no copy
        // of the whole packet — the pump's buffer is reused for
        // the next read. 0.4.51 (Moat m16): the builders take
        // the envelope, never the packet.
        val replyTarget = replyTargetFor(packet, isV6, udpStart)
        val buildResponse: (ByteArray) -> ByteArray = { payload ->
            if (isV6) {
                buildResponsePacketV6(replyTarget, payload)
            } else {
                buildResponsePacket(replyTarget, payload)
            }
        }

        // 0.4.49 — antivirus + anti-malware: the kill-switch
        // (DNS leg). A quarantined app's lookups get NXDOMAIN
        // regardless of the name — its network is cut dead.
        // Only consulted when the quarantine set is non-empty;
        // the UID resolve is one system call per query in that
        // state only, and a failure fails open (see
        // isQuarantinedDnsQuery).
        if (isQuarantinedDnsQuery(packet, isV6, udpStart)) {
            noteMalwareBlocked()
            output.write(buildResponse(DnsMoat.buildNxdomainResponse(query, dns)))
            return
        }

        // 0.4.49 — antivirus + anti-malware: a known-malicious
        // domain in the feed blocks exactly like any other
        // blocklist name, and counts as a malware block on the
        // card as well as a moat block.
        val malwareBlocked = isMalwareDomain(query.name)
        if (isBlockedAny(query.name) || malwareBlocked) {
            noteBlocked()
            if (malwareBlocked) noteMalwareBlocked()
            if (isLearnedOnly(query.name)) {
                noteLearnedBlocked()
            }
            if (loggedThisRun.add(query.name)) {
                scope.guardedStoreWrite(store, "moat-block-log") { log("Moat blocked ${query.name}") }
            }
            output.write(buildResponse(DnsMoat.buildNxdomainResponse(query, dns)))
            return
        }

        // 0.4.52 — ads + pop-up blocker: a curated ad-server
        // domain blocks exactly like any other blocklist name,
        // and counts as an ads block on the card as well as a
        // moat block. After the static/malware check, so a name
        // in both lists counts as a moat block, not an ads
        // block; before the authored-rule observation, so an
        // ad name is never a sighting. Counted here, at the
        // DNS leg — the SNI legs block the same lookup without
        // counting again.
        if (isAdDomain(query.name)) {
            noteBlocked()
            noteAdsBlocked()
            if (loggedThisRun.add(query.name)) {
                scope.guardedStoreWrite(store, "moat-block-log") { log("Moat blocked ${query.name}") }
            }
            output.write(buildResponse(DnsMoat.buildNxdomainResponse(query, dns)))
            return
        }

        // Nov 13 autonomy (Stage 2): authored rules see ONLY
        // traffic isBlockedAny passed (precedence preserved — see
        // observeDnsName). A BLOCK decision from an ACTIVE rule
        // answers NXDOMAIN like any other block; the observation
        // runs BEFORE the sighting so the threshold count
        // includes this query honestly. Blocked names are never
        // sightings, exactly like the static path above.
        if (observeDnsName(query.name, query.qtype, enforce = true)) {
            noteBlocked()
            if (loggedThisRun.add(query.name)) {
                scope.guardedStoreWrite(store, "moat-block-log") { log("Moat blocked ${query.name}") }
            }
            output.write(buildResponse(DnsMoat.buildNxdomainResponse(query, dns)))
            return
        }

        // Learning filter (0.4.21): the name passed the block
        // check, so it is a sighting — whether or not the
        // upstream answer that follows succeeds. Frequency is
        // what the brain judges from.
        noteSighting(query.name)

        // 0.4.53 freeze fix: a cached positive answer serves at
        // once, on the pump thread like the NXDOMAIN answers
        // above — no upstream round trip, no pool thread. Every
        // block check (static, malware, ads, authored rules) has
        // already run for this name, and only answers that passed
        // the CNAME checks below are ever stored, so the cache
        // cannot resurrect a blocked name. The sighting above
        // still counts: frequency is what the brain judges from,
        // cached or not.
        val cached = dnsCache.get(
            normalizeLearnedName(query.name),
            query.qtype,
            query.id,
            SystemClock.elapsedRealtime()
        )
        if (cached != null) {
            dnsCacheHits.incrementAndGet()
            output.write(buildResponse(cached))
            return
        }

        // 0.4.39: the upstream query runs off the pump thread.
        // forward() blocks up to 6s (two resolvers x 3s timeout)
        // — inline, one slow resolver stalled ALL VPN traffic and
        // the whole phone looked offline. DNS is request/response
        // by TXID, so out-of-order completion is harmless; the
        // response is built from this packet's own bytes, and the
        // pump thread never waits.
        // 0.4.49 (M4): DNS forwards run on dnsPool, not ioPool
        // — a TCP-connect burst must never starve DNS.
        dnsPool.execute {
            val upstream = try {
                forward(dns)
            } catch (t: Throwable) {
                null
            }
            if (upstream == null) {
                dropForwardFail.incrementAndGet()
                // 0.4.53 freeze fix: SERVFAIL, not a silent drop.
                // A drop left the app waiting out its own resolver
                // timeout (~5s frozen) before retrying; SERVFAIL
                // fails fast and the app retries cleanly. It is
                // not a fake answer — it says the lookup failed,
                // which is the truth (see buildServfailResponse).
                try {
                    output.write(buildResponse(DnsMoat.buildServfailResponse(query, dns)))
                } catch (ignored: Exception) {
                }
                return@execute
            }
            // G3.16: validate the upstream reply before trusting it:
            // a wrong TXID or question means a forged or mismatched
            // reply — never forward it to the app. 0.4.53: answer
            // SERVFAIL instead of dropping, same fail-fast reason
            // as above; the forged bytes still never reach the app.
            if (!DnsMoat.replyMatchesQuery(query, upstream)) {
                dropForwardFail.incrementAndGet()
                try {
                    output.write(buildResponse(DnsMoat.buildServfailResponse(query, dns)))
                } catch (ignored: Exception) {
                }
                return@execute
            }
            // G3.16: CNAME-chain inspection — a reply that aliases to
            // a blocked name is a block, answered with NXDOMAIN like
            // any other blocked lookup. Learning filter (0.4.21):
            // the block check covers learned verdicts too, and
            // targets that do not block are sighting candidates by
            // the same rule as query names.
            // 0.4.49 — antivirus + anti-malware: a CNAME target
            // in the malware feed blocks the same way, and counts
            // as a malware block.
            // 0.4.51 (Leaks M1): the nullable walk — an
            // unparseable answer section DROPS the reply instead
            // of forwarding it unchanged, because a cloaked CNAME
            // could hide exactly there. (DNSSEC validation is
            // still absent — that half of M1 is a separate, larger
            // piece; see the fix log.)
            val cnameTargets = DnsMoat.findCnameTargetsOrNull(upstream) ?: run {
                dropForwardFail.incrementAndGet()
                // 0.4.53: SERVFAIL instead of drop (fail fast, see
                // above) — the unparseable reply still never
                // reaches the app (Leaks M1 unchanged).
                try {
                    output.write(buildResponse(DnsMoat.buildServfailResponse(query, dns)))
                } catch (ignored: Exception) {
                }
                return@execute
            }
            val cnameTarget = cnameTargets.firstOrNull { isBlockedAny(it) || isMalwareDomain(it) }
            if (cnameTarget != null) {
                noteBlocked()
                if (isMalwareDomain(cnameTarget)) noteMalwareBlocked()
                if (isLearnedOnly(cnameTarget)) {
                    noteLearnedBlocked()
                }
                if (loggedThisRun.add(cnameTarget)) {
                    scope.guardedStoreWrite(store, "moat-block-log") { log("Moat blocked $cnameTarget") }
                }
                val response = buildResponse(DnsMoat.buildNxdomainResponse(query, dns))
                try {
                    output.write(response)
                } catch (ignored: Exception) {
                }
                return@execute
            }
            // 0.4.52 — ads + pop-up blocker: a CNAME target in
            // the curated ads list blocks the same way. Counted
            // here — the target is a distinct name from the query,
            // which already passed its own check, so this is one
            // block of one name, never a double count.
            val cnameAdTarget = cnameTargets.firstOrNull { isAdDomain(it) }
            if (cnameAdTarget != null) {
                noteBlocked()
                noteAdsBlocked()
                if (loggedThisRun.add(cnameAdTarget)) {
                    scope.guardedStoreWrite(store, "moat-block-log") { log("Moat blocked $cnameAdTarget") }
                }
                val response = buildResponse(DnsMoat.buildNxdomainResponse(query, dns))
                try {
                    output.write(response)
                } catch (ignored: Exception) {
                }
                return@execute
            }
            cnameTargets.forEach {
                // Nov 13 autonomy (Stage 2): CNAME targets are
                // OBSERVED only — authored rules never enforce on
                // an alias target this stage (a deliberate limit:
                // alias enforcement would answer NXDOMAIN for a
                // query whose own name passed every check).
                // Observation runs before the sighting, as on the
                // query paths. The decision is ignored by design.
                observeDnsName(it, null, enforce = false)
                noteSighting(it)
            }
            // 0.4.53 freeze fix: store the validated answer —
            // only here, after replyMatchesQuery and both CNAME
            // block checks passed, so the cache only ever holds
            // answers this path would have forwarded anyway.
            dnsCache.put(
                normalizeLearnedName(query.name),
                query.qtype,
                upstream,
                SystemClock.elapsedRealtime()
            )
            val response = buildResponse(upstream)
            try {
                output.write(response)
            } catch (ignored: Exception) {
            }
        }
    }

    /** IPv4/UDP/53: the DNS filter path (blocklist, else forward) — see [handleDns]. */
    private fun handleDnsV4(packet: ByteArray, packetLen: Int, output: OutputStream, ipHeaderLen: Int) {
        handleDns(packet, packetLen, output, false, ipHeaderLen)
    }

    /**
     * IPv6 packets for port 53 (DNS) — G3.6 handled plain IPv6/UDP;
     * G3.8 walks the extension chain. The 0.4.7 verdict was
     * "0=2,58=1": two packets wore a Hop-by-Hop extension header
     * and one was ICMPv6, and a first-header histogram could not
     * say what hid behind the extensions. So this walks 0
     * (Hop-by-Hop), 43 (Routing) and 60 (Destination Options) —
     * each carries its length in 8-octet units after the first 8
     * bytes — up to 8 extensions, to the final upper-layer
     * protocol. Fragment (44), AH (51) and ESP (50) are dropped:
     * fragmented or encrypted DNS is out of scope. 0.4.51 (Leaks
     * M3): the drop is fail-closed, but another app's IPsec VPN
     * data plane cannot work through the moat (its IKE UDP/500 is
     * relayed, its ESP is dropped) — documented breakage, no leak
     * fix. The histogram
     * records the FINAL protocol, so the card answers what the
     * traffic really is: 17 means DNS arrived (and is then
     * handled), 58 means confirmed ICMPv6 noise. The DNS handling
     * itself is identical to the IPv4 path; the response packet is
     * built extension-free, with ports read from the request's
     * walked UDP offset.
     *
     * G3.9: after walking, the final protocol dispatches: UDP/53
     * to the filter, other UDP to the relay, TCP to the proxy,
     * anything else dropped and counted.
     */
    private fun handlePacketV6(packet: ByteArray, packetLen: Int, output: OutputStream) {
        if (packetLen < IPV6_HEADER_LEN + UDP_HEADER_LEN) {
            dropParseFail++
            return
        }
        // Walk the extension chain to the upper-layer protocol.
        // The extension header at `offset` starts with its own
        // next-header byte, then its length in 8-octet units
        // (not counting its first 8 bytes).
        var nextHeader = packet[IPV6_NEXT_HEADER_OFFSET].toInt() and 0xFF
        var offset = IPV6_HEADER_LEN
        var hops = 0
        while (nextHeader == 0 || nextHeader == 43 || nextHeader == 60) {
            if (hops >= MAX_EXTENSIONS || packetLen < offset + 2) {
                dropParseFail++
                return
            }
            hops++
            val extLen = packet[offset + 1].toInt() and 0xFF
            val nextOffset = offset + (extLen + 1) * 8
            if (nextOffset > packetLen) {
                dropParseFail++
                return
            }
            nextHeader = packet[offset].toInt() and 0xFF
            offset = nextOffset
        }
        // The histogram records the FINAL protocol, after walking.
        v6Next[nextHeader] = (v6Next[nextHeader] ?: 0) + 1
        when (nextHeader) {
            PROTOCOL_UDP -> {
                val udpStart = offset
                if (packetLen < udpStart + UDP_HEADER_LEN) {
                    dropParseFail++
                    return
                }
                val dstPort = DnsMoat.u16(packet, udpStart + 2)
                if (dstPort == DNS_PORT) {
                    handleDnsV6(packet, packetLen, output, udpStart)
                } else {
                    forwardUdp(packet, packetLen, output, true, udpStart)
                }
            }
            PROTOCOL_TCP -> forwardTcp(packet, packetLen, output, true, offset)
            // 0.4.51 (Moat m14, Leaks M3): Fragment (44), AH (51)
            // and ESP (50) are dropped as unhandled IP protocols —
            // they are not "non-UDP" (ICMPv6 still counts there).
            // The drop is fail-closed (nothing leaks), but it means
            // another app's IPsec VPN data plane cannot work through
            // the moat at all (its IKE UDP/500 is relayed, its ESP
            // is dropped) — documented breakage, no leak fix.
            44, 50, 51 -> dropV6Unhandled++
            else -> dropNonUdp++
        }
    }

    /** IPv6/UDP/53: the DNS filter path (blocklist, else forward) — see [handleDns]. */
    private fun handleDnsV6(packet: ByteArray, packetLen: Int, output: OutputStream, udpStart: Int) {
        handleDns(packet, packetLen, output, true, udpStart)
    }

    /**
     * Forwards a query to a public resolver over a socket protected
     * from the tunnel (protect() keeps its traffic outside the VPN,
     * or it would loop back into the tunnel). 0.4.53 freeze fix:
     * races 1.1.1.1 and 8.8.8.8 in parallel and takes the first
     * answer (see raceFirstAnswer) — sequentially, one slow
     * resolver on a lossy cellular link taxed every lookup up to
     * 3s before the second was even tried. Returns the upstream
     * response bytes, or null when both fail.
     *
     * 0.4.51 (Leaks M1, DNSSEC half — NOT IMPLEMENTED, by
     * decision, not by omission): there is no DNSSEC validation
     * anywhere in the tree, and no DoH client to hang it on —
     * this forward is plain UDP, and the only resolver-side
     * signal available would be the AD bit in the reply. An
     * AD-bit check over this plaintext channel is UNSOUND and
     * was deliberately not added: anyone who can forge a reply
     * (the exact attacker the audit's C3 names — plaintext
     * upstream, TXID-only validation) can set AD=1 on the
     * forgery, so the check would pass spoofed answers while
     * claiming validation. AD also cannot implement the
     * fail-closed-on-bogus policy: AD=0 is the correct answer
     * for every legitimately unsigned zone, so AD=0 cannot
     * mean "drop". Real validation needs the RRSIG chain
     * checked against the root trust anchor (a validating
     * resolver library — a new dependency — or a hand-rolled
     * validator with anchor management, failure policy, and
     * negative-answer handling), plus an authenticated
     * transport (DoT/DoH) so the AD bit or the records come
     * from the resolver and not a forger. That is a dedicated
     * design, not a moat patch; see the fix log.
     */
    private fun forward(query: ByteArray): ByteArray? {
        // One protected socket per resolver, created up front so
        // the loser can be closed the moment a winner answers —
        // closing is what breaks its blocking receive at once
        // instead of leaving a race thread parked for the full
        // timeout. A socket that cannot be protected does not race.
        val sockets = ArrayList<DatagramSocket>()
        val tasks = ArrayList<() -> ByteArray?>()
        for (host in UPSTREAMS) {
            val socket = try {
                DatagramSocket()
            } catch (ignored: Exception) {
                continue
            }
            if (!protect(socket)) {
                try { socket.close() } catch (ignored: Exception) {}
                continue
            }
            sockets.add(socket)
            tasks.add {
                try {
                    socket.soTimeout = UPSTREAM_TIMEOUT_MS
                    socket.send(
                        DatagramPacket(query, query.size, InetAddress.getByName(host), DNS_PORT)
                    )
                    val buf = ByteArray(MAX_PACKET)
                    val reply = DatagramPacket(buf, buf.size)
                    socket.receive(reply)
                    reply.data.copyOf(reply.length)
                } catch (ignored: Exception) {
                    // Timeout, unreachable, or closed as the loser:
                    // this resolver simply does not answer.
                    null
                }
            }
        }
        val answer = try {
            raceFirstAnswer(tasks, dnsRacePool, UPSTREAM_TIMEOUT_MS + 500L, hedgeMs = 300L)
        } catch (ignored: Exception) {
            null
        }
        // Close every socket: the winner is done, the loser unblocks.
        for (socket in sockets) {
            try { socket.close() } catch (ignored: Exception) {}
        }
        if (answer != null) return answer
        // Both resolvers failed (or neither could race — pool
        // saturation rejects both tasks and raceFirstAnswer
        // returns null at once; the sequential shape this
        // replaced is the fallback only when no task ran, which
        // the caller cannot distinguish from a double failure, so
        // the honest answer either way is failure + SERVFAIL).
        // 0.4.51 (Moat m17): first upstream failure per run, logged
        // once — a slow or dead resolver used to stall DNS silently
        // with only dropForwardFail to show for it. 0.4.53: the
        // caller answers SERVFAIL (fail fast, never a fake answer);
        // this only names the cause.
        if (!forwardFailLogged) {
            forwardFailLogged = true
            scope.guardedStoreWrite(store, "moat-upstream-fail") {
                log("Upstream DNS lookup failed on both resolvers — lookups answer SERVFAIL so apps retry at once.")
            }
        }
        return null
    }

    /**
     * 0.4.51 (Moat m16): the reply envelope for a UDP packet,
     * extracted from the request — the response builders need
     * only these fields, never the whole packet. UdpFlow keeps
     * this (24/40 bytes) instead of the full request packet.
     * srcAddr/dstAddr are COPIES (the pump reuses its buffer).
     * ipId is the IPv4 header ID (echoed so the client matches
     * the reply, see Moat m24); 0 for v6, which has no header ID.
     */
    private class UdpReplyTarget(
        val srcAddr: ByteArray,
        val dstAddr: ByteArray,
        val srcPort: Int,
        val dstPort: Int,
        val ipId: Int
    )

    /**
     * 0.4.51 (Moat m16): extracts the reply envelope from a
     * request packet — the only fields the response builders
     * read. [udpStart] is the UDP offset (the IP header length
     * for v4, the walked offset for v6). The port fields are
     * the REQUEST's ports; the builders swap them (the reply's
     * source is the request's destination), exactly as the old
     * builders did reading the packet directly.
     */
    private fun replyTargetFor(packet: ByteArray, isV6: Boolean, udpStart: Int): UdpReplyTarget {
        return if (isV6) {
            UdpReplyTarget(
                srcAddr = packet.copyOfRange(8, 24),
                dstAddr = packet.copyOfRange(24, 40),
                srcPort = DnsMoat.u16(packet, udpStart),
                dstPort = DnsMoat.u16(packet, udpStart + 2),
                ipId = 0
            )
        } else {
            UdpReplyTarget(
                srcAddr = packet.copyOfRange(12, 16),
                dstAddr = packet.copyOfRange(16, 20),
                srcPort = DnsMoat.u16(packet, udpStart),
                dstPort = DnsMoat.u16(packet, udpStart + 2),
                ipId = DnsMoat.u16(packet, 4)
            )
        }
    }

    /**
     * One relayed UDP flow (G3.9). The reply envelope is kept
     * so replies can be wrapped back with the request's
     * addresses and ports; the envelope holds copies of just
     * those fields, never the whole packet. Payloads are never
     * inspected.
     * 0.4.51 (Moat m16): the whole request packet used to be
     * retained here (bounded — at most MAX_UDP_FLOWS (128)
     * flows, one packet each). The response builders now take
     * the extracted envelope ([UdpReplyTarget]) instead, so
     * the flow keeps 24/40 bytes, not an MTU-sized packet.
     * Behaviour-preserving: the builders read exactly the
     * same fields from the envelope as they did from the
     * packet.
     */
    private class UdpFlow(
        val socket: DatagramSocket,
        val replyTarget: UdpReplyTarget,
        val isV6: Boolean,
        // 0.4.59: destination + map key stored for the pump fast
        // path (no per-packet InetAddress/key rebuild).
        val dstIp: InetAddress? = null,
        val key: String = ""
    ) {
        // 0.4.59: see TcpState.ipBlockGen.
        var ipBlockGen: Int = -1
        /**
         * 0.4.53 freeze fix: last handled packet either way
         * (monotonic ms), for oldest-idle eviction at the flow
         * cap (see UdpEvictionPolicy). Volatile: the pump writes
         * on send, the reader thread writes on receive, the pump
         * reads at admission.
         */
        @Volatile
        var lastActivityMs: Long = SystemClock.elapsedRealtime()
    }

    /**
     * G3.9: relays a non-DNS UDP datagram to its real destination
     * through a protect()ed socket (so it leaves outside the
     * tunnel and never loops back), and relays replies back into
     * the tunnel with addresses and ports swapped. Payloads are
     * never read or logged — only forwarded. One socket per flow,
     * reaped after 600s idle. Packets addressed to the tunnel
     * itself on a non-DNS port are dropped (nothing listens there,
     * and relaying them would loop).
     */
    private fun forwardUdp(
        packet: ByteArray,
        packetLen: Int,
        output: OutputStream,
        isV6: Boolean,
        transportStart: Int
    ) {
        val udpLen = DnsMoat.u16(packet, transportStart + 4)
        if (udpLen < UDP_HEADER_LEN) {
            dropParseFail++
            return
        }
        val dnsEnd = minOf(packetLen, transportStart + udpLen)
        val srcPort = DnsMoat.u16(packet, transportStart)
        val dstPort = DnsMoat.u16(packet, transportStart + 2)
        // 0.4.59 pump fast path (UDP/QUIC — Maps and TikTok ride
        // it): same flow as the previous datagram skips address
        // copies, InetAddress builds, hostAddress formatting, the
        // key string, the hash lookup and the payload copy. The
        // payload is sent straight from the pump buffer slice
        // (DatagramSocket.send is synchronous). Raw-IP denylist
        // still applies via the generation check.
        val lastUdp = lastUdpFlow
        if (lastUdp != null && lastUdp.isV6 == isV6 &&
            !lastUdp.socket.isClosed && lastUdp.dstIp != null &&
            lastUdp.replyTarget.srcPort == srcPort &&
            lastUdp.replyTarget.dstPort == dstPort &&
            addrEquals(packet, if (isV6) 8 else 12, lastUdp.replyTarget.srcAddr) &&
            addrEquals(packet, if (isV6) 24 else 16, lastUdp.replyTarget.dstAddr)
        ) {
            if (lastUdp.ipBlockGen != ipBlockGeneration) {
                if (isBlockedIp(lastUdp.dstIp.hostAddress, dstPort)) {
                    noteMalwareBlocked()
                    return
                }
                lastUdp.ipBlockGen = ipBlockGeneration
            }
            try {
                lastUdp.socket.send(
                    DatagramPacket(
                        packet, transportStart + UDP_HEADER_LEN,
                        dnsEnd - (transportStart + UDP_HEADER_LEN),
                        lastUdp.dstIp, dstPort
                    )
                )
                lastUdp.lastActivityMs = SystemClock.elapsedRealtime()
            } catch (ignored: Exception) {
                udpFlows.remove(lastUdp.key, lastUdp)
                try { lastUdp.socket.close() } catch (ignored2: Exception) {}
                lastUdpFlow = null
            }
            return
        }
        val srcAddr = packet.copyOfRange(if (isV6) 8 else 12, if (isV6) 24 else 16)
        val dstAddr = packet.copyOfRange(if (isV6) 24 else 16, if (isV6) 40 else 20)
        val srcIp = InetAddress.getByAddress(srcAddr)
        val dstIp = InetAddress.getByAddress(dstAddr)
        if (!isV6 && dstIp.hostAddress == TUN_ADDRESS) {
            dropWrongPort++
            return
        }
        // 0.4.51 (Leaks C5): the v6 tunnel address, same loop
        // protection as the v4 one above — packets addressed to
        // the tunnel itself on a non-DNS port are dropped.
        // Byte compare, not hostAddress: the OS's v6 formatting
        // (compressed vs expanded) is not guaranteed.
        if (isV6 && dstAddr.contentEquals(TUN_ADDRESS_V6_BYTES)) {
            dropWrongPort++
            return
        }
        // 0.4.49 — above-par #5: raw-IP blocking. A denylisted
        // destination drops here, before any flow exists — so
        // nothing leaves. Every datagram is checked, not just
        // new flows, so an existing flow to a newly-listed IP
        // dies the same way. Port 53 is exempt (moat DNS
        // plumbing — see isBlockedIp). Counts as a malware
        // block on the card.
        if (isBlockedIp(dstIp.hostAddress, dstPort)) {
            noteMalwareBlocked()
            return
        }
        val key = "${if (isV6) "6" else "4"}|${srcIp.hostAddress}:$srcPort>${dstIp.hostAddress}:$dstPort"
        var flow = udpFlows[key]
        if (flow == null || flow.socket.isClosed) {
            // 0.4.49 — antivirus + anti-malware: the per-app
            // kill-switch (UDP leg). A quarantined app's UDP
            // flows never start — the datagram is dropped
            // without creating a flow, so nothing leaves.
            // Only consulted when the quarantine set is
            // non-empty; the UID resolve is one system call per
            // NEW flow, and a failure fails open. Flows created
            // BEFORE the quarantine are closed by the refresh
            // sweep (see sweepQuarantinedFlows).
            if (quarantineCache.isNotEmpty()) {
                val ownerUid = resolveUdpOwnerUid(srcAddr, srcPort, dstAddr, dstPort)
                if (ownerUid >= 0 && isQuarantinedUid(ownerUid)) {
                    noteMalwareBlocked()
                    return
                }
            }
            // Nov 13 review (solid floor, F6-moat): UDP flow cap.
            // Every live flow holds one reader-pool thread, so
            // unbounded UDP flows starve the shared reader pool.
            // 0.4.53 freeze fix: the cap is 128 (was 32 — a busy
            // phone holds 32 QUIC flows easily, and the next app's
            // packets vanished into a stall-then-fallback freeze),
            // and at the cap the oldest-idle flow gives up its
            // slot instead of the new flow dropping (see
            // UdpEvictionPolicy: only a flow idle past
            // UDP_EVICT_MIN_IDLE_MS is evicted, never one that
            // carried traffic moments ago). No idle-enough victim
            // means the datagram drops as before (counted) — UDP
            // senders retry. Only new admissions are gated:
            // recreating a socket for a key already mapped grows
            // nothing. The unconditional idle reap stays 600s: a
            // quiet game session must not be reaped without
            // pressure (the 0.4.41 lesson); eviction is the faster
            // recycling, and it only fires under pressure.
            if (flow == null && udpFlows.size >= MAX_UDP_FLOWS) {
                val victimKey = UdpEvictionPolicy.pickVictim(
                    udpFlows.mapValues { it.value.lastActivityMs },
                    SystemClock.elapsedRealtime(),
                    UDP_EVICT_MIN_IDLE_MS
                )
                val victim = victimKey?.let { udpFlows.remove(it) }
                if (victim == null) {
                    poolDropped.incrementAndGet()
                    udpCapDrops++
                    return
                }
                udpEvictions++
                try { victim.socket.close() } catch (ignored: Exception) {}
            }
            val freshSocket = try {
                DatagramSocket().also { if (!protect(it)) { it.close(); return } }
            } catch (ignored: Exception) {
                return
            }
            val fresh = UdpFlow(freshSocket, replyTargetFor(packet, isV6, transportStart), isV6, dstIp, key)
            val prev = udpFlows.putIfAbsent(key, fresh)
            if (prev == null) {
                flow = fresh
                // 0.4.51 (Moat m4 + game transport): a UDP flow
                // was admitted — count it by transport and by
                // UID (one system call per new flow; the same
                // NEEDS-DEVICE attribution caveat as the TCP
                // side). A flow that then fails the reader
                // permit below still counts as created.
                udpFlowsCreated++
                noteUidFlow(
                    udpFlowsByUid,
                    resolveUdpOwnerUid(srcAddr, srcPort, dstAddr, dstPort)
                )
                // 0.4.41: readers run on readerPool, never ioPool —
                // a dropped reader left a zombie flow (see the
                // readerPool comment above).
                // 0.4.45: the pool is bounded now — a rejection is
                // counted and the flow is cleaned up at once, so
                // the 0.4.41 zombie can never come back.
                // 0.4.51: the pool is shared with TCP, so a UDP
                // reader takes a reader permit too — otherwise
                // the TCP reservation in tcpConnect could
                // over-count free readers. No permit means drop
                // the datagram (counted); UDP senders retry.
                // 0.4.51 (B7): the check rides tryReserveReader,
                // the testable seam (same as tcpConnect below).
                if (!tryReserveReader(readerPermits)) {
                    poolDropped.incrementAndGet()
                    readerRefusals.incrementAndGet()
                    udpFlows.remove(key, fresh)
                    try { fresh.socket.close() } catch (ignored: Exception) {}
                } else {
                    try {
                        readerPool.execute {
                            try {
                                udpRelayReader(key, fresh, output)
                            } finally {
                                readerPermits.release()
                            }
                        }
                    } catch (e: RejectedExecutionException) {
                        readerPermits.release()
                        poolDropped.incrementAndGet()
                        udpFlows.remove(key, fresh)
                        try { fresh.socket.close() } catch (ignored: Exception) {}
                    }
                }
            } else {
                try { freshSocket.close() } catch (ignored: Exception) {}
                flow = prev
            }
        }
        // 0.4.59: remember for the fast path; the raw-IP check
        // above passed for this generation.
        flow.ipBlockGen = ipBlockGeneration
        lastUdpFlow = flow
        try {
            // 0.4.59: send from the pump buffer slice — no payload copy.
            flow.socket.send(
                DatagramPacket(
                    packet, transportStart + UDP_HEADER_LEN,
                    dnsEnd - (transportStart + UDP_HEADER_LEN),
                    dstIp, dstPort
                )
            )
            flow.lastActivityMs = SystemClock.elapsedRealtime()
        } catch (ignored: Exception) {
            udpFlows.remove(key, flow)
            try { flow.socket.close() } catch (ignored: Exception) {}
        }
    }

    private fun udpRelayReader(key: String, flow: UdpFlow, output: OutputStream) {
        // 0.4.45: 16 KB, was the full 64 KB datagram maximum —
        // each live flow holds one buffer (see UDP_READER_BUF).
        val buf = ByteArray(UDP_READER_BUF)
        try {
            flow.socket.soTimeout = UDP_IDLE_MS
            while (running) {
                val reply = DatagramPacket(buf, buf.size)
                try {
                    flow.socket.receive(reply)
                } catch (e: SocketTimeoutException) {
                    break // idle: reap the flow
                } catch (ignored: Exception) {
                    break // closed or broken: reap the flow
                }
                flow.lastActivityMs = SystemClock.elapsedRealtime()
                // 0.4.59: wrap straight from the receive buffer —
                // the builders copy into the response packet, so
                // the intermediate copyOf was pure allocation.
                val response = if (flow.isV6) {
                    buildResponsePacketV6(flow.replyTarget, reply.data, 0, reply.length)
                } else {
                    buildResponsePacket(flow.replyTarget, reply.data, 0, reply.length)
                }
                try { output.write(response) } catch (ignored: Exception) { break }
            }
        } catch (t: Throwable) {
            // Nov 13 review: a pool thread has no uncaught handler
            // of its own — anything escaping here (e.g. soTimeout
            // on a socket closed by teardown racing reader start)
            // reaches the default handler and kills the process
            // (see StoreGuard's header). The finally below still
            // reaps the flow.
        } finally {
            udpFlows.remove(key, flow)
            try { flow.socket.close() } catch (ignored: Exception) {}
        }
    }

    /**
     * One proxied TCP connection (G3.9). The proxy terminates TCP
     * twice: once toward the client (sequence numbers it invents
     * and tracks itself) and once toward the real server (a plain
     * protected Socket whose own stack handles that side). No
     * options are negotiated: no window scaling, no SACK — a fixed
     * 64K window and in-order-only relay, with retransmits
     * re-ACKed and out-of-order segments dropped for the client
     * to resend. Payloads are never inspected; server-to-client
     * segments are sent in TCP_SEGMENT (8192-byte) chunks — the
     * local stack has no MTU check on the receive path (0.4.39).
     * All sendTcp callers must hold the tcb lock.
     * 0.4.51 (Moat m23): that rule is now true at every call site
     * — the tcpConnect rejection catch took the lock (see Moat
     * M5), and closeTcbSilent takes it itself.
     * 0.4.51 (B7): internal, not private — the RST-ordering
     * tests construct TcpStates and drive teardownWithRst
     * directly. Production use is unchanged.
     */
    internal class TcpState(
        val srcAddr: ByteArray,
        val dstAddr: ByteArray,
        val isV6: Boolean,
        val srcPort: Int,
        val dstPort: Int,
        val clientIsn: Long,
        val serverIsn: Long,
        val out: OutputStream,
        writeBudget: WriteBudget,
        // 0.4.59: the flow's map key, stored so the pump fast
        // path (which never builds the key string) can still
        // close/remove the flow. Default keeps test
        // constructions compiling unchanged.
        val key: String = ""
    ) {
        // 0.4.59: negotiated window-scale shift (0 = none). Set
        // from the client SYN before connect; the SYN-ACK offers
        // scaling only when the client did (RFC 7323).
        var windowScaleShift: Int = 0
        // 0.4.59: ipBlockGeneration this flow last passed the
        // raw-IP check against (-1 = never). Pump-thread-only.
        var ipBlockGen: Int = -1
        // 0.4.54: this flow's bounded client→server write queue
        // (see FlowWriteQueue / writerPool). The pump offers
        // copied segments; a writer thread blocks on the socket.
        val writeQueue = FlowWriteQueue(
            WRITE_QUEUE_MAX_BYTES, WRITE_QUEUE_MAX_ITEMS, writeBudget
        )
        var clientSeq: Long = clientIsn + 1 // next expected client seq
        var serverSeq: Long = serverIsn + 1 // next seq to send to client
        // 0.4.51 (Moat M5): these three are read across threads
        // (pump, relay readers, sweep, teardown) — a stale
        // `closed` read could double-RST, relay into a closed
        // socket, or miss a close. Volatile, like the byte
        // counters below; the tcb lock still orders the
        // multi-field updates, volatile only orders the flag
        // itself. seq numbers stay lock-guarded (see sendTcp).
        @Volatile
        var socket: Socket? = null
        @Volatile
        var connected: Boolean = false
        @Volatile
        var closed: Boolean = false
        // 0.4.40: last packet in or out, for the idle reap. Volatile
        // so the sweep thread sees pump and relay updates at once.
        // Set at creation; refreshed on every packet the flow handles
        // and every relayed chunk it returns.
        @Volatile
        var lastActivity: Long = System.currentTimeMillis()
        // Nov 13 autonomy (Stage 6, R1): application bytes carried
        // in each direction. The socket read timeout is gated on
        // this history (see tcpRelayReader): a flow that has
        // carried bytes in EITHER direction is exempt — a
        // quiet-but-alive session must never be killed by the
        // timeout. Volatile: the pump thread writes the upstream
        // count, the relay thread writes the downstream count,
        // and the relay thread reads both when a read times out.
        // Each counter has exactly one writer at a time, so no
        // update is ever lost; retransmits, drops, and throttled
        // segments are never counted (they transferred nothing).
        // 0.4.54: the upstream count is written by the flow's
        // writer thread when bytes actually reach the socket
        // (was: the pump, at inline-write time) — one drainer per
        // flow at a time keeps the single-writer shape, and a
        // segment still sitting in the write queue has not
        // reached the server, so it earns no exemption yet.
        @Volatile
        var bytesClientToServer: Long = 0L
        @Volatile
        var bytesServerToClient: Long = 0L
        // G3.16: DNS-over-TCP filtering state — port-53 payload
        // bytes are buffered here until each length-prefixed
        // message is complete, then inspected one at a time
        // (see forwardTcp). 0.4.51 (Leaks H3): EVERY message is
        // inspected, not just the first — the old code set a
        // dnsChecked flag after the first query and relayed the
        // rest of the flow opaquely, so pipelined queries past
        // the first bypassed the filter entirely.
        var dnsBuf: ByteArray = ByteArray(0)
        // Nov 13 autonomy (Stage 4a): first-segment flow-check
        // state. flowChecked: the flow check ran once (set for
        // ALL flows at the first in-order data segment; the
        // check itself skips port 53). uidCache: resolve-once
        // UID attribution (FlowUidCache). rateBucket: non-null
        // when an ACTIVE RATE_LIMIT rule matched this flow —
        // the relay throttles client→server segments through it.
        var flowChecked: Boolean = false
        var uidCache: FlowUidCache = FlowUidCache()
        var rateBucket: RateLimitBucket? = null
        // 0.4.51 (Leaks H4): SNI reassembly state — the first
        // ClientHello's bytes, accumulated across segments until
        // the first TLS record is complete (or the cap is hit),
        // then parsed once. Bounded (SNI_REASSEMBLY_MAX),
        // handshake bytes only, dropped the moment the parse
        // runs. Done when an SNI is obtained (first segment or
        // reassembly) so no further segment is buffered.
        var sniBuf: ByteArray = ByteArray(0)
        var sniReassemblyDone: Boolean = false
    }

    /** Returns the DNS message inside a length-prefixed TCP buffer, or null while incomplete. */
    private fun readTcpDnsMessage(buf: ByteArray): ByteArray? {
        if (buf.size < 2) return null
        val len = DnsMoat.u16(buf, 0)
        if (buf.size < 2 + len) return null
        return buf.copyOfRange(2, 2 + len)
    }

    /**
     * G3.16: answers or forwards ONE query of a DNS-over-TCP
     * flow. Called with the tcb lock held, once per complete
     * length-prefixed message in the flow (see forwardTcp).
     * Returns true when the flow stays open (the message was
     * forwarded upstream), false when the flow was closed here
     * (blocked, or unparseable). A blocked name gets a
     * length-prefixed NXDOMAIN and the flow closes without the
     * query ever reaching the upstream socket; an allowed name's
     * original framed bytes go upstream untouched.
     * 0.4.51 (Leaks H3): unparseable queries fail CLOSED now —
     * RST + close, never forwarded blind. The old code forwarded
     * them upstream (fail open), and only the first query was
     * ever inspected at all.
     */
    private fun handleTcpDnsMessage(
        key: String,
        tcb: TcpState,
        msg: ByteArray,
        framedMsg: ByteArray
    ): Boolean {
        val query = DnsMoat.parseQuery(msg)
        val sock = tcb.socket
        if (query == null || sock == null) {
            // Fail closed: an unparseable message (or a flow with
            // no socket, which forwardTcp should have excluded)
            // is RST + closed, never relayed blind. A well-formed
            // client never trips this; a garbled first message was
            // the old fail-open hole.
            sendTcpRst(tcb)
            closeTcbSilent(key, tcb)
            return false
        }
        // Learning filter (0.4.21): the per-message check covers
        // learned verdicts exactly like the UDP paths. An allowed
        // name is a sighting; a learned-only block counts
        // separately, like the UDP learned blocks.
        // Nov 13 autonomy (Stage 2): authored rules see only
        // traffic isBlockedAny passed (short-circuit: a blocked
        // name never reaches the engine). A BLOCK decision falls
        // through to the shared NXDOMAIN path below; anything
        // else sights and forwards. Observation runs before the
        // sighting, so the threshold count is honest.
        // 0.4.49 — antivirus + anti-malware: the kill-switch
        // (DNS-over-TCP leg). A quarantined app's lookups are
        // answered NXDOMAIN like any other block, and the flow
        // is closed at once — its network is cut dead. A
        // known-malicious domain blocks the same way. (The TCP
        // leg in observeTcpFlow skips port-53 flows, so this is
        // where their kill-switch lives.)
        val quarantinedDns = quarantineCache.isNotEmpty() && run {
            val ownerUid = resolveFlowUid(tcb)
            ownerUid >= 0 && isQuarantinedUid(ownerUid)
        }
        val malwareBlocked = isMalwareDomain(query.name)
        if (!quarantinedDns && !isBlockedAny(query.name) && !malwareBlocked &&
            !observeDnsName(query.name, query.qtype, enforce = true)
        ) {
            noteSighting(query.name)
            // Only this message's framed bytes go upstream —
            // never the whole buffer (later pipelined messages
            // are inspected in their own turn, by the caller).
            // 0.4.54: queued like any other client→server bytes
            // (this runs on the pump thread too — a stalled DNS
            // upstream must not block the moat). framedMsg is
            // already a private copy, so ownership transfers.
            // bytesClientToServer is counted by the writer on
            // actual write (Stage 6 R1).
            if (!tcb.writeQueue.offer(framedMsg)) {
                // Queue full means the upstream is not draining;
                // the caller's clientSeq already advanced past
                // this message, so silently dropping it would
                // strand the resolver. Fail closed like the
                // unparseable path: RST + close, the client
                // retries on a fresh flow.
                writerQueueDrops.incrementAndGet()
                sendTcpRst(tcb)
                closeTcbSilent(key, tcb)
                return false
            }
            ensureWriter(key, tcb)
            return true
        }
        noteBlocked()
        if (quarantinedDns || malwareBlocked) noteMalwareBlocked()
        if (isLearnedOnly(query.name)) {
            noteLearnedBlocked()
        }
        if (loggedThisRun.add(query.name)) {
            scope.guardedStoreWrite(store, "moat-block-log") { log("Moat blocked ${query.name}") }
        }
        val nx = DnsMoat.buildNxdomainResponse(query, msg)
        val framed = ByteArray(2 + nx.size)
        DnsMoat.setU16(framed, 0, nx.size)
        nx.copyInto(framed, 2)
        sendTcp(tcb, FLAG_PSH or FLAG_ACK, framed, 0, framed.size)
        tcb.serverSeq += framed.size
        sendTcp(tcb, FLAG_FIN or FLAG_ACK, NO_PAYLOAD, 0, 0)
        tcb.serverSeq += 1
        closeTcbSilent(key, tcb)
        return false
    }

    /**
     * Nov 13 autonomy (Stage 4a): the TCP flow check — the
     * authored-rule observation hook for non-DNS TCP flows.
     * Called with the tcb lock held, ONCE per flow, at the first
     * in-order data segment after connect (see forwardTcp).
     * Returns true when the flow must be RST + closed; false
     * forwards it. Order mirrors the DNS path exactly, so
     * precedence is structural, not a promise:
     * 0. 0.4.49 — antivirus + anti-malware: a quarantined app
     *    is RST + closed at once (the kill-switch), before any
     *    SNI work — no payload ever leaves.
     * 1. SNI present + never-block → forward, no telemetry.
     * 2. SNI present + isBlockedAny (or a malware-feed domain)
     *    → count/log like the DNS path, return true (the caller
     *    RSTs + closes). The SNI is also a behavior observation.
     * 3. Engine evaluation with sniName / destinationIp / port /
     *    owningUid / windowed sighting count; tallies mirror
     *    observeDnsName. A RATE_LIMIT decision arms the flow's
     *    token bucket (enforced on the relay path).
     * 4. Evasion: a matched SNI with no prior sighting this
     *    window (the connection itself is the first evidence —
     *    the name never crossed DNS) counts per matched rule.
     * 5. BLOCK → count, log only when the SNI is known
     *    (IP/port/UID blocks are counted, never logged with an
     *    address), return true WITHOUT a sighting.
     * 6. Otherwise the SNI (when known) is sighted, reusing the
     *    candidate/DGA/windowed guards in noteSighting — and
     *    observed by the behavior watch (warn-only).
     *
     * RED LINES: the SNI parse reads ONLY the server_name
     * extension of this first segment (TlsSniParser); the
     * packet slice is never copied or retained, and SNI names,
     * UIDs, and IPs are NEVER persisted — memory only. ECH /
     * garbled / truncated input parses as null (unknown), and
     * unknown never satisfies a condition, so a parse failure
     * can never cause a block or a match.
     * 0.4.51 (Leaks H4): one deliberate, bounded exception to
     * "no reassembly" — when this first segment parses as null,
     * forwardTcp buffers the first ClientHello's bytes (at most
     * SNI_REASSEMBLY_MAX, handshake only) until the first TLS
     * record is complete, then parses once and drops the bytes
     * (see tryReassembledSni). The parser itself still reads
     * only a server_name from one contiguous range; the buffer
     * holds handshake bytes transiently, never bodies, never
     * retained past the parse, never persisted. The reassembled
     * pass enforces the blocklists only — the rule engine is
     * not re-run on it (its tallies would double-count), so
     * authored-rule evaluation on a split ClientHello stays a
     * documented limitation; see the fix log.
     *
     * STILL-TO-PROVE (on-device, Dec 1): whether the
     * tunnel-visible tuple matches the kernel connection table
     * for UID attribution (see resolveFlowUid), and felt
     * smoothness for real apps. Fail-soft is guaranteed by code
     * read: any internal failure returns false (fail-open).
     * Never throws.
     */
    private fun observeTcpFlow(
        tcb: TcpState,
        packet: ByteArray,
        payloadStart: Int,
        payloadLen: Int
    ): Boolean {
        return try {
            val rules = ruleCache
            // 0.4.49 — antivirus + anti-malware: the per-app
            // kill-switch (TCP leg). A quarantined app's flows
            // are RST + closed at the first data segment — the
            // connection attempt is visible, but no payload ever
            // leaves. Only consulted when the quarantine set is
            // non-empty (zero cost on the common path); the UID
            // resolve is the flow's cached one, so the rule
            // evaluation below reuses it for free. The moat
            // never cuts on suspicion — only a MALWARE verdict
            // quarantines, never the behavior watch.
            // Honest limit: enforcement is at the first DATA
            // segment, not SYN — the kernel connection does not
            // exist at SYN time, so the moat cannot attribute
            // it yet. The SYN-ACK already went out; the first
            // segment is RST instead, before any payload.
            // Connections opened before the quarantine are
            // closed by the refresh sweep (see
            // sweepQuarantinedFlows).
            if (quarantineCache.isNotEmpty()) {
                val ownerUid = resolveFlowUid(tcb)
                if (ownerUid >= 0 && isQuarantinedUid(ownerUid)) {
                    noteMalwareBlocked()
                    return true
                }
            }
            // SNI: ports 443 + 853 + 8443 (see TLS_INSPECT_PORTS),
            // this first segment only, from the packet slice — no
            // copy. A split ClientHello parses as null here and is
            // reassembled by the caller (see tryReassembledSni in
            // forwardTcp); this function only ever parses one
            // contiguous range.
            var sniName: String? = null
            if (tcb.dstPort in TLS_INSPECT_PORTS && payloadLen > 0) {
                sniName = TlsSniParser.parseServerName(packet, payloadStart, payloadLen)
                if (sniName != null) {
                    // An SNI obtained here needs no reassembly.
                    tcb.sniReassemblyDone = true
                }
                if (tcb.dstPort == AutonomyStage4Defaults.TLS_PORT) {
                    // 0.4.51 (Leaks H4): the fail-soft rate, counted
                    // per flow. sniNull443 counts only flows where
                    // NO SNI was ever obtained (first segment or
                    // reassembly — see tryReassembledSni); a split
                    // hello that resolves later never lands there.
                    sniSeen443++
                }
            }
            // Layer 1: never-block SNI names generate no
            // telemetry at all — silence is the point.
            if (sniName != null && NeverBlockList.matches(sniName)) return false
            // Static/knowledge/learned/malware precedence: an
            // SNI the blocklists already decide blocks here,
            // exactly like the DNS path — authored rules never
            // see it.
            val sniMalware = sniName != null && isMalwareDomain(sniName)
            // 0.4.52 — ads + pop-up blocker: an ad-server SNI
            // blocks here too. NOT counted again — the DNS leg
            // already counted this lookup (an SNI-only path, e.g.
            // hardcoded-IP DoH, is blocked but not counted: an
            // undercount, never an inflated one).
            val sniAd = sniName != null && isAdDomain(sniName)
            if (sniName != null && (isBlockedAny(sniName) || sniMalware || sniAd)) {
                noteBlocked()
                if (sniMalware) noteMalwareBlocked()
                if (isLearnedOnly(sniName)) {
                    noteLearnedBlocked()
                }
                if (loggedThisRun.add(sniName)) {
                    scope.guardedStoreWrite(store, "moat-block-log") {
                        log("Moat blocked $sniName")
                    }
                }
                // 0.4.49 — antivirus + anti-malware: the
                // behavior watch sees a blocked SNI too — an
                // established app reaching a tracker/malware
                // name it never touched before is exactly a
                // signal candidate (warn-only, never a block).
                noteBehavior(resolveFlowUid(tcb), sniName, System.currentTimeMillis())
                // 0.4.49 — above-par #6: the per-app tracker
                // report counts this block for its owner.
                notePerAppBlocked(resolveFlowUid(tcb))
                return true
            }
            if (rules.isEmpty()) {
                if (sniName != null) {
                    noteSighting(sniName)
                    // 0.4.49: the behavior watch observes even
                    // with no authored rules — the watch is not
                    // the engine.
                    noteBehavior(resolveFlowUid(tcb), sniName, System.currentTimeMillis())
                }
                return false
            }
            val nowMillis = System.currentTimeMillis()
            val sightingCount = if (sniName != null) {
                windowedSightings.count(sniName, sightingWindowMinutes, nowMillis) + 1
            } else {
                0
            }
            val dstIpText = try {
                InetAddress.getByAddress(tcb.dstAddr).hostAddress ?: ""
            } catch (ignored: Exception) {
                ""
            }
            val owningUid = resolveFlowUid(tcb)
            val context = RuleEvaluationContext(
                neverBlockMatch = false,
                learnedAllowedMatch = sniName != null &&
                    DnsMoat.isInSet(sniName, learnedAllowedCache)
            )
            // Nov 13 autonomy (Stage 4b): per-rule threshold
            // windows, as on the DNS path — memoized, built
            // only when a cached rule carries a threshold AND
            // an SNI name exists to count (without SNI there is
            // no name to count, and the single-number count of
            // 0 is the honest fallback).
            val sightingCountProvider: ((Int) -> Int)? =
                if (sniName != null && rules.any { it.threshold != null }) {
                    val sni = sniName
                    val counts = HashMap<Int, Int>()
                    // NOTE (Dec 1 CI fix): the lambda MUST be bound
                    // to a named val first — see the DNS-path site
                    // above; a bare lambda here was parsed as a
                    // trailing lambda of the HashMap() call.
                    val provider: (Int) -> Int = { windowMinutes ->
                        counts.getOrPut(windowMinutes) {
                            windowedSightings.count(sni, windowMinutes, nowMillis) + 1
                        }
                    }
                    provider
                } else {
                    null
                }
            val input = RuleInput(
                sniName = sniName,
                destinationIp = dstIpText.ifEmpty { null },
                port = tcb.dstPort,
                owningUid = owningUid,
                timestampMillis = nowMillis,
                sightingCount = sightingCount,
                sightingCountProvider = sightingCountProvider
            )
            val evaluation = RuleEngine.evaluate(input, rules, context)
            for (id in evaluation.matchedRuleIds) {
                tallyFor(id).noteMatch()
            }
            for (id in evaluation.wouldBlockRuleIds) {
                val tally = tallyFor(id)
                tally.noteWouldBlock()
                if (context.learnedAllowedMatch) tally.noteWouldBlockOnAllowed()
            }
            for (id in evaluation.disabledRuleIds) {
                tallyFor(id).noteError()
            }
            val rateLimitedBy = evaluation.rateLimitedByRuleId
            if (rateLimitedBy != null) {
                tallyFor(rateLimitedBy).noteRateLimit()
                // Arm the flow's token bucket: the relay path
                // throttles through it (see forwardTcp). Rate and
                // burst are CHOSEN DEFAULTS (Stage 4a).
                tcb.rateBucket = RateLimitBucket(
                    AutonomyStage4Defaults.RATE_LIMIT_BYTES_PER_SEC,
                    AutonomyStage4Defaults.RATE_LIMIT_BURST_BYTES,
                    SystemClock.elapsedRealtime()
                )
            }
            // Evasion signal: a matched SNI with no prior
            // sighting this window means the name never crossed
            // DNS — the connection itself is the first evidence.
            // Counted per matched rule, flushed with the tallies;
            // never a block on its own.
            if (sniName != null && evaluation.matchedRuleIds.isNotEmpty() && sightingCount <= 1) {
                for (id in evaluation.matchedRuleIds) {
                    ruleEvasionCounts.getOrPut(id) { AtomicLong(0) }.incrementAndGet()
                }
            }
            // 0.4.49 — antivirus + anti-malware: the behavior
            // watch (above-par #3). Every SNI the moat sees is
            // one observation for the owning app — warn-only by
            // design, never a block. The UID resolve is the
            // flow's cached one.
            if (sniName != null) {
                noteBehavior(owningUid, sniName, nowMillis)
            }
            // 0.4.49 — antivirus + anti-malware: a fleet malware
            // rule (id "malware:...") that blocks traffic counts
            // as a malware block on the card — see the DNS path.
            if (evaluation.blocksTraffic &&
                evaluation.matchedRuleIds.any { MalwareFeed.isMalwareRuleId(it) }
            ) {
                noteMalwareBlocked()
            }
            if (evaluation.blocksTraffic) {
                noteBlocked()
                // 0.4.49 — above-par #6: the per-app tracker
                // report counts this block for its owner
                // (the UID the rule evaluation already resolved).
                notePerAppBlocked(owningUid)
                if (sniName != null && loggedThisRun.add(sniName)) {
                    scope.guardedStoreWrite(store, "moat-block-log") {
                        log("Moat blocked $sniName")
                    }
                }
                return true
            }
            if (sniName != null) noteSighting(sniName)
            false
        } catch (ignored: Throwable) {
            false
        }
    }

    /**
     * Nov 13 autonomy (Stage 4a): per-app attribution — the UID
     * owning this flow's connection, resolved ONCE per flow
     * through the flow's [FlowUidCache] (a failure or an
     * unknown result is cached like any other, never retried).
     * API 29+ only ([Build.VERSION_CODES.Q]); below that, and
     * on any failure, INVALID_UID — never an error, never a
     * block. No PackageManager lookups on the moat path: UIDs
     * only, for rule matching.
     *
     * STILL-TO-PROVE (on-device, Dec 1): whether the
     * tunnel-visible tuple (the client's source address/port as
     * the VPN sees it) matches the kernel connection table the
     * system call consults. If it does not, attribution
     * silently yields INVALID_UID on every flow — rules on UID
     * conditions simply never match, and nothing breaks. That
     * outcome is only observable on the phone, never from a
     * code read.
     */

    /**
     * 0.4.51 (Leaks H4): SNI reassembly — the second chance for a
     * ClientHello split across segments. Called from forwardTcp's
     * data path (tcb lock held) for TLS-port flows whose first
     * segment yielded no SNI. Appends this segment's payload to
     * the flow's bounded buffer; when the first TLS record is
     * complete (or the cap is hit), parses once, drops the
     * buffered bytes, and enforces the blocklists on the name.
     * Returns true when the flow must be RST + closed.
     * The segment itself is still relayed by the caller when this
     * returns false — buffering never stalls the handshake, and a
     * block here still lands before any application data (only
     * handshake bytes have crossed). The rule engine is NOT
     * re-run: it already evaluated this flow with SNI unknown,
     * and a second evaluation would double-tally its matches. So
     * the reassembled pass enforces static/knowledge/learned/
     * malware blocks, sights the name, and notes the behavior
     * observation — the same SNI branch observeTcpFlow runs,
     * minus the engine. Never throws.
     */
    private fun tryReassembledSni(
        tcb: TcpState,
        packet: ByteArray,
        payloadStart: Int,
        payloadLen: Int
    ): Boolean {
        return try {
            if (tcb.sniReassemblyDone) return false
            tcb.sniBuf += packet.copyOfRange(payloadStart, payloadStart + payloadLen)
            if (tcb.sniBuf.size > SNI_REASSEMBLY_MAX) {
                tcb.sniBuf = tcb.sniBuf.copyOfRange(0, SNI_REASSEMBLY_MAX)
            }
            val buf = tcb.sniBuf
            if (buf.size < 5) return false // record header not here yet
            val recordLen = DnsMoat.u16(buf, 3)
            val complete = buf.size >= 5 + recordLen
            val capped = buf.size >= SNI_REASSEMBLY_MAX
            if (!complete && !capped) return false // wait for more
            tcb.sniReassemblyDone = true
            val sniName = TlsSniParser.parseServerName(buf, 0, buf.size)
            tcb.sniBuf = ByteArray(0) // drop the buffered bytes at once
            if (sniName == null) {
                if (tcb.dstPort == AutonomyStage4Defaults.TLS_PORT) sniNull443++
                return false
            }
            if (NeverBlockList.matches(sniName)) return false
            val sniMalware = isMalwareDomain(sniName)
            // 0.4.52 — ads + pop-up blocker: an ad-server SNI
            // blocks here too, without counting again (see the
            // first SNI leg — the DNS leg already counted it).
            val sniAd = isAdDomain(sniName)
            if (isBlockedAny(sniName) || sniMalware || sniAd) {
                noteBlocked()
                if (sniMalware) noteMalwareBlocked()
                if (isLearnedOnly(sniName)) {
                    noteLearnedBlocked()
                }
                if (loggedThisRun.add(sniName)) {
                    scope.guardedStoreWrite(store, "moat-block-log") {
                        log("Moat blocked $sniName")
                    }
                }
                noteBehavior(resolveFlowUid(tcb), sniName, System.currentTimeMillis())
                notePerAppBlocked(resolveFlowUid(tcb))
                return true
            }
            noteSighting(sniName)
            noteBehavior(resolveFlowUid(tcb), sniName, System.currentTimeMillis())
            false
        } catch (ignored: Throwable) {
            false
        }
    }

    /**
     * Nov 13 autonomy (Stage 4a): per-app attribution — the UID
     * owning this flow's connection, resolved ONCE per flow
     * through the flow's [FlowUidCache] (a failure or an
     * unknown result is cached like any other, never retried).
     * API 29+ only ([Build.VERSION_CODES.Q]); below that, and
     * on any failure, INVALID_UID — never an error, never a
     * block. No PackageManager lookups on the moat path: UIDs
     * only, for rule matching.
     *
     * STILL-TO-PROVE (on-device, Dec 1): whether the
     * tunnel-visible tuple (the client's source address/port as
     * the VPN sees it) matches the kernel connection table the
     * system call consults. If it does not, attribution
     * silently yields INVALID_UID on every flow — rules on UID
     * conditions simply never match, and nothing breaks. That
     * outcome is only observable on the phone, never from a
     * code read.
     */
    /**
     * 0.4.51 (Moat m4): the TCP twin of [resolveUdpOwnerUid] —
     * the owning UID for a tunnel-visible TCP tuple, for the
     * SYN-gate drop branch (where no TCB exists yet to carry
     * the cached [resolveFlowUid] answer). Same still-to-prove
     * as resolveFlowUid: whether the tunnel-visible tuple
     * matches the kernel connection table is UNVERIFIED on
     * device (NEEDS-DEVICE). INVALID_UID on any failure — an
     * unresolvable owner is never counted. Never throws.
     */
    private fun resolveTcpOwnerUid(
        srcAddr: ByteArray,
        srcPort: Int,
        dstAddr: ByteArray,
        dstPort: Int
    ): Int {
        if (Build.VERSION.SDK_INT < Build.VERSION_CODES.Q) return INVALID_UID
        return try {
            val cm = getSystemService(ConnectivityManager::class.java) ?: return INVALID_UID
            val local = InetSocketAddress(InetAddress.getByAddress(srcAddr), srcPort)
            val remote = InetSocketAddress(InetAddress.getByAddress(dstAddr), dstPort)
            val uid = cm.getConnectionOwnerUid(PROTOCOL_TCP, local, remote)
            if (uid < 0) INVALID_UID else uid
        } catch (t: Throwable) {
            INVALID_UID
        }
    }

    /**
     * 0.4.51 (Moat m4): one per-UID flow count. INVALID_UID is
     * never counted (unknown stays unknown); no new UID is
     * admitted past PerAppTrackerReport.MAX_APPS entries, so
     * a UID storm cannot grow the maps without bound. The
     * per-UID totals are reported in the destroy log and
     * persisted via setMoatUidFlows.
     */
    private fun noteUidFlow(counts: ConcurrentHashMap<Int, AtomicInteger>, uid: Int) {
        if (uid < 0) return
        if (!counts.containsKey(uid) && counts.size >= PerAppTrackerReport.MAX_APPS) return
        counts.getOrPut(uid) { AtomicInteger(0) }.incrementAndGet()
    }

    /**
     * 0.4.51 (Moat m4): the per-UID snapshot for the destroy
     * log and the store — "uid=tcp,udp,gate;uid=tcp,udp,gate",
     * top 10 UIDs by total flows, most first. UIDs only, never
     * names. A UID with no flows in a column reads 0 there.
     */
    private fun uidFlowsSnapshot(): String {
        val uids = (tcpFlowsByUid.keys + udpFlowsByUid.keys + synGateDropsByUid.keys)
        return uids.sortedByDescending { uid ->
            (tcpFlowsByUid[uid]?.get() ?: 0) +
                (udpFlowsByUid[uid]?.get() ?: 0) +
                (synGateDropsByUid[uid]?.get() ?: 0)
        }.take(10).joinToString(";") { uid ->
            "$uid=${tcpFlowsByUid[uid]?.get() ?: 0}," +
                "${udpFlowsByUid[uid]?.get() ?: 0}," +
                "${synGateDropsByUid[uid]?.get() ?: 0}"
        }
    }

    private fun resolveFlowUid(tcb: TcpState): Int {
        return tcb.uidCache.uidOrResolve {
            if (Build.VERSION.SDK_INT < Build.VERSION_CODES.Q) {
                INVALID_UID
            } else {
                try {
                    val cm = getSystemService(ConnectivityManager::class.java)
                        ?: return@uidOrResolve INVALID_UID
                    val local = InetSocketAddress(
                        InetAddress.getByAddress(tcb.srcAddr), tcb.srcPort
                    )
                    val remote = InetSocketAddress(
                        InetAddress.getByAddress(tcb.dstAddr), tcb.dstPort
                    )
                    val uid = cm.getConnectionOwnerUid(PROTOCOL_TCP, local, remote)
                    if (uid < 0) INVALID_UID else uid
                } catch (t: Throwable) {
                    INVALID_UID
                }
            }
        }
    }

    /** 0.4.59: byte-compare a packet address field against a stored copy (fast path). */
    private fun addrEquals(packet: ByteArray, off: Int, addr: ByteArray): Boolean {
        if (off + addr.size > packet.size) return false
        for (i in addr.indices) if (packet[off + i] != addr[i]) return false
        return true
    }

    private fun forwardTcp(
        packet: ByteArray,
        packetLen: Int,
        output: OutputStream,
        isV6: Boolean,
        transportStart: Int
    ) {
        if (packetLen < transportStart + TCP_HEADER_LEN) {
            dropParseFail++
            return
        }
        val tcpHeaderLen = ((packet[transportStart + 12].toInt() ushr 4) and 0xF) * 4
        if (tcpHeaderLen < TCP_HEADER_LEN || packetLen < transportStart + tcpHeaderLen) {
            dropParseFail++
            return
        }
        val srcPort = DnsMoat.u16(packet, transportStart)
        val dstPort = DnsMoat.u16(packet, transportStart + 2)
        val seq = u32(packet, transportStart + 4)
        val flags = packet[transportStart + 13].toInt() and 0xFF
        // 0.4.39: slice, don't copy — the payload is written
        // straight from the packet buffer below. Only the rare
        // port-53 DNS buffering still copies.
        val payloadStart = transportStart + tcpHeaderLen
        val payloadLen = if (packetLen > payloadStart) packetLen - payloadStart else 0
        // 0.4.59 pump fast path: a non-SYN packet for the same
        // flow as the previous packet skips the address copies,
        // InetAddress builds, hostAddress string formatting (x3),
        // the map key string and the hash lookup — the
        // per-packet allocators every segment used to pay on the
        // single pump thread. The raw-IP denylist still applies
        // via the generation check. SYN always takes the slow
        // path (new flow).
        var resolvedTcb: TcpState? = null
        var key = ""
        if ((flags and FLAG_SYN) == 0) {
            val last = lastTcpFlow
            if (last != null && last.isV6 == isV6 &&
                last.srcPort == srcPort && last.dstPort == dstPort &&
                addrEquals(packet, if (isV6) 8 else 12, last.srcAddr) &&
                addrEquals(packet, if (isV6) 24 else 16, last.dstAddr)
            ) {
                if (last.ipBlockGen != ipBlockGeneration) {
                    val dstHost = try {
                        InetAddress.getByAddress(last.dstAddr).hostAddress
                    } catch (ignored: Exception) {
                        null
                    }
                    if (isBlockedIp(dstHost, dstPort)) {
                        noteMalwareBlocked()
                        return
                    }
                    last.ipBlockGen = ipBlockGeneration
                }
                resolvedTcb = last
                key = last.key
            }
        }
        if (resolvedTcb == null) {
        val srcAddr = packet.copyOfRange(if (isV6) 8 else 12, if (isV6) 24 else 16)
        val dstAddr = packet.copyOfRange(if (isV6) 24 else 16, if (isV6) 40 else 20)
        val srcIp = InetAddress.getByAddress(srcAddr)
        val dstIp = InetAddress.getByAddress(dstAddr)
        if (!isV6 && dstIp.hostAddress == TUN_ADDRESS) {
            dropWrongPort++
            return
        }
        // 0.4.51 (Leaks C5): the v6 tunnel address, same loop
        // protection as the v4 one above — packets addressed to
        // the tunnel itself are dropped, never proxied. Byte
        // compare, not hostAddress (see forwardUdp).
        if (isV6 && dstAddr.contentEquals(TUN_ADDRESS_V6_BYTES)) {
            dropWrongPort++
            return
        }
        // 0.4.49 — above-par #5: raw-IP blocking. A denylisted
        // destination drops here, before any TCB exists — no
        // SYN-ACK, no connect, nothing leaves (a silent drop,
        // the same shape as the SYN rate-limit drop below).
        // Every segment is checked, not just SYNs, so an
        // existing flow to a newly-listed IP dies the same way.
        // Port 53 is exempt (moat DNS plumbing — see
        // isBlockedIp). Counts as a malware block on the card.
        if (isBlockedIp(dstIp.hostAddress, dstPort)) {
            noteMalwareBlocked()
            return
        }
        key = "${if (isV6) "6" else "4"}|${srcIp.hostAddress}:$srcPort>${dstIp.hostAddress}:$dstPort"
        if ((flags and FLAG_SYN) != 0 && (flags and FLAG_ACK) == 0) {
            // Nov 13 review (solid floor, F4-moat): TCP connect
            // rate limit — a reconnect storm (one stuck app
            // retransmitting SYNs) must not saturate ioPool and
            // stall every app's traffic. 0.4.53 freeze fix: the
            // flat 20/s window is a token bucket sized for app
            // bursts (see SynTokenBucket): an app open's dozens of
            // connections pass at once instead of stalling in
            // retransmit backoff behind a silent drop, and a stuck
            // app is still capped at the refill rate. Past the
            // bucket the SYN drops silently: no TCB, no SYN-ACK,
            // counted in poolDropped and synGateTrips. The client's
            // TCP stack retransmits, so a dropped SYN delays a
            // connection instead of killing it. (The RST-instead-
            // of-drop alternative stays untaken: whether a
            // pre-connect RST is honoured is UNVERIFIED — Moat
            // M6.) The gate runs BEFORE the stale-TCB removal
            // below: a dropped retransmit must not kill the
            // connect already in flight for the same tuple.
            if (!synGate.tryAcquire(SystemClock.elapsedRealtime())) {
                poolDropped.incrementAndGet()
                synGateTrips++
                // 0.4.51 (Moat m4): whose SYN died here — one
                // system call per dropped SYN, bounded by the
                // gate itself (this branch only runs past the
                // bucket). INVALID_UID is never counted.
                noteUidFlow(
                    synGateDropsByUid,
                    resolveTcpOwnerUid(srcAddr, srcPort, dstAddr, dstPort)
                )
                return
            }
            // New connection. A stale TCB for the same tuple (a
            // SYN retransmit after a lost SYN-ACK) is dropped.
            // G3.14 counts the retransmit; the drop behavior itself
            // is unchanged, so the counters measure what 0.4.13 did.
            tcpFlows.remove(key)?.let { old ->
                tcpSynResend++
                synchronized(old) { old.closed = true }
                // 0.4.54: release any queued upload bytes back to
                // the shared budget; the socket close unblocks a
                // writer mid-write, which releases its chunk.
                old.writeQueue.clear()
                try { old.socket?.close() } catch (ignored: Exception) {}
            }
            // 0.4.51 (Moat m12): ISNs from a random source, not the
            // monotonic clock — nanoTime's low 31 bits are
            // predictable and collide across flows created in the
            // same window. Random.Default is seeded from the
            // platform secure source at startup; the tuple still
            // differs per flow, so this is hardening, not a fix
            // for a live exploit.
            val serverIsn = (Random.nextInt() and 0x7FFFFFFF).toLong()
            val tcb = TcpState(srcAddr, dstAddr, isV6, srcPort, dstPort, seq, serverIsn, output, writeBudget, key)
            // 0.4.59: window scaling only when the client offered
            // it in this SYN (RFC 7323); the SYN-ACK then carries
            // MSS + wscale options (see sendTcp). The raw-IP check
            // above already passed for this generation.
            tcb.windowScaleShift = if (
                parseWindowScaleOption(
                    packet, transportStart + TCP_HEADER_LEN,
                    tcpHeaderLen - TCP_HEADER_LEN
                ) >= 0
            ) {
                WINDOW_SCALE_SHIFT
            } else {
                0
            }
            tcb.ipBlockGen = ipBlockGeneration
            lastTcpFlow = tcb
            tcpFlows[key] = tcb
            // 0.4.51 (Moat m4 + game transport): a flow was
            // created — count it by transport, and by UID via
            // the cached resolve (one system call per flow; the
            // cache means observeTcpFlow reuses it instead of
            // resolving again). A flow that then fails the io
            // permit below still counts as created: the count
            // answers "who opened what", not "who stayed open".
            // The UID half is NEEDS-DEVICE (see the maps' doc).
            tcpFlowsCreated++
            noteUidFlow(tcpFlowsByUid, resolveFlowUid(tcb))
            // 0.4.51: admit the connect with a permit first.
            // ioPool's handler only drops and counts, so
            // execute() never throws — a saturated submit used
            // to leave this TCB orphaned (no SYN-ACK, no RST,
            // no cleanup) until a retransmit or the sweep
            // (Dec 6, #3). No permit means RST + remove at
            // once, so the client learns immediately instead
            // of hanging; the permit is released when
            // tcpConnect returns.
            if (!ioPermits.tryAcquire()) {
                poolDropped.incrementAndGet()
                ioRefusals.incrementAndGet()
                synchronized(tcb) {
                    if (!tcb.closed) {
                        tcb.closed = true
                        sendTcpRst(tcb)
                    }
                }
                tcpFlows.remove(key, tcb)
                return
            }
            // 0.4.51 (Moat m3): the submit itself is guarded —
            // the pool's handler only drops and counts, so a throw
            // is unreachable in practice, but an unguarded throw
            // here used to leak the io permit and orphan the TCB
            // (no SYN-ACK, no RST, no cleanup) until a retransmit
            // or the sweep. RST + remove at once, mirroring the
            // reader submit site in tcpConnect.
            try {
                ioPool.execute {
                    try {
                        tcpConnect(key, tcb, dstIp, dstPort)
                    } finally {
                        ioPermits.release()
                    }
                }
            } catch (e: RejectedExecutionException) {
                ioPermits.release()
                poolDropped.incrementAndGet()
                synchronized(tcb) {
                    if (!tcb.closed) {
                        tcb.closed = true
                        sendTcpRst(tcb)
                    }
                }
                tcpFlows.remove(key, tcb)
            }
            return
        }
        resolvedTcb = tcpFlows[key] ?: return // stray packet for no connection: drop
        resolvedTcb.ipBlockGen = ipBlockGeneration
        lastTcpFlow = resolvedTcb
        }
        val tcb = resolvedTcb ?: return
        synchronized(tcb) {
            if (tcb.closed) return
            // 0.4.40: any packet the flow handles counts as activity.
            tcb.lastActivity = System.currentTimeMillis()
            if ((flags and FLAG_RST) != 0) {
                closeTcbSilent(key, tcb)
                return
            }
            val sock = tcb.socket
            if (!tcb.connected || sock == null) {
                // Data before the connect finished: ACK what we
                // expect and let the client retransmit after the
                // SYN-ACK lands. (Normal clients never send data
                // before the SYN-ACK, so this is nearly unreachable.)
                sendTcp(tcb, FLAG_ACK, NO_PAYLOAD, 0, 0)
                return
            }
            if (payloadLen > 0) {
                if (seq == tcb.clientSeq) {
                    // Nov 13 autonomy (Stage 4a): first-segment
                    // flow check — SNI inspection, per-app
                    // attribution, and authored-rule evaluation
                    // for TCP flows. Runs ONCE per flow, at the
                    // first in-order data segment after connect,
                    // with the tcb lock held. Port 53 is skipped:
                    // DNS-over-TCP owns it (see handleTcpDnsMessage).
                    // A true result means an ACTIVE rule (or the
                    // blocklists, via the SNI) blocked the flow:
                    // RST + close, like any other block.
                    if (!tcb.flowChecked) {
                        tcb.flowChecked = true
                        if (tcb.dstPort != DNS_PORT &&
                            observeTcpFlow(tcb, packet, payloadStart, payloadLen)
                        ) {
                            sendTcpRst(tcb)
                            closeTcbSilent(key, tcb)
                            return
                        }
                    }
                    // G3.16: DNS-over-TCP filtering. 0.4.51 (Leaks
                    // H3): EVERY length-prefixed message of a
                    // port-53 flow is inspected, one at a time —
                    // the old code inspected only the first query
                    // and relayed the rest opaquely, so pipelined
                    // queries past the first bypassed the filter.
                    // Complete messages are consumed from the
                    // buffer as they are handled; an incomplete
                    // tail waits for the next segment. Oversize
                    // without a complete message, and unparseable
                    // messages, fail CLOSED (RST + close — see
                    // handleTcpDnsMessage), never forwarded blind.
                    if (tcb.dstPort == DNS_PORT) {
                        tcb.dnsBuf += packet.copyOfRange(payloadStart, payloadStart + payloadLen)
                        tcb.clientSeq += payloadLen
                        while (true) {
                            val msg = readTcpDnsMessage(tcb.dnsBuf)
                            if (msg == null) {
                                if (tcb.dnsBuf.size > TCP_DNS_MAX) {
                                    // Oversize without a complete
                                    // message: fail closed.
                                    sendTcpRst(tcb)
                                    closeTcbSilent(key, tcb)
                                    return
                                }
                                break // incomplete: wait for more
                            }
                            val framedLen = 2 + msg.size
                            val framedMsg = tcb.dnsBuf.copyOfRange(0, framedLen)
                            tcb.dnsBuf = tcb.dnsBuf.copyOfRange(framedLen, tcb.dnsBuf.size)
                            if (!handleTcpDnsMessage(key, tcb, msg, framedMsg)) return
                            if (tcb.closed) return
                        }
                    } else {
                        // 0.4.51 (Leaks H4): SNI reassembly — if
                        // the first segment yielded no SNI, buffer
                        // this segment's payload toward the first
                        // ClientHello and check it. A block here
                        // RSTs + closes before any application data
                        // crosses (only handshake bytes have). The
                        // segment is still relayed below when the
                        // reassembly returns false.
                        if (tcb.dstPort in TLS_INSPECT_PORTS && !tcb.sniReassemblyDone) {
                            if (tryReassembledSni(tcb, packet, payloadStart, payloadLen)) {
                                sendTcpRst(tcb)
                                closeTcbSilent(key, tcb)
                                return
                            }
                        }
                        // Nov 13 autonomy (Stage 4a): RATE_LIMIT
                        // enforcement — the token bucket armed by
                        // observeTcpFlow gates client→server
                        // segments. A denied segment is DROPPED
                        // without advancing clientSeq: the trailing
                        // ACK becomes a duplicate ACK and the client
                        // retransmits (the same drop semantics as
                        // out-of-order handling). Never RST/FIN, never
                        // an error path: any bucket failure forwards
                        // (fail-open). Server→client relay is never
                        // throttled. A segment can never exceed the
                        // burst (MAX_PACKET 32767 < burst 65536), so
                        // no segment stalls forever.
                        var throttled = false
                        val bucket = tcb.rateBucket
                        if (bucket != null) {
                            throttled = try {
                                !bucket.tryConsume(payloadLen, SystemClock.elapsedRealtime())
                            } catch (t: Throwable) {
                                false
                            }
                        }
                        if (throttled) {
                            rateLimitDroppedSegments.incrementAndGet()
                        } else if (tcb.writeQueue.offer(
                                packet.copyOfRange(
                                    payloadStart, payloadStart + payloadLen
                                )
                            )
                        ) {
                            // 0.4.54 (freeze investigation item
                            // 6): the segment is copied into the
                            // flow's bounded write queue; a writer
                            // thread performs the blocking socket
                            // write. The pump never blocks on one
                            // flow's send buffer again. clientSeq
                            // advances on enqueue and the trailing
                            // ACK reopens the client's window —
                            // the queue cap is the backpressure
                            // (see the drop branch below).
                            // bytesClientToServer is counted by
                            // the writer when bytes actually reach
                            // the socket (Stage 6 R1 exemption:
                            // queued bytes have not reached the
                            // server yet).
                            tcb.clientSeq += payloadLen
                            ensureWriter(key, tcb)
                        } else {
                            // 0.4.54: write queue (or shared
                            // budget) full — this flow's uplink is
                            // slower than the client. Drop the
                            // segment WITHOUT advancing clientSeq:
                            // the trailing ACK is a duplicate ACK,
                            // the client's window closes, and it
                            // retransmits once the writer drains.
                            // Only this flow stalls; the pump and
                            // every other flow keep moving. Same
                            // drop semantics as the rate limiter
                            // above and out-of-order handling.
                            writerQueueDrops.incrementAndGet()
                        }
                    }
                } else if (seq < tcb.clientSeq) {
                    // Retransmit of consumed bytes: re-ACK below,
                    // never relayed twice.
                } else {
                    // Out-of-order: drop; the client retransmits
                    // in order.
                }
            }
            if ((flags and FLAG_FIN) != 0 && seq + payloadLen == tcb.clientSeq) {
                // 0.4.54: the FIN rides the write queue as an
                // in-order marker — shutdownOutput must never
                // overtake upload bytes still queued ahead of it.
                // The marker is exempt from the queue caps, so a
                // full queue cannot lose the half-close. If the
                // queue is already closed the flow is ending
                // anyway; clientSeq still advances so the ACK
                // below acknowledges the FIN.
                tcb.clientSeq += 1 // FIN consumes one sequence number
                if (tcb.writeQueue.offerFin()) ensureWriter(key, tcb)
            }
            // ACK the client's progress (data, retransmits, FIN).
            sendTcp(tcb, FLAG_ACK, NO_PAYLOAD, 0, 0)
        }
    }

    private fun tcpConnect(key: String, tcb: TcpState, dstIp: InetAddress, dstPort: Int) {
        tcpConn++
        // Nov 13 review: the socket must stay reachable from the
        // catch below — a connect() failure used to drop the only
        // reference to a bound socket, leaking its fd until GC
        // (one fd per refused/timed-out connect).
        var failedSock: Socket? = null
        val sock = try {
            Socket().also {
                failedSock = it
                // G3.15: bind BEFORE protect. A bare Socket has no
                // valid fd until it is bound or connected, and
                // protect() works by marking that fd — so protecting
                // an unbound Socket silently returned false 132/132
                // on 0.4.14, while the constructor-bound
                // DatagramSocket path always worked. Binding to port
                // 0 picks an ephemeral port and sends nothing. A
                // bind failure is marked distinctly so it lands in
                // the "other" bucket, never misread as a close.
                try {
                    it.bind(java.net.InetSocketAddress(0))
                } catch (be: Exception) {
                    it.close()
                    throw Exception("bind failed")
                }
                if (!protect(it)) { it.close(); throw Exception("protect failed") }
                // 0.4.58: Nagle + server delayed-ACK stalls
                // small upload chunks 40-200ms each; the moat
                // relays app bytes, it must not batch them.
                try { it.tcpNoDelay = true } catch (ignored: Exception) {}
                // 0.4.59: deep socket buffers (must be set before
                // connect to size the advertised window): the
                // relay reader/writer drain in bursts, and default
                // buffers throttled bulk flows between bursts.
                try { it.receiveBufferSize = 256 * 1024 } catch (ignored: Exception) {}
                try { it.sendBufferSize = 256 * 1024 } catch (ignored: Exception) {}
                it.connect(InetSocketAddress(dstIp, dstPort), TCP_CONNECT_TIMEOUT_MS)
            }
        } catch (e: Exception) {
            // Close whatever the attempt built: bind/protect
            // failures already closed explicitly (a re-close is a
            // no-op), but a connect() failure never did — see
            // failedSock above.
            try { failedSock?.close() } catch (ignored: Exception) {}
            tcpFail++
            // G3.14: split the failure by cause. Order matters:
            // ConnectException is a SocketException, so it is
            // checked first; a socket closed mid-connect (killed by
            // a SYN retransmit) lands in the closed bucket.
            when {
                e.message == "protect failed" -> tcpFailProtect++
                e is java.net.ConnectException -> tcpFailRefused++
                e is java.net.SocketTimeoutException -> tcpFailTimeout++
                e is java.net.SocketException -> tcpFailClosed++
                else -> tcpFailOther++
            }
            synchronized(tcb) {
                if (!tcb.closed) {
                    tcb.closed = true
                    sendTcpRst(tcb)
                }
            }
            tcpFlows.remove(key, tcb)
            return
        }
        synchronized(tcb) {
            if (tcb.closed) {
                try { sock.close() } catch (ignored: Exception) {}
                return
            }
            // 0.4.51: reserve the relay reader BEFORE the
            // SYN-ACK. The pool is bounded and the flow caps
            // admit far more flows than readers, so the old
            // order — SYN-ACK first, discover no reader left
            // after — failed the client instantly with
            // ECONNRESET (Dec 6, #2). No reader free means
            // drop the SYN instead: close the outbound socket,
            // remove the TCB, return with no SYN-ACK and no
            // RST — the client retransmits the SYN and the
            // flow is retried, instead of failing fast.
            // 0.4.51 (B7): the check rides tryReserveReader,
            // the testable seam — a test proves refusal happens
            // before any SYN-ACK is recorded.
            if (!tryReserveReader(readerPermits)) {
                poolDropped.incrementAndGet()
                readerRefusals.incrementAndGet()
                tcb.closed = true
                tcpFlows.remove(key, tcb)
                try { sock.close() } catch (ignored: Exception) {}
                return
            }
            tcb.socket = sock
            tcb.connected = true
            // 0.4.40: the connect completing counts as activity.
            tcb.lastActivity = System.currentTimeMillis()
            tcpOk++
            // SYN-ACK: our server sequence number, ack = the
            // client's next expected sequence. serverSeq already
            // accounts for the SYN itself (serverIsn + 1).
            sendTcp(tcb, FLAG_SYN or FLAG_ACK, NO_PAYLOAD, 0, 0, seq = tcb.serverIsn)
        }
        // 0.4.41: readers run on readerPool, never ioPool — a
        // dropped reader left a zombie flow (see the readerPool
        // comment above).
        // 0.4.45: the pool is bounded now — a rejection is counted
        // and the flow is closed at once (RST so the client learns
        // immediately), so the 0.4.41 zombie can never come back.
        // 0.4.51: with the permit reserved above, a rejection
        // here is unreachable in practice (a held permit always
        // means a thread is free) — the catch stays as
        // belt-and-braces, and releases the permit.
        try {
            readerPool.execute {
                try {
                    tcpRelayReader(key, tcb)
                } finally {
                    readerPermits.release()
                }
            }
        } catch (e: RejectedExecutionException) {
            readerPermits.release()
            poolDropped.incrementAndGet()
            // 0.4.51 (Moat M5): sendTcp is documented "must be
            // called with the tcb lock held" — this catch used to
            // RST + close outside any lock, so the serverSeq /
            // clientSeq reads inside sendTcp could race the pump
            // thread. Take the lock; closeTcbSilent re-takes it
            // (reentrant).
            synchronized(tcb) {
                try {
                    sendTcpRst(tcb)
                } catch (ignored: Exception) {
                }
                closeTcbSilent(key, tcb)
            }
        }
    }

    private fun tcpRelayReader(key: String, tcb: TcpState) {
        val sock = tcb.socket ?: return
        val readBuf = ByteArray(32768)
        var cleanEof = false
        try {
            // 0.4.45: read timeout (Nov 9 diagnosis #3) — a reader
            // blocked forever on a dead socket held its thread and
            // flow for the life of the moat. The timeout lands in
            // the read's catch below, which breaks the loop and
            // reaps the flow in finally.
            // Nov 13 autonomy (Stage 6, R1): the timeout is GATED
            // BY BYTE HISTORY, decided on the read path — not at
            // timeout-set time. The timeout stays armed while the
            // flow is young (a zero-byte flow that never carries
            // anything still dies at 300s, exactly as before), and
            // a flow earns its exemption only when bytes actually
            // move — which can happen on either thread, at any
            // time, including while this read is blocked. Clearing
            // soTimeout from the pump thread mid-read has no
            // defined effect on the read already in flight, so the
            // exemption is decided HERE, when the timeout fires:
            // a SocketTimeoutException on a flow that has carried
            // bytes in EITHER direction is a wake-up, not a death
            // — the loop reads again (re-arming the 300s window).
            // The idle sweep still reaps exempt flows under memory
            // pressure (see sweepIdleTcp), and a clean EOF, FIN,
            // or RST still ends them at once. TikTok's streaming
            // flows carry traffic, so they are exempt — that is
            // the point. No new numbers: the 300s timeout is
            // unchanged.
            sock.soTimeout = TCP_READ_TIMEOUT_MS
            val input = sock.getInputStream()
            while (true) {
                val n = try {
                    input.read(readBuf)
                } catch (e: SocketTimeoutException) {
                    // 0.4.51 (Moat M2): a flow the teardown
                    // already marked closed (RST sent, socket
                    // closed by onPumpDied/onRevoke) must exit
                    // here, not re-arm the timeout forever — the
                    // old code re-armed 300s indefinitely for any
                    // byte-carrying flow, holding a reader permit
                    // + thread + fd until a revive that may never
                    // come (capped at 6/hour). A closed flow's
                    // read can still time out instead of throwing
                    // when the socket close races this read.
                    if (tcb.closed) break
                    // R1: zero-byte flows die here, as before;
                    // byte-carrying flows read again.
                    if (tcpReadTimeoutExempt(
                            tcb.bytesClientToServer, tcb.bytesServerToClient
                        )
                    ) {
                        continue
                    }
                    break
                } catch (ignored: Exception) {
                    break
                }
                if (n < 0) {
                    cleanEof = true
                    break
                }
                if (n == 0) continue
                // Nov 13 autonomy (Stage 6, R1): downstream bytes
                // earn the timeout exemption (see above).
                tcb.bytesServerToClient += n
                var off = 0
                while (off < n) {
                    val chunk = minOf(TCP_SEGMENT, n - off)
                    // 0.4.39: slice directly from the read buffer —
                    // no per-chunk copy or allocation.
                    synchronized(tcb) {
                        if (tcb.closed) return
                        // 0.4.40: relayed bytes count as activity.
                        tcb.lastActivity = System.currentTimeMillis()
                        sendTcp(tcb, FLAG_PSH or FLAG_ACK, readBuf, off, chunk)
                        tcb.serverSeq += chunk
                    }
                    off += chunk
                }
            }
        } catch (t: Throwable) {
            // Nov 13 review: same pool-thread rule as
            // udpRelayReader — soTimeout/getInputStream on a
            // socket closed by a racing reap or teardown must
            // never escape the thread and kill the process. The
            // finally below still reaps the flow.
        } finally {
            synchronized(tcb) {
                if (!tcb.closed) {
                    tcb.closed = true
                    if (cleanEof) {
                        sendTcp(tcb, FLAG_FIN or FLAG_ACK, NO_PAYLOAD, 0, 0)
                        tcb.serverSeq += 1
                    } else {
                        sendTcpRst(tcb)
                    }
                }
            }
            // 0.4.54: the flow is over — queued upload bytes
            // return to the shared budget; a writer blocked on
            // this socket wakes on the close and exits.
            tcb.writeQueue.clear()
            try { sock.close() } catch (ignored: Exception) {}
            tcpFlows.remove(key, tcb)
        }
    }

    /**
     * 0.4.51 (Moat M5, Moat m21): SILENT close — marks the flow
     * closed, closes its socket, removes it from the map. It
     * sends NO FIN and NO RST itself: every caller must signal
     * first where a signal is owed (RST before close on the
     * teardown/sweep/quarantine paths; nothing owed when the
     * client already RST, or the flow was never connected). The
     * name says so now, so a future caller cannot close a live
     * flow silently by accident. Takes the tcb lock (reentrant
     * — most callers already hold it); the socket close and
     * map removal ride the same lock.
     */
    private fun closeTcbSilent(key: String, tcb: TcpState) {
        synchronized(tcb) {
            tcb.closed = true
            // 0.4.54: queued upload bytes die with the flow and
            // their budget returns at once; closing the socket
            // unblocks a writer mid-write, which releases the
            // chunk it holds and exits.
            tcb.writeQueue.clear()
            try { tcb.socket?.close() } catch (ignored: Exception) {}
            tcpFlows.remove(key, tcb)
        }
    }

    /**
     * 0.4.54: makes sure a writer is draining [tcb]'s write
     * queue. Called by the pump after every accepted offer (data,
     * FIN marker, DNS-over-TCP message), with the tcb lock held.
     * The queue's drain role guarantees one drainer per flow; if
     * a writer already holds it, this is a no-op and that writer
     * picks the new chunk up (see FlowWriteQueue's no-lost-wakeup
     * contract). A rejected submit (pool saturated — unreachable
     * while writers are capped at the reader ceiling, see
     * writerPool) hands the role back: chunks stay queued and
     * the next segment's offer retries. Never blocks, never
     * throws into the pump.
     */
    private fun ensureWriter(key: String, tcb: TcpState) {
        if (!tcb.writeQueue.tryStartDraining()) return
        try {
            writerPool.execute { drainWriter(key, tcb) }
        } catch (e: RejectedExecutionException) {
            tcb.writeQueue.abandonDrain()
            poolDropped.incrementAndGet()
        }
    }

    /**
     * 0.4.54: the per-flow writer loop — the blocking
     * client→server socket writes that used to run inline on
     * the pump thread (freeze investigation item 6). Runs on
     * writerPool, one drainer per flow at a time. The tcb lock
     * is NEVER held across a socket write; it is taken only to
     * signal a failure close. Ordering is the queue's FIFO; the
     * FIN marker shutdownOutput()s in order, after every byte
     * queued ahead of it. A write failure RSTs + closes the flow
     * exactly as the old inline catch did. Every polled chunk's
     * budget is released when its write ends, success or failure.
     */
    private fun drainWriter(key: String, tcb: TcpState) {
        val queue = tcb.writeQueue
        try {
            while (true) {
                val first = queue.poll()
                if (first == null) {
                    if (queue.endDrainOrContinue()) continue
                    return
                }
                // 0.4.59: coalesce queued segments into ONE socket
                // write (up to 32 KB). Before, every client segment
                // was its own write() — with tcpNoDelay each became
                // its own wire segment, syscall and ACK clock, so a
                // TikTok upload paid full per-segment cost through
                // the whole stack. Gathering copies bytes once
                // (memcpy) and removes the syscalls. Order and FIN
                // position are preserved: gathering stops at the
                // FIN marker, data writes first, then half-close.
                val gathered = ArrayList<FlowWriteQueue.Chunk>()
                var total = 0
                var finAfter = false
                var chunk: FlowWriteQueue.Chunk? = first
                while (chunk != null) {
                    val bytes = chunk.bytes
                    if (bytes == null) {
                        finAfter = true
                        break
                    }
                    gathered.add(chunk)
                    total += bytes.size
                    if (total >= 32768) break
                    chunk = queue.poll()
                }
                if (gathered.isEmpty()) {
                    // FIN marker alone: half-close in order.
                    // Nothing can be queued after it (offer refuses
                    // past FIN), so the drain ends here.
                    try { tcb.socket?.shutdownOutput() } catch (ignored: Exception) {}
                    queue.endDrainOrContinue()
                    return
                }
                try {
                    val out = tcb.socket?.getOutputStream()
                        ?: throw java.io.IOException("socket gone")
                    if (gathered.size == 1) {
                        out.write(gathered[0].bytes!!)
                    } else {
                        var buf = writeBuffer.get()
                        if (buf == null || buf.size < total) {
                            buf = ByteArray(maxOf(total, 32768))
                            writeBuffer.set(buf)
                        }
                        var off = 0
                        for (c in gathered) {
                            val b = c.bytes!!
                            b.copyInto(buf, off)
                            off += b.size
                        }
                        out.write(buf, 0, total)
                    }
                    // Nov 13 autonomy (Stage 6, R1): bytes that
                    // reached the server earn the read-timeout
                    // exemption (see tcpRelayReader). Counted
                    // here, on actual write — queued or dropped
                    // segments never earn it.
                    tcb.bytesClientToServer += total
                    tcb.lastActivity = System.currentTimeMillis()
                } catch (ignored: Exception) {
                    for (c in gathered) queue.releaseChunk(c)
                    // Same failure shape as the old inline write
                    // catch: RST so the client learns at once,
                    // then silent close (which clears the queue
                    // and returns the remaining budget). If the
                    // flow was already closed by teardown/sweep,
                    // the socket close is what woke this write —
                    // no second RST.
                    synchronized(tcb) {
                        if (!tcb.closed) {
                            tcb.closed = true
                            try { sendTcpRst(tcb) } catch (ignored2: Exception) {}
                        }
                    }
                    closeTcbSilent(key, tcb)
                    queue.endDrainOrContinue()
                    return
                }
                for (c in gathered) queue.releaseChunk(c)
                if (finAfter) {
                    try { tcb.socket?.shutdownOutput() } catch (ignored: Exception) {}
                    queue.endDrainOrContinue()
                    return
                }
            }
        } catch (t: Throwable) {
            // A writer must never take the process down (same
            // pool-thread rule as the relay readers). Release the
            // drain role so a later offer can restart draining.
            queue.abandonDrain()
        }
    }

    private fun sendTcpRst(tcb: TcpState) {
        tcpRst++
        sendTcp(tcb, FLAG_RST or FLAG_ACK, NO_PAYLOAD, 0, 0)
    }

    /**
     * Builds one TCP packet back to the client: source and
     * destination addresses and ports swapped, sequence and ack
     * from the TCB (overridable for the SYN-ACK, whose seq is the
     * server ISN itself). 20-byte header (SYN-ACK adds MSS/wscale
     * options, 0.4.59), 64K window field (scaled when negotiated),
     * checksum over the pseudo-header. Must be called with the
     * tcb lock held.
     *
     * 0.4.39: payload is (buf, off, len) — callers pass their own
     * buffer slice, no intermediate copy.
     */
    private fun sendTcp(
        tcb: TcpState,
        flags: Int,
        buf: ByteArray,
        off: Int,
        len: Int,
        seq: Long = tcb.serverSeq,
        ack: Long = tcb.clientSeq
    ) {
        val ipLen = if (tcb.isV6) IPV6_HEADER_LEN else IP_HEADER_MIN
        // 0.4.59: the SYN-ACK carries options — MSS always (its
        // absence made clients use 536-byte segments upstream),
        // window scale when the client offered it. Every other
        // packet keeps the fixed 20-byte header. The advertised
        // window field stays 65535; with scaling negotiated the
        // client reads it shifted (65535 << shift).
        val isSynAck = (flags and FLAG_SYN) != 0
        val optionsLen = when {
            !isSynAck -> 0
            tcb.windowScaleShift > 0 -> 8 // MSS(4) + wscale(3) + NOP(1)
            else -> 4 // MSS only
        }
        val tcpLen = TCP_HEADER_LEN + optionsLen
        // 0.4.57 efficiency: reuse a per-thread send buffer —
        // downstream video was one allocation per segment.
        // sendTcp runs under the tcb lock on reader/pump
        // threads; ThreadLocal keeps concurrent flows apart,
        // and the write below is synchronous, so reuse is safe.
        val total = ipLen + tcpLen + len
        var out = sendBuffer.get()
        if (out == null || out.size < total) {
            out = ByteArray(maxOf(total, IPV6_HEADER_LEN + TCP_HEADER_LEN + TCP_SEGMENT))
            sendBuffer.set(out)
        }
        if (tcb.isV6) {
            out[0] = 0x60
            DnsMoat.setU16(out, 4, tcpLen + len)
            out[6] = PROTOCOL_TCP.toByte()
            out[7] = 64 // hop limit
            tcb.dstAddr.copyInto(out, 8) // source = original destination
            tcb.srcAddr.copyInto(out, 24) // destination = original source
        } else {
            out[0] = 0x45
            DnsMoat.setU16(out, 2, total)
            DnsMoat.setU16(out, 4, ipId.incrementAndGet() and 0xFFFF)
            DnsMoat.setU16(out, 6, 0) // flags + fragment: unfragmented
            out[8] = 64 // TTL
            out[9] = PROTOCOL_TCP.toByte()
            DnsMoat.setU16(out, 10, 0) // checksum, filled below
            tcb.dstAddr.copyInto(out, 12)
            tcb.srcAddr.copyInto(out, 16)
            DnsMoat.setU16(out, 10, checksum(out, 0, IP_HEADER_MIN))
        }
        val t = ipLen
        DnsMoat.setU16(out, t, tcb.dstPort) // source port = original dest port
        DnsMoat.setU16(out, t + 2, tcb.srcPort) // dest port = original source port
        setU32(out, t + 4, seq)
        setU32(out, t + 8, ack)
        out[t + 12] = ((tcpLen / 4) shl 4).toByte() // data offset
        out[t + 13] = flags.toByte()
        DnsMoat.setU16(out, t + 14, TCP_WINDOW)
        DnsMoat.setU16(out, t + 16, 0) // checksum, filled below
        DnsMoat.setU16(out, t + 18, 0) // urgent pointer
        if (optionsLen > 0) {
            // MSS option: largest segment the client should send
            // us — the TUN MTU minus headers (0.4.59).
            val o = t + TCP_HEADER_LEN
            out[o] = 2
            out[o + 1] = 4
            DnsMoat.setU16(out, o + 2, TUN_MTU - ipLen - TCP_HEADER_LEN)
            if (optionsLen == 8) {
                out[o + 4] = 3 // window scale
                out[o + 5] = 3
                out[o + 6] = tcb.windowScaleShift.toByte()
                out[o + 7] = 1 // NOP padding to 4-byte boundary
            }
        }
        // 0.4.39: copy straight from the caller's buffer — no
        // intermediate copy per chunk.
        buf.copyInto(out, t + tcpLen, off, off + len)
        val sum = tcpChecksum(tcb, out, t, tcpLen + len)
        DnsMoat.setU16(out, t + 16, if (sum == 0) 0xFFFF else sum)
        // 0.4.51 (Moat m11): a failed write is counted, not just
        // swallowed — a half-dead tun used to produce no counter,
        // no log, nothing, while tcpRst (counted in sendTcpRst
        // before the write) claimed RSTs that never left the phone.
        // tcpRst still counts attempts; tcpWriteFail counts the
        // writes that died, so the two together say what was
        // actually sent. Reported in the destroy log.
        try {
            tcb.out.write(out, 0, total)
        } catch (ignored: Exception) {
            tcpWriteFail.incrementAndGet()
        }
    }

    /**
     * TCP checksum over the pseudo-header (source, destination,
     * length, protocol) plus the TCP segment. 0.4.39: computed
     * incrementally — the old version built a combined
     * pseudo-header+segment buffer (a full extra copy and
     * allocation per packet). One's-complement addition is
     * associative, and both pseudo-headers are even-length, so
     * summing the regions separately is bit-identical.
     */
    private fun tcpChecksum(tcb: TcpState, buf: ByteArray, off: Int, len: Int): Int =
        TcpChecksum.tcpChecksum(tcb.dstAddr, tcb.srcAddr, tcb.isV6, buf, off, len)

    private fun u32(data: ByteArray, offset: Int): Long =
        ((data[offset].toLong() and 0xFF) shl 24) or
            ((data[offset + 1].toLong() and 0xFF) shl 16) or
            ((data[offset + 2].toLong() and 0xFF) shl 8) or
            (data[offset + 3].toLong() and 0xFF)

    private fun setU32(out: ByteArray, offset: Int, value: Long) {
        out[offset] = (value ushr 24).toByte()
        out[offset + 1] = (value ushr 16).toByte()
        out[offset + 2] = (value ushr 8).toByte()
        out[offset + 3] = value.toByte()
    }

    /**
     * Wraps a DNS payload in a fresh IPv4/UDP packet addressed back to
     * the original sender: source and destination IPs and ports are
     * swapped, and both checksums are recomputed (see checksum()).
     */
    private fun buildResponsePacket(
        target: UdpReplyTarget,
        dnsPayload: ByteArray,
        payloadOff: Int = 0,
        payloadLen: Int = dnsPayload.size - payloadOff
    ): ByteArray {
        val udpLen = UDP_HEADER_LEN + payloadLen
        val out = ByteArray(IP_HEADER_MIN + udpLen)
        // IPv4 header (no options).
        out[0] = 0x45
        out[1] = 0
        DnsMoat.setU16(out, 2, out.size)
        // 0.4.51 (Moat m24): echo the request's IP ID so the client
        // matches the reply — standard for DNS replies (this is the
        // IP header ID field, not the DNS transaction ID).
        DnsMoat.setU16(out, 4, target.ipId)
        DnsMoat.setU16(out, 6, 0) // flags + fragment: unfragmented
        out[8] = 64 // TTL
        out[9] = PROTOCOL_UDP.toByte()
        DnsMoat.setU16(out, 10, 0) // checksum, filled below
        // Source = the request's destination, destination = the request's source.
        target.dstAddr.copyInto(out, 12)
        target.srcAddr.copyInto(out, 16)
        DnsMoat.setU16(out, 10, checksum(out, 0, IP_HEADER_MIN))
        // UDP header: ports swapped, length, checksum over pseudo-header.
        val udpStart = IP_HEADER_MIN
        DnsMoat.setU16(out, udpStart, target.dstPort)
        DnsMoat.setU16(out, udpStart + 2, target.srcPort)
        DnsMoat.setU16(out, udpStart + 4, udpLen)
        DnsMoat.setU16(out, udpStart + 6, 0)
        dnsPayload.copyInto(out, udpStart + UDP_HEADER_LEN, payloadOff, payloadOff + payloadLen)
        val udpSum = udpChecksum(out, udpStart, udpLen)
        DnsMoat.setU16(out, udpStart + 6, if (udpSum == 0) 0xFFFF else udpSum)
        return out
    }

    /**
     * Wraps a DNS payload in a fresh IPv6/UDP packet addressed back to
     * the original sender: source and destination addresses and ports
     * are swapped. IPv6 has no header checksum, but the UDP checksum
     * is MANDATORY (unlike IPv4, where zero means "none") and is
     * computed over the IPv6 pseudo-header — see udpChecksumV6. A
     * computed zero is sent as 0xFFFF, since zero means "no checksum".
     * requestUdpStart is the request's UDP offset after extension
     * walking (40 for plain packets, further in for wrapped ones);
     * the RESPONSE itself is always built extension-free.
     */
    private fun buildResponsePacketV6(
        target: UdpReplyTarget,
        dnsPayload: ByteArray,
        payloadOff: Int = 0,
        payloadLen: Int = dnsPayload.size - payloadOff
    ): ByteArray {
        val udpLen = UDP_HEADER_LEN + payloadLen
        val out = ByteArray(IPV6_HEADER_LEN + udpLen)
        // IPv6 header (no extensions): version 6, traffic class and
        // flow label zero, payload length, next header UDP, hop limit.
        out[0] = 0x60
        DnsMoat.setU16(out, 4, udpLen)
        out[6] = PROTOCOL_UDP.toByte()
        out[7] = 64 // hop limit
        // Source = the request's destination, destination = the request's source.
        target.dstAddr.copyInto(out, 8)
        target.srcAddr.copyInto(out, 24)
        // UDP header: ports swapped, length, checksum over pseudo-header.
        val udpStart = IPV6_HEADER_LEN
        DnsMoat.setU16(out, udpStart, target.dstPort)
        DnsMoat.setU16(out, udpStart + 2, target.srcPort)
        DnsMoat.setU16(out, udpStart + 4, udpLen)
        DnsMoat.setU16(out, udpStart + 6, 0)
        dnsPayload.copyInto(out, udpStart + UDP_HEADER_LEN, payloadOff, payloadOff + payloadLen)
        val udpSum = udpChecksumV6(out, udpStart, udpLen)
        DnsMoat.setU16(out, udpStart + 6, if (udpSum == 0) 0xFFFF else udpSum)
        return out
    }

    /**
     * IPv6 UDP checksum: the pseudo-header (source, destination,
     * 32-bit upper-layer length, three zero bytes, next header)
     * followed by the UDP header and payload, with the checksum
     * field zeroed.
     */
    private fun udpChecksumV6(packet: ByteArray, udpStart: Int, udpLen: Int): Int {
        val pseudo = ByteArray(40 + udpLen)
        packet.copyInto(pseudo, 0, 8, 24) // source
        packet.copyInto(pseudo, 16, 24, 40) // destination
        // Upper-layer length is 32 bits in IPv6 (not 16 as in IPv4).
        pseudo[32] = 0
        pseudo[33] = 0
        DnsMoat.setU16(pseudo, 34, udpLen)
        pseudo[36] = 0
        pseudo[37] = 0
        pseudo[38] = 0
        pseudo[39] = PROTOCOL_UDP.toByte()
        packet.copyInto(pseudo, 40, udpStart, udpStart + udpLen)
        // The checksum field inside the copied UDP header must be zero.
        pseudo[40 + 6] = 0
        pseudo[40 + 7] = 0
        return checksum(pseudo, 0, pseudo.size)
    }
    private fun udpChecksum(packet: ByteArray, udpStart: Int, udpLen: Int): Int {
        val pseudo = ByteArray(12 + udpLen)
        packet.copyInto(pseudo, 0, 12, 16) // source
        packet.copyInto(pseudo, 4, 16, 20) // destination
        pseudo[8] = 0
        pseudo[9] = PROTOCOL_UDP.toByte()
        DnsMoat.setU16(pseudo, 10, udpLen)
        packet.copyInto(pseudo, 12, udpStart, udpStart + udpLen)
        // The checksum field inside the copied UDP header must be zero.
        pseudo[12 + 6] = 0
        pseudo[12 + 7] = 0
        return checksum(pseudo, 0, pseudo.size)
    }

    /** Standard Internet checksum: one's-complement sum, folded, inverted. */
    private fun checksum(data: ByteArray, offset: Int, length: Int): Int {
        var sum = 0L
        var i = offset
        val end = offset + length
        while (i + 1 < end) {
            sum += ((data[i].toInt() and 0xFF) shl 8) or (data[i + 1].toInt() and 0xFF)
            i += 2
        }
        if (i < end) sum += (data[i].toInt() and 0xFF) shl 8
        while (sum ushr 16 != 0L) sum = (sum and 0xFFFF) + (sum ushr 16)
        return sum.toInt().inv() and 0xFFFF
    }

    companion object {
        private const val TUN_ADDRESS = "10.223.0.2"
        // 0.4.51 (Leaks C5): the IPv6 tunnel address (ULA
        // fd00::2/128), alongside the IPv4 one above. The
        // builder already carried the ::/0 route, but with no
        // v6 address the OS had nothing to deliver v6 packets
        // to — the v6 handler only ever ran if the OS chose to
        // deliver them. Whether v6 actually flows is still
        // NEEDS-DEVICE: read the Watch card's v6 counters on
        // an IPv6 network (see the fix log). The bytes below
        // are the address in wire order, for the byte-level
        // tunnel-address check in forwardUdp/forwardTcp — a
        // string compare would depend on the OS's address
        // formatting (compressed vs expanded), which is not
        // guaranteed.
        private const val TUN_ADDRESS_V6 = "fd00::2"
        private val TUN_ADDRESS_V6_BYTES = byteArrayOf(
            0xfd.toByte(), 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x02
        )
        private const val DNS_PORT = 53
        // 0.4.51 (Leaks H4): the TLS ports whose SNI is inspected
        // — 443 as before, plus 853 (DNS-over-TLS) and 8443 (the
        // common alt-TLS port). A tracker on a non-443 TLS port
        // used to sail past the SNI layer entirely.
        private val TLS_INSPECT_PORTS =
            setOf(AutonomyStage4Defaults.TLS_PORT, 853, 8443)
        // 0.4.51 (Leaks H4): the SNI reassembly cap — the first
        // ClientHello's bytes are buffered only up to here (16 KB
        // covers any real ClientHello; a larger first flight is
        // not a ClientHello worth waiting for).
        private const val SNI_REASSEMBLY_MAX = 16384
        private const val PROTOCOL_UDP = 17
        private const val PROTOCOL_TCP = 6
        // 0.4.49 — antivirus + anti-malware: the UID → package
        // LRU holds at most this many UIDs (see uidPackageCache).
        private const val UID_PACKAGE_CACHE_MAX = 64
        private const val IP_HEADER_MIN = 20
        private const val IPV6_HEADER_LEN = 40
        private const val IPV6_NEXT_HEADER_OFFSET = 6
        private const val MAX_EXTENSIONS = 8
        private const val UDP_HEADER_LEN = 8
        private const val TCP_HEADER_LEN = 20
        private const val TCP_WINDOW = 65535
        // 0.4.39: 8192 — 6x fewer packets per 16 KB read than the
        // old 1400, so 6x fewer checksums, allocations, and TUN
        // writes. The local stack has no MTU check on the receive
        // path; the 64K advertised window covers it.
        // 0.4.59: 16384 with the 10000 TUN MTU and window scaling
        // (below) — half the downstream packets again.
        private const val TCP_SEGMENT = 16384
        // 0.4.59: TUN MTU (see Builder.setMtu). MSS advertised in
        // the SYN-ACK is MTU minus IP/TCP headers; before this the
        // SYN-ACK carried NO MSS option, so clients fell back to
        // the RFC default 536-byte segments upstream — ~3x the
        // packets per uploaded byte even before the MTU raise.
        private const val TUN_MTU = 10000
        // 0.4.59: window-scale shift offered in the SYN-ACK when
        // the client offered scaling: 65535 << 3 = ~512 KB
        // advertised window, so a bulk uploader is not window-
        // clocked every 64 KB through the pump. The write queue
        // caps (256 KB/flow, 8 MB shared) remain the memory bound;
        // segments past them drop-and-retransmit as before.
        private const val WINDOW_SCALE_SHIFT = 3
        private const val TCP_CONNECT_TIMEOUT_MS = 10_000
        private const val TCP_DNS_MAX = 4096
        // 0.4.41: 600s, was 120s — a game's UDP session keyed by
        // (IP, port) must not be reaped for a quiet spell, or the
        // next packet recreates the flow on a new ephemeral port
        // and the server drops it.
        // 0.4.45: the UDP reader buffer — 16 KB, was the full
        // 64 KB datagram maximum. A UDP datagram is at most
        // 65,507 bytes, but real traffic is far smaller; 16 KB
        // covers it, and each live flow holds one buffer. A
        // larger datagram is truncated rather than crashing.
        private const val UDP_IDLE_MS = 600_000
        private const val UDP_READER_BUF = 16384
        // 0.4.40: TCP idle reap — sweep every 60s, close flows idle
        // over 2 minutes. Two minutes is long past any live
        // connection's quiet gap (even a stalled game or a slow
        // download sends something sooner), and short enough that
        // a dead flow never holds memory for a whole moat run.
        // 0.4.41: that "long past" claim was wrong for games —
        // quiet lobby/matchmaking sessions sit silent for 5+
        // minutes while both ends consider them alive — so the
        // sweep is now gated on MAX_TCP_FLOWS below and only
        // fires under real memory pressure.
        // 0.4.45: idle 300s → 120s, and the gate 256 → 64 flows
        // (Nov 9 diagnosis #3). The 0.4.41 gate left up to 256
        // idle flows — each with a socket, buffers, and a reader
        // thread — sitting unreaped on a 4 GB phone. 64 flows is
        // still several times a phone's real concurrent count.
        // 0.4.50: gate back to 256 — the 0.4.45 tightening
        // correlates with the Pop Slots regression (Dec 5): a
        // game with ~12 SDKs plus background apps trips 64 live
        // flows in normal play, so the sweep reaped live game
        // sessions. 0.4.41 played fine at 256; dead flows are
        // still bounded by the 300s reader timeout.
        // 0.4.51 (Moat m9): the 0.4.45 paragraph above is
        // SUPERSEDED — the gate is 256 again (see below), and
        // the "64 flows is still several times a phone's real
        // concurrent count" claim was wrong for games in normal
        // play. It is kept as history, not as a live claim.
        private const val TCP_SWEEP_MS = 60_000L
        private const val TCP_IDLE_MS = 120_000L
        // 0.4.51 (Moat M3): the idle limit for flows that have
        // carried bytes in either direction (the read-timeout
        // exemption, R1). The 120s limit still reaps zero-byte
        // flows; a byte-carrying session gets 15 minutes of
        // silence before the sweep reaps it under pressure —
        // quiet lobby/matchmaking/menu sessions sit silent 5+
        // minutes while both ends consider them alive (the
        // 0.4.41 lesson), and 120s killed them whenever the
        // phone passed 256 live flows. The sweep is still the
        // only reaper for exempt flows (their reader timeout
        // re-arms forever), so the limit is longer, not
        // immunity. Chosen value, not measured — see the fix log.
        private const val TCP_IDLE_EXEMPT_MS = 900_000L
        // 0.4.45: socket read timeout for tcpRelayReader (Nov 9
        // diagnosis #3) — a reader blocked forever on a dead
        // socket held its thread and flow for the life of the
        // moat. 5 minutes: long past any live connection's quiet
        // gap, and the timeout lands in the reader's existing
        // catch → finally, which reaps the flow.
        private const val TCP_READ_TIMEOUT_MS = 300_000
        // 0.4.41: the reap's pressure gate — see sweepIdleTcp.
        // 0.4.50: back to 256 (was 64 since 0.4.45) — see the
        // note on the 0.4.45 tightening above.
        private const val MAX_TCP_FLOWS = 256
        // Nov 13 review (solid floor, F6-moat): UDP flow cap.
        // 0.4.53 freeze fix: 32 → 128. The old cap assumed a
        // phone's real concurrent UDP flows sit far below 32; a
        // busy phone holds 32 QUIC flows (YouTube/Facebook/
        // TikTok/games) easily, and the next app's datagrams
        // vanished until its QUIC timeout fell back to TCP —
        // seconds of frozen app, phone fine. At the cap the
        // oldest-idle flow is evicted (UDP_EVICT_MIN_IDLE_MS),
        // and the reader ceiling below grew with this cap so UDP
        // still cannot starve TCP readers outright: 128 UDP + 32
        // TCP readers fit the 160 ceiling, and past that the
        // permit refusals are counted by cause. Chosen numbers,
        // not measured — the counters name the truth on-device.
        private const val MAX_UDP_FLOWS = 128
        // 0.4.53: a UDP flow idle at least this long may be
        // evicted at the cap for a new flow; anything more recent
        // is never evicted (see UdpEvictionPolicy).
        private const val UDP_EVICT_MIN_IDLE_MS = 10_000L
        // Nov 13 review (solid floor, F4-moat): TCP connect rate
        // limit. 0.4.53 freeze fix: token bucket (see
        // SynTokenBucket) — capacity admits an app-open /
        // reconnect-storm burst whole, refill caps a stuck app's
        // retransmit storm. Past the bucket, SYNs drop silently
        // (counted in poolDropped + synGateTrips) and the client
        // retransmits. Chosen numbers, not measured.
        private const val SYN_BUCKET_CAPACITY = 200
        private const val SYN_REFILL_PER_SEC = 100
        // 0.4.53 freeze fix: DNS positive-answer cache bound
        // (see DnsResponseCache). 1,000 entries of small answers
        // is a few hundred KB worst case.
        private const val DNS_CACHE_MAX_ENTRIES = 1000
        // 0.4.53: upstream-race threads — twice dnsPool's 16,
        // one pair per in-flight forward.
        private const val MAX_DNS_RACE_THREADS = 32
        // 0.4.45: reader-pool ceiling (Nov 9 diagnosis #3) — one
        // thread per live flow, capped.
        // 0.4.50: 64 → 96 — the post-restore reconnect storm hit
        // the 64 ceiling; 96 lets the storm through while the
        // pool stays bounded.
        // 0.4.53 freeze fix: 96 → 160, with the UDP cap raise
        // (128) above — 128 UDP readers + 32 TCP readers fit
        // exactly, so neither transport starves the other at the
        // caps. Thread stack cost on the 4 GB phone is the
        // still-to-prove half: readerRefusals + her word on
        // smooth decide, and the ceiling is one number to tune.
        private const val MAX_READER_THREADS = 160
        // 0.4.51: ioPool's cap as a named constant — the
        // connect-admission permits (ioPermits, below) must
        // match it exactly, or a permit could be held while
        // the pool still drops the submit.
        // 0.4.53 freeze fix: 32 → 64. The SYN bucket now admits
        // app-open bursts whole; with only 32 concurrent connects
        // the burst would RST at the io permit instead (counted
        // in ioRefusals). Connect threads mostly block in
        // connect(), so 64 is cheap headroom.
        private const val MAX_IO_THREADS = 64
        // 0.4.54 (freeze investigation item 6): client→server
        // write-queue bounds. Per flow: 256 KB of queued upload
        // bytes (about 4x the advertised 64K window — enough to
        // absorb an upload burst while the writer drains, small
        // enough that one stuck flow holds little) and 512 items
        // (bounds tiny-segment floods the byte cap cannot see).
        // Across all flows: an 8 MB shared budget, so worst-case
        // queued memory is hard-bounded on the 4 GB phone no
        // matter how many flows upload into dead servers at
        // once. Past any cap the segment drops without advancing
        // clientSeq (counted in writerQueueDrops) and only that
        // flow stalls. Writer threads cap at the reader ceiling:
        // a flow with pending writes holds a reader permit, so
        // writers can never outnumber readers.
        // 0.4.59: 512 KB to match the scaled advertised window
        // (65535 << 3); the 8 MB shared budget still bounds total.
        private const val WRITE_QUEUE_MAX_BYTES = 512 * 1024
        private const val WRITE_QUEUE_MAX_ITEMS = 512
        private const val WRITE_BUDGET_MAX_BYTES = 8L * 1024 * 1024
        private const val MAX_WRITER_THREADS = 160
        // 0.4.45: batched heartbeat + block counts (Nov 9
        // diagnosis #4). Heartbeat beats are 30s: persist every
        // 3rd beat (90s) and flush block counts every 2nd beat
        // (60s). A 50-block batch flushes immediately in
        // noteBlocked — the count flush never waits on the clock.
        // 0.4.49 (M1): every 3rd beat, was every 4th (120s).
        private const val HEARTBEAT_PERSIST_BEATS = 3
        private const val BLOCK_FLUSH_BEATS = 2
        private const val BLOCK_FLUSH_COUNT = 50
        private const val FLAG_FIN = 0x01
        private const val FLAG_SYN = 0x02
        private const val FLAG_RST = 0x04
        private const val FLAG_PSH = 0x08
        private const val FLAG_ACK = 0x10
        // 0.4.57: content/API families that must always pass
        // (see isContentCdnAllowed). TikTok never degraded.
        // 0.4.59: dnsDecisionCache verdict bits.
        private const val DECISION_CONTENT_ALLOWED = 1
        private const val DECISION_STATIC = 2
        private const val DECISION_KNOWLEDGE = 4
        private const val DECISION_LEARNED_BLOCKED = 8
        private const val DECISION_LEARNED_ALLOWED = 16
        private const val DECISION_MALWARE = 32
        private const val DECISION_ADS = 64
        private const val DECISION_CACHE_MAX = 8192
        private val CONTENT_CDN_ALLOWED = arrayOf(
            "tiktok.com", "tiktokcdn.com", "tiktokcdn-us.com",
            "tiktokv.com", "tiktokv.us", "musical.ly",
            "isnssdk.com", "sgsnssdk.com", "byteoversea.com",
            "byteimg.com", "ibytedtos.com", "pstatp.com",
            "snssdk.com", "fbcdn.net", "cdninstagram.com",
            "whatsapp.net", "googlevideo.com", "ytimg.com",
            "ggpht.com", "googleusercontent.com", "sc-cdn.net",
            "twimg.com", "scdn.co", "nflxvideo.net",
            "nflximg.net", "nflxso.net", "media-amazon.com"
        )
        private const val MAX_PACKET = 32767
        private const val HEARTBEAT_MS = 30_000L
        // 0.4.51 (Moat m18): how long a teardown waits for the pump
        // thread to exit before giving up and starting a new one.
        // A stale pump can still be inside handlePacket after the
        // join — the generation guard (see onPumpDied) stops it
        // killing the next run, and its writes to the old (closed)
        // output stream fail silently by design (see sendTcp).
        private const val PUMP_JOIN_TIMEOUT_MS = 1000L
        // Learning filter (0.4.21): sightings that promote a name
        // to the candidate queue, the sightings-map cap (a reset,
        // never a block — counts just start over), and the cache
        // refresh cadence in heartbeat beats (~5 minutes).
        // Nov 13 autonomy (Stage 4a): the compiled sighting
        // threshold default. noteSighting now reads the tuned
        // value from the bounded parameter snapshot (which
        // defaults to this number); the const stays as the
        // documented compiled default.
        private const val SIGHTING_THRESHOLD = 3
        private const val MAX_SIGHTINGS = 5000
        private const val LEARN_REFRESH_BEATS = 10
        // 0.4.51 (Moat m17): 3s per resolver, was 5s.
        // 0.4.53 freeze fix: the resolvers race in parallel now
        // (the Dec 13 investigation reversed the m17 call: on
        // cellular data with no Wi-Fi, sequential 3s + 3s was a
        // per-app freeze, not a marginal gain). Worst case per
        // query is one 3s timeout, then SERVFAIL. The doubled
        // upstream query load is two small UDP packets per
        // uncached lookup; the cache absorbs the repeats.
        private const val UPSTREAM_TIMEOUT_MS = 3_000
        private val UPSTREAMS = arrayOf("1.1.1.1", "8.8.8.8")

        fun start(context: Context) {
            context.startService(Intent(context, DnsMoatService::class.java))
        }

        fun stop(context: Context) {
            // Disconnect via an intent, NOT stopService alone: the
            // service RSTs live TCP clients and then closes its own
            // tunnel fd in onDestroy on ACTION_STOP (see
            // onStartCommand), which is what drops the VPN for real.
            context.startService(
                Intent(context, DnsMoatService::class.java).setAction(ACTION_STOP)
            )
        }

        /**
         * 0.4.40: rebuild the tunnel with the current bypass list.
         * The service handles it in place (teardown + establish);
         * when the moat is down the intent is a no-op and the next
         * raise reads the fresh list. Never touches moatEnabled.
         */
        fun reestablish(context: Context) {
            context.startService(
                Intent(context, DnsMoatService::class.java).setAction(ACTION_REESTABLISH)
            )
        }

        private const val ACTION_STOP = "com.voidscry.app.STOP_MOAT"
        private const val ACTION_REESTABLISH = "com.voidscry.app.REESTABLISH_MOAT"
    }
}

/**
 * Nov 13 autonomy (Stage 6, R1): the socket read-timeout
 * exemption, pure. A TCP flow that has transferred application
 * bytes in EITHER direction is exempt from the 300s socket read
 * timeout — a quiet-but-alive session (a game lobby, a
 * streaming app sitting between chunks) must never be killed by
 * it. A flow with zero bytes in both directions keeps the
 * timeout. The relay reader calls this when the timeout fires
 * (see tcpRelayReader); the unit tests drive it directly.
 */
internal fun tcpReadTimeoutExempt(
    bytesClientToServer: Long,
    bytesServerToClient: Long
): Boolean = bytesClientToServer > 0L || bytesServerToClient > 0L

/**
 * Nov 13 autonomy (Stage 6, R1): the idle-sweep reap decision,
 * pure — the 0.4.41 pressure gate AND the 0.4.40/0.4.45 idle
 * limit, unchanged. The sweep reaps only when more than
 * [maxFlows] flows are alive AND this flow has been idle longer
 * than [idleLimitMs]. Timeout exemption never satisfies this
 * predicate on its own: an exempt flow idle past the limit
 * under pressure is still reaped. The unit tests drive it
 * directly.
 * 0.4.51 (Moat M3): the CALLER picks the limit — sweepIdleTcp
 * passes TCP_IDLE_EXEMPT_MS (15 min) for byte-carrying flows
 * and TCP_IDLE_MS (120s) otherwise. The predicate itself is
 * unchanged, so its tests still pin the same behaviour.
 */
internal fun tcpIdleSweepShouldReap(
    flowCount: Int,
    maxFlows: Int,
    idleMs: Long,
    idleLimitMs: Long
): Boolean = flowCount > maxFlows && idleMs > idleLimitMs

/**
 * 0.4.51 (B7): the RST-before-tunnel-close ordering, extracted
 * so unit tests can drive it without a VpnService. RSTs every
 * live TCP client in [flows] via [sendRst], then runs [closeTun].
 * The ORDER is the 0.4.51 fix: RSTs must go out before the tunnel
 * closes, or clients hang on dead sessions until their own
 * timeout. A client already closed gets no second RST. Never
 * throws: a failing send is skipped, exactly like the inline
 * loop this replaces (one deviation from the build log's sketch,
 * which had no try/catch — the old rstAllTcpClients never threw,
 * and the seam must keep that contract). Production entry point
 * is DnsMoatService.rstAllTcpClients, which keeps the UDP
 * bookkeeping and passes a no-op closeTun (its call sites close
 * the tunnel themselves, after the RSTs).
 */
internal fun teardownWithRst(
    flows: Map<String, DnsMoatService.TcpState>,
    sendRst: (DnsMoatService.TcpState) -> Unit,
    closeTun: () -> Unit,
) {
    try {
        for ((_, tcb) in flows) {
            try {
                synchronized(tcb) {
                    if (!tcb.closed) {
                        tcb.closed = true
                        sendRst(tcb)
                    }
                }
            } catch (ignored: Exception) {
            }
        }
    } catch (ignored: Exception) {
    }
    closeTun()
}

/**
 * 0.4.51 (B7): the reader-reservation admission check, extracted
 * so unit tests can drive it without a VpnService. One permit
 * per live flow reader; a permit is taken BEFORE the SYN-ACK
 * (tcpConnect) or the UDP reader submit (forwardUdp), so a
 * connection is never promised a reader that does not exist
 * (the 0.4.51 fix for SYN-ACK-then-RST). False means refuse
 * before any SYN-ACK is recorded. The caller releases the
 * permit when the reader ends.
 */
internal fun tryReserveReader(permits: Semaphore): Boolean = permits.tryAcquire()

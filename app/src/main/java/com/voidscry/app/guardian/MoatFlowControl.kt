package com.voidscry.app.guardian

import java.util.concurrent.Executor
import java.util.concurrent.ExecutorCompletionService
import java.util.concurrent.TimeUnit

/**
 * 0.4.53 freeze-fix batch: the moat's flow-control decisions as pure
 * logic, so the unit tests drive them without a VpnService (the same
 * seam pattern as tryReserveReader / teardownWithRst in
 * DnsMoatService.kt). No Android dependency.
 *
 * Why this file exists (Dec 13, 2026 investigation): Cheri's apps
 * froze with the moat on — just the app she was in, not the whole
 * phone. The steady-state caps were the cause candidates that fit:
 * a flat 20 SYN/s silent-drop gate (an app open bursts dozens of
 * connections; the rest stall in TCP retransmit backoff), a 32-flow
 * UDP cap held for 600s idle, and DNS with no cache, sequential
 * upstreams, and drop-on-failure. Each piece below replaces one of
 * those shapes. Felt smoothness is still decided on her phone, not
 * here — these tests prove the arithmetic only.
 */

/**
 * Token-bucket SYN gate (replaces the flat 20/s fixed window).
 *
 * Sized for app bursts: [capacity] tokens admit a whole app-open /
 * reconnect-storm burst at once, refilling continuously at
 * [refillPerSec]. Storm protection stays: a single stuck app
 * retransmitting SYNs forever is still capped at the refill rate
 * once the bucket drains, so ioPool cannot be saturated by one app.
 *
 * Pump-thread-only in production (forwardTcp runs only there), so
 * no synchronization — the same contract the old window state had.
 * Times are monotonic milliseconds (elapsedRealtime in production);
 * a backwards or repeated timestamp never mints tokens.
 */
internal class SynTokenBucket(
    private val capacity: Int,
    private val refillPerSec: Int
) {
    private var tokens: Double = capacity.toDouble()
    private var lastRefillMs: Long = -1L

    /** True (and one token spent) when a SYN may pass at [nowMs]. */
    fun tryAcquire(nowMs: Long): Boolean {
        refill(nowMs)
        if (tokens >= 1.0) {
            tokens -= 1.0
            return true
        }
        return false
    }

    /** Refills to a full bucket (moat raise / restore). */
    fun reset(nowMs: Long) {
        tokens = capacity.toDouble()
        lastRefillMs = nowMs
    }

    private fun refill(nowMs: Long) {
        if (lastRefillMs < 0L) {
            lastRefillMs = nowMs
            return
        }
        val elapsedMs = nowMs - lastRefillMs
        if (elapsedMs <= 0L) return
        lastRefillMs = nowMs
        tokens = minOf(
            capacity.toDouble(),
            tokens + elapsedMs.toDouble() * refillPerSec.toDouble() / 1000.0
        )
    }
}

/**
 * UDP admission under pressure: which live flow, if any, gives up
 * its slot for a new one. The victim is the flow idle the longest,
 * and only when it has been idle at least [minIdleMs] — a flow that
 * carried traffic moments ago (a live QUIC session, a game) is
 * never evicted for a newcomer; if every flow is recently active
 * the new datagram drops and the sender retries, exactly as the
 * old cap behaved. Pure: the caller owns closing the victim.
 */
internal object UdpEvictionPolicy {

    /**
     * Returns the key of the flow to evict, or null when no flow is
     * idle enough. [lastActivityMs] maps flow key to its last
     * handled-packet time (monotonic or wall — only differences
     * against [nowMs] matter, so caller and map must share a clock).
     */
    fun pickVictim(
        lastActivityMs: Map<String, Long>,
        nowMs: Long,
        minIdleMs: Long
    ): String? {
        var victim: String? = null
        var victimIdleMs = -1L
        for ((key, lastMs) in lastActivityMs) {
            val idleMs = nowMs - lastMs
            if (idleMs > victimIdleMs) {
                victimIdleMs = idleMs
                victim = key
            }
        }
        return if (victim != null && victimIdleMs >= minIdleMs) victim else null
    }
}

/**
 * Positive-answer DNS response cache, keyed by (name, qtype).
 *
 * Every lookup used to pay a full upstream round trip; on cellular
 * data that turned each app open into dozens of serial delays, and
 * one lost query froze that app for its resolver timeout. A cached
 * answer is served immediately, with the new query's transaction ID
 * patched in and every record TTL aged by the time spent in cache.
 *
 * Safety shape:
 * - Only RCODE-0 answers with at least one answer record are stored
 *   (no NXDOMAIN/NODATA caching — a name that starts resolving, or
 *   stops being blocked, is never masked by this cache).
 * - Expiry is the smallest record TTL in the answer, capped at
 *   [MAX_TTL_MS]; an unparseable answer section is never stored.
 * - The caller runs every block check BEFORE consulting the cache
 *   and stores only answers that already passed the CNAME checks,
 *   so a cached reply can never resurrect a blocked name. (A CNAME
 *   target that becomes blocked mid-TTL is the same exposure as
 *   the client's own resolver cache.)
 * - Bounded LRU: at most [maxEntries] entries, eldest evicted.
 * - Thread-safe: dnsPool threads store, the pump thread reads.
 */
internal class DnsResponseCache(private val maxEntries: Int) {

    private class Entry(
        val response: ByteArray,
        val storedAtMs: Long,
        val expiresAtMs: Long,
        /** Offsets of the 4-byte TTL fields, with their stored values. */
        val ttlFields: List<Pair<Int, Long>>
    )

    // Access-ordered so the eldest entry is the least recently used.
    private val entries = object : LinkedHashMap<String, Entry>(64, 0.75f, true) {
        override fun removeEldestEntry(eldest: MutableMap.MutableEntry<String, Entry>?): Boolean =
            size > maxEntries
    }

    /**
     * The cached answer for ([name], [qtype]) with [queryId] patched
     * in and TTLs aged, or null on a miss/expiry. [name] must already
     * be normalized (lowercase, no trailing dot) by the caller.
     */
    @Synchronized
    fun get(name: String, qtype: Int, queryId: Int, nowMs: Long): ByteArray? {
        val key = key(name, qtype)
        val entry = entries[key] ?: return null
        if (nowMs >= entry.expiresAtMs) {
            entries.remove(key)
            return null
        }
        val out = entry.response.copyOf()
        DnsMoat.setU16(out, 0, queryId)
        val ageSec = (nowMs - entry.storedAtMs) / 1000L
        if (ageSec > 0L) {
            for ((offset, ttlSec) in entry.ttlFields) {
                val aged = maxOf(0L, ttlSec - ageSec)
                out[offset] = (aged ushr 24).toByte()
                out[offset + 1] = (aged ushr 16).toByte()
                out[offset + 2] = (aged ushr 8).toByte()
                out[offset + 3] = aged.toByte()
            }
        }
        return out
    }

    /**
     * Stores [response] for ([name], [qtype]) when it is a cacheable
     * positive answer (see class doc). Returns true when stored.
     */
    @Synchronized
    fun put(name: String, qtype: Int, response: ByteArray, nowMs: Long): Boolean {
        if (response.size < 12) return false
        val flags = DnsMoat.u16(response, 2)
        if (flags and 0x8000 == 0) return false // not a response
        if (flags and 0x000F != 0) return false // only NOERROR
        if (flags and 0x0200 != 0) return false // truncated: never cache
        val anCount = DnsMoat.u16(response, 6)
        if (anCount < 1) return false
        val ttlFields = ttlFieldsOf(response) ?: return false
        if (ttlFields.isEmpty()) return false
        val minTtlSec = ttlFields.minOf { it.second }
        if (minTtlSec < 1L) return false
        val lifetimeMs = minOf(minTtlSec * 1000L, MAX_TTL_MS)
        entries[key(name, qtype)] = Entry(
            response = response.copyOf(),
            storedAtMs = nowMs,
            expiresAtMs = nowMs + lifetimeMs,
            ttlFields = ttlFields
        )
        return true
    }

    @Synchronized
    fun clear() {
        entries.clear()
    }

    @Synchronized
    fun size(): Int = entries.size

    private fun key(name: String, qtype: Int): String = "$qtype|$name"

    /**
     * Walks the answer/authority/additional sections collecting each
     * record's TTL field (offset to value). Null when any section is
     * unparseable — the caller then stores nothing. The question
     * section is walked with the same compression-aware name reader
     * shape as DnsMoat's CNAME walk; OPT pseudo-records in the
     * additional section carry no real TTL and are skipped.
     */
    private fun ttlFieldsOf(response: ByteArray): List<Pair<Int, Long>>? {
        val qdCount = DnsMoat.u16(response, 4)
        val anCount = DnsMoat.u16(response, 6)
        val nsCount = DnsMoat.u16(response, 8)
        val arCount = DnsMoat.u16(response, 10)
        var pos = 12
        repeat(qdCount) {
            pos = skipName(response, pos) ?: return null
            if (pos + 4 > response.size) return null
            pos += 4
        }
        val fields = ArrayList<Pair<Int, Long>>()
        val recordCount = anCount + nsCount + arCount
        repeat(recordCount) {
            pos = skipName(response, pos) ?: return null
            if (pos + 10 > response.size) return null
            val type = DnsMoat.u16(response, pos)
            val ttlOffset = pos + 4
            val ttl = ((response[ttlOffset].toLong() and 0xFF) shl 24) or
                ((response[ttlOffset + 1].toLong() and 0xFF) shl 16) or
                ((response[ttlOffset + 2].toLong() and 0xFF) shl 8) or
                (response[ttlOffset + 3].toLong() and 0xFF)
            val rdLen = DnsMoat.u16(response, pos + 8)
            if (type != TYPE_OPT) fields.add(ttlOffset to ttl)
            pos += 10
            if (pos + rdLen > response.size) return null
            pos += rdLen
        }
        return fields
    }

    /** Offset just past the name at [offset], or null when malformed. */
    private fun skipName(packet: ByteArray, offset: Int): Int? {
        var pos = offset
        var steps = 0
        while (true) {
            if (++steps > MAX_NAME_STEPS) return null
            if (pos >= packet.size) return null
            val len = packet[pos].toInt() and 0xFF
            when {
                len == 0 -> return pos + 1
                len and 0xC0 == 0xC0 -> {
                    if (pos + 1 >= packet.size) return null
                    return pos + 2
                }
                len and 0xC0 != 0 -> return null
                else -> {
                    if (pos + 1 + len > packet.size) return null
                    pos += 1 + len
                }
            }
        }
    }

    private companion object {
        const val MAX_TTL_MS = 3_600_000L
        const val MAX_NAME_STEPS = 128
        const val TYPE_OPT = 41
    }
}

/**
 * Races resolver attempts in parallel and returns the first
 * non-null answer (replaces sequential 3s + 3s upstream tries: one
 * slow resolver no longer taxes every lookup on a lossy link).
 *
 * Each task runs on [executor]; a task that throws or returns null
 * simply loses. Returns null when every task loses or [timeoutMs]
 * passes with no winner. Losing tasks are NOT interrupted here —
 * the caller unblocks them (DnsMoatService closes the loser
 * sockets, which breaks their receive at once). If the executor
 * rejects every task, returns null and the caller falls back.
 */
internal fun raceFirstAnswer(
    tasks: List<() -> ByteArray?>,
    executor: Executor,
    timeoutMs: Long,
    hedgeMs: Long = 0L
): ByteArray? {
    if (tasks.isEmpty()) return null
    val completion = ExecutorCompletionService<ByteArray?>(executor)
    var submitted = 0
    // 0.4.59: hedged start — the first task runs alone for
    // hedgeMs; the rest join only if it has not answered by
    // then (or already failed). Racing both resolvers on EVERY
    // uncached lookup doubled DNS sockets, threads and traffic
    // on a 4 GB phone; a healthy first resolver answers in tens
    // of ms, so the hedge keeps the slow-resolver rescue and
    // drops the everyday cost. hedgeMs = 0 keeps the old shape.
    val firstBatch = if (hedgeMs > 0L) 1 else tasks.size
    for (task in tasks.take(firstBatch)) {
        try {
            completion.submit(task)
            submitted++
        } catch (ignored: Exception) {
            // Rejected: that resolver simply does not race.
        }
    }
    if (submitted == 0 && firstBatch >= tasks.size) return null
    if (hedgeMs > 0L && tasks.size > 1) {
        val hedgeDeadlineNs =
            System.nanoTime() + TimeUnit.MILLISECONDS.toNanos(hedgeMs)
        var firstFinished = false
        var hedgeDone = submitted == 0
        while (!hedgeDone) {
            val remainingNs = hedgeDeadlineNs - System.nanoTime()
            if (remainingNs <= 0L) break
            val future = try {
                completion.poll(remainingNs, TimeUnit.NANOSECONDS)
            } catch (ignored: InterruptedException) {
                Thread.currentThread().interrupt()
                return null
            } ?: break
            val answer = try {
                future.get()
            } catch (ignored: Exception) {
                null
            }
            if (answer != null) return answer
            firstFinished = true
            hedgeDone = true // first task failed: start the rest now
        }
        for (task in tasks.drop(1)) {
            try {
                completion.submit(task)
                submitted++
            } catch (ignored: Exception) {
                // Rejected: that resolver simply does not race.
            }
        }
        if (submitted == 0) return null
        // The first task may already have finished (null) above;
        // count it so the loop below does not wait for it again.
        if (firstFinished) submitted--
        if (submitted == 0) return null
    }
    val deadlineNs = System.nanoTime() + TimeUnit.MILLISECONDS.toNanos(timeoutMs)
    var finished = 0
    while (finished < submitted) {
        val remainingNs = deadlineNs - System.nanoTime()
        if (remainingNs <= 0L) return null
        val future = try {
            completion.poll(remainingNs, TimeUnit.NANOSECONDS)
        } catch (ignored: InterruptedException) {
            Thread.currentThread().interrupt()
            return null
        } ?: return null
        finished++
        val answer = try {
            future.get()
        } catch (ignored: Exception) {
            null
        }
        if (answer != null) return answer
    }
    return null
}

/**
 * 0.4.54 (freeze investigation item 6, Dec 13, 2026): the global
 * byte budget for client→server write queues. Every flow's queue
 * reserves against this one budget, so total queued upload bytes
 * across ALL flows are hard-bounded no matter how many flows are
 * uploading into slow servers at once — the per-flow cap alone
 * would allow cap × flow-count. Thread-safe (pump reserves, writer
 * threads release); lock-free CAS so the pump never waits on it.
 */
internal class WriteBudget(private val maxBytes: Long) {
    private val used = java.util.concurrent.atomic.AtomicLong(0)

    /** True (and [n] bytes reserved) when the budget admits [n]. */
    fun tryReserve(n: Int): Boolean {
        if (n <= 0) return true
        while (true) {
            val cur = used.get()
            if (cur + n > maxBytes) return false
            if (used.compareAndSet(cur, cur + n)) return true
        }
    }

    /** Returns [n] previously reserved bytes. Never goes negative. */
    fun release(n: Int) {
        if (n <= 0) return
        while (true) {
            val cur = used.get()
            val next = maxOf(0L, cur - n)
            if (used.compareAndSet(cur, next)) return
        }
    }

    fun usedBytes(): Long = used.get()
}

/**
 * 0.4.54: one TCP flow's bounded client→server write queue — the
 * fix for the pump-thread blocking write (freeze investigation
 * item 6, proven in code Dec 13: forwardTcp wrote upload bytes
 * inline on the single pump thread, so a full send buffer during
 * an upload — Cheri's TikTok video-making lag, Dec 13 evening —
 * stalled every app's traffic behind one flow's socket).
 *
 * The pump now only COPIES the segment and offers it here; a writer
 * thread performs the blocking socket write. Ordering is strict
 * FIFO per flow, with the client's FIN as an in-order marker chunk
 * (bytes == null) so shutdownOutput can never overtake queued data.
 *
 * Backpressure: offer() returns false when the per-flow byte cap,
 * the item cap, or the shared [WriteBudget] is full. The caller
 * then drops that segment WITHOUT advancing clientSeq — the
 * trailing ACK is a duplicate ACK, the client's window closes, and
 * it retransmits when the queue drains. Only that flow stalls; the
 * pump and every other flow keep moving. The FIN marker is exempt
 * from the byte/item caps (one marker, zero bytes): a FIN must
 * never be lost behind a full queue, or the flow half-closes late
 * and the server waits on data that already arrived.
 *
 * Budget accounting: bytes are reserved at offer() and released by
 * the writer only after the write completes (or fails) via
 * [releaseChunk], or by [clear] for chunks still queued at close.
 * A chunk the writer has polled but not yet written still counts —
 * the memory is still held, so the bound stays honest.
 *
 * Drain ownership: exactly one writer drains a flow at a time.
 * [tryStartDraining] claims that role; the writer loops poll/write
 * until poll() is empty, then calls [endDrainOrContinue], which
 * atomically either keeps the role (work arrived meanwhile) or
 * releases it. The pump calls tryStartDraining after every
 * accepted offer, so no wakeup can be lost: an offer either lands
 * before endDrainOrContinue's check (the writer sees it) or after
 * the role was released (the pump's claim succeeds).
 *
 * Thread-safe: pump offers, one writer polls, close paths clear.
 */
internal class FlowWriteQueue(
    private val maxBytes: Int,
    private val maxItems: Int,
    private val budget: WriteBudget
) {
    /** One queued unit: payload bytes, or null for the FIN marker. */
    internal class Chunk(val bytes: ByteArray?)

    private val items = ArrayDeque<Chunk>()
    private var queuedBytes = 0
    private var closed = false
    private var finQueued = false
    private var draining = false

    /**
     * Queues [bytes] (ownership transfers; caller must not reuse
     * the array). False = queue/budget full or closed: the caller
     * drops the segment and stalls only this flow.
     */
    @Synchronized
    fun offer(bytes: ByteArray): Boolean {
        if (closed || finQueued) return false
        if (items.size >= maxItems) return false
        if (queuedBytes + bytes.size > maxBytes) return false
        if (!budget.tryReserve(bytes.size)) return false
        items.addLast(Chunk(bytes))
        queuedBytes += bytes.size
        return true
    }

    /**
     * Queues the FIN marker in order, exempt from the caps (see
     * class doc). False only when closed or a FIN is already
     * queued — a retransmitted FIN needs no second marker.
     */
    @Synchronized
    fun offerFin(): Boolean {
        if (closed || finQueued) return false
        finQueued = true
        items.addLast(Chunk(null))
        return true
    }

    /** Next chunk for the writer, or null when empty. */
    @Synchronized
    fun poll(): Chunk? {
        if (items.isEmpty()) return null
        val chunk = items.removeFirst()
        chunk.bytes?.let { queuedBytes -= it.size }
        return chunk
    }

    /** Releases a polled chunk's budget after its write ends. */
    fun releaseChunk(chunk: Chunk) {
        chunk.bytes?.let { budget.release(it.size) }
    }

    /**
     * Close: drops every queued chunk, releases their budget, and
     * refuses further offers. A chunk already polled by the writer
     * is the writer's to release (its write fails on the closed
     * socket, then it releases). Idempotent.
     */
    @Synchronized
    fun clear() {
        closed = true
        for (chunk in items) chunk.bytes?.let { budget.release(it.size) }
        items.clear()
        queuedBytes = 0
    }

    /** Claims the single-drainer role. True = caller must drain. */
    @Synchronized
    fun tryStartDraining(): Boolean {
        if (draining) return false
        draining = true
        return true
    }

    /**
     * Writer finished a drain pass (poll() came back empty).
     * True = more work arrived meanwhile, keep draining. False =
     * role released; the next accepted offer re-claims it.
     */
    @Synchronized
    fun endDrainOrContinue(): Boolean {
        if (items.isNotEmpty()) return true
        draining = false
        return false
    }

    /**
     * The drain submit was rejected (writer pool saturated): give
     * the role back so the next offer retries the submit. Queued
     * chunks stay queued — delayed, never dropped.
     */
    @Synchronized
    fun abandonDrain() {
        draining = false
    }

    @Synchronized
    fun queuedBytes(): Int = queuedBytes

    @Synchronized
    fun size(): Int = items.size

    @Synchronized
    fun isClosed(): Boolean = closed
}

/**
 * 0.4.59: parses the window-scale option (kind 3) out of a
 * client SYN's TCP options. [off]/[len] bound the options area
 * (past the fixed 20-byte header). Returns the shift (capped at
 * 14 per RFC 7323), or -1 when the option is absent or the
 * options are malformed — the caller then negotiates no scaling,
 * exactly the pre-0.4.59 behaviour. Pure, unit-tested.
 */
internal fun parseWindowScaleOption(bytes: ByteArray, off: Int, len: Int): Int {
    var i = off
    val end = minOf(off + len, bytes.size)
    while (i < end) {
        when (bytes[i].toInt() and 0xFF) {
            0 -> return -1 // end of options
            1 -> i++ // NOP
            else -> {
                if (i + 1 >= end) return -1
                val optLen = bytes[i + 1].toInt() and 0xFF
                if (optLen < 2 || i + optLen > end) return -1
                if ((bytes[i].toInt() and 0xFF) == 3) {
                    if (optLen != 3) return -1
                    return minOf(bytes[i + 2].toInt() and 0xFF, 14)
                }
                i += optLen
            }
        }
    }
    return -1
}

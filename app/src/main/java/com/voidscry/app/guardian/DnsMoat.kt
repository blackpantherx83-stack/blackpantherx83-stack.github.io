package com.voidscry.app.guardian

/**
 * The DNS Moat's packet tools (build G3). Pure Kotlin, no
 * Android dependency, so the logic is testable on its own. The
 * blocklist itself lives in ThreatIntel (0.4.35) — versioned and
 * dated, so the owner can tell whether her protection is current.
 *
 * Defense only: this list blocks outbound lookups for advertising,
 * tracking, telemetry, and a few documented miner families. It never
 * redirects, spoofs, or answers a blocked name with a false address —
 * a blocked query gets NXDOMAIN ("that name does not exist"), which is
 * the honest answer for a lookup this device refuses to make.
 *
 * Matching is by suffix: a listed domain blocks itself and every
 * subdomain of it (ads.example.com is blocked by example.com).
 */
object DnsMoat {

    /**
     * The blocklist lives in ThreatIntel (0.4.35) — versioned, dated,
     * and shown on the Watch card. This alias keeps the matching
     * code unchanged.
     */
    private val BLOCKED: Set<String> get() = ThreatIntel.DOMAINS

    /** True when [domain] is listed, or is a subdomain of a listed domain. */
    fun isBlocked(domain: String): Boolean = isInSet(domain, BLOCKED)

    /**
     * The same suffix rule against any set (the learning filter's
     * learned sets): [domain] matches when it equals an entry or is
     * a subdomain of one. Pure, like [isBlocked].
     *
     * 0.4.53: label-stripping hash lookup (the AdsFeed pattern)
     * instead of a linear scan with endsWith per entry. Semantics
     * are identical — the name and each parent suffix are checked
     * against the set, which is exactly "equals an entry or ends
     * with .entry" — but a 1,543-entry malware set now costs
     * O(labels) per query instead of O(entries). The equivalence is
     * pinned by unit tests against the old scan on the real lists.
     */
    fun isInSet(domain: String, set: Set<String>): Boolean {
        // 0.4.59: zero-alloc fast path — names reaching here are
        // almost always already normalized (lowercase, no padding,
        // no trailing dot); trim/lowercase allocated three strings
        // per call, several calls per DNS query, on the pump.
        var clean = domain.isNotEmpty() && domain.first() > ' ' &&
            domain.last() != '.' && domain.last() > ' '
        if (clean) {
            for (c in domain) if (c in 'A'..'Z') { clean = false; break }
        }
        var name = if (clean) domain else domain.trim().trimEnd('.').lowercase()
        if (name.isEmpty() || set.isEmpty()) return false
        while (true) {
            if (name in set) return true
            val dot = name.indexOf('.')
            if (dot < 0) return false
            name = name.substring(dot + 1)
            if (name.isEmpty()) return false
        }
    }

    /** A parsed DNS query: header fields plus the question section. */
    data class DnsQuery(
        val id: Int,
        val flags: Int,
        val name: String,
        val qtype: Int,
        val qclass: Int,
        /** Offset just past the question section in the original packet. */
        val questionEnd: Int
    )

    /**
     * Parses the first question of a DNS packet (header + question).
     * Returns null for packets too short, malformed, or with no question.
     * Handles label-compression pointers (0xC0..) when reading the name,
     * with a step cap so a hostile pointer loop cannot spin forever.
     */
    fun parseQuery(packet: ByteArray): DnsQuery? {
        if (packet.size < 12) return null
        val qdCount = u16(packet, 4)
        if (qdCount < 1) return null
        val (name, afterName) = parseName(packet, 12) ?: return null
        if (afterName + 4 > packet.size) return null
        return DnsQuery(
            id = u16(packet, 0),
            flags = u16(packet, 2),
            name = name,
            qtype = u16(packet, afterName),
            qclass = u16(packet, afterName + 2),
            questionEnd = afterName + 4
        )
    }

    /**
     * Reads a domain name starting at [offset]. Returns the dotted name
     * and the offset just past the name in the original stream (past the
     * terminating zero byte, or past the two-byte pointer when the name
     * was reached through a jump). Null on truncation or pointer abuse.
     */
    private fun parseName(packet: ByteArray, offset: Int): Pair<String, Int>? {
        val labels = StringBuilder()
        var pos = offset
        var next = -1 // stream offset to resume at after a pointer jump
        var steps = 0
        while (true) {
            if (++steps > MAX_NAME_STEPS) return null
            if (pos >= packet.size) return null
            val len = packet[pos].toInt() and 0xFF
            when {
                len == 0 -> {
                    val end = if (next != -1) next else pos + 1
                    return labels.toString() to end
                }
                len and 0xC0 == 0xC0 -> {
                    // Compression pointer: two bytes, low 14 bits are the target.
                    if (pos + 1 >= packet.size) return null
                    val target = ((len and 0x3F) shl 8) or (packet[pos + 1].toInt() and 0xFF)
                    if (next == -1) next = pos + 2
                    pos = target
                }
                len and 0xC0 != 0 -> return null // reserved label forms
                else -> {
                    if (pos + 1 + len > packet.size) return null
                    if (labels.isNotEmpty()) labels.append('.')
                    labels.append(
                        String(packet, pos + 1, len, Charsets.US_ASCII)
                    )
                    pos += 1 + len
                }
            }
        }
    }

    /**
     * Builds an NXDOMAIN response for [query]: the same transaction ID
     * and the identical question section copied from the original
     * packet, response flags (QR set, the query's opcode and RD bit
     * preserved, RA set, RCODE 3), and zero answer/authority/additional
     * records. The caller wraps this in an IP/UDP packet.
     */
    fun buildNxdomainResponse(query: DnsQuery, packet: ByteArray): ByteArray =
        buildErrorResponse(query, packet, rcode = 3)

    /**
     * 0.4.53: builds a SERVFAIL response for [query] — same shape as
     * the NXDOMAIN builder, RCODE 2. Answered when every upstream
     * resolver failed, instead of dropping the query: a drop makes
     * the app wait out its own resolver timeout (~5s of frozen app)
     * before retrying, while SERVFAIL fails fast and the app
     * retries cleanly at once. This is not a fake answer — it says
     * plainly that the lookup failed, which is the truth.
     */
    fun buildServfailResponse(query: DnsQuery, packet: ByteArray): ByteArray =
        buildErrorResponse(query, packet, rcode = 2)

    private fun buildErrorResponse(query: DnsQuery, packet: ByteArray, rcode: Int): ByteArray {
        val questionLen = query.questionEnd - 12
        val out = ByteArray(12 + questionLen)
        setU16(out, 0, query.id)
        val flags = 0x8000 or // QR: this is a response
            (query.flags and 0x7800) or // OPCODE, as asked
            (query.flags and 0x0100) or // RD, as asked
            0x0080 or // RA: recursion available
            rcode // RCODE: 3 NXDOMAIN, 2 SERVFAIL
        setU16(out, 2, flags)
        setU16(out, 4, 1) // QDCOUNT
        setU16(out, 6, 0) // ANCOUNT
        setU16(out, 8, 0) // NSCOUNT
        setU16(out, 10, 0) // ARCOUNT
        packet.copyInto(out, 12, 12, query.questionEnd)
        return out
    }

    /**
     * G3.16: checks an upstream reply against the query it should
     * answer: QR set, same transaction ID, same question name. A
     * reply failing any of these is not trusted — it is dropped,
     * never forwarded to the app. (A forged reply with a guessed
     * TXID still has to match the question name.)
     */
    fun replyMatchesQuery(query: DnsQuery, reply: ByteArray): Boolean {
        if (reply.size < 12) return false
        if (u16(reply, 2) and 0x8000 == 0) return false // not a response
        if (u16(reply, 0) != query.id) return false
        val replyQuery = parseQuery(reply) ?: return false
        return replyQuery.name.equals(query.name, ignoreCase = true)
    }

    /**
     * 0.4.51 (Leaks M1): the nullable CNAME walk. Returns null
     * when the reply's answer section cannot be parsed — the
     * caller then DROPS the reply instead of forwarding it
     * unchanged, because an unparseable answer section is exactly
     * where a cloaked CNAME could hide. Returns an empty list
     * only when the reply genuinely has no answers (ANCOUNT == 0);
     * a reply too short to hold a header is unparseable (null).
     * The question section is walked first, so a malformed
     * question also yields null — but the callers in
     * DnsMoatService only call this after replyMatchesQuery
     * already parsed the question successfully, so in practice
     * only the answer-section walk can fail there.
     */
    fun findCnameTargetsOrNull(reply: ByteArray): List<String>? {
        if (reply.size < 12) return null
        val qdCount = u16(reply, 4)
        val anCount = u16(reply, 6)
        if (anCount == 0) return emptyList()
        var pos = 12
        repeat(qdCount) {
            val (_, afterName) = parseName(reply, pos) ?: return null
            if (afterName + 4 > reply.size) return null
            pos = afterName + 4
        }
        val targets = ArrayList<String>()
        repeat(anCount) {
            val (_, afterName) = parseName(reply, pos) ?: return null
            if (afterName + 10 > reply.size) return null
            val type = u16(reply, afterName)
            val rdLen = u16(reply, afterName + 8)
            val rdataStart = afterName + 10
            if (rdataStart + rdLen > reply.size) return null
            if (type == 5) { // CNAME
                val (target, _) = parseName(reply, rdataStart) ?: return null
                targets.add(target)
            }
            pos = rdataStart + rdLen
        }
        return targets
    }

    /**
     * G3.16: walks a reply's answer section and returns every CNAME
     * target, in order. Delegates to [findCnameTargetsOrNull]; an
     * unparseable reply yields an empty list (fail open — a parse
     * failure is not evidence of cloaking). Kept for
     * findBlockedCnameTarget, whose callers forward unchanged by
     * design. The two DNS forward sites use
     * findCnameTargetsOrNull directly and DROP an unparseable
     * reply instead (0.4.51, Leaks M1). The learning filter uses
     * the full list: blocked targets block, the rest are sighting
     * candidates by the same rule as query names.
     */
    fun findCnameTargets(reply: ByteArray): List<String> =
        findCnameTargetsOrNull(reply) ?: emptyList()

    /**
     * G3.16: walks a reply's answer section looking for a CNAME
     * whose target is blocklisted (CNAME cloaking: a harmless-
     * looking name aliasing to a tracker). Returns the blocked
     * target, or null when there is none — including when the
     * reply cannot be parsed, in which case the caller forwards
     * it unchanged (availability over inspection for malformed
     * replies; a parse failure is not evidence of cloaking).
     */
    fun findBlockedCnameTarget(reply: ByteArray): String? =
        findCnameTargets(reply).firstOrNull { isBlocked(it) }

    /**
     * 0.4.51 (Leaks H5): builds a minimal DNS query for the
     * canary probe — one question, RD set, QTYPE A, QCLASS IN.
     * Pure, so the unit tests drive it directly (round-trips
     * through [parseQuery]).
     */
    fun buildQuery(id: Int, name: String): ByteArray? {
        return try {
            val labels = name.trim().trimEnd('.').lowercase().split(".")
            if (labels.isEmpty() || labels.any { it.isEmpty() || it.length > 63 }) return null
            var size = 12
            for (label in labels) size += 1 + label.length
            size += 1 + 4
            if (size > 512) return null
            val out = ByteArray(size)
            setU16(out, 0, id and 0xFFFF)
            setU16(out, 2, 0x0100) // RD set
            setU16(out, 4, 1) // QDCOUNT
            var pos = 12
            for (label in labels) {
                out[pos++] = label.length.toByte()
                label.toByteArray(Charsets.US_ASCII).copyInto(out, pos)
                pos += label.length
            }
            out[pos++] = 0
            setU16(out, pos, 1) // QTYPE A
            setU16(out, pos + 2, 1) // QCLASS IN
            out
        } catch (t: Throwable) {
            null
        }
    }

    /** What the canary probe proved about the filter. */
    enum class CanaryOutcome {
        /** The reply was NXDOMAIN for a name the moat must block — the filter is live. */
        FILTERED,
        /** The reply carried a real answer for a name the moat must block — the filter is not filtering. */
        BYPASSED,
        /** No reply, a reply that does not match the query, or any other inconclusive shape — not evidence either way. */
        INCONCLUSIVE
    }

    /**
     * 0.4.51 (Leaks H5): evaluates one canary reply. [query]
     * is the query the probe sent; [reply] is the bytes that
     * came back, or null on timeout / socket failure. Only a
     * reply that matches the query (TXID + question name, via
     * [replyMatchesQuery]) counts: a mismatched reply is
     * INCONCLUSIVE, never a bypass — a wrong answer could be
     * a spoof, and the probe must not cry leak on one. RCODE 3
     * (NXDOMAIN) is FILTERED; any answer record is BYPASSED;
     * anything else (NODATA, SERVFAIL, unparseable) is
     * INCONCLUSIVE. Pure. Never throws.
     */
    fun evaluateCanary(query: DnsQuery, reply: ByteArray?): CanaryOutcome {
        return try {
            if (reply == null) return CanaryOutcome.INCONCLUSIVE
            if (!replyMatchesQuery(query, reply)) return CanaryOutcome.INCONCLUSIVE
            val rcode = u16(reply, 2) and 0x000F
            if (rcode == 3) return CanaryOutcome.FILTERED
            if (rcode != 0) return CanaryOutcome.INCONCLUSIVE
            val anCount = u16(reply, 6)
            if (anCount > 0) CanaryOutcome.BYPASSED else CanaryOutcome.INCONCLUSIVE
        } catch (t: Throwable) {
            CanaryOutcome.INCONCLUSIVE
        }
    }

    fun u16(packet: ByteArray, offset: Int): Int =
        ((packet[offset].toInt() and 0xFF) shl 8) or (packet[offset + 1].toInt() and 0xFF)

    fun setU16(packet: ByteArray, offset: Int, value: Int) {
        packet[offset] = (value ushr 8).toByte()
        packet[offset + 1] = value.toByte()
    }

    private const val MAX_NAME_STEPS = 128
}

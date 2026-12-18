package com.voidscry.app.guardian

import java.util.concurrent.Executors
import org.junit.Assert.assertEquals
import org.junit.Assert.assertFalse
import org.junit.Assert.assertNotNull
import org.junit.Assert.assertNull
import org.junit.Assert.assertTrue
import org.junit.Test

/**
 * 0.4.53 freeze-fix batch: the pure flow-control logic behind the
 * moat caps — SYN token bucket, UDP oldest-idle eviction, DNS
 * positive-answer cache, upstream race, hash-matcher equivalence,
 * and the SERVFAIL builder. These prove the arithmetic; felt
 * smoothness is decided on Cheri's phone, not here.
 */
class MoatFlowControlTest {

    // ---- SynTokenBucket ----

    @Test
    fun bucketAdmitsAppBurstWhole() {
        val bucket = SynTokenBucket(capacity = 200, refillPerSec = 100)
        var admitted = 0
        repeat(60) { if (bucket.tryAcquire(1_000L)) admitted++ }
        assertEquals(60, admitted)
    }

    @Test
    fun bucketCapsAtCapacityThenRefills() {
        val bucket = SynTokenBucket(capacity = 200, refillPerSec = 100)
        repeat(200) { assertTrue(bucket.tryAcquire(0L)) }
        assertFalse(bucket.tryAcquire(0L))
        // Half a second later: 50 tokens back.
        repeat(50) { assertTrue(bucket.tryAcquire(500L)) }
        assertFalse(bucket.tryAcquire(500L))
        // A stuck app is capped at the refill rate, forever.
        var admitted = 0
        for (t in 600L..10_600L step 100L) {
            repeat(50) { if (bucket.tryAcquire(t)) admitted++ }
        }
        // 10 seconds at 100/s, minus the boundary token rounding.
        assertTrue("admitted=$admitted", admitted in 990..1010)
    }

    @Test
    fun bucketNeverExceedsCapacityAfterLongIdle() {
        val bucket = SynTokenBucket(capacity = 200, refillPerSec = 100)
        repeat(200) { assertTrue(bucket.tryAcquire(0L)) }
        var admitted = 0
        repeat(300) { if (bucket.tryAcquire(3_600_000L)) admitted++ }
        assertEquals(200, admitted)
    }

    @Test
    fun bucketBackwardsClockMintsNothing() {
        val bucket = SynTokenBucket(capacity = 2, refillPerSec = 100)
        assertTrue(bucket.tryAcquire(5_000L))
        assertTrue(bucket.tryAcquire(5_000L))
        assertFalse(bucket.tryAcquire(4_000L))
        assertFalse(bucket.tryAcquire(5_000L))
    }

    @Test
    fun bucketResetRefillsForReconnectStorm() {
        val bucket = SynTokenBucket(capacity = 200, refillPerSec = 100)
        repeat(200) { assertTrue(bucket.tryAcquire(0L)) }
        assertFalse(bucket.tryAcquire(0L))
        bucket.reset(1_000L)
        repeat(200) { assertTrue(bucket.tryAcquire(1_000L)) }
        assertFalse(bucket.tryAcquire(1_000L))
    }

    // ---- UdpEvictionPolicy ----

    @Test
    fun evictionPicksOldestIdle() {
        val flows = mapOf("a" to 90_000L, "b" to 10_000L, "c" to 50_000L)
        assertEquals("b", UdpEvictionPolicy.pickVictim(flows, 100_000L, 10_000L))
    }

    @Test
    fun evictionRefusesWhenAllRecentlyActive() {
        val flows = mapOf("a" to 99_000L, "b" to 95_000L)
        assertNull(UdpEvictionPolicy.pickVictim(flows, 100_000L, 10_000L))
    }

    @Test
    fun evictionBoundaryIdleExactlyEnough() {
        val flows = mapOf("a" to 90_000L)
        assertEquals("a", UdpEvictionPolicy.pickVictim(flows, 100_000L, 10_000L))
        assertNull(UdpEvictionPolicy.pickVictim(flows, 99_999L, 10_000L))
    }

    @Test
    fun evictionEmptyFlowsNoVictim() {
        assertNull(UdpEvictionPolicy.pickVictim(emptyMap(), 100_000L, 10_000L))
    }

    // ---- DnsResponseCache ----

    /** Builds a minimal A-record answer for [name] with [ttlSec]. */
    private fun dnsAnswer(name: String, id: Int, ttlSec: Long, rcode: Int = 0): ByteArray {
        val query = DnsMoat.buildQuery(id, name)!!
        // Header: QR + RD + RA + rcode, QD=1, AN=1.
        val out = ByteArray(query.size + 16)
        query.copyInto(out)
        DnsMoat.setU16(out, 2, 0x8180 or rcode)
        DnsMoat.setU16(out, 6, 1)
        var pos = query.size
        out[pos++] = 0xC0.toByte(); out[pos++] = 0x0C // name pointer
        DnsMoat.setU16(out, pos, 1); pos += 2 // TYPE A
        DnsMoat.setU16(out, pos, 1); pos += 2 // CLASS IN
        out[pos++] = (ttlSec ushr 24).toByte()
        out[pos++] = (ttlSec ushr 16).toByte()
        out[pos++] = (ttlSec ushr 8).toByte()
        out[pos++] = ttlSec.toByte()
        DnsMoat.setU16(out, pos, 4); pos += 2 // RDLEN
        out[pos++] = 93; out[pos++] = 184.toByte(); out[pos++] = 216.toByte(); out[pos++] = 34
        return out
    }

    @Test
    fun cacheServesHitWithNewIdAndAgedTtl() {
        val cache = DnsResponseCache(maxEntries = 1000)
        assertTrue(cache.put("example.com", 1, dnsAnswer("example.com", 0x1111, 300), 0L))
        val hit = cache.get("example.com", 1, 0x2222, 60_000L)
        assertNotNull(hit)
        assertEquals(0x2222, DnsMoat.u16(hit!!, 0))
        // TTL aged 300 -> 240 (answer TTL field sits 12 bytes before end... last 16-byte RR: TTL at size-10).
        val ttlOffset = hit.size - 10
        val ttl = ((hit[ttlOffset].toLong() and 0xFF) shl 24) or
            ((hit[ttlOffset + 1].toLong() and 0xFF) shl 16) or
            ((hit[ttlOffset + 2].toLong() and 0xFF) shl 8) or
            (hit[ttlOffset + 3].toLong() and 0xFF)
        assertEquals(240L, ttl)
    }

    @Test
    fun cacheExpiresAtMinTtl() {
        val cache = DnsResponseCache(maxEntries = 1000)
        assertTrue(cache.put("example.com", 1, dnsAnswer("example.com", 1, 30), 0L))
        assertNotNull(cache.get("example.com", 1, 2, 29_999L))
        assertNull(cache.get("example.com", 1, 2, 30_000L))
        assertEquals(0, cache.size())
    }

    @Test
    fun cacheMissesOnQtypeAndName() {
        val cache = DnsResponseCache(maxEntries = 1000)
        assertTrue(cache.put("example.com", 1, dnsAnswer("example.com", 1, 300), 0L))
        assertNull(cache.get("example.com", 28, 2, 0L))
        assertNull(cache.get("other.com", 1, 2, 0L))
    }

    @Test
    fun cacheRefusesErrorsAndEmptyAnswers() {
        val cache = DnsResponseCache(maxEntries = 1000)
        // NXDOMAIN (rcode 3) never caches.
        assertFalse(cache.put("gone.com", 1, dnsAnswer("gone.com", 1, 300, rcode = 3), 0L))
        // SERVFAIL never caches.
        assertFalse(cache.put("bad.com", 1, dnsAnswer("bad.com", 1, 300, rcode = 2), 0L))
        // Zero TTL never caches.
        assertFalse(cache.put("zero.com", 1, dnsAnswer("zero.com", 1, 0), 0L))
        // Truncated flag never caches.
        val truncated = dnsAnswer("cut.com", 1, 300)
        DnsMoat.setU16(truncated, 2, DnsMoat.u16(truncated, 2) or 0x0200)
        assertFalse(cache.put("cut.com", 1, truncated, 0L))
        // Garbage never caches.
        assertFalse(cache.put("junk.com", 1, byteArrayOf(1, 2, 3), 0L))
        assertEquals(0, cache.size())
    }

    @Test
    fun cacheEvictsEldestPastBound() {
        val cache = DnsResponseCache(maxEntries = 3)
        for (i in 0 until 4) {
            assertTrue(cache.put("host$i.com", 1, dnsAnswer("host$i.com", i, 300), 0L))
        }
        assertEquals(3, cache.size())
        assertNull(cache.get("host0.com", 1, 9, 0L))
        assertNotNull(cache.get("host3.com", 1, 9, 0L))
    }

    // ---- raceFirstAnswer ----

    @Test
    fun raceTakesFastAnswerOverSlow() {
        val pool = Executors.newFixedThreadPool(2)
        try {
            val answer = raceFirstAnswer(
                listOf(
                    { Thread.sleep(2_000L); byteArrayOf(1) },
                    { byteArrayOf(2) }
                ),
                pool,
                timeoutMs = 5_000L
            )
            assertNotNull(answer)
            assertEquals(2, answer!![0].toInt())
        } finally {
            pool.shutdownNow()
        }
    }

    @Test
    fun raceSurvivesLoserFailureAndThrow() {
        val pool = Executors.newFixedThreadPool(3)
        try {
            val answer = raceFirstAnswer(
                listOf(
                    { null },
                    { throw RuntimeException("resolver down") },
                    { byteArrayOf(7) }
                ),
                pool,
                timeoutMs = 5_000L
            )
            assertNotNull(answer)
            assertEquals(7, answer!![0].toInt())
        } finally {
            pool.shutdownNow()
        }
    }

    @Test
    fun raceAllFailReturnsNull() {
        val pool = Executors.newFixedThreadPool(2)
        try {
            assertNull(
                raceFirstAnswer(listOf({ null }, { null }), pool, timeoutMs = 5_000L)
            )
        } finally {
            pool.shutdownNow()
        }
    }

    @Test
    fun raceTimeoutReturnsNull() {
        val pool = Executors.newFixedThreadPool(1)
        try {
            val started = System.nanoTime()
            val answer = raceFirstAnswer(
                listOf({ Thread.sleep(10_000L); byteArrayOf(1) }),
                pool,
                timeoutMs = 200L
            )
            assertNull(answer)
            assertTrue(System.nanoTime() - started < 5_000_000_000L)
        } finally {
            pool.shutdownNow()
        }
    }

    // ---- Hash matcher equivalence (old linear scan vs new) ----

    private fun oldScan(domain: String, set: Set<String>): Boolean {
        val name = domain.trim().trimEnd('.').lowercase()
        if (name.isEmpty()) return false
        return set.any { entry -> name == entry || name.endsWith(".$entry") }
    }

    @Test
    fun hashMatcherMatchesOldScan() {
        val set = setOf(
            "doubleclick.net", "ads.example.com", "tracker.io",
            "com", "a.b.c.d.example.org"
        )
        val names = listOf(
            "doubleclick.net", "x.doubleclick.net", "deep.x.doubleclick.net",
            "notdoubleclick.net", "doubleclick.net.evil.com", "ads.example.com",
            "www.ads.example.com", "example.com", "anything.com", "com",
            "tracker.io", "xtracker.io", "a.b.c.d.example.org",
            "z.a.b.c.d.example.org", "b.c.d.example.org", "org", "",
            "DOUBLECLICK.NET", "x.DoubleClick.Net.", "  tracker.io  "
        )
        for (name in names) {
            assertEquals(
                "name=$name",
                oldScan(name, set),
                DnsMoat.isInSet(name, set)
            )
        }
        assertFalse(DnsMoat.isInSet("doubleclick.net", emptySet()))
    }

    // ---- SERVFAIL builder ----

    @Test
    fun servfailShapeMatchesQuery() {
        val queryBytes = DnsMoat.buildQuery(0x4242, "example.com")!!
        val query = DnsMoat.parseQuery(queryBytes)!!
        val servfail = DnsMoat.buildServfailResponse(query, queryBytes)
        assertEquals(0x4242, DnsMoat.u16(servfail, 0))
        val flags = DnsMoat.u16(servfail, 2)
        assertTrue(flags and 0x8000 != 0) // QR
        assertEquals(2, flags and 0x000F) // SERVFAIL
        assertEquals(1, DnsMoat.u16(servfail, 4)) // QDCOUNT
        assertEquals(0, DnsMoat.u16(servfail, 6)) // ANCOUNT
        assertTrue(DnsMoat.replyMatchesQuery(query, servfail))
        // NXDOMAIN builder unchanged: RCODE 3.
        val nx = DnsMoat.buildNxdomainResponse(query, queryBytes)
        assertEquals(3, DnsMoat.u16(nx, 2) and 0x000F)
    }

    // ---- WriteBudget + FlowWriteQueue (0.4.54 pump-write fix) ----

    @Test
    fun budgetAdmitsUpToCapAndReleases() {
        val budget = WriteBudget(100)
        assertTrue(budget.tryReserve(60))
        assertTrue(budget.tryReserve(40))
        assertFalse(budget.tryReserve(1))
        assertEquals(100L, budget.usedBytes())
        budget.release(40)
        assertTrue(budget.tryReserve(40))
        budget.release(1_000) // over-release never goes negative
        assertEquals(0L, budget.usedBytes())
    }

    @Test
    fun queuePreservesOrderAndFinMarker() {
        val q = FlowWriteQueue(1024, 16, WriteBudget(4096))
        assertTrue(q.offer(byteArrayOf(1, 2)))
        assertTrue(q.offer(byteArrayOf(3)))
        assertTrue(q.offerFin())
        assertEquals(2, q.poll()!!.bytes!!.size)
        assertEquals(1, q.poll()!!.bytes!!.size)
        assertNull(q.poll()!!.bytes) // FIN marker, in order
        assertNull(q.poll())
    }

    @Test
    fun queueByteCapDropsOnlyThatFlow() {
        val budget = WriteBudget(1_000_000)
        val full = FlowWriteQueue(100, 16, budget)
        val other = FlowWriteQueue(100, 16, budget)
        assertTrue(full.offer(ByteArray(60)))
        assertFalse(full.offer(ByteArray(60))) // 120 > 100 cap
        assertTrue(full.offer(ByteArray(40))) // exactly at cap
        assertFalse(full.offer(ByteArray(1)))
        // The other flow is untouched by this flow's full queue.
        assertTrue(other.offer(ByteArray(100)))
    }

    @Test
    fun queueItemCapBoundsTinySegments() {
        val q = FlowWriteQueue(1_000_000, 3, WriteBudget(1_000_000))
        repeat(3) { assertTrue(q.offer(ByteArray(1))) }
        assertFalse(q.offer(ByteArray(1)))
    }

    @Test
    fun globalBudgetBoundsAllQueuesTogether() {
        val budget = WriteBudget(150)
        val a = FlowWriteQueue(1000, 16, budget)
        val b = FlowWriteQueue(1000, 16, budget)
        assertTrue(a.offer(ByteArray(100)))
        assertFalse(b.offer(ByteArray(100))) // 200 > 150 global
        assertTrue(b.offer(ByteArray(50)))
        // Writer completes a's chunk: budget frees for b.
        val chunk = a.poll()!!
        a.releaseChunk(chunk)
        assertTrue(b.offer(ByteArray(100)))
    }

    @Test
    fun budgetHeldUntilWriteCompletesNotPoll() {
        val budget = WriteBudget(100)
        val q = FlowWriteQueue(1000, 16, budget)
        assertTrue(q.offer(ByteArray(100)))
        val chunk = q.poll()!!
        // Polled but not yet written: memory still held, budget full.
        assertFalse(q.offer(ByteArray(1)))
        q.releaseChunk(chunk)
        assertTrue(q.offer(ByteArray(100)))
    }

    @Test
    fun finExemptFromCapsAndNeverDuplicated() {
        val q = FlowWriteQueue(10, 1, WriteBudget(10))
        assertTrue(q.offer(ByteArray(10))) // byte + item caps full
        assertTrue(q.offerFin()) // FIN still queues, in order
        assertFalse(q.offerFin()) // no second marker
        assertFalse(q.offer(ByteArray(1))) // no data after FIN
        assertNotNull(q.poll()!!.bytes)
        assertNull(q.poll()!!.bytes)
    }

    @Test
    fun clearReleasesQueuedBudgetAndRefusesOffers() {
        val budget = WriteBudget(1000)
        val q = FlowWriteQueue(1000, 16, budget)
        assertTrue(q.offer(ByteArray(300)))
        assertTrue(q.offer(ByteArray(200)))
        assertTrue(q.offerFin())
        q.clear()
        assertEquals(0L, budget.usedBytes())
        assertEquals(0, q.size())
        assertEquals(0, q.queuedBytes())
        assertFalse(q.offer(ByteArray(1)))
        assertFalse(q.offerFin())
        q.clear() // idempotent
        assertEquals(0L, budget.usedBytes())
    }

    @Test
    fun clearLeavesPolledChunkForWriterToRelease() {
        val budget = WriteBudget(1000)
        val q = FlowWriteQueue(1000, 16, budget)
        assertTrue(q.offer(ByteArray(100)))
        assertTrue(q.offer(ByteArray(100)))
        val inFlight = q.poll()!!
        q.clear() // releases the still-queued 100 only
        assertEquals(100L, budget.usedBytes())
        q.releaseChunk(inFlight) // writer's failed write releases its 100
        assertEquals(0L, budget.usedBytes())
    }

    @Test
    fun drainRoleSingleOwnerNoLostWakeup() {
        val q = FlowWriteQueue(1000, 16, WriteBudget(1000))
        assertTrue(q.tryStartDraining())
        assertFalse(q.tryStartDraining()) // one drainer only
        // Offer lands while draining: endDrain keeps the role.
        assertTrue(q.offer(ByteArray(10)))
        assertTrue(q.endDrainOrContinue())
        q.poll()?.let { q.releaseChunk(it) }
        // Empty now: role released, next offer re-claims.
        assertFalse(q.endDrainOrContinue())
        assertTrue(q.offer(ByteArray(10)))
        assertTrue(q.tryStartDraining())
    }

    // ---- 0.4.59 hedged race + window-scale parse ----

    @Test
    fun hedgedRaceFastFirstNeverStartsSecond() {
        val pool = Executors.newFixedThreadPool(2)
        try {
            var secondRan = false
            val answer = raceFirstAnswer(
                listOf(
                    { byteArrayOf(1) },
                    { secondRan = true; byteArrayOf(2) }
                ),
                pool,
                timeoutMs = 5_000L,
                hedgeMs = 300L
            )
            assertNotNull(answer)
            assertEquals(1, answer!![0].toInt())
            assertFalse(secondRan)
        } finally {
            pool.shutdownNow()
        }
    }

    @Test
    fun hedgedRaceSlowFirstStartsSecondAfterHedge() {
        val pool = Executors.newFixedThreadPool(2)
        try {
            val answer = raceFirstAnswer(
                listOf(
                    { Thread.sleep(2_000L); byteArrayOf(1) },
                    { byteArrayOf(2) }
                ),
                pool,
                timeoutMs = 5_000L,
                hedgeMs = 100L
            )
            assertNotNull(answer)
            assertEquals(2, answer!![0].toInt())
        } finally {
            pool.shutdownNow()
        }
    }

    @Test
    fun hedgedRaceFirstFailsSecondAnswers() {
        val pool = Executors.newFixedThreadPool(2)
        try {
            val answer = raceFirstAnswer(
                listOf({ null }, { byteArrayOf(7) }),
                pool,
                timeoutMs = 5_000L,
                hedgeMs = 300L
            )
            assertNotNull(answer)
            assertEquals(7, answer!![0].toInt())
        } finally {
            pool.shutdownNow()
        }
    }

    @Test
    fun windowScaleParseFindsOption() {
        // MSS(4) + NOP + wscale(3, shift 7) + EOL
        val opts = byteArrayOf(2, 4, 0x05, 0xB4.toByte(), 1, 3, 3, 7, 0)
        assertEquals(7, parseWindowScaleOption(opts, 0, opts.size))
    }

    @Test
    fun windowScaleParseAbsentAndMalformed() {
        val mssOnly = byteArrayOf(2, 4, 0x05, 0xB4.toByte())
        assertEquals(-1, parseWindowScaleOption(mssOnly, 0, mssOnly.size))
        assertEquals(-1, parseWindowScaleOption(ByteArray(0), 0, 0))
        val truncated = byteArrayOf(3, 3)
        assertEquals(-1, parseWindowScaleOption(truncated, 0, truncated.size))
        val badLen = byteArrayOf(3, 4, 7, 0)
        assertEquals(-1, parseWindowScaleOption(badLen, 0, badLen.size))
        // Shift caps at 14 (RFC 7323).
        val big = byteArrayOf(3, 3, 20)
        assertEquals(14, parseWindowScaleOption(big, 0, big.size))
    }

    @Test
    fun abandonDrainKeepsChunksForRetry() {
        val q = FlowWriteQueue(1000, 16, WriteBudget(1000))
        assertTrue(q.offer(ByteArray(10)))
        assertTrue(q.tryStartDraining())
        q.abandonDrain() // pool rejected the submit
        assertEquals(1, q.size()) // delayed, not dropped
        assertTrue(q.tryStartDraining()) // next offer retries
    }
}

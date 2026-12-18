package com.voidscry.app.guardian

/**
 * Allocation-free TCP checksum (pseudo-header + segment).
 *
 * 0.4.39: extracted from DnsMoatService as pure functions so the
 * packet path can be unit-tested. The checksum is computed
 * incrementally instead of building a combined
 * pseudo-header+segment buffer (a full extra copy and allocation
 * per packet). One's-complement addition is associative, and both
 * pseudo-headers are even-length, so summing the regions
 * separately is bit-identical to the concatenated form.
 */
internal object TcpChecksum {

    fun tcpChecksum(
        dstAddr: ByteArray,
        srcAddr: ByteArray,
        isV6: Boolean,
        buf: ByteArray,
        off: Int,
        len: Int
    ): Int {
        var sum = 0L
        if (isV6) {
            sum = addChecksumWords(sum, dstAddr, 0, 16)
            sum = addChecksumWords(sum, srcAddr, 0, 16)
            sum += len // 32-bit length: high word 0, low word len
            sum += 6 // 3 zero bytes + protocol byte
        } else {
            sum = addChecksumWords(sum, dstAddr, 0, 4)
            sum = addChecksumWords(sum, srcAddr, 0, 4)
            sum += 6 // 0x00, protocol as one 16-bit word
            sum += len
        }
        sum = addChecksumWords(sum, buf, off, len)
        while (sum ushr 16 != 0L) sum = (sum and 0xFFFF) + (sum ushr 16)
        return sum.toInt().inv() and 0xFFFF
    }

    /** One's-complement word sum over [offset, offset+length); odd tail byte pads as the high byte. */
    fun addChecksumWords(sum: Long, data: ByteArray, offset: Int, length: Int): Long {
        var s = sum
        var i = offset
        val end = offset + length
        // 0.4.59: 8 bytes per step. Summing big-endian 32-bit
        // words and folding the carries at the end is the same
        // one's-complement sum (addition is associative; the
        // caller folds to 16 bits). Downstream video checksums
        // every segment on the reader thread — this loop is the
        // hottest arithmetic in the moat.
        while (i + 8 <= end) {
            s += ((data[i].toLong() and 0xFF) shl 24) or
                ((data[i + 1].toLong() and 0xFF) shl 16) or
                ((data[i + 2].toLong() and 0xFF) shl 8) or
                (data[i + 3].toLong() and 0xFF)
            s += ((data[i + 4].toLong() and 0xFF) shl 24) or
                ((data[i + 5].toLong() and 0xFF) shl 16) or
                ((data[i + 6].toLong() and 0xFF) shl 8) or
                (data[i + 7].toLong() and 0xFF)
            i += 8
            // Keep the accumulator bounded on long segments.
            if (s ushr 48 != 0L) s = (s and 0xFFFFFFFFL) + (s ushr 32)
        }
        while (i + 1 < end) {
            s += ((data[i].toInt() and 0xFF) shl 8) or (data[i + 1].toInt() and 0xFF)
            i += 2
        }
        if (i < end) s += (data[i].toInt() and 0xFF) shl 8
        // Fold 32-bit carries down before returning so callers
        // summing several regions stay in the same range.
        while (s ushr 32 != 0L) s = (s and 0xFFFFFFFFL) + (s ushr 32)
        return s
    }
}

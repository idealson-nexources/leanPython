"""Compression (zlib, gzip and raw deflate formats) and checksums."""
from binascii import crc32

import _tools

DEFLATED, MAX_WBITS, DEF_MEM_LEVEL, DEF_BUF_SIZE = 8, 15, 8, 16384
Z_NO_COMPRESSION, Z_BEST_SPEED, Z_BEST_COMPRESSION, Z_DEFAULT_COMPRESSION = 0, 1, 9, -1
Z_DEFAULT_STRATEGY, Z_FILTERED, Z_HUFFMAN_ONLY = 0, 1, 2
Z_NO_FLUSH, Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH, Z_FINISH = range(5)
ZLIB_VERSION = ZLIB_RUNTIME_VERSION = "1.3.1"


class error(Exception):
    pass


def adler32(data, value=1):
    return _tools.adler32(data, value & 0xFFFFFFFF)


def _wrap(data, level, wbits):
    if not -1 <= level <= 9:
        raise error("Bad compression level")
    body = _tools.deflate(data, 6 if level < 0 else level)
    if wbits < 0:
        return body
    if wbits > 15:
        return (b"\x1f\x8b\x08\0\0\0\0\0" + (b"\2" if level == 9 else b"\4" if level == 1 else b"\0") + b"\x03" + body
                + crc32(data).to_bytes(4, "little") + (len(data) & 0xFFFFFFFF).to_bytes(4, "little"))
    h = 0x7800 | (0 if level in (0, 1) else 1 if 2 <= level < 6 else 2 if level in (-1, 6) else 3) << 6
    return (h + 31 - h % 31).to_bytes(2, "big") + body + adler32(data).to_bytes(4, "big")


def compress(data, /, level=-1, wbits=MAX_WBITS):
    if isinstance(data, str):
        raise TypeError("a bytes-like object is required, not 'str'")
    return _wrap(bytes(data), level, wbits)


def _unwrap(b, wbits):
    """Decoded data and position after the stream, or None when `b` ends too early."""
    fmt = "raw" if wbits < 0 else "gzip" if 24 <= wbits <= 31 or wbits >= 40 and b[:1] == b"\x1f" else "zlib"
    i = 0
    if fmt == "zlib":
        if len(b) < 2:
            return None
        if b[0] & 15 != 8 and (b[0] * 256 + b[1]) % 31 == 0:
            raise error("Error -3 while decompressing data: unknown compression method")
        if (b[0] * 256 + b[1]) % 31 or b[0] >> 4 > 7:
            raise error("Error -3 while decompressing data: incorrect header check")
        if b[1] & 32:
            raise error("Error 2 while decompressing data")
        i = 2
    elif fmt == "gzip":
        if len(b) < 10:
            return None
        if b[:2] != b"\x1f\x8b":
            raise error("Error -3 while decompressing data: incorrect header check")
        f, i = b[3], 10
        if f & 4:
            i += 2 + int.from_bytes(b[i:i + 2], "little")
        for k in 8, 16:
            if f & k:
                i = b.find(b"\0", i) + 1
                if i == 0:
                    return None
        if f & 2:
            i += 2
    r = _tools.inflate(b, i)
    if r is None:
        return None
    if isinstance(r, str):
        raise error("Error -3 while decompressing data: " + r)
    out, i = r
    if fmt == "zlib":
        if len(b) < i + 4:
            return None
        if adler32(out) != int.from_bytes(b[i:i + 4], "big"):
            raise error("Error -3 while decompressing data: incorrect data check")
        i += 4
    elif fmt == "gzip":
        if len(b) < i + 8:
            return None
        if crc32(out) != int.from_bytes(b[i:i + 4], "little"):
            raise error("Error -3 while decompressing data: incorrect data check")
        if len(out) & 0xFFFFFFFF != int.from_bytes(b[i + 4:i + 8], "little"):
            raise error("Error -3 while decompressing data: incorrect length check")
        i += 8
    return out, i


def decompress(data, /, wbits=MAX_WBITS, bufsize=DEF_BUF_SIZE):
    r = _unwrap(bytes(data), wbits)
    if r is None:
        raise error("Error -5 while decompressing data: incomplete or truncated stream")
    return r[0]


class _Compress:
    """Collects its input and emits the whole stream when finished."""

    def __init__(self, level, wbits, zdict):
        if zdict:
            raise NotImplementedError("compression dictionaries are not supported")
        self._a, self._b, self._done = (level, wbits), bytearray(), False

    def compress(self, data):
        self._b += data
        return b""

    def flush(self, mode=Z_FINISH):
        if mode == Z_NO_FLUSH:
            return b""
        if mode != Z_FINISH:
            raise NotImplementedError("only Z_FINISH is supported: partial flushes need a streaming encoder")
        if self._done:
            raise error("Error -2 while finishing compression: inconsistent stream state")
        self._done = True
        return _wrap(bytes(self._b), *self._a)


class _Decompress:
    """Collects its input and decodes once the stream is complete."""

    def __init__(self, wbits, zdict):
        if zdict:
            raise NotImplementedError("compression dictionaries are not supported")
        self._w, self._b, self._out = wbits, b"", b""
        self.eof, self.unused_data, self.unconsumed_tail = False, b"", b""

    def decompress(self, data, max_length=0):
        if self.eof and not self._out:
            self.unused_data += data
            return b""
        if not self.eof:
            self._b += data
            r = _unwrap(self._b, self._w)
            if r is None:
                return b""
            self.eof, self._out, self.unused_data = True, r[0], self._b[r[1]:]
        n = max_length or len(self._out)
        out, self._out = self._out[:n], self._out[n:]
        return out

    def flush(self, length=DEF_BUF_SIZE):
        out, self._out = self._out, b""
        return out


def compressobj(level=-1, method=DEFLATED, wbits=MAX_WBITS, memLevel=DEF_MEM_LEVEL, strategy=Z_DEFAULT_STRATEGY, zdict=None):
    return _Compress(level, wbits, zdict)


def decompressobj(wbits=MAX_WBITS, zdict=b""):
    return _Decompress(wbits, zdict)

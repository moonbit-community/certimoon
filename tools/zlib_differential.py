"""Compare the compiled zlib_inflate export with Python zlib in Node's Wasm VM."""

import argparse
from base64 import b64encode
from itertools import permutations
import json
from pathlib import Path
import random
import struct
import subprocess
import zlib


def read_u32(data, pos):
    """Read a Wasm varuint32 (including valid non-minimal encodings)."""
    n = 0
    for shift in range(0, 35, 7):
        if pos >= len(data):
            raise ValueError("truncated LEB128")
        b = data[pos]
        pos += 1
        n |= (b & 127) << shift
        if b < 128 and n < 1 << 32:
            return n, pos
    raise ValueError("invalid varuint32")


def u32(n):
    if not 0 <= n < 1 << 32:
        raise ValueError("varuint32 out of range")
    data = bytearray()
    while n >= 128:
        data.append(128 | (n & 127))
        n >>= 7
    data.append(n)
    return bytes(data)


def imports_memory(payload):
    """Walk import descriptors up to the first memory, if any."""
    count, pos = read_u32(payload, 0)

    def byte():
        nonlocal pos
        if pos >= len(payload):
            raise ValueError("truncated import descriptor")
        pos += 1
        return payload[pos - 1]

    def skip_leb():
        # Type references can be signed, and table64 has 64-bit limits.
        while byte() & 128:
            pass

    for _ in range(count):
        for _ in range(2):  # module and field names
            length, pos = read_u32(payload, pos)
            pos += length
        kind = byte()
        if kind == 2:
            return True
        if kind == 0:  # function type
            skip_leb()
        elif kind in (1, 3):  # table or global
            if byte() in (0x63, 0x64):  # (ref null ht) or (ref ht)
                skip_leb()
            flags = byte()
            if kind == 1:
                skip_leb()
                if flags & 1:
                    skip_leb()
        elif kind == 4:  # tag
            byte()
            skip_leb()
        else:
            raise ValueError("unknown import kind")
    return False


def expose_memory(module):
    """Export memory 0 on a test copy of a core module with a linear memory."""
    if module[:8] != b"\0asm\1\0\0\0":
        raise ValueError("expected a core Wasm module")
    insert = len(module)
    pos = 8
    exports = None
    imports = None
    has_memory = False
    while pos < len(module):
        start = pos
        section = module[pos]  # section IDs are single bytes
        size, pos = read_u32(module, pos + 1)
        end = pos + size
        if end > len(module):
            raise ValueError("truncated Wasm section")
        if section == 2:
            imports = module[pos:end]
        if section == 5:
            has_memory = read_u32(module[pos:end], 0)[0] > 0
        if section == 7:
            if exports is not None:
                raise ValueError("duplicate export section")
            exports = start, end, module[pos:end]
        # Start, element, data count, code, data. Tags precede globals.
        if section in (8, 9, 12, 10, 11):
            insert = min(insert, start)
        pos = end
    if exports is None:
        start = end = insert
        payload = b"\0"
    else:
        start, end, payload = exports
    count, first = read_u32(payload, 0)
    pos = first
    present = False
    for _ in range(count):
        length, pos = read_u32(payload, pos)
        if pos + length >= len(payload):
            raise ValueError("truncated export name or kind")
        name = payload[pos:pos + length]
        pos += length
        kind = payload[pos]
        index, pos = read_u32(payload, pos + 1)
        if name == b"memory":
            if (kind, index) != (2, 0):
                raise ValueError("export name 'memory' already in use")
            present = True
    if pos != len(payload):
        raise ValueError("trailing bytes in export section")
    if present:
        return module
    if not has_memory and not (imports and imports_memory(imports)):
        raise ValueError("no linear memory to export")
    payload = u32(count + 1) + payload[first:] + b"\x06memory\x02\x00"
    return module[:start] + b"\x07" + u32(len(payload)) + payload + module[end:]


def fixed_codes():
    # RFC 1951 section 3.2.6. String order here is transmission order.
    for first, last, code, width in ((0, 143, 48, 8), (144, 255, 400, 9),
                                    (256, 279, 0, 7), (280, 287, 192, 8)):
        for symbol in range(first, last + 1):
            yield format(code + symbol - first, f"0{width}b"), symbol


CODES = dict(fixed_codes())
ENCODE = {v: k for k, v in CODES.items()}
LENGTH = (3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35,
          43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258)
EXTRA = (0,) * 8 + (1,) * 4 + (2,) * 4 + (3,) * 4 + (4,) * 4 + (5,) * 4 + (0,)
DIST_EXTRA = (0,) * 4 + tuple(k for k in range(1, 14) for _ in range(2))


ORDER = (16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15)


def canonical(widths):
    code, codes = 0, {}
    for d in range(1, max(widths) + 1):
        code *= 2
        for symbol, width in enumerate(widths):
            if width == d:
                codes[format(code, f"0{d}b")] = symbol
                code += 1
    return codes


def commands(stream, *, raw=False):
    """Yield (required source bytes, output size) per atomic write.

    Python zlib supplies the output. Its API doesn't expose command boundaries,
    which we need to check the exact dirty destination on truncation or overflow.
    """
    bits = "".join(f"{b:08b}"[::-1] for b in stream)
    p, size, last = (0 if raw else 16), 0, False

    def read(width):
        nonlocal p
        p += width
        return int(bits[p-width:p][::-1] or "0", 2)

    def symbol(codes):
        nonlocal p
        for width in range(1, 16):
            key = bits[p:p+width]
            if key in codes:
                p += width
                return codes[key]
        raise ValueError("invalid code")

    while not last:
        last, kind = read(1), read(2)
        if kind == 0:
            p = (p + 7) & ~7
            n = read(16)
            complement = read(16)
            assert complement == n ^ 65535
            p += 8 * n
            size += n
            yield p // 8, size
            continue
        if kind == 1:
            lit, dist = CODES, canonical([5] * 32)
        else:
            assert kind == 2
            nl, nd, nc = read(5) + 257, read(5) + 1, read(4) + 4
            widths = [0] * 19
            for i in ORDER[:nc]:
                widths[i] = read(3)
            lengths, codes = [], canonical(widths)
            while len(lengths) < nl + nd:
                s = symbol(codes)
                if s < 16:
                    lengths.append(s)
                elif s == 16:
                    lengths.extend([lengths[-1]] * (3 + read(2)))
                elif s == 17:
                    lengths.extend([0] * (3 + read(3)))
                else:
                    lengths.extend([0] * (11 + read(7)))
            assert len(lengths) == nl + nd
            lit, dist = canonical(lengths[:nl]), canonical(lengths[nl:])
        while True:
            sym = symbol(lit)
            if sym == 256:
                break
            if sym < 256:
                size += 1
            else:
                j = sym - 257
                size += LENGTH[j] + read(EXTRA[j])
                p_extra = DIST_EXTRA[symbol(dist)]
                p += p_extra
            yield (p + 7) // 8, size
    assert (p + 7) // 8 == len(stream) - (0 if raw else 4)


def packed(bits):
    bits += "0" * (-len(bits) % 8)
    return bytes(int(bits[i:i+8][::-1], 2) for i in range(0, len(bits), 8))


def member(raw, data, cmf=0x78):
    return (bytes([cmf, -(cmf << 8) % 31]) + raw +
            struct.pack(">I", zlib.adler32(data)))


def b64(data):
    return b64encode(data).decode("ascii")


def valid(stream, data, truncate=False):
    decoder = zlib.decompressobj()
    source = stream + b"trailing"
    expected = decoder.decompress(source)
    assert decoder.eof and expected == data
    used = len(source) - len(decoder.unused_data)
    assert used == len(stream)
    checksum = zlib.adler32(data)
    n = len(data)
    writes = list(commands(stream))
    assert (writes[-1][1] if writes else 0) == n
    yield b64(stream), n, n, b64(expected), [used, checksum]
    for cap in (n, n + 17):
        yield b64(source), cap, n, b64(expected), [used, checksum]
    if n:
        cap = n - 1
        committed = max((size for _, size in writes if size <= cap), default=0)
        yield b64(stream), cap, -2, b64(expected[:committed]), None
        # At the exact byte completing the first overflowing command, the
        # result changes from Invalid to OutputFull even without a trailer.
        need = next(end for end, size in writes if size > cap)
        for end, status in ((need - 1, -1), (need, -2)):
            prefix = max((size for pos, size in writes if pos <= end and size <= cap),
                         default=0)
            yield b64(stream[:end]), cap, status, b64(expected[:prefix]), None
    bad = stream[:-1] + bytes([stream[-1] ^ 1])
    try:
        zlib.decompress(bad)
    except zlib.error:
        yield b64(bad), n, -1, b64(expected), [used, checksum ^ 1]
    else:
        raise AssertionError("zlib accepted a corrupted checksum")
    if truncate:
        for end in range(used):
            prefix = max((size for need, size in writes if need <= end), default=0)
            yield b64(stream[:end]), n, -1, b64(expected[:prefix]), None


def le(n, width):
    return format(n, f"0{width}b")[::-1] if width else ""


def stored_block(data, last):
    # Keep 65535 as one LEN even on zlib versions that split large inputs.
    return struct.pack("<BHH", last, len(data), len(data) ^ 65535) + data


def fixed_match(n, d):
    j = max(i for i, base in enumerate(LENGTH) if base <= n)
    length = ENCODE[257 + j] + le(n - LENGTH[j], EXTRA[j])
    base = 1
    for symbol, width in enumerate(DIST_EXTRA):
        if d < base + (1 << width):
            return length + f"{symbol:05b}" + le(d - base, width)
        base += 1 << width
    raise ValueError("distance out of range")


def copy_cases():
    history = bytes(range(256)) * 256
    for n in (0, 1, 2, 3, 4, 5, 7, 8, 9, 65535):
        data = history[:n]
        yield from valid(member(stored_block(data, True), data), data, n < 10)
    for d in (1, 2, 3, 4, 5, 7, 8, 15, 16, 17, 32768):
        # A nonuniform history distinguishes overlapping copies from memcpy.
        prefix = history[:d + 1]
        # Cross the bulk threshold and both sides of a complete doubled period.
        for n in (3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 257, 258):
            raw = stored_block(prefix, False) + packed("110" + fixed_match(n, d) + ENCODE[256])
            data = prefix + (prefix[-d:] * ((n + d - 1) // d))[:n]
            yield from valid(member(raw, data), data, d < 32768)


def dynamic(nl, nd, lengths, tokens="", last=True, widths=None):
    # Explicit run instructions make malformed headers and repeats straddling
    # the two alphabets independent of zlib's choice of compressor strategy.
    if widths is None:
        widths = [3] * 5 + [0] * 11 + [3] * 3
    header = str(int(last)) + "01" + le(nl - 257, 5) + le(nd - 1, 5) + le(15, 4)
    header += "".join(le(widths[i], 3) for i in ORDER)
    encode = {v: k for k, v in canonical(widths).items()}
    for instr in lengths:
        if isinstance(instr, tuple):
            sym, n = instr
            header += encode[sym] + le(n - (11 if sym == 18 else 3), {16: 2, 17: 3, 18: 7}[sym])
        else:
            header += encode[instr]
    return header + tokens


def dynamic_cases(rng):
    payloads = [
        b"The quick brown fox jumps over the lazy dog.\n" * 3600,
        b"".join(json.dumps({"index": k, "code": "let x = value + 7"}).encode()
                 for k in range(3000)),
        b"A" * 70000, rng.randbytes(98304),
        bytes(rng.randrange(9) for _ in range(100000)),
    ]
    for level in range(1, 10):
        dynamic_count = 0
        for data in payloads:
            stream = zlib.compress(data, level)
            dynamic_count += (stream[2] >> 1 & 3) == 2
            yield from valid(stream, data)
        assert dynamic_count >= 3
    short = zlib.compress(b"A" * 3000, 6)
    assert short[2] >> 1 & 3 == 2
    yield from valid(short, b"A" * 3000, True)
    yield b64(short), 3000, -4, "", None, 4095
    yield b64(short), 3000, 3000, b64(b"A" * 3000), [len(short), zlib.adler32(b"A" * 3000)], 8192

    # Preserve history across the byte-aligned stored block emitted by
    # Z_SYNC_FLUSH, including when the same dynamic tables are rebuilt.
    segment = payloads[1][:24576]
    enc = zlib.compressobj(level=6)
    stream = enc.compress(segment) + enc.flush(zlib.Z_SYNC_FLUSH)
    stream += enc.compress(segment) + enc.flush()
    yield from valid(stream, segment * 2)

    for tail in (3, 7, 11):
        raw = bytes.fromhex("05 c0 81 08 00 00 00 00 20 7f eb") + bytes([tail])
        if tail == 11:  # singleton literal tree, unassigned branch
            stream = member(raw, b"")
            try:
                zlib.decompress(stream)
            except zlib.error:
                yield b64(stream), 0, -1, "", None
            else:
                raise AssertionError("Python accepted an unassigned singleton branch")
        else:
            yield from valid(member(raw, b""), b"", True)

    # A, EOB and length 3 have codes 0, 10 and 11. The distance is one.
    alphabet = [(18, 65), 1, (18, 138), (18, 52), 2, 2]
    for rep, n in ((16, 6), (17, 10), (18, 16)):
        widths = alphabet + [0, (rep, n)]
        stream = member(packed(dynamic(261, n - 2, widths, "010")), b"A")
        yield from valid(stream, b"A", True)
    # The final LL width and both distance widths are repeated nonzero ones.
    across = [2, 2, (18, 138), (18, 116), 2, (16, 3), 2, 2]
    yield from valid(member(packed(dynamic(258, 4, across, "10")), b""), b"", True)
    codes = alphabet + [1]
    # Move the two-bit EOB through every byte position. A full stream
    # permits read-ahead into the trailer. Its truncated prefixes also
    # exercise successful short literals with fewer than eight bits left.
    for n in range(1, 9):
        bits = dynamic(258, 1, codes, "0" * n + "10")
        yield from valid(member(packed(bits), b"A" * n), b"A" * n, True)
    sample = dynamic(258, 1, codes, "011010")
    yield from valid(member(packed(sample), b"AAAA"), b"AAAA", True)
    stored = b"\x00\x01\x00\xfe\xffA"
    fixed = "010" + ENCODE[257] + "00000" + ENCODE[256]
    more = dynamic(258, 1, codes, "11010", last=False)
    for blocks in (fixed + more + sample, more + fixed + sample):
        yield from valid(member(stored + packed(blocks), b"A" * 11), b"A" * 11, True)

    # Rebuild over a live root. The next block has no distance codes.
    # A missing distance must fail even though index 0 used to be valid.
    first = dynamic(258, 1, codes, "011010", last=False)
    empty = dynamic(258, 1, alphabet + [0], "010")
    yield from valid(member(packed(first + empty), b"AAAAA"), b"AAAAA", True)
    missing = dynamic(258, 1, alphabet + [0], "11010")
    stale = member(packed(first + missing), b"A" * 7)
    try:
        zlib.decompress(stale)
    except zlib.error:
        yield b64(stale), 7, -1, b64(b"AAAA"), None
    else:
        raise AssertionError("Python accepted a match with an empty distance tree")

    # Emit each depth on both sides of each root boundary. The two
    # deepest leaves of the complete tree are both fifteen bits long.
    deep_cl = [4] * 15 + [5, 6, 7, 7]
    depths = list(range(1, 16)) + [15]
    tokens = "".join(canonical(depths))
    ll = depths[:-1] + [(18, 138), (18, 103), 15, 0]
    bits = dynamic(257, 1, ll, tokens, widths=deep_cl)
    yield from valid(member(packed(bits), bytes(range(15))), bytes(range(15)), True)
    history = bytes(range(256))
    data, tokens, d = bytearray(history), "", 1
    for code, symbol in canonical(depths).items():
        tokens += "11" + code + le(0, DIST_EXTRA[symbol])
        for _ in range(3):
            data.append(data[-d])
        d += 1 << DIST_EXTRA[symbol]
    bits = dynamic(258, 16, alphabet + depths, tokens + "10", widths=deep_cl)
    raw = stored_block(history, False) + packed(bits)
    yield from valid(member(raw, data), data, True)

    # Use the longest possible code in each of the three tables. There
    # are 286 literal/length slots, including trailing zero widths.
    deep_ll = list(range(1, 15)) + [(18, 51), 15, (18, 138), (18, 52), 15, (18, 29)]
    bits = dynamic(286, 1, deep_ll + [0], "1" * 14 + "0" + "1" * 15, widths=deep_cl)
    yield from valid(member(packed(bits), b"A"), b"A", True)
    deep_dist = [15, 15] + list(range(1, 15))
    bits = dynamic(258, 16, alphabet + deep_dist, "011" + "1" * 14 + "010", widths=deep_cl)
    yield from valid(member(packed(bits), b"AAAA"), b"AAAA", True)

    # A dynamic match can see a previous stored payload, but CINFO=0
    # restricts it to 256 bytes even when more history is available.
    history = b"\x00\x01\x01\xfe\xfe" + b"A" * 257
    bits = dynamic(258, 17, alphabet + [(18, 16), 1], "110" + le(0, 7) + "10")
    raw = history + packed(bits)
    yield from valid(member(raw, b"A" * 260), b"A" * 260)
    for cap in (257, 260):
        yield b64(member(raw, b"A" * 260, cmf=8)), cap, -1, b64(b"A" * 257), None

    zeros = [(18, 138), (18, 118)]
    # zlib restricts HDIST to 30. RFC 1951 permits up to 32 transmitted
    # lengths, but distance codes 30 and 31 must never appear in the data.
    for nd in (31, 32):
        stream = member(packed(dynamic(257, nd, zeros + [1, (18, nd)], "0")), b"")
        yield b64(stream), 0, 0, "", [len(stream), 1]
        bad = dynamic(258, nd, alphabet + [(18, nd - 1), 1], "011010")
        yield b64(member(packed(bad), b"AAAA")), 4, -1, b64(b"A"), None

    broken = [
        dynamic(287, 1, []), dynamic(288, 1, []),
        dynamic(257, 1, [], widths=[0] * 19),
        dynamic(257, 1, [], widths=[1] * 19),
        dynamic(257, 1, [], widths=[2, 2] + [0] * 17),
        dynamic(257, 1, [], widths=[1] + [0] * 18),
        dynamic(257, 1, [(16, 3)]),
        dynamic(257, 1, zeros + [1, (16, 3)]),
        dynamic(257, 1, zeros + [(17, 3)]),
        dynamic(257, 1, zeros + [(18, 11)]),
        dynamic(257, 1, [1] + zeros + [0]),  # no end-of-block code
        dynamic(257, 1, zeros + [2, 0]),  # incomplete literal tree
        dynamic(257, 1, [1, 1, (18, 138), (18, 116), 1, 0]),
        dynamic(257, 3, zeros + [1, 1, 1, 1]),
        dynamic(257, 2, zeros + [1, 2, 2]),
        dynamic(257, 1, zeros + [1, 0], "1"),  # unassigned singleton branch
        dynamic(258, 1, alphabet + [0], "11"),  # empty distance tree
        dynamic(258, 1, codes, "111"),  # unassigned distance branch
    ]
    for bits in broken:
        stream = member(packed(bits), b"")
        try:
            zlib.decompress(stream)
        except zlib.error:
            yield b64(stream), 0, -1, "", None
        else:
            raise AssertionError("Python accepted a malformed tree")


def cases():
    rng = random.Random(1950)
    yield from copy_cases()
    zero_tag = bytes(63473) + bytes([255]) * 256 + bytes([240])
    assert zlib.adler32(zero_tag) == 0
    payloads = [b"ABC", zero_tag, bytes([255]) * 12000, b"ABC" * 40000]
    # A partial row, an exact row, two rows, and the last whole row in NMAX.
    for n in (31, 32, 33, 63, 64, 65, 5535, 5536, 5537):
        payloads.append(bytes((i * 73 + i // 32) % 256 for i in range(n)))
    for length in (0, 1, 2, 255, 256, 5551, 5552, 5553, 11104, 11105,
                   65534, 65535, 65536, 131073):
        payloads.append(rng.randbytes(length))
    for data in payloads:
        yield from valid(zlib.compress(data, level=0), data, len(data) <= 3)
        enc = zlib.compressobj(strategy=zlib.Z_FIXED)
        stream = enc.compress(data) + enc.flush()
        yield from valid(stream, data, len(stream) <= 100 and len(data) <= 12000)

    for raw, data in [
        ("0300", b""), ("03fc", b""), ("730400", b"A"), ("73040200", b"AAAA"),
        ("000100feff41030200", b"AAAA"),
        ("731c0500", b"A" * 259), ("731cf90000", b"A" * 259),
        ("fbff7f40c0f71f03632f260000", b"\xff" * 119 + b"\xf7\xf8" + b"\xff" * 136),
    ]:
        yield from valid(member(bytes.fromhex(raw), data), data, True)

    # Fixed -> fixed (the second block starts at bit 18), and fixed -> stored.
    first = "010" + ENCODE[65] + ENCODE[256]
    repeat = "110" + ENCODE[257] + "00000" + ENCODE[256]
    mixed = packed(first + "100") + b"\x02\x00\xfd\xffBC"
    yield from valid(member(packed(first + repeat), b"AAAA"), b"AAAA", True)
    yield from valid(member(mixed, b"ABC"), b"ABC", True)

    # A fixed block can refer back through a stored block into an earlier
    # fixed block. The eight-byte distance-3 match produces ABCABCAB.
    history = packed(first + "000") + b"\x02\x00\xfd\xffBC"
    match = "110" + ENCODE[262] + "00010" + ENCODE[256]
    joined = b"ABCABCABCAB"
    yield from valid(member(history + packed(match), joined), joined, True)

    # Cover every literal code, including the boundary between 8 and 9 bits.
    alphabet = bytes(range(256))
    literal_bits = "".join(ENCODE[b] for b in alphabet)
    raw = packed("110" + literal_bits + ENCODE[256])
    yield from valid(member(raw, alphabet), alphabet, True)

    # A stored history lets us exercise both ends of every distance range.
    data = rng.randbytes(32768)
    stored = b"\x00\x00\x80\xff\x7f" + data
    distance = 1
    for dsym, k in enumerate(DIST_EXTRA):
        for extra in sorted({0, (1 << k) - 1}):
            d = distance + extra
            match = (data[-d:] * 3)[:3]
            suffix = f"{dsym:05b}" + (format(extra, f"0{k}b")[::-1] if k else "")
            raw = stored + packed("110" + ENCODE[257] + suffix + ENCODE[256])
            yield from valid(member(raw, data + match), data + match)
            for cinfo in range(7):
                window = 1 << (cinfo + 8)
                if d not in (window, window + 1):
                    continue
                small = member(raw, data + match, cmf=(cinfo << 4) | 8)
                if d == window:
                    yield from valid(small, data + match)
                else:
                    # Some zlib builds omit strict distance-vs-CINFO checking.
                    for cap in (len(data), len(data) + 3):
                        yield b64(small), cap, -1, b64(data), None
        distance += 1 << k

    for j, (n, k) in enumerate(zip(LENGTH, EXTRA)):
        for extra in sorted({0, (1 << k) - 1}):
            bits = "110" + ENCODE[65] + ENCODE[257 + j]
            if k:
                bits += format(extra, f"0{k}b")[::-1]
            raw = packed(bits + "00000" + ENCODE[256])
            data = b"A" * (1 + n + extra)
            yield from valid(member(raw, data), data, True)

    for bad in (ENCODE[286], ENCODE[287], ENCODE[257] + "11110",
                ENCODE[257] + "11111", ENCODE[257] + "00000"):
        stream = member(packed("110" + bad + ENCODE[256]), b"")
        for cap in (0, 4):
            yield b64(stream), cap, -1, "", None
    yield from dynamic_cases(rng)
    for kind in ("101", "111"):
        stream = member(packed(first + kind), b"A")
        yield b64(stream), 1, -1, b64(b"A"), None
        yield b64(stream), 0, -2, "", None  # capacity fails before the bad header


def dict_member(raw, data, dictionary, cmf=0x78):
    flg = 32 + (-(cmf * 256 + 32) % 31)
    return (bytes([cmf, flg]) + struct.pack(">I", zlib.adler32(dictionary)) +
            raw + struct.pack(">I", zlib.adler32(data)))


def dict_cases(framed):
    """The oracle supplies bytes. Parse command boundaries for atomic errors."""
    def case(src, cap, status, dictionary, prefix=b"", meta=None, *, has=1,
             nw=4096, requested=None, untouched=False):
        return (b64(src), cap, status, b64(prefix), meta, nw, True,
                b64(dictionary), has, requested, untouched)

    def valid(raw, dictionary, cmf=0x78):
        oracle = zlib.decompressobj(-15, zdict=dictionary)
        data = oracle.decompress(raw)
        assert oracle.eof and not oracle.unused_data
        stream = dict_member(raw, data, dictionary, cmf) if framed else raw
        check = zlib.decompressobj(15 if framed else -15, zdict=dictionary)
        assert check.decompress(stream + b"tail") == data
        assert check.eof and check.unused_data == b"tail"
        n = len(data)
        metadata = [len(stream)]
        if framed:
            metadata.append(zlib.adler32(data))
        yield case(stream, n, n, dictionary, data, metadata, has=-1)
        yield case(stream + b"tail", n + 11, n, dictionary, data, metadata, nw=4123)
        writes = list(commands(raw, raw=True))
        for cap in sorted({0, 1, n // 2, n - 1}):
            if 0 <= cap < n:
                upto = max((m for _, m in writes if m <= cap), default=0)
                yield case(stream, cap, -2, dictionary, data[:upto])
        cuts = (range(len(stream)) if len(stream) <= 24 else
                sorted({0, 1, 2, 3, 4, 5, 6, len(stream) // 2, len(stream) - 1}))
        for end in cuts:
            if end >= len(stream):
                continue
            upto = max((m for pos, m in writes if pos + (6 if framed else 0) <= end),
                       default=0)
            yield case(stream[:end], n, -1, dictionary, data[:upto],
                       untouched=framed and end < 6)
        for nw in (0, 4095):
            yield case(stream, n, -4, dictionary, nw=nw, has=0, untouched=True)
        if framed:
            want = zlib.adler32(dictionary)
            yield case(stream, n, -5, dictionary, has=0, requested=want)
            yield case(stream, n, -6, b"!" + dictionary, requested=want)
            damaged = stream[:-1] + bytes([stream[-1] ^ 1])
            yield case(damaged, n, -7, dictionary, data, [len(stream), metadata[1] ^ 1])

    rng = random.Random(1950)
    for size in (0, 1, 256, 32768, 40000):
        dictionary = rng.randbytes(size)
        data = dictionary[-512:] * 4 + b"hello world" * 107
        for strategy in (zlib.Z_DEFAULT_STRATEGY, zlib.Z_FIXED):
            enc = zlib.compressobj(6, wbits=-15, zdict=dictionary, strategy=strategy)
            yield from valid(enc.compress(data) + enc.flush(), dictionary)
        yield from valid(b"\x03\x00", dictionary)
        if size:
            distance = min(size, 32768)
            raw = packed("110" + fixed_match(258, distance) + ENCODE[256])
            yield from valid(raw, dictionary)
    for prefix, dist in ((b"", 1), (b"", 3), (b"X", 3), (b"XYZ", 6), (b"", 256)):
        dictionary = b"A" + b"B" * 252 + b"ABC"
        for n in (3, 8, 16, 17, 32, 258):
            bits = "".join(ENCODE[x] for x in prefix) + fixed_match(n, dist)
            yield from valid(packed("110" + bits + ENCODE[256]), dictionary, cmf=8)
    # The inaccessible prefix changes DICTID, even when a strict 256-byte
    # window limits the history. Test both an in-seed copy and a splice.
    for n in (3, 258):
        raw = packed("110" + fixed_match(n, 256) + ENCODE[256])
        yield from valid(raw, b"ignored prefix" + bytes(range(256)), cmf=8)
    yield case(b"", 0, -4, b"", nw=0, untouched=True)
    yield case(b"", 0, -1, b"", untouched=True)
    if framed:
        strict = bytes.fromhex("083c6531424203060000018c00c6")
        dictionary = b"A" + b"B" * 256
        assert strict == dict_member(strict[6:-4], b"ABB", dictionary, 8)
        # Some oracle builds accept d > window. The locked CINFO policy rejects
        # this match even before an otherwise failing capacity check.
        for cap in (0, 3):
            yield case(strict, cap, -1, dictionary)
        for end in range(2, 6):
            yield case(strict[:end], 0, -1, b"", has=0, untouched=True)
        for bad in (b"\x78\x21", b"\x79\x20", b"\x88\x3b"):
            yield case(bad + strict[2:], 0, -1, b"", has=0, untouched=True)
        for has in (0, 1):
            plain = zlib.compress(b"abc")
            yield case(plain, 3, 3, dictionary, b"abc", [len(plain), zlib.adler32(b"abc")], has=has)
            yield case(plain[:-1] + b"\x00", 3, -7, dictionary, b"abc",
                       [len(plain), zlib.adler32(b"abc") & ~255], has=has)
            yield case(member(b"\x83\x21\x00", b"ABCABCAB"), 8, -1, b"ABC", has=has)
    else:
        for cap in (0, 8):
            yield case(b"\x83\x21\x00", cap, -1, b"BC")


def run_dict(wasm, framed):
    vectors = list(dict_cases(framed))
    orders = list(permutations(range(4)))
    entry = "zlib_inflate_dict" if framed else "flate_inflate_dict"
    request = {"binary": b64(expose_memory(wasm.read_bytes())), "cases": vectors,
               "orders": orders, "entry": entry}
    subprocess.run(["node", "-e", RUNNER], input=json.dumps(request), text=True, check=True)
    print(f"ok: {len(vectors) * len(orders)} {entry} executions across {len(orders)} placements")


ADLER_RUNNER = r"""
const {binary, data, cases} = JSON.parse(require("fs").readFileSync(0, "utf8"));
const module_ = new WebAssembly.Module(Buffer.from(binary, "base64"));
const {memory, adler32_update: update} = new WebAssembly.Instance(module_).exports;
if (update.length !== 4) throw Error("wrong Adler ABI");
const bytes = Buffer.from(memory.buffer), src = 16387;
for (const [index, list] of cases.entries()) {
  const input = Buffer.from(data[index], "base64");
  input.copy(bytes, src);
  bytes.writeUInt32LE(input.length, src - 4);
  const before = Buffer.from(bytes);
  for (const [seed, off, n, split, expected] of list) {
    const got = update(seed, src, off, n) >>> 0;
    const chunk = update(update(seed, src, off, split), src, off + split, n - split) >>> 0;
    if (got !== expected || chunk !== expected)
      throw Error(JSON.stringify({index, seed, off, n, split, expected, got, chunk}));
  }
  if (!before.equals(bytes)) throw Error("Adler wrote memory");
}
"""


def run_adler(wasm):
    rng = random.Random(65521)
    data = [rng.randbytes(12035), b"\xff" * 12035]
    cases = []
    for buf in data:
        checks = []
        for off in range(36):
            for n in (*range(36), 63, 64, 65, 5535, 5536, 5537, 5551, 5552, 5553,
                      11072, 11103, 11104, 11105, 12000):
                for seed in (0, 1, 0xffffffff, 0x0001ffff, 0xfff0fff0, rng.getrandbits(32)):
                    checks.append((seed, off, n, rng.randrange(n + 1),
                                   zlib.adler32(buf[off:off + n], seed)))
        for n in range(12001):
            off, seed = rng.randrange(36), rng.getrandbits(32)
            checks.append((seed, off, n, rng.randrange(n + 1), zlib.adler32(buf[off:off + n], seed)))
        cases.append(checks)
    request = dict(binary=b64(expose_memory(wasm.read_bytes())), data=list(map(b64, data)), cases=cases)
    subprocess.run(["node", "-e", ADLER_RUNNER], input=json.dumps(request), text=True, check=True)
    print(f"ok: {sum(map(len, cases))} seeded Adler slices and split updates")


RUNNER = r"""
const {binary, cases, orders, entry = "zlib_inflate"} = JSON.parse(require("fs").readFileSync(0, "utf8"));
const module_ = new WebAssembly.Module(Buffer.from(binary, "base64"));
const {memory, [entry]: inflate} = new WebAssembly.Instance(module_).exports;
const seeded = entry.endsWith("_dict"), framed = entry.startsWith("zlib");
if (inflate.length !== (seeded ? framed ? 5 : 4 : 3)) throw Error("wrong inflate ABI");
let trial = 0;
for (const order of orders)
for (const [encoded, cap, status, output, metadata, nw = 4096, shared = false,
            dictionary = "", has = 1, requested = null, untouched = false] of cases) {
  const dirty = trial++ % 2 ? 0xaa : 0xff;
  const input = Buffer.from(encoded, "base64");
  const seed = Buffer.from(dictionary, "base64");
  const sizes = [input.length, cap, nw, seed.length], address = [];
  let end = 16384, empty;
  for (const k of order) {
    if (shared && sizes[k] === 0) {
      empty ??= end;
      address[k] = empty;
    } else address[k] = end;
    end += sizes[k] + 17 + k * 2;
  }
  end += 64;
  const [src, dst, work, dict] = address;
  if (memory.buffer.byteLength < end)
    memory.grow(Math.ceil((end - memory.buffer.byteLength) / 65536));
  const bytes = Buffer.from(memory.buffer);
  bytes.fill(0xdd, 16384 - 16);
  input.copy(bytes, src);
  bytes.writeUInt32LE(input.length, src - 4);
  bytes.writeUInt32LE(cap, dst - 4);
  bytes.writeUInt32LE(nw, work - 4);
  bytes.fill(dirty, work, work + nw);
  if (seeded) {
    bytes.writeUInt32LE(seed.length, dict - 4);
    seed.copy(bytes, dict);
  }
  const expected = Buffer.from(bytes);
  Buffer.from(output, "base64").copy(expected, dst);
  if (metadata) {
    expected.writeUInt32LE(metadata[0], work);
    if (metadata.length > 1) expected.writeUInt32LE(metadata[1], work + 4);
  }
  const actual = !seeded ? inflate(src, dst, work) : framed
    ? inflate(src, dst, dict, has, work) : inflate(src, dst, dict, work);
  if (requested !== null) expected.writeUInt32LE(requested, work + 8);
  else if (nw >= 4096 && !untouched) bytes.copy(expected, work + 8, work + 8, work + 4096);
  if ((actual >= 0 || actual === -7) && metadata) {
    const end = metadata[0] - (framed ? 4 : 0);
    expected.writeUInt32LE(end, work + 4092);
  }
  if (actual !== status || !bytes.equals(expected)) {
    const offset = bytes.findIndex((v, i) => v !== expected[i]);
    throw Error('placement ' + order + ', case ' + trial + ', ' + input.subarray(0, 36).toString('hex') + ', input ' + input.length + ', cap ' + cap + ', expected ' +
                status + ', got ' + actual + ', first differing byte ' + offset);
  }
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True)
    args = parser.parse_args()
    run_adler(args.wasm)
    run_dict(args.wasm, True)
    vectors = list(cases())
    # Empty objects may share the same static zero-length header, even work.
    vectors.extend([("", 0, -1, "", None, 4096, True),
                    ("", 0, -4, "", None, 0, True),
                    (b64(zlib.compress(b"abc")), 4, -4, "", None, 4095)])
    orders = list(permutations(range(3)))
    request = {"binary": b64(expose_memory(args.wasm.read_bytes())), "cases": vectors,
               "orders": orders}
    subprocess.run(["node", "-e", RUNNER], input=json.dumps(request), text=True, check=True)
    print(f"ok: {len(vectors) * len(orders)} Wasm executions passed Python zlib and whole-memory ABI checks across {len(orders)} placements")


if __name__ == "__main__":
    main()

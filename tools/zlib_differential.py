"""Compare the compiled stored and fixed-Huffman export with Python zlib in Node's Wasm VM."""

import argparse
from base64 import b64encode
import json
from pathlib import Path
import random
import struct
import subprocess
import zlib


def expose_memory(module):
    # This release closure has exactly one export, function 3. Extend just
    # section 7 in the in-memory test copy, preserving all code bytes.
    original = b"\x07\x10\x01\x0czlib_inflate\x00\x03"
    memory = b"\x06memory\x02\x00"
    if module.count(original) != 1:
        raise ValueError("unexpected export section, check the release closure")
    extended = bytes((7, 16 + len(memory), 2)) + original[3:] + memory
    return module.replace(original, extended)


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


def commands(stream):
    """Yield (required source bytes, output size) per atomic write.

    Python zlib supplies the output. Its API doesn't expose command boundaries,
    which we need to check the exact dirty destination on truncation or overflow.
    """
    bits = "".join(f"{b:08b}"[::-1] for b in stream)
    p, size, last = 16, 0, False

    def read(width):
        nonlocal p
        p += width
        return int(bits[p-width:p][::-1] or "0", 2)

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
        assert kind == 1
        while True:
            for width in (7, 8, 9):
                sym = CODES.get(bits[p:p+width])
                if sym is not None:
                    p += width
                    break
            else:
                raise ValueError("invalid fixed code")
            if sym == 256:
                break
            if sym < 256:
                size += 1
            else:
                j = sym - 257
                size += LENGTH[j] + read(EXTRA[j])
                dsym = int(bits[p:p+5], 2)
                p += 5 + DIST_EXTRA[dsym]
            yield (p + 7) // 8, size
    assert (p + 7) // 8 == len(stream) - 4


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


def cases():
    rng = random.Random(1950)
    zero_tag = bytes(63473) + bytes([255]) * 256 + bytes([240])
    assert zlib.adler32(zero_tag) == 0
    payloads = [b"ABC", zero_tag, bytes([255]) * 12000, b"ABC" * 40000]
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
    # A valid dynamic EOB-only tree is outside this kernel's supported subset.
    dynamic = member(bytes.fromhex("05 c0 81 08 00 00 00 00 20 7f eb 03"), b"")
    assert zlib.decompress(dynamic) == b""
    yield b64(dynamic), 0, -1, "", None
    for kind in ("101", "111"):
        stream = member(packed(first + kind), b"A")
        yield b64(stream), 1, -1, b64(b"A"), None
        yield b64(stream), 0, -2, "", None  # capacity fails before the bad header


RUNNER = r"""
const {binary, cases} = JSON.parse(require("fs").readFileSync(0, "utf8"));
const module_ = new WebAssembly.Module(Buffer.from(binary, "base64"));
const {memory, zlib_inflate} = new WebAssembly.Instance(module_).exports;
for (const [encoded, cap, status, output, metadata] of cases) {
  const input = Buffer.from(encoded, "base64");
  const src = 16384, dst = src + input.length + 19, work = dst + cap + 23;
  if (memory.buffer.byteLength < work + 64)
    memory.grow(Math.ceil((work + 64 - memory.buffer.byteLength) / 65536));
  const bytes = Buffer.from(memory.buffer);
  bytes.fill(0xdd, src - 16);
  input.copy(bytes, src);
  bytes.writeUInt32LE(input.length, src - 4);
  bytes.writeUInt32LE(cap, dst - 4);
  bytes.writeUInt32LE(16, work - 4);
  const expected = Buffer.from(bytes);
  Buffer.from(output, "base64").copy(expected, dst);
  if (metadata) {
    expected.writeUInt32LE(metadata[0], work);
    expected.writeUInt32LE(metadata[1], work + 4);
  }
  const actual = zlib_inflate(src, dst, work);
  if (actual !== status || !bytes.equals(expected)) {
    const offset = bytes.findIndex((v, i) => v !== expected[i]);
    throw Error('input ' + input.length + ', cap ' + cap + ', expected ' +
                status + ', got ' + actual + ', first differing byte ' + offset);
  }
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True)
    args = parser.parse_args()
    vectors = list(cases())
    request = {"binary": b64(expose_memory(args.wasm.read_bytes())), "cases": vectors}
    subprocess.run(["node", "-e", RUNNER], input=json.dumps(request), text=True, check=True)
    print(f"ok: {len(vectors)} Wasm executions passed Python zlib and whole-memory ABI checks")


if __name__ == "__main__":
    main()

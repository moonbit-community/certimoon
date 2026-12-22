"""Check the two RFC 1952 release exports against Python and every memory byte."""
import argparse
from itertools import permutations
import gzip
import json
from pathlib import Path
import random
import struct
import subprocess
import zlib

from crc32_differential import reference_table
from zlib_differential import b64, commands, expose_memory


ROOT = Path(__file__).resolve().parents[1]
WASM = ROOT / "_build/wasm/release/build/moonbit-community/certimoon/binverify/gzip/gzip.wasm"


def header(flags=0, extra=b"\x00xyz", name=b"f\xff", comment=b"hello"):
    h = bytearray(b"\x1f\x8b\x08" + bytes([flags]) + b"\x00\xab\xcd\xef\x04\xff")
    if flags & 4:
        h += struct.pack("<H", len(extra)) + extra
    if flags & 8:
        h += name + b"\0"
    if flags & 16:
        h += comment + b"\0"
    if flags & 2:
        h += struct.pack("<H", zlib.crc32(h) & 65535)
    return bytes(h)


def frame(data, body, head):
    return head + body + struct.pack("<II", zlib.crc32(data), len(data))


def member(data, flags=0, level=6, strategy=zlib.Z_DEFAULT_STRATEGY, **kwargs):
    enc = zlib.compressobj(level, wbits=-15, strategy=strategy)
    raw = enc.compress(data) + enc.flush()
    head = header(flags, **kwargs)
    stream = frame(data, raw, head)
    decoder = zlib.decompressobj(wbits=31)
    assert decoder.decompress(stream + b"tail") == data
    assert decoder.eof and decoder.unused_data == b"tail"
    return stream, data, len(head), list(commands(raw, raw=True))


def change(stream, i, mask=1):
    bad = bytearray(stream)
    bad[i] ^= mask
    return bytes(bad)


def invalid(stream):
    try:
        decoder = zlib.decompressobj(wbits=31)
        decoder.decompress(stream)
        assert not decoder.eof
    except zlib.error:
        pass


def vector(stream, cap, status, output=b"", meta=(), *, prefix=False, work=4103,
           table=8199, pristine=False):
    return [prefix, b64(stream), cap, table, work, status, b64(output), meta, pristine]


def metadata(stream, h, base=0):
    return [base + len(stream), *struct.unpack("<II", stream[-8:]), base + h]


def valid(parts):
    stream = b"".join(x[0] for x in parts)
    data = b"".join(x[1] for x in parts)
    assert gzip.decompress(stream) == data
    for prefix in (True, False):
        members = parts[:1] if prefix else parts
        total = sum(len(x[1]) for x in members)
        for cap in sorted({0, max(0, total - 1), total, total + 13}):
            produced, pos, meta = 0, 0, []
            for part, output, h, writes in members:
                if produced + len(output) > cap:
                    produced += max((n for _, n in writes if n <= cap - produced), default=0)
                    yield vector(stream, cap, -2, data[:produced], meta[:2], prefix=prefix)
                    break
                produced += len(output)
                meta = metadata(part, h, pos)
                pos += len(part)
            else:
                yield vector(stream, cap, total, data[:total], meta, prefix=prefix,
                             work=4096, table=8192)


def truncations(part, previous=None):
    stream, output, h, writes = part
    for end in range(len(stream)):
        cut = stream[:end]
        invalid(cut)
        n = max((size for pos, size in writes if h + pos <= end), default=0)
        if previous is None:
            for prefix in (True, False):
                yield vector(cut, len(output), -1, output[:n], prefix=prefix, pristine=end < h)
        elif end:
            first, decoded, header_size, _ = previous
            meta = metadata(first, header_size)
            # No raw call can touch the prior scratch on a short header.
            yield vector(first + cut, len(decoded) + len(output), -1, decoded + output[:n],
                         meta if end < h else meta[:2])


def cases():
    small = b"abcabcabcde" * 4
    # Four optional fields, each with both FTEXT values.
    for flags in range(32):
        part = member(small, flags)
        yield from valid([part])
        yield from truncations(part)
        stream, output, h, _ = part
        for i in ([-8, -5, -4, -1] + ([h - 2, h - 1] if flags & 2 else [])):
            broken = change(stream, i)
            invalid(broken)
            for prefix in (True, False):
                if i < 0:
                    yield vector(broken, len(output), -7, output, metadata(broken, h), prefix=prefix)
                else:
                    yield vector(broken, len(output), -7, prefix=prefix, pristine=True)
    all_fields = member(small, 31)
    stream, output, h, _ = all_fields
    for i, mask in [(0, 1), (1, 1), (2, 1), (3, 32), (3, 64), (3, 128)]:
        bad = change(stream, i, mask)
        invalid(bad)
        for prefix in (True, False):
            yield vector(bad, 0, -1, prefix=prefix, pristine=True)
    for w, t in [(0, 8192), (1, 8192), (4095, 8192), (4096, 0),
                 (4096, 8191), (0, 0), (4100, 10)]:
        for src in (b"", stream, stream + stream):
            for prefix in (True, False):
                yield vector(src, 99, -4, work=w, table=t, prefix=prefix, pristine=True)
    empty = member(b"", 31, extra=b"", name=b"", comment=b"")
    fixed = member(b"AAAA", 10, strategy=zlib.Z_FIXED)
    stored = member(b"abc" * 27, 2, level=0)
    dynamic = member(b"abcde" * 1024 + bytes(range(8)), 31)
    for part, kind in [(stored, 0), (fixed, 1), (dynamic, 2)]:
        assert part[0][part[2]] >> 1 & 3 == kind
        yield from truncations(part)
        yield from truncations(part, previous=all_fields)
    for parts in [[empty], [empty, empty], [fixed, all_fields], [stored, fixed, dynamic],
                  [dynamic, empty, fixed, all_fields, stored], [empty] * 5]:
        yield from valid(parts)
    for tail in [b"\0", b"\0" * 16, b"garbage", stream[:h-1], stream[:-1],
                 change(stream, -8), change(stream, -4), change(stream, h - 1),
                 header() + b"\x03\x02\x00" + bytes(8)]:
        # The final case starts with a distance-one match: previous output
        # must never supply history to a new member.
        invalid(tail)
        yield vector(stream + tail, len(output), len(output), output, metadata(stream, h), prefix=True)
        complete = tail in (change(stream, -8), change(stream, -4))
        decoded = complete or tail == stream[:-1]
        code = -7 if complete or tail == change(stream, h - 1) else -1
        meta = metadata(tail, h, len(stream)) if complete else metadata(stream, h)[:2]
        yield vector(stream + tail, 2 * len(output), code, output * (1 + decoded), meta)
    rng = random.Random(1952)
    for level in range(10):
        for size in (1, 7, 8, 9, 131, 32769):
            data = (rng.randbytes(53) * (size // 53 + 1))[:size]
            yield from valid([member(data, rng.randrange(32), level)])
    yield from valid([member(small, 31, extra=b"x" * 65535, name=b"n" * 1024)])


RUNNER = r"""
const config = JSON.parse(require("fs").readFileSync(0));
if (process.versions.node.split(".")[0] !== "22") throw Error("use Node.js v22");
const mod = new WebAssembly.Module(Buffer.from(config.binary, "base64"));
if (WebAssembly.Module.imports(mod).length) throw Error("unexpected imports");
const {memory, gzip_inflate, gzip_inflate_member} = new WebAssembly.Instance(mod).exports;
const table = Buffer.from(config.table, "base64");
let checks = 0;
for (const [prefix, data, cap, nt, nw, status, out, words, pristine] of config.cases) {
  const input = Buffer.from(data, "base64"), expected = Buffer.from(out, "base64");
  const sizes = [input.length, cap, nt, nw];
  for (const order of config.orders) {
    const p = [];
    let end = 29;
    for (const k of order) { p[k] = end; end += sizes[k] + 17; }
    if (end > memory.buffer.byteLength)
      memory.grow(Math.ceil((end - memory.buffer.byteLength) / 65536));
    const bytes = Buffer.from(memory.buffer);
    bytes.fill((checks * 73 + 0xa7) & 255);
    const [src, dst, t, w] = p;
    p.forEach((ptr, i) => bytes.writeUInt32LE(sizes[i], ptr - 4));
    input.copy(bytes, src);
    table.copy(bytes, t, 0, Math.min(nt, 8192));
    const want = Buffer.from(bytes);
    const result = (prefix ? gzip_inflate_member : gzip_inflate)(...p);
    if (result !== status) throw Error(JSON.stringify({checks, order, result, status, sizes, prefix}));
    expected.copy(want, dst);
    words.forEach((value, i) => want.writeUInt32LE(value, w + i * 4));
    // Raw scratch is private. Every other byte, including the workspace
    // tail, prior metadata on failure and the unused output, must agree.
    if (!pristine) bytes.copy(want, w + Math.max(8, words.length * 4),
                              w + Math.max(8, words.length * 4), w + 4096);
    if (words.length === 4) want.writeUInt32LE(words[0] - 8, w + 4092);
    if (!bytes.equals(want)) {
      const at = bytes.findIndex((b, i) => b !== want[i]);
      throw Error(JSON.stringify({checks, order, sizes, result, at, p, actual:bytes[at], want:want[at]}));
    }
    ++checks;
  }
}
console.log(process.version, checks, "whole-memory executions across", config.orders.length, "orders");
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", default=WASM, type=Path)
    args = parser.parse_args()
    config = dict(binary=b64(expose_memory(args.wasm.read_bytes())), cases=list(cases()),
                  orders=list(permutations(range(4))), table=b64(b"".join(reference_table())))
    subprocess.run(["node", "-e", RUNNER], input=json.dumps(config), text=True, check=True)


if __name__ == "__main__":
    main()

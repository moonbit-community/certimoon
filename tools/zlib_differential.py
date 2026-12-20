"""Compare the compiled stored-only export with Python zlib in Node's Wasm VM."""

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


def committed(stream, cap):
    """Count whole blocks fitting the output on a valid level-zero stream."""
    pos, size = 2, 0
    while True:
        hdr, length, complement = struct.unpack_from("<BHH", stream, pos)
        if hdr & 6 or length ^ complement != 65535:
            raise ValueError("expected a stored block")
        if size + length > cap:
            return size
        size += length
        pos += 5 + length
        if hdr & 1:
            return size


def b64(data):
    return b64encode(data).decode("ascii")


def cases():
    rng = random.Random(1950)
    # The zero prefix adds one per byte to s2, making both residues zero.
    zero_tag = bytes(63473) + bytes([255]) * 256 + bytes([240])
    assert zlib.adler32(zero_tag) == 0
    payloads = [b"ABC", zero_tag, bytes([255]) * 12000]
    for length in (0, 1, 2, 255, 256, 5551, 5552, 5553, 11104, 11105,
                   65534, 65535, 65536, 131073):
        payloads.append(rng.randbytes(length))
    for data in payloads:
        stream = zlib.compress(data, level=0)
        decoder = zlib.decompressobj()
        source = stream + b"trailing"
        expected = decoder.decompress(source)
        assert decoder.eof and expected == data
        used = len(source) - len(decoder.unused_data)
        assert used == len(stream)
        checksum = zlib.adler32(data)
        n = len(data)
        for cap in (n, n + 17):
            yield b64(source), cap, n, b64(expected), [used, checksum]
        if n:
            cap = n - 1
            yield b64(stream), cap, -2, b64(expected[:committed(stream, cap)]), None
        bad = stream[:-1] + bytes([stream[-1] ^ 1])
        try:
            zlib.decompress(bad)
        except zlib.error:
            yield b64(bad), n, -1, b64(expected), [used, checksum ^ 1]
        else:
            raise AssertionError("zlib accepted a corrupted checksum")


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
    print(f"ok: {len(vectors)} Wasm executions matched Python zlib and whole memory")


if __name__ == "__main__":
    main()

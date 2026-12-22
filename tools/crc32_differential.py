"""Exercise both release exports on Node 22 against Python's zlib.crc32."""

import argparse
import json
from pathlib import Path
import random
import struct
import subprocess
import zlib

from zlib_differential import b64, expose_memory


ROOT = Path(__file__).resolve().parents[1]
WASM = ROOT / "_build/wasm/release/build/moonbit-community/certimoon/binverify/crc32/crc32.wasm"


def reference_table():
    # Independent bit-at-a-time oracle, including each of the seven extensions.
    row = list(range(256))
    for _ in range(8):
        for j, value in enumerate(row):
            for _ in range(8):
                value = (value >> 1) ^ (0xedb88320 if value & 1 else 0)
            row[j] = value
        yield struct.pack("<256I", *row)


def node_run(wasm, script, **params):
    params["wasm"] = b64(expose_memory(wasm))
    return json.loads(subprocess.check_output(
        ["node", "-e", BOOT + script], input=json.dumps(params).encode()))


BOOT = r"""
const config = JSON.parse(require('fs').readFileSync(0));
if (process.versions.node.split('.')[0] !== '22') throw Error('use Node.js v22');
const mod = new WebAssembly.Module(Buffer.from(config.wasm, 'base64'));
if (WebAssembly.Module.imports(mod).length) throw Error('unexpected imports');
const {memory, crc32_init_table: init, crc32_update: update} =
    new WebAssembly.Instance(mod).exports;
"""


RUNNER = r"""
const table = Buffer.from(config.table, 'base64');
const input = Buffer.from(config.input, 'base64');
let checks = 0, streams = 0, inits = 0;
function check(ok, message) {
  if (!ok) throw Error(message);
}
function reserve(n) {
  if (memory.buffer.byteLength < n)
    memory.grow(Math.ceil((n - memory.buffer.byteLength) / 65536));
  return Buffer.from(memory.buffer);
}
for (const first of [true, false]) {
  const src = first ? 32 : 8288;
  const ptr = first ? src + input.length + 31 : 21;
  const bytes = reserve(Math.max(ptr + 8230, src + input.length) + 64);
  for (const size of [0, 1, 4096, 8191, 8192, 8229]) {
    bytes.fill(0x5a);
    bytes.fill(0xaa, ptr, ptr + size);
    bytes.writeUInt32LE(size, ptr - 4);
    bytes.writeUInt32LE(input.length, src - 4);
    input.copy(bytes, src);
    const expected = Buffer.from(bytes);
    if (size >= 8192) table.copy(expected, ptr);
    check(init(ptr) === (size < 8192 ? -4 : 0), 'init status ' + size);
    check(bytes.equals(expected), 'init table or canary ' + size);
    ++inits;
  }
  const saved = Buffer.from(bytes);
  function run(c, off, n) {
    const v = update(c, src, off, n, ptr) >>> 0;
    check(bytes.equals(saved), 'write on update ' + [first, c, off, n]);
    ++checks;
    return v;
  }
  for (const [off, n, seed, expected, split, left] of config.cases) {
    const full = run(seed, off, n);
    check(full === expected, 'checksum ' + [first, off, n, seed, full, expected]);
    const a = run(seed, off, split);
    check(a === left && run(a, off + split, n - split) === full,
          'stream ' + [first, off, n, split, seed]);
    ++streams;
  }
}
console.log(JSON.stringify({node: process.version, inits, checks, streams}));
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, default=WASM)
    args = parser.parse_args()
    rng = random.Random(0xedb88320)
    data = rng.randbytes(262144 + 32)
    cases = []
    for off in range(16):
        for n in [*range(129), 1024, 65536, 262144]:
            part = memoryview(data)[off:off+n]
            for seed in [0, 0xffffffff, 0x80000000, 0xcbf43926, rng.getrandbits(32)]:
                split = rng.randrange(n + 1)
                cases.append([off, n, seed, zlib.crc32(part, seed), split,
                              zlib.crc32(part[:split], seed)])
    # End-of-buffer and exact full-buffer reads as well as interior slices.
    for off in (0, len(data)):
        cases.append([off, len(data)-off, 0, zlib.crc32(data[off:]), 0, 0])
    print(node_run(args.wasm.read_bytes(), RUNNER, input=b64(data), cases=cases,
                   table=b64(b"".join(reference_table()))))


if __name__ == "__main__":
    main()

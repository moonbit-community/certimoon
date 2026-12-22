"""Measure the release Wasm on Node 22, with Python zlib.crc32 for context."""

import argparse
import hashlib
from pathlib import Path
import statistics
import time
import zlib

from crc32_differential import WASM, node_run


SIZES = (32, 1024, 82956, 262144, 4194304)
RUNNER = r"""
const {sizes, sums, samples, batch} = config;
const tab = 16384, src = 32768, largest = Math.max(...sizes);
// Separate pre-dirtied workspaces keep initialization independent of
// table reuse. Touch pages and write object headers outside the timer.
const cold = src + largest + 64, stride = 8256, count = 5000;
memory.grow(Math.ceil((cold + stride * count - memory.buffer.byteLength) / 65536));
const bytes = Buffer.from(memory.buffer);
bytes.writeUInt32LE(8192, tab - 4);
bytes.writeUInt32LE(largest, src - 4);
for (let i = 0; i < largest; ++i) bytes[src+i] = i & 255;
function initialize(n) {
  bytes.fill(0xaa, cold - 4, cold + stride * n);
  for (let i = 0; i < n; ++i) bytes.writeUInt32LE(8192, cold + stride * i - 4);
  const start = process.hrtime.bigint();
  for (let i = 0; i < n; ++i)
    if (init(cold + stride * i) !== 0) throw Error('init');
  return Number(process.hrtime.bigint() - start) / n / 1000;
}
initialize(2000);
const latency = Array.from({length: samples}, () => initialize(count));
if (init(tab) !== 0) throw Error('warm table');
const speeds = sizes.map((size, j) => {
  const n = Math.ceil(batch / size);
  const expected = sums[j] | 0;
  function run(count) {
    const start = process.hrtime.bigint();
    for (let i = 0; i < count; ++i)
      if (update(0, src, 0, size, tab) !== expected) throw Error('checksum');
    return count * size / Number(process.hrtime.bigint() - start);
  }
  run(n);
  return Array.from({length: samples}, () => run(n));
});
console.log(JSON.stringify({node: process.version, arch: process.arch, latency, speeds}));
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, default=WASM)
    parser.add_argument("--samples", type=int, default=9)
    parser.add_argument("--batch-mib", type=int, default=32)
    args = parser.parse_args()
    if min(args.samples, args.batch_mib) < 1:
        parser.error("positive samples and batch size required")
    batch = args.batch_mib * 2**20
    data = bytes(range(256)) * (max(SIZES) // 256)
    binary = args.wasm.read_bytes()
    result = node_run(binary, RUNNER, sizes=SIZES, batch=batch, samples=args.samples,
                      sums=[zlib.crc32(data[:n]) for n in SIZES])
    print(f"Node {result['node']} {result['arch']}, {len(binary)} bytes, "
          f"SHA-256 {hashlib.sha256(binary).hexdigest()}")
    print(f"Cold table initialization {statistics.median(result['latency']):.3f} µs")
    print("Bytes | Node Wasm GB/s | Python zlib GB/s")
    failed = []
    for size, speeds in zip(SIZES, result["speeds"]):
        payload = data[:size]
        runs = (batch + size - 1) // size
        reference = []
        for _ in range(args.samples):
            start = time.perf_counter_ns()
            for _ in range(runs):
                zlib.crc32(payload)
            reference.append(size * runs / (time.perf_counter_ns() - start))
        speed = statistics.median(speeds)
        print(f"{size:,} | {speed:.3f} | {statistics.median(reference):.3f}")
        if size >= 82956 and speed < 2.2:
            failed.append(size)
    if failed:
        raise SystemExit(f"below 2.2 GB/s at {failed}")


if __name__ == "__main__":
    main()

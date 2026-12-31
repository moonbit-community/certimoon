"""Benchmark the release gzip decoder on Node 22, with Python gzip for context."""
import argparse
import gzip
import hashlib
import json
import platform
import statistics
import subprocess
import time
import zlib
from pathlib import Path

from differential.crc32 import reference_table
from differential.gzip import WASM, frame, header
from wasm_harness import b64, expose_memory
from zlib_bench import corpora


def inputs():
    members = []
    for name, data, zstream in corpora():
        stream = frame(data, zstream[2:-4], header())
        members.append((data, stream))
        yield name, data, stream
    yield "concatenated", *(b"".join(parts) for parts in zip(*members))


RUNNER = r"""
const config = JSON.parse(require("fs").readFileSync(0));
if (process.versions.node.split(".")[0] !== "22") throw Error("use Node.js v22");
const mod = new WebAssembly.Module(Buffer.from(config.binary, "base64"));
const {memory, gzip_inflate} = new WebAssembly.Instance(mod).exports;
const speeds = [];
for (const [raw, stream] of config.cases) {
  const data = Buffer.from(raw, "base64"), input = Buffer.from(stream, "base64");
  const table = 16384, work = table + 8200, src = work + 4104;
  const dst = (src + input.length + 15) & ~7, end = dst + data.length;
  if (end > memory.buffer.byteLength)
    memory.grow(Math.ceil((end - memory.buffer.byteLength) / 65536));
  const bytes = Buffer.from(memory.buffer);
  bytes.writeUInt32LE(8192, table - 4);
  bytes.writeUInt32LE(4096, work - 4);
  bytes.writeUInt32LE(input.length, src - 4);
  bytes.writeUInt32LE(data.length, dst - 4);
  Buffer.from(config.table, "base64").copy(bytes, table);
  input.copy(bytes, src);
  const runs = Math.ceil(config.batch / data.length);
  function measure(n) {
    const start = process.hrtime.bigint();
    for (let i = 0; i < n; ++i)
      if (gzip_inflate(src, dst, table, work) !== data.length) throw Error("inflate failed");
    const elapsed = Number(process.hrtime.bigint() - start);
    if (!bytes.subarray(dst, end).equals(data) || bytes.readUInt32LE(work) !== input.length ||
        bytes.readUInt32LE(work+4) !== input.readUInt32LE(input.length-8) ||
        bytes.readUInt32LE(work+8) !== input.readUInt32LE(input.length-4)) throw Error("bad output");
    return n * data.length * 1000 / elapsed;
  }
  measure(Math.max(runs, 128));
  speeds.push(Array.from({length:config.samples}, () => measure(runs)));
}
console.log(JSON.stringify({node:process.version, v8:process.versions.v8, speeds}));
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, default=WASM)
    parser.add_argument("--samples", type=int, default=7)
    parser.add_argument("--batch-mib", type=int, default=16)
    args = parser.parse_args()
    if min(args.samples, args.batch_mib) < 1:
        parser.error("positive samples and batch size required")
    batch = args.batch_mib * 2**20
    binary = args.wasm.read_bytes()
    cases = list(inputs())
    request = dict(binary=b64(expose_memory(binary)), table=b64(b"".join(reference_table())),
                   cases=[[b64(x), b64(z)] for _, x, z in cases], samples=args.samples, batch=batch)
    result = json.loads(subprocess.check_output(["node", "-e", RUNNER],
                                               input=json.dumps(request), text=True))
    print("Wasm SHA-256", hashlib.sha256(binary).hexdigest())
    print(f"Node {result['node']} V8 {result['v8']} Python {platform.python_version()} "
          f"zlib {zlib.ZLIB_RUNTIME_VERSION} {platform.system()} {platform.machine()}")
    print(f"Median MB/s, {args.samples} samples of >= {args.batch_mib} MiB, decoded bytes")
    print("corpus            raw    gzip   Python     Wasm")
    for (name, data, stream), speeds in zip(cases, result["speeds"]):
        assert gzip.decompress(stream) == data
        runs = -(-batch // len(data))
        timings = []
        for _ in range(args.samples):
            start = time.perf_counter_ns()
            for _ in range(runs):
                gzip.decompress(stream)
            timings.append(runs * len(data) * 1000 / (time.perf_counter_ns() - start))
        print(f"{name:13} {len(data):7} {len(stream):7} "
              f"{statistics.median(timings):8.2f} {statistics.median(speeds):8.2f}")


if __name__ == "__main__":
    main()

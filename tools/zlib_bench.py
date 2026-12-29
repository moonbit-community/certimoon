"""Time the release zlib_inflate export on Node 22 and Python's zlib.

Run with python3 -B tools/zlib_bench.py after building binverify/zlib.
Pass --baseline path/to/previous.wasm to alternate measurements on the same inputs.
"""

import argparse
import hashlib
import json
from pathlib import Path
import statistics
import subprocess
import time
import zlib

from zlib_differential import b64, expose_memory


ROOT = Path(__file__).resolve().parents[1]
WASM = ROOT / "_build/wasm/release/build/moonbit-community/certimoon/binverify/zlib/zlib.wasm"


def corpora(text_path=None):
    text = (text_path.read_bytes() if text_path else
            (ROOT / "README.md").read_bytes() + (ROOT / "zlib.wasm/PLAN.md").read_bytes())
    repetitive = (b"A" * 16384 + b"abcd1234" * 2048) * 8
    for name, data in (("text", text), ("repetitive", repetitive)):
        stream = zlib.compress(data, 6)
        assert stream[2] & 6 == 4
        yield name, data, stream

    enc = zlib.compressobj(level=6, strategy=zlib.Z_FIXED)
    parts = [text[i:i+8192] for i in range(0, len(text), 8192)]
    stream = b"".join(enc.compress(part) + enc.flush(zlib.Z_BLOCK)
                      for part in parts[:-1]) + enc.compress(parts[-1]) + enc.flush()
    assert stream[2] & 7 == 2
    yield "fixed", text, stream
    stored = bytes(range(256)) * 1024
    yield "stored", stored, zlib.compress(stored, 0)


RUNNER = r"""
const {modules, cases, samples, batch} = JSON.parse(require("fs").readFileSync(0));
if (process.versions.node.split('.')[0] !== '22') throw Error("use Node.js v22");
const engines = modules.map(binary => {
  const mod = new WebAssembly.Module(Buffer.from(binary, "base64"));
  return new WebAssembly.Instance(mod).exports;
});
const results = [];
for (const {raw, stream} of cases) {
  const data = Buffer.from(raw, "base64"), input = Buffer.from(stream, "base64");
  const src = 16384, dst = (src + input.length + 15) & ~7;
  const work = (dst + data.length + 15) & ~7;
  const runs = Math.ceil(batch / data.length);
  const measure = engines.map(({memory, zlib_inflate}) => {
    const end = work + 4096;
    if (memory.buffer.byteLength < end)
      memory.grow(Math.ceil((end - memory.buffer.byteLength) / 65536));
    const bytes = Buffer.from(memory.buffer);
    input.copy(bytes, src);
    bytes.writeUInt32LE(input.length, src - 4);
    bytes.writeUInt32LE(data.length, dst - 4);
    bytes.writeUInt32LE(4096, work - 4);
    bytes.fill(0xaa, work, end);
    function run(n) {
      const start = process.hrtime.bigint();
      for (let i = 0; i < n; ++i)
        if (zlib_inflate(src, dst, work) !== data.length) throw Error("inflate failed");
      const elapsed = Number(process.hrtime.bigint() - start);
      if (!bytes.subarray(dst, dst + data.length).equals(data) ||
          bytes.readUInt32LE(work) !== input.length ||
          bytes.readUInt32LE(work + 4) !== input.readUInt32BE(input.length - 4))
        throw Error("incorrect output or metadata");
      return n * data.length * 1000 / elapsed;
    }
    run(1);
    run(Math.max(128, runs));
    return () => run(runs);
  });
  const times = engines.map(() => []);
  for (let i = 0; i < samples; ++i)
    for (let j = 0; j < engines.length; ++j) {
      const k = (i + j) % engines.length;
      times[k].push(measure[k]());
    }
  results.push(times);
}
console.log(JSON.stringify({node: process.version, v8: process.versions.v8, results}));
"""


def reference(data, stream, runs, samples):
    assert zlib.decompress(stream) == data
    speeds = []
    for _ in range(samples):
        start = time.perf_counter_ns()
        for _ in range(runs):
            zlib.decompress(stream)
        speeds.append(runs * len(data) * 1000 / (time.perf_counter_ns() - start))
    return statistics.median(speeds)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, default=WASM)
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--text", type=Path, help="saved README.md + zlib/PLAN.md corpus")
    parser.add_argument("--samples", type=int, default=7)
    parser.add_argument("--batch-mib", type=int, default=16)
    args = parser.parse_args()
    if min(args.samples, args.batch_mib) < 1:
        parser.error("sample and batch sizes must be positive")
    batch = args.batch_mib * 2**20
    modules = []
    for name, path in (("baseline", args.baseline), ("wasm", args.wasm)):
        if path:
            binary = path.read_bytes()
            print(name, hashlib.sha256(binary).hexdigest(), flush=True)
            modules.append(b64(expose_memory(binary)))
    inputs = list(corpora(args.text))
    request = dict(modules=modules, samples=args.samples, batch=batch,
                   cases=[dict(raw=b64(data), stream=b64(stream)) for _, data, stream in inputs])
    report = json.loads(subprocess.check_output(["node", "-e", RUNNER],
                                               input=json.dumps(request), text=True))
    print(f"Node {report['node']} V8 {report['v8']} Python zlib {zlib.ZLIB_RUNTIME_VERSION}")
    print(f"Median MB/s, {args.samples} samples of >= {args.batch_mib} MiB, decoded bytes")
    print("corpus          raw   zlib   Python  " +
          ("baseline     Wasm  speedup   paired" if args.baseline else "    Wasm"))
    paired = []
    for (name, data, stream), times in zip(inputs, report["results"]):
        ref = reference(data, stream, -(-batch // len(data)), args.samples)
        speeds = list(map(statistics.median, times))
        ratio = f" {speeds[1]/speeds[0]:7.3f}x" if args.baseline else ""
        if args.baseline:
            paired.append(statistics.median(new / old for old, new in zip(*times)))
            ratio += f" {paired[-1]:7.3f}x"
        print(f"{name:12} {len(data):6} {len(stream):6} {ref:8.2f}  " +
              " ".join(f"{s:8.2f}" for s in speeds) + ratio)
    if paired:
        print(f"Geometric mean of median paired ratios: {statistics.geometric_mean(paired):.4f}x")


if __name__ == "__main__":
    main()

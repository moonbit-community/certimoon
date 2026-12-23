"""Benchmark one-shot Store, Fast and Standard on the same payloads as Python zlib."""
import gzip
import hashlib
import json
import platform
import random
import statistics
import subprocess
import sys
import timeit
import zlib

from deflate_differential import ROOT, WASM, b64, expose_memory, reference_table

RUN = r"""
const cfg = JSON.parse(require("fs").readFileSync(0));
if (process.versions.node.split(".")[0] !== "22") throw Error("use Node.js v22");
const {memory,deflate_raw,zlib_deflate,gzip_deflate} = new WebAssembly.Instance(
  new WebAssembly.Module(Buffer.from(cfg.binary,"base64"))).exports;
const rows=[];
for (const [payload,reps] of cfg.runs) {
  const data=Buffer.from(payload,"base64"), n=data.length;
  const t=16384,w=t+8208,d=w+360528,s=d+16,o=s+n+16;
  const bound=n+5*Math.max(1,Math.ceil(n/32768));
  const extra=o+bound+18-memory.buffer.byteLength;
  if (extra>0) memory.grow(Math.ceil(extra/65536));
  const b=Buffer.from(memory.buffer);
  Buffer.from(cfg.table,"base64").copy(b,t);
  data.copy(b,s);
  b.writeUInt32LE(8192,t-4);
  b.writeUInt32LE(0,d-4);
  b.writeUInt32LE(n,s-4);
  const row=[];
  for (const mode of [0,1,2]) {
    b.writeUInt32LE([64,196672,360512][mode],w-4);
    for (const [call,f] of [[()=>deflate_raw(s,o,mode,d,0,w),0],
                            [()=>zlib_deflate(s,o,mode,d,0,w),6],
                            [()=>gzip_deflate(s,o,mode,t,w),18]]) {
      b.writeUInt32LE(bound+f,o-4);
      const size=call();
      if (size<=0 || size>bound+f || (!mode && size!==bound+f)) throw Error("size");
      function sample() {
        let sum=0;
        const start=process.hrtime.bigint();
        for (let j=0;j<reps;j++) sum+=call();
        const dt=Number(process.hrtime.bigint()-start)/reps;
        if (sum!==size*reps) throw Error("status");
        return dt;
      }
      sample();
      row.push([size,Array.from({length:7},sample).sort((a,b)=>a-b)[3]]);
    }
  }
  rows.push(row);
}
console.log(JSON.stringify({version:process.version,cpu:require("os").cpus()[0].model,rows}));
"""


def corpora():
    rng = random.Random(1951)
    code = b"\n".join(p.read_bytes() for p in sorted((ROOT / "compressspec").glob("spec_*.mbt")))
    page = rng.randbytes(32768)
    return [("Source", code), ("Repetitive", b"abcde" * 52428),
            ("Random", rng.randbytes(256 * 1024)), ("Repeated pages", page * 8)]


def main():
    binary = WASM.read_bytes()
    samples = corpora()
    runs = [(b64(data), max(8, 2**21 // len(data))) for _, data in samples]
    config = dict(binary=b64(expose_memory(binary)), table=b64(b"".join(reference_table())), runs=runs)
    bench = json.loads(subprocess.check_output(["node", "-e", RUN], input=json.dumps(config).encode()))
    print("# M17 DEFLATE throughput and output size\n")
    print(f"Node.js {bench['version']} on {bench['cpu']} ({platform.system()}, {platform.machine()}). "
          f"Python {sys.version.split()[0]} uses zlib {zlib.ZLIB_RUNTIME_VERSION}.\n")
    print(f"Release `deflate.wasm` SHA-256 `{hashlib.sha256(binary).hexdigest()}`.\n")
    print("## Raw DEFLATE comparison\n")
    print("| Corpus | Fast bytes | Standard bytes | Size reduction | Fast MiB/s | Standard MiB/s |")
    print("|---|---:|---:|---:|---:|---:|")
    for (name, data), row in zip(samples, bench["rows"]):
        (fast, fast_ns), (standard, std_ns) = row[3], row[6]
        rate = len(data) * 1e9 / 2**20
        print(f"| {name} | {fast:,} | {standard:,} | {1-standard/fast:.2%} | "
              f"{rate/fast_ns:,.1f} | {rate/std_ns:,.1f} |")
    print("\nStandard builds and validates a tree for each block. When fixed or stored "
          "wins, Standard repeats the Fast scan before writing that block.\n")
    print("Throughput is the median input MiB/s of seven batches. Each Wasm call reuses "
          "preallocated buffers sized at the stored bound and an initialized CRC table. "
          "A warm-up batch precedes timing. Python allocates its output on each call. "
          "The ratio is compressed bytes divided by input bytes, including framing.\n")
    print("Source joins the sorted `compressspec/spec_*.mbt` files with newlines. "
          "Repetitive cycles through `abcde`. Random is 256 KiB of pseudorandom bytes. "
          "Repeated pages copies a single pseudorandom 32 KiB page eight times to exercise "
          "the maximum match distance. The random seed is 1951.")
    for (name, data), (_, reps), row in zip(samples, runs, bench["rows"]):
        n = len(data)
        print(f"\n## {name} ({n:,} bytes, {reps} calls per batch)\n")
        print("| Encoder | MiB/s | Output bytes | Ratio |")
        print("|---|---:|---:|---:|")
        labels = [f"Wasm {mode} {fmt}" for mode in ("Store", "Fast", "Standard") for fmt in ("raw", "zlib", "gzip")]
        for fn in (zlib.compress, gzip.compress):
            for level in (0, 1, 6):
                labels.append(f"Python {fn.__module__} -{level}")
                size = len(fn(data, level))
                durations = timeit.repeat(lambda: fn(data, level), number=reps, repeat=7)
                row.append((size, statistics.median(durations)*1e9/reps))
        for label, (size, ns) in zip(labels, row):
            print(f"| {label} | {n * 1e9 / (2**20 * ns):,.1f} | {size:,} | {size/n:.2%} |")
    print("\nReproduce from the repository root with Node.js v22 on PATH.\n")
    print("```sh\nmoon build binverify/deflate --target wasm --release\n"
          "python3 -B tools/deflate_bench.py\n```")


if __name__ == "__main__":
    main()

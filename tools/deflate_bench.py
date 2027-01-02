"""Benchmark one-shot Store, Fast and Standard on the same payloads as Python zlib."""
import gzip
import hashlib
import json
from pathlib import Path
import platform
import random
import statistics
import subprocess
import sys
import tempfile
import timeit
import zlib

from differential.crc32 import reference_table
from wasm_harness import BUILD_EXPORTS as BUILD, ROOT, b64, expose_memory, wasm_path

WASM = wasm_path("deflate")

WASM_LABELS = [f"Wasm {mode} {fmt}" for mode in ("Store", "Fast", "Standard")
               for fmt in ("raw", "zlib", "gzip")]

RUN = r"""
const cfg = JSON.parse(require("fs").readFileSync(0));
const {inflateRawSync,inflateSync,gunzipSync}=require("node:zlib");
if (process.versions.node.split(".")[0] !== "22") throw Error("use Node.js v22");
const {memory,deflate_raw,zlib_deflate,gzip_deflate} = new WebAssembly.Instance(
  new WebAssembly.Module(Buffer.from(cfg.binary,"base64"))).exports;
const core=cfg.core && new WebAssembly.Module(Buffer.from(cfg.core,"base64"));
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
    for (const [call,f,decode] of [[()=>deflate_raw(s,o,mode,d,0,w),0,inflateRawSync],
                                   [()=>zlib_deflate(s,o,mode,d,0,w),6,inflateSync],
                                   [()=>gzip_deflate(s,o,mode,t,w),18,gunzipSync]]) {
      b.writeUInt32LE(bound+f,o-4);
      const size=call();
      if (size<=0 || size>bound+f || (!mode && size!==bound+f)) throw Error("size");
      if (!decode(b.subarray(o,o+size)).equals(data)) throw Error("round trip");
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
  if (core) {
    const cc=new WebAssembly.Instance(core).exports;
    const ptr=cc.allocate(n);
    data.copy(Buffer.from(cc.memory.buffer),ptr);
    const size=cc.encode(ptr,6);
    const sample=()=>{
      let sum=0;
      const start=process.hrtime.bigint();
      for (let j=0;j<reps;j++) sum+=cc.encode(ptr,6);
      const dt=Number(process.hrtime.bigint()-start)/reps;
      if (size<=0 || sum!==size*reps) throw Error("core/compress");
      return dt;
    };
    sample();
    row.push([size,Array.from({length:7},sample).sort((a,b)=>a-b)[3]]);
  }
  rows.push(row);
}
console.log(JSON.stringify({version:process.version,cpu:require("os").cpus()[0].model,rows}));
"""


def core_codec():
    """Build a separate release module with the installed core library."""
    home = Path.home() / ".moon"
    if not (home / "lib/core/compress/zlib").is_dir():
        return None
    with tempfile.TemporaryDirectory() as sandbox:
        root = Path(sandbox)
        (root / "moon.mod").write_text('name = "bench/corecodec"\n')
        (root / "moon.pkg").write_text('''pkgtype(kind: "foreign_library")
import { "moonbitlang/core/compress/zlib" }
options("allow-experimental-packages": ["moonbitlang/core/compress/zlib"])
''')
        (root / "bench.mbt").write_text('''///|
#export_name("allocate")
pub fn allocate(n : Int) -> Bytes {
  Bytes::make(n, b'0')
}

///|
#export_name("encode")
#borrow(data)
pub fn encode(data : Bytes, level : Int) -> Int {
  @zlib.compress(data, strategy=Standard(level~)).length()
}
''')
        subprocess.run(["moon", "build", "--target", "wasm", "--release"],
                       cwd=root, check=True, stdout=subprocess.DEVNULL)
        return b64(expose_memory((root / "_build/wasm/release/build/corecodec.wasm").read_bytes()))


def corpora():
    def join(paths):
        return b"\n".join(p.read_bytes() for p in paths)

    rng = random.Random(1951)
    page = rng.randbytes(32768)
    return [
        ("MoonBit", join(sorted((ROOT / "zlibproof/spec").glob("*.mbt")))),
        ("Python", join(sorted((ROOT / "tools").glob("*.py")))[:200 * 1024]),
        ("Documentation", join([ROOT / "README.md", ROOT / "zlib.wasm/PLAN.md",
                                ROOT / "zlib.wasm/PLAN_V2.md", *sorted((ROOT / "zlib.wasm/exports").glob("*/README.md"))])),
        ("Theory JSON", join(ROOT / pkg / "__snapshot__/theory.json"
                             for pkg in ("zlibproof/spec", "zlibproof/crc32"))),
        ("Wasm", b"".join((BUILD / pkg / f"{pkg}.wasm").read_bytes()
                          for pkg in ("deflate", "flate", "zlib", "gzip", "crc32"))),
        ("Repetitive", b"abcde" * 52428),
        ("Repeated pages", page * 8),
        ("Random", rng.randbytes(256 * 1024)),
    ]


def raw_deflate(data, level):
    encoder = zlib.compressobj(level, wbits=-15)
    return encoder.compress(data) + encoder.flush()


def ratio_gate(samples, rows):
    def show(label, counts):
        n, std, ref = counts
        print(f"| {label} | {n:,} | {std:,} | {ref:,} | {std/ref-1:+.2%} |")

    print("## Standard zlib versus Python zlib -6\n")
    print("| Corpus | Input bytes | Standard bytes | zlib -6 bytes | Difference |")
    print("|---|---:|---:|---:|---:|")
    totals = [0, 0, 0]
    failed = []
    for (name, data), row in zip(samples, rows, strict=True):
        sizes = [len(data), row[WASM_LABELS.index("Wasm Standard zlib")][0], len(zlib.compress(data, 6))]
        totals = [x+y for x, y in zip(totals, sizes)]
        show(name, sizes)
        for last, label in [("Wasm", "Real world"), ("Repetitive", "Representative"),
                            ("Repeated pages", "All compressible"), ("Random", "Full suite")]:
            if name == last:
                show(f"**{label}**", totals)
                if 100*totals[1] > 105*totals[2]:
                    failed.append(label)
    print("\nEach aggregate sums bytes through the preceding row, counting each input once. "
          "Representative includes the five real-world inputs and repetitive data. "
          "All compressible adds the maximum-distance workload. The full suite also includes random data. "
          "The gate compares the integer totals before rounding.\n")
    if failed:
        raise SystemExit("5% size gate failed for " + ", ".join(failed))
    print("**PASS** — Standard stays within the 5% ceiling on all four aggregates.\n")


def main():
    binary = WASM.read_bytes()
    samples = corpora()
    runs = [(b64(data), max(8, 2**21 // len(data))) for _, data in samples]
    core = core_codec()
    config = dict(core=core, binary=b64(expose_memory(binary)), table=b64(b"".join(reference_table())), runs=runs)
    bench = json.loads(subprocess.check_output(["node", "-e", RUN], input=json.dumps(config).encode()))
    print("# M18 DEFLATE throughput and output size\n")
    print(f"Node.js {bench['version']} on {bench['cpu']} ({platform.system()}, {platform.machine()}). "
          f"Python {sys.version.split()[0]} uses zlib {zlib.ZLIB_RUNTIME_VERSION}.\n")
    print(f"Release `deflate.wasm` SHA-256 `{hashlib.sha256(binary).hexdigest()}`.\n")
    ratio_gate(samples, bench["rows"])
    print("## Raw DEFLATE comparison\n")
    print("| Corpus | Fast bytes | Standard bytes | Size reduction | Fast MiB/s | Standard MiB/s |")
    print("|---|---:|---:|---:|---:|---:|")
    for (name, data), row in zip(samples, bench["rows"]):
        fast, fast_ns = row[WASM_LABELS.index("Wasm Fast raw")]
        standard, std_ns = row[WASM_LABELS.index("Wasm Standard raw")]
        rate = len(data) * 1e9 / 2**20
        print(f"| {name} | {fast:,} | {standard:,} | {1-standard/fast:.2%} | "
              f"{rate/fast_ns:,.1f} | {rate/std_ns:,.1f} |")
    print("\nStandard indexes all trigrams and searches at most 64 links per position. "
          "It stops at 128 matched bytes, drops three-byte matches beyond distance 4,096, "
          "and tries one byte of lookahead for matches shorter than 32. "
          "Fixed and stored fallback reuse the scan and its price.\n")
    print("The installed `moonbitlang/core/compress/zlib` runs its allocating one-shot "
          "`compress` with `Standard(level=6)` in a separate release Wasm instance.\n"
          if core else "The local MoonBit installation has no core/compress/zlib package.\n")
    print("Throughput is the median input MiB/s of seven batches. Each Certimoon call reuses "
          "preallocated buffers sized at the stored bound and an initialized CRC table. "
          "Node decodes each Certimoon output before timing. A warm-up batch precedes timing. "
          "Python allocates its output on each call. "
          "The ratio is compressed bytes divided by input bytes, including framing.\n")
    print("MoonBit joins sorted `compressspec/*.mbt`. Python takes the first 200 KiB of sorted "
          "`tools/*.py`. Documentation joins the root README, both zlib plans and sorted "
          "`zlib.wasm/exports/*/README.md`. Theory JSON joins the compressspec and crc32proof theory snapshots. "
          "Text files use newline separators. Wasm concatenates the deflate, flate, zlib, gzip and crc32 release binaries. "
          "Repetitive cycles through `abcde`. Random is 256 KiB of pseudorandom bytes. "
          "Repeated pages copies a single pseudorandom 32 KiB page eight times to exercise "
          "the maximum match distance. The random seed is 1951.")
    for (name, data), (_, reps), row in zip(samples, runs, bench["rows"]):
        n = len(data)
        print(f"\n## {name} ({n:,} bytes, {reps} calls per batch)\n")
        print("| Encoder | MiB/s | Output bytes | Ratio |")
        print("|---|---:|---:|---:|")
        labels = WASM_LABELS.copy()
        if core:
            labels.append("MoonBit core zlib -6")
        for fmt, fn in (("raw", raw_deflate), ("zlib", zlib.compress), ("gzip", gzip.compress)):
            for level in (0, 1, 6):
                labels.append(f"Python {fmt} -{level}")
                size = len(fn(data, level))
                durations = timeit.repeat(lambda: fn(data, level), number=reps, repeat=7)
                row.append((size, statistics.median(durations)*1e9/reps))
        for label, (size, ns) in zip(labels, row, strict=True):
            print(f"| {label} | {n * 1e9 / (2**20 * ns):,.1f} | {size:,} | {size/n:.2%} |")
    print("\nReproduce from the repository root with Node.js v22 on PATH.\n")
    print("```sh\nfor p in deflate flate zlib gzip crc32; do moon build zlib.wasm/exports/$p --target wasm --release; done\n"
          "python3 -B tools/deflate_bench.py\n```")


if __name__ == "__main__":
    main()

"""Reproduce the stored encoder measurements with the audited release Wasm."""
import gzip
import hashlib
import json
import platform
import statistics
import subprocess
import sys
import timeit
import zlib

from deflate_differential import WASM, b64, expose_memory, reference_table

SIZES = (32, 1024, 83 * 1024, 256 * 1024, 1024 * 1024)
RUN = r"""
const cfg = JSON.parse(require("fs").readFileSync(0));
if (process.versions.node.split(".")[0] !== "22") throw Error("use Node.js v22");
const {memory,deflate_raw,zlib_deflate,gzip_deflate} = new WebAssembly.Instance(
  new WebAssembly.Module(Buffer.from(cfg.binary,"base64"))).exports;
memory.grow(36);
const b=Buffer.from(memory.buffer), t=16384,w=t+8208,d=w+80,s=d+16,o=s+1048592;
Buffer.from(cfg.table,"base64").copy(b,t);
b.writeUInt32LE(8192,t-4); b.writeUInt32LE(64,w-4); b.writeUInt32LE(0,d-4);
for (let i=0;i<1048576;i++) b[s+i]=(i*73+193)&255;
const rows=[];
for (const [n,reps] of cfg.runs) {
  b.writeUInt32LE(n,s-4);
  const size=n+5*Math.ceil(n/32768);
  const row=[];
  for (const [call,f] of [[()=>deflate_raw(s,o,0,d,0,w),0],
                          [()=>zlib_deflate(s,o,0,d,0,w),6],
                          [()=>gzip_deflate(s,o,0,t,w),18]]) {
    b.writeUInt32LE(size+f,o-4);
    let sum=0;
    function sample() {
      let a=process.hrtime.bigint();
      for (let j=0;j<reps;j++) sum+=call();
      return Number(process.hrtime.bigint()-a)/reps;
    }
    sample();
    row.push(Array.from({length:7},sample).sort((a,b)=>a-b)[3]);
    if(sum!==8*reps*(size+f)) throw Error("unexpected status");
  }
  rows.push(row);
}
console.log(JSON.stringify({version:process.version,cpu:require("os").cpus()[0].model,rows}));
"""


def main():
    binary = WASM.read_bytes()
    runs = [(n, max(32, min(250000, 16 * 1024 * 1024 // n))) for n in SIZES]
    config = dict(binary=b64(expose_memory(binary)), table=b64(b"".join(reference_table())), runs=runs)
    bench = json.loads(subprocess.check_output(["node", "-e", RUN], input=json.dumps(config).encode()))
    print("# M15 stored DEFLATE throughput\n")
    print(f"Node.js {bench['version']} on {bench['cpu']} ({platform.system()}, {platform.machine()}). "
          f"Python {sys.version.split()[0]} uses zlib {zlib.ZLIB_RUNTIME_VERSION}.\n")
    print(f"Release `deflate.wasm` SHA-256 `{hashlib.sha256(binary).hexdigest()}`.\n")
    print("Median input MiB/s over seven batches, after warming up the Wasm calls. "
          "Node reuses preallocated buffers at the exact bound and a prepared CRC table. "
          "The Python level-zero calls allocate their own output. Input byte i is "
          "`(73*i + 193) mod 256`. Both runtimes use the same batch sizes.\n")
    print("| Input | Calls/batch | Raw | Zlib | Gzip | Python zlib | Python gzip |")
    print("|---|---:|---:|---:|---:|---:|---:|")
    for (n, reps), row, label in zip(runs, bench["rows"], ["32 B", "1 KiB", "83 KiB", "256 KiB", "1 MiB"]):
        data = bytes((i * 73 + 193) & 255 for i in range(n))
        for fn in (zlib.compress, gzip.compress):
            durations = timeit.repeat(lambda: fn(data, 0), number=reps, repeat=7)
            row.append(statistics.median(durations) * 1e9 / reps)
        print(f"| {label} | {reps} | " + " | ".join(f"{n * 1e9 / (2**20 * ns):,.1f}" for ns in row) + " |")
    print("\nReproduce from the repository root with Node.js v22 on PATH.\n")
    print("```sh\nmoon build binverify/deflate --target wasm --release\n"
          "python3 -B tools/deflate_bench.py\n```")


if __name__ == "__main__":
    main()

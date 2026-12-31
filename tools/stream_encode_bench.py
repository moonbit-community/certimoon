"""Compare release Wasm throughput including per-stream initialization and Finish."""
import hashlib
import json
import platform
import random
import subprocess

from differential.stream_encode import TABLE, WASM
from wasm_harness import ROOT, b64, expose_memory, wasm_path

ONE = wasm_path("deflate")

REPORT = ROOT / "tools/benchmarks/stream-encode-m19.md"
RUN = r"""
const cfg=JSON.parse(require("node:fs").readFileSync(0));
if (process.versions.node.split(".")[0]!=="22") throw Error("use Node.js v22");
const load=s=>new WebAssembly.Instance(new WebAssembly.Module(Buffer.from(s,"base64"))).exports;
const a=load(cfg.one), b=load(cfg.stream), rows=[];
const w=16384, s=w+459120, t=w-8208, h=s-8;
function setup(api,n,data,mode,bound) {
  const end=s+n+16+bound;
  if (end>api.memory.buffer.byteLength)
    api.memory.grow(Math.ceil((end-api.memory.buffer.byteLength)/65536));
  const mem=Buffer.from(api.memory.buffer);
  Buffer.from(cfg.table,"base64").copy(mem,t);
  data.copy(mem,s);
  for (const [ptr,len] of [[s,n],[h,0],[t,8192],[s+n+16,bound],
        [w,[64,196672,360512][mode]+(api===a?0:98592)]]) mem.writeUInt32LE(len,ptr-4);
  return mem;
}
for (const [label,payload] of cfg.cases) {
  const data=Buffer.from(payload,"base64"),n=data.length,d=s+n+16;
  for (const f of [0,1,2]) for (const mode of [0,1,2]) {
    const bound=n+5*Math.ceil(n/32768)+[0,6,18][f];
    const m=setup(a,n,data,mode,bound), u=setup(b,n,data,mode,bound);
    const one=()=>f===2?a.gzip_deflate(s,d,mode,t,w):
        (f?a.zlib_deflate:a.deflate_raw)(s,d,mode,h,0,w);
    const size=one();
    if (size<1 || size>bound) throw Error("one-shot");
    const incremental=chunk=>()=>{
      if (b.deflate_init(w,f,mode,h,0)!==0) throw Error("init");
      let i=0,j=0;
      for (;;) {
        const len=Math.min(chunk,n-i),last=+(i+len===n);
        const rc=b.deflate_step(w,s,i,len,d,j,Math.min(chunk,bound-j),t,last);
        i+=u.readUInt32LE(w); j+=u.readUInt32LE(w+4);
        if (!rc) return j;
        if (rc!==1 && rc!==2) throw Error("step "+rc);
      }
    };
    const tests=[one,incremental(4096),incremental(32768)];
    for (const fn of tests.slice(1)) {
      if (fn()!==size || !m.subarray(d,d+size).equals(u.subarray(d,d+size))) throw Error("wire");
    }
    const samples=tests.map(()=>[]), reps=Math.ceil(4*1048576/n);
    for (let round=-1;round<7;round++) for (let i=0;i<3;i++) {
      const k=(i+round+3)%3,fn=tests[k],start=process.hrtime.bigint();
      let bytes=0;
      for(let j=0;j<reps;j++) bytes+=fn();
      const ns=Number(process.hrtime.bigint()-start);
      if (bytes!==reps*size) throw Error("size");
      if(round>=0) samples[k].push(n*reps*1e9/ns/1048576);
    }
    rows.push([label,["Raw","Zlib","Gzip"][f],["Store","Fast","Standard"][mode],size,
               ...samples.map(xs=>xs.sort((x,y)=>x-y)[3])]);
  }
}
console.log(JSON.stringify({cpu:require("os").cpus()[0].model,node:process.version,rows}));
"""


def main():
    text = (ROOT / "zlib.wasm/raw/deflate/deflate.wasm.mbt").read_bytes()
    n = 256 * 1024
    payloads = [("Source", (text * (1 + n // len(text)))[:n]),
                ("Random", random.Random(1951).randbytes(n))]
    cfg = dict(stream=b64(expose_memory(WASM.read_bytes())), one=b64(expose_memory(ONE.read_bytes())),
               table=b64(TABLE), cases=[(name, b64(data)) for name, data in payloads])
    result = json.loads(subprocess.check_output(["node", "-e", RUN], text=True, input=json.dumps(cfg)))
    lines = ["# M19 incremental encoder throughput", "",
             f"{result['cpu']} · {platform.system()} {platform.release()} · Node {result['node']}", "",
             "Throughput in MiB/s is the median of seven rotating 4 MiB batches after one warmup. "
             "Each 256 KiB stream includes initialization, checksums, block copies and Finish. "
             "Input and output slices have the indicated cap. Buffers and the CRC table are reused. "
             "Both streaming schedules must match the one-shot bytes before timing.", "",
             "Source repeats the block writer. Random uses Python seed 1951.", "",
             "| Input | Format | Mode | Output bytes | One-shot | 4 KiB | 32 KiB |",
             "| --- | --- | --- | ---: | ---: | ---: | ---: |"]
    for label, fmt, mode, size, one, small, large in result["rows"]:
        lines.append(f"| {label} | {fmt} | {mode} | {size:,} | {one:.1f} | {small:.1f} | {large:.1f} |")
    lines.extend(["", "Run \x60python3 -B tools/stream_encode_bench.py\x60 to regenerate this report.", ""])
    for binary in (WASM, ONE):
        lines.append(f"- {binary.name} SHA-256 \x60{hashlib.sha256(binary.read_bytes()).hexdigest()}\x60")
    report = "\n".join(lines) + "\n"
    REPORT.write_text(report)
    print(report, end="")


if __name__ == "__main__":
    main()

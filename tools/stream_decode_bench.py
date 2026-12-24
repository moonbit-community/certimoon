"""Paired Node 22 release Wasm raw inflate throughput, including initialization."""
import hashlib
import json
import platform
import random
import subprocess
import zlib

from stream_decode_differential import ONE, ROOT, WASM, b64, compress, expose_memory

REPORT = ROOT / "tools/benchmarks/stream-decode-m20.md"
RUN = r"""
const cfg=JSON.parse(require("node:fs").readFileSync(0));
if (process.versions.node.split(".")[0]!=="22") throw Error("use Node.js v22");
const load=s=>new WebAssembly.Instance(new WebAssembly.Module(Buffer.from(s,"base64"))).exports;
const one=load(cfg.one), stream=load(cfg.stream), rows=[];
const w=16384,s=w+40976,aux=w-16;
function setup(api,raw,d,n) {
  const end=d+n;
  if(end>api.memory.buffer.byteLength)
    api.memory.grow(Math.ceil((end-api.memory.buffer.byteLength)/65536));
  const mem=Buffer.from(api.memory.buffer);
  raw.copy(mem,s);
  for(const [ptr,len] of [[aux,0],[s,raw.length],[d,n],[w,api===one?4096:40960]])
    mem.writeUInt32LE(len,ptr-4);
  return mem;
}
for (const [label,wire,payload] of cfg.cases) {
  const raw=Buffer.from(wire,"base64"), data=Buffer.from(payload,"base64");
  const n=data.length,d=s+raw.length+16;
  const a=setup(one,raw,d,n),b=setup(stream,raw,d,n);
  const single=()=>one.flate_inflate(s,d,w);
  const incremental=chunk=>()=>{
    if(stream.inflate_init(w,0)!==0) throw Error("init");
    let i=0,j=0;
    for (;;) {
      const len=Math.min(chunk,raw.length-i);
      const rc=stream.inflate_step(w,s,i,len,d,j,Math.min(chunk,n-j),aux,0,aux,+(i+len===raw.length));
      i+=b.readUInt32LE(w); j+=b.readUInt32LE(w+4);
      if (!rc && i===raw.length) return j;
      if (rc!==1 && rc!==2) throw Error("step "+rc);
    }
  };
  const tests=[single,incremental(4096),incremental(32768)];
  for(const [i,fn] of tests.entries()) {
    if(fn()!==n || !(i?b:a).subarray(d,d+n).equals(data)) throw Error("output mismatch");
  }
  const samples=tests.map(()=>[]), reps=Math.ceil(4*1048576/n);
  for(let round=-1;round<7;round++) for(let i=0;i<3;i++) {
    const k=(i+round+3)%3,fn=tests[k],start=process.hrtime.bigint();
    let bytes=0;
    for(let j=0;j<reps;j++) bytes+=fn();
    const ns=Number(process.hrtime.bigint()-start);
    if(bytes!==reps*n) throw Error("size");
    if(round>=0) samples[k].push(bytes*1e9/ns/1048576);
  }
  rows.push([label,raw.length,...samples.map(xs=>xs.sort((x,y)=>x-y)[3])]);
}
console.log(JSON.stringify({cpu:require("os").cpus()[0].model,node:process.version,rows}));
"""


def main():
    source = (ROOT / "internal/inflate/inflate.wasm.mbt").read_bytes()
    n = 256 * 1024
    text = (source * (n // len(source) + 1))[:n]
    cases = [("Source", text, 6, 0), ("Fixed source", text, 6, zlib.Z_FIXED),
             ("Repetitive", b"A" * n, 6, 0),
             ("Random stored", random.Random(1951).randbytes(n), 0, 0)]
    cfg = dict(stream=b64(expose_memory(WASM.read_bytes())), one=b64(expose_memory(ONE.read_bytes())),
               cases=[(name, b64(compress(data, level, strategy)), b64(data))
                      for name, data, level, strategy in cases])
    result = json.loads(subprocess.check_output(["node", "-e", RUN], input=json.dumps(cfg), text=True))
    lines = ["# M20 incremental raw DEFLATE decoding", "",
             f"{result['cpu']} · {platform.system()} {platform.release()} · Node {result['node']}", "",
             "Each cell gives the median output MiB/s across seven rotating 4 MiB batches "
             "after warmup. Each 256 KiB stream includes initialization. Both input and "
             "output slices are capped at the indicated chunk size. The harness reuses "
             "memory and compares all three outputs with the original bytes before timing.", "",
             "Source repeats the inline-WAT one-shot decoder. Python zlib compresses at level 6 "
             "except for the seeded random corpus (seed 1951, level 0).", "",
             "| Corpus | Wire bytes | One-shot | 4 KiB | 32 KiB |",
             "| --- | ---: | ---: | ---: | ---: |"]
    for label, size, one, small, large in result["rows"]:
        lines.append(f"| {label} | {size:,} | {one:.1f} | {small:.1f} | {large:.1f} |")
    lines.extend(["", "Run `python3 -B tools/stream_decode_bench.py` to regenerate the report.", ""])
    for binary in (WASM, ONE):
        lines.append(f"- {binary.name} SHA-256 `{hashlib.sha256(binary.read_bytes()).hexdigest()}`")
    report = "\n".join(lines) + "\n"
    REPORT.write_text(report)
    print(report, end="")


if __name__ == "__main__":
    main()

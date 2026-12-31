"""Paired Node 22 release Wasm Raw/Zlib/Gzip incremental inflate throughput."""
import gzip
import hashlib
import json
import platform
import random
import subprocess
import zlib

from differential.stream_decode import CRC_WASM, ONE, WASM, compress
from wasm_harness import ROOT, b64, expose_memory, wasm_path

ZLIB_ONE = wasm_path("zlib")
GZIP_ONE = wasm_path("gzip")
REPORT = ROOT / "tools/benchmarks/stream-decode-m21.md"

RUN = r"""
const cfg=JSON.parse(require("node:fs").readFileSync(0));
if (process.versions.node.split(".")[0]!=="22") throw Error("use Node.js v22");
const load=s=>new WebAssembly.Instance(new WebAssembly.Module(Buffer.from(s,"base64"))).exports;
const oneRaw=load(cfg.oneRaw), oneZlib=load(cfg.oneZlib), oneGzip=load(cfg.oneGzip);
const crcMod=load(cfg.crc), stream=load(cfg.stream), rows=[];
const crcTable = (() => {
  const mem = Buffer.from(crcMod.memory.buffer), p = 16384;
  mem.writeUInt32LE(8192, p - 4);
  if (crcMod.crc32_init_table(p) !== 0) throw Error("crc init");
  return Buffer.from(mem.subarray(p, p + 8192));
})();
const w=16384, t=w+40976, s=t+8208, aux=w-16;
function setup(api,raw,d,n) {
  const end=d+n;
  if(end>api.memory.buffer.byteLength)
    api.memory.grow(Math.ceil((end-api.memory.buffer.byteLength)/65536));
  const mem=Buffer.from(api.memory.buffer);
  raw.copy(mem,s);
  crcTable.copy(mem,t);
  for(const [ptr,len] of [[aux,0],[t,8192],[s,raw.length],[d,n],[w,api===stream?40960:4096]])
    mem.writeUInt32LE(len,ptr-4);
  return mem;
}
for (const [fmt,label,wire,payload] of cfg.cases) {
  const raw=Buffer.from(wire,"base64"), data=Buffer.from(payload,"base64");
  const n=data.length, d=s+raw.length+16;
  const oneApi = fmt===0 ? oneRaw : fmt===1 ? oneZlib : oneGzip;
  const a=setup(oneApi,raw,d,n), b=setup(stream,raw,d,n);
  const single = fmt===0 ? ()=>oneRaw.flate_inflate(s,d,w)
               : fmt===1 ? ()=>oneZlib.zlib_inflate(s,d,w)
               : ()=>oneGzip.gzip_inflate_member(s,d,t,w);
  const incremental=chunk=>()=>{
    if(stream.inflate_init(w,fmt)!==0) throw Error("init");
    let i=0,j=0;
    for (;;) {
      const len=Math.min(chunk,raw.length-i);
      const rc=stream.inflate_step(w,s,i,len,d,j,Math.min(chunk,n-j),aux,0,t,+(i+len===raw.length));
      i+=b.readUInt32LE(w); j+=b.readUInt32LE(w+4);
      if (!rc && i===raw.length) return j;
      if (rc!==1 && rc!==2) throw Error("step "+rc);
    }
  };
  const tests=[single,incremental(4096),incremental(32768)];
  for(const [i,fn] of tests.entries()) {
    if(fn()!==n || !(i?b:a).subarray(d,d+n).equals(data)) throw Error("output mismatch "+fmt+" "+label);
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
  rows.push([fmt,label,raw.length,...samples.map(xs=>xs.sort((x,y)=>x-y)[3])]);
}
console.log(JSON.stringify({cpu:require("os").cpus()[0].model,node:process.version,rows}));
"""


def main():
    source = (ROOT / "zlib.wasm/raw/inflate/inflate.wasm.mbt").read_bytes()
    n = 256 * 1024
    text = (source * (n // len(source) + 1))[:n]
    rand = random.Random(1951).randbytes(n)
    corpora = [
        ("Source", text, 6, 0),
        ("Fixed source", text, 6, zlib.Z_FIXED),
        ("Repetitive", b"A" * n, 6, 0),
        ("Random stored", rand, 0, 0),
    ]
    cases = []
    for fmt, fmt_name in [(0, "Raw"), (1, "Zlib"), (2, "Gzip")]:
        for name, data, level, strategy in corpora:
            if fmt == 0:
                wire = compress(data, level, strategy)
            elif fmt == 1:
                enc = zlib.compressobj(level, wbits=15, strategy=strategy)
                wire = enc.compress(data) + enc.flush()
            else:
                enc = zlib.compressobj(level, wbits=31, strategy=strategy)
                wire = enc.compress(data) + enc.flush()
            cases.append((fmt, f"{fmt_name} / {name}", b64(wire), b64(data)))
    cfg = dict(
        stream=b64(expose_memory(WASM.read_bytes())),
        oneRaw=b64(expose_memory(ONE.read_bytes())),
        oneZlib=b64(expose_memory(ZLIB_ONE.read_bytes())),
        oneGzip=b64(expose_memory(GZIP_ONE.read_bytes())),
        crc=b64(expose_memory(CRC_WASM.read_bytes())),
        cases=cases,
    )
    result = json.loads(subprocess.check_output(["node", "-e", RUN], input=json.dumps(cfg), text=True))
    lines = ["# M21 incremental Raw / Zlib / Gzip decoding", "",
             f"{result['cpu']} · {platform.system()} {platform.release()} · Node {result['node']}", "",
             "Each cell gives the median output MiB/s across seven rotating 4 MiB batches "
             "after warmup. Each 256 KiB stream includes initialization. Both input and "
             "output slices are capped at the indicated chunk size. All outputs are "
             "compared byte-for-byte with the original payload before timing.", "",
             "| Format / Corpus | Wire bytes | One-shot | 4 KiB | 32 KiB |",
             "| --- | ---: | ---: | ---: | ---: |"]
    for _, label, size, one, small, large in result["rows"]:
        lines.append(f"| {label} | {size:,} | {one:.1f} | {small:.1f} | {large:.1f} |")
    lines.extend(["", "Run `python3 -B tools/stream_decode_bench.py` to regenerate the report.", ""])
    for binary in (WASM, ONE, ZLIB_ONE, GZIP_ONE):
        lines.append(f"- {binary.name} SHA-256 `{hashlib.sha256(binary.read_bytes()).hexdigest()}`")
    report = "\n".join(lines) + "\n"
    REPORT.write_text(report)
    print(report, end="")


if __name__ == "__main__":
    main()

"""Compare incremental raw inflate with Python zlib and the release flate kernel."""
from base64 import b64decode
from itertools import permutations
import json
from pathlib import Path
import random
import subprocess
import zlib

from flate_differential import EXTRA_DISTANCES
from zlib_differential import (ENCODE, b64, dynamic, dynamic_cases, expose_memory,
                               fixed_match, packed, stored_block)

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / "_build/wasm/release/build/moonbit-community/certimoon/binverify"
WASM = BUILD / "stream_decode/stream_decode.wasm"
ONE = BUILD / "flate/flate.wasm"


def compress(data, level=6, strategy=zlib.Z_DEFAULT_STRATEGY, seed=None):
    kw = {} if seed is None else {"zdict": seed}
    enc = zlib.compressobj(level, wbits=-15, strategy=strategy, **kw)
    return enc.compress(data) + enc.flush()


def inputs(rng):
    page = rng.randbytes(32768)
    text = (ROOT / "internal/inflate").glob("*.wasm.mbt")
    source = b"".join(p.read_bytes() for p in sorted(text))
    for label, data in [("empty", b""), ("byte", b"x"), ("short", b"hello world!"),
                        ("text", source), ("overlap", b"abac" * 32769),
                        ("pages", page * 3), ("random", rng.randbytes(65539))]:
        for level, strategy in [(0, 0), (6, zlib.Z_FIXED), (6, 0)]:
            yield label, compress(data, level, strategy), None, data
    # zlib's matcher cannot generate the full legal distance. Encode it directly.
    far = packed("110" + fixed_match(258, 32768) * 256 + ENCODE[256])
    yield "wrap", stored_block(page, False) + far, None, (page * 4)[:32768 + 258 * 256]
    yield "far-seed", far, b"discard" + page, (page * 3)[:258 * 256]
    for n in [0, 1, 256, 32768, 40000]:
        seed = rng.randbytes(n)
        data = (seed[-1000:] + b"x") * 10
        yield "seed", compress(data, seed=seed), seed, data
        if n:
            yield "seed-overlap", packed("110" + fixed_match(258, 1) + ENCODE[256]), seed, seed[-1:] * 258
    # Shift headers through every bit alignment and mix all three block types.
    alphabet = [(18, 65), 1, (18, 138), (18, 52), 2, 2, 1]
    for i in range(8):
        fixed = "010" + ENCODE[200] * i + ENCODE[256]
        dyn = dynamic(258, 1, alphabet, "011010", last=False)
        tail = "110" + fixed_match(258, 1) + ENCODE[256]
        yield "mixed", stored_block(b"M", False) + packed(fixed + dyn + tail), None, (
            b"M" + bytes([200]) * i + b"A" * 262)
    # Include the existing hand-built deep trees, singleton and empty trees,
    # repeat codes 16/17/18 and invalid canonical trees. Strip only full wrappers.
    seen = set()
    for encoded, cap, status, _, meta, *_ in dynamic_cases(rng):
        if status != -1 and (status < 0 or not meta or meta[0] != len(b64decode(encoded))):
            continue
        wire = b64decode(encoded)
        if len(wire) > 500 or len(wire) < 8 or wire[0] != 0x78:
            continue
        raw = wire[2:-4]
        if raw in seen or raw in EXTRA_DISTANCES:
            continue
        if status == -1 and (cap != 0 or meta):
            continue
        seen.add(raw)
        yield "tree", raw, None, None if status < 0 else zlib.decompress(raw, -15)
    for raw in sorted(EXTRA_DISTANCES):
        yield "rfc-distance", raw, None, b""
    for sym in (286, 287):
        yield "reserved-length", packed("110" + ENCODE[sym]), None, None
    for sym in (30, 31):
        yield "reserved-distance", packed("110" + ENCODE[257] + f"{sym:05b}"), None, None
    for raw in ("07", "010000ff00", "030200", "000100feff4107", "05c0810800000000207feb0b"):
        yield "invalid", bytes.fromhex(raw), None, None
    for _ in range(80):
        n = rng.randrange(1, 2049)
        data = bytes(rng.randrange(10) for _ in range(n))
        yield "random-tree", compress(data, rng.randrange(1, 10)), None, data


def vectors():
    rng = random.Random(195120)
    for label, raw, seed, data in inputs(rng):
        suffix = rng.randbytes(rng.randrange(1, 40)) if data is not None else b""
        kwargs = {} if seed is None else {"zdict": seed}
        dec = zlib.decompressobj(-15, **kwargs)
        try:
            if data is None:
                dec.decompress(raw)
                assert not dec.eof, (label, raw.hex())
            else:
                # The reference must not finish on any proper byte prefix.
                out = bytearray()
                for i in range(len(raw) - 1):
                    out.extend(dec.decompress(raw[i:i + 1]))
                    assert not dec.eof
                out.extend(dec.decompress(raw[-1:] + suffix))
                assert out == data and dec.eof and dec.unused_data == suffix
        except zlib.error:
            if data is not None and raw not in EXTRA_DISTANCES:
                raise
        yield [label, b64(raw), None if seed is None else b64(seed),
               None if data is None else b64(data), b64(suffix)]


RUN = r"""
const cfg = JSON.parse(require("node:fs").readFileSync(0));
const bytes = s => Buffer.from(s || "", "base64");
const load = code => {
  const mod = new WebAssembly.Module(bytes(code));
  if (WebAssembly.Module.imports(mod).length) throw Error("imports");
  return new WebAssembly.Instance(mod).exports;
};
const a=load(cfg.stream), one=load(cfg.one);
let rng=195120, calls=0, schedules=0, cuts=0, rejected=0, invalid=0;
let referenceCuts=0;
const random = () => rng = (Math.imul(1664525,rng)+1013904223)>>>0;
let context;
function check(b,reason) { if (!b) throw Error(JSON.stringify({reason,context})); }
function layout(api,sizes,order) {
  const p=[];
  let end=16403;
  for(const j of order) {
    p[j]=end;
    end+=sizes[j]+17+2*j;
  }
  if(end>api.memory.buffer.byteLength) api.memory.grow(Math.ceil((end-api.memory.buffer.byteLength)/65536));
  const b=Buffer.from(api.memory.buffer);
  b.fill(1+random()%255);
  p.forEach((v,i)=>b.writeUInt32LE(sizes[i],v-4));
  return [b,p];
}
for (const order of cfg.orders) {
  const [b,[w,s,d,h,t]]=layout(a,[40960,8,8,4,17],order);
  context=order;
  const reject=(fn,rc=-1)=>{
    const saved=Buffer.from(b);
    check(fn()===rc && saved.equals(b),"non-atomic rejection");
    rejected++;
  };
  const step=(i=0,n=8,j=0,k=8,e=0)=>a.inflate_step(w,s,i,n,d,j,k,h,1,t,e);
  for (const size of [0,255,40959]) {
    b.writeUInt32LE(size,w-4);
    reject(()=>a.inflate_init(w,2),-8);
    reject(()=>step(),-8);
  }
  b.writeUInt32LE(40960,w-4);
  for(const f of [1,2,-1,0x7fffffff]) reject(()=>a.inflate_init(w,f));
  check(a.inflate_init(w,0)===0,"init");
  for(const args of [[-1],[1],[9,0],[0,-1],[0,0x7fffffff],[0,8,-1],[0,8,1],
      [0,8,0,-1],[0,8,0,0x7fffffff],[0,8,0,8,-1],[0,8,0,8,2]]) reject(()=>step(...args));
  for(const [off,v] of [[8,1],[12,0],[12,12],[16,2],[20,2],[24,2],[28,1],[32,3],
      [36,1],[44,256],[48,1],[52,8],[56,32769],[60,32768],[68,16],[76,15]]) {
    const old=b.readUInt32LE(w+off);
    b.writeUInt32LE(v,w+off);
    reject(()=>step());
    b.writeUInt32LE(old,w+off);
  }
}
for (const [label,wire,seed,data,trailing] of cfg.cases) {
  const raw=bytes(wire), dict=bytes(seed), has=seed===null?0:-1, expect=bytes(data);
  const src=Buffer.concat([raw,bytes(trailing)]), good=data!==null;
  const cap=good?expect.length:65536;
  context=[label,raw.length,cap,has];
  const [m,[is,id,ih,iw]]=layout(one,[src.length,cap,dict.length,4096],[0,1,2,3]);
  src.copy(m,is); dict.copy(m,ih);
  const ref=()=>one.flate_inflate_dict(is,id,ih,iw);
  const rc=ref();
  check(good?rc===cap && m.readUInt32LE(iw)===raw.length && m.subarray(id,id+rc).equals(expect):
        rc===-1,"one-shot "+rc);
  if (!good) invalid++;
  // Every proper byte prefix is independently passed to the one-shot kernel.
  if(good) for(let cut=0;cut<raw.length;cut++) {
    m.writeUInt32LE(cut,is-4);
    check(ref()===-1,"one-shot truncation "+cut);
    referenceCuts++;
  }
  const modes=["whole","byte","random","random","empty-final"];
  if(label==="short" || label==="seed-overlap") modes.push(...cfg.orders);
  for(const mode of modes) {
    const order=Array.isArray(mode)?mode:cfg.orders[schedules%cfg.orders.length];
    const [b,[w,s,d,h,t]]=layout(a,[40973,src.length+7,cap+13,dict.length,19],order);
    src.copy(b,s+3); dict.copy(b,h);
    const image=Buffer.from(b), word=k=>b.readUInt32LE(w+k);
    image.fill(0,w,w+256); image.writeUInt32LE(1,w+12); image.writeUInt32LE(32768,w+44);
    check(a.inflate_init(w,0)===0 && b.equals(image),"initial image");
    let i=0,j=0,end=0,result,first=true,iter=0;
    const tiny=mode==="byte", rand=mode==="random";
    while(true) {
      context=[label,raw.length,cap,mode,i,j,word(12),word(108)];
      if(++iter>10*(src.length+cap+4)) throw Error("stalled");
      if(good && tiny && (first || result===1) && i<raw.length) {
        // Speculate a final empty chunk. Rewind the private trial header
        // only. With no available bits or output, no scratch can change.
        const saved=Buffer.from(b.subarray(w,w+256));
        const n=a.inflate_step(w,s,3+i,0,d,5+j,cap-j,h,has,t,1);
        check(n===-1 && word(12)===11 && !word(0) && !word(4),"truncated");
        check(a.inflate_step(w,s,3+i,1,d,5+j,cap-j,h,has,t,0)===-1 &&
              !word(0) && !word(4),"failed retry");
        saved.copy(b,w);
        cuts++;
      }
      if(i===end && result!==2) {
        end=Math.min(src.length,i+(tiny?1:rand?1+random()%43:src.length));
      }
      const empty=rand && iter%9===1 && i<src.length;
      const n=empty?0:end-i;
      const k=Math.min(cap-j,tiny?1:rand?(iter%7===2?0:1+random()%257):cap);
      const eof=+(i+n===src.length && (mode!=="empty-final" || n===0));
      result=a.inflate_step(w,s,3+i,n,d,5+j,k,first?h:s,first?has:1,t,eof);
      calls++; first=false;
      const used=word(0), out=word(4);
      check(used<=n && out<=k && word(52)<8 && word(48)<(1<<word(52)) &&
            b.readInt32LE(w+32)===result,"progress/reservoir");
      check(result===0 || result===-1 || (result===1 && used===n && !eof) ||
            (result===2 && out===k),"status "+result);
      check(word(44)===32768 && !word(8) && !word(24) && !word(28) && !word(36),"raw header");
      i+=used; j+=out;
      const total=Math.min(dict.length,32768)+j;
      check(word(40)===j && word(56)===Math.min(32768,total) && word(60)===(total&32767),"history");
      check(i<=raw.length,"consumed suffix");
      check(b[d+5+j]===image[d+5+j],"overwrote next byte");
      if(result<=0) break;
    }
    check(result===(good?0:-1) && word(12)===(good?10:11),"terminal "+result);
    if(good) {
      check(i===raw.length && j===cap && b.subarray(d+5,d+5+j).equals(expect),"output");
      const hist=Buffer.concat([dict.subarray(-32768),expect]).subarray(-32768);
      const pos=word(60);
      for(let k=0;k<hist.length;k++)
        check(b[w+8192+((pos-hist.length+k)&32767)]===hist[k],"ring image");
    }
    b.copy(image,w,w,w+40960); b.copy(image,d+5,d+5,d+5+j);
    check(b.equals(image),"outside state and output");
    check(a.inflate_step(w,s,3,src.length,d,5,cap,h,has,t,0)===result &&
          !word(0) && !word(4),"terminal retry");
    image.fill(0,w,w+8);
    check(b.equals(image),"terminal writes");
    schedules++;
  }
}
check(referenceCuts===cuts,"a truncation point was skipped");
console.log(JSON.stringify({vectors:cfg.cases.length,invalid,schedules,calls,cuts,referenceCuts,rejected,placements:cfg.orders.length}));
"""


def main():
    cfg = dict(stream=b64(expose_memory(WASM.read_bytes())), one=b64(expose_memory(ONE.read_bytes())),
               orders=list(permutations(range(5))), cases=list(vectors()))
    subprocess.run(["node", "-e", RUN], input=json.dumps(cfg), text=True, check=True)


if __name__ == "__main__":
    main()

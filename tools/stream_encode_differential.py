"""Check incremental scheduling, the complete memory image, and both decoder families."""
import gzip
import hashlib
import json
from itertools import permutations
import random
import subprocess
import zlib

from deflate_differential import BUILD, ROOT, b64, expose_memory, reference_table, stream

WASM = BUILD / "stream_encode/stream_encode.wasm"
TABLE = b"".join(reference_table())


def vectors():
    rng = random.Random(19511950)
    page = rng.randbytes(32768)
    text = (ROOT / "internal/deflate/deflate.wasm.mbt").read_bytes()
    corpus = [(str(n), rng.randbytes(n))
              for n in (0, 1, 7, 1000, 32767, 32768, 32769, 65536, 100000)]
    corpus += [("window", page * 4), ("repeat", b"A" * 131073),
               ("source", text * 5), ("mixed", b"x" * 32768 + page + b"!")]
    for label, data in corpus:
        dictionary = rng.randbytes(8000) + page
        suffix = rng.randbytes(rng.randrange(1, 65))
        for fmt, seed in [("flate", None), ("flate", dictionary), ("zlib", None),
                          ("zlib", dictionary), ("gzip", None), ("zlib", b"")]:
            for mode in range(3):
                wire, commits, bound, scratch = stream(fmt, data, seed, mode)
                # Every successful schedule must equal this independently decoded wire.
                kw = {} if seed is None else {"zdict": seed}
                dec = zlib.decompressobj({"flate": -15, "zlib": 15, "gzip": 31}[fmt], **kw)
                assert dec.decompress(wire + suffix) + dec.flush() == data
                assert dec.eof and dec.unused_data == suffix and len(wire) <= bound
                if fmt == "gzip":
                    assert gzip.decompress(wire) == data
                yield [label, fmt, mode, b64(data), None if seed is None else b64(seed),
                       b64(wire), commits, bound, b64(suffix), scratch]


RUN = r"""
const cfg = JSON.parse(require('fs').readFileSync(0));
const unpack = s => Buffer.from(s, 'base64');
const unzip = s => require('node:zlib').inflateSync(unpack(s));
const modules = {};
for (const [name, bytes] of Object.entries(cfg.modules)) {
  const m = new WebAssembly.Module(unpack(bytes));
  if (WebAssembly.Module.imports(m).length) throw Error(name+" has imports");
  modules[name] = new WebAssembly.Instance(m).exports;
}
const enc = modules.stream_encode, one = modules.deflate, table = unpack(cfg.table);
const sizes = [98656,295264,459104], block = 32768, current = 33024, pending = 65792, work = 98592;
let seed = 0x19511952, calls = 0, runs = 0, images = 0, errors = 0;
const random = () => (seed = (Math.imul(1664525,seed) + 1013904223) >>> 0);
const check = (condition,what) => { if (!condition) throw Error(what); };
function layout(api, lengths, order, share=false) {
  const ptr = [];
  let next=16389, empty;
  for (const j of order) {
    if (share && !lengths[j] && empty) { ptr[j]=empty; continue; }
    ptr[j]=next;
    if (!lengths[j]) empty=next;
    next+=lengths[j]+17+2*j;
  }
  const mem=api.memory;
  if (next>mem.buffer.byteLength) mem.grow(Math.ceil((next-mem.buffer.byteLength)/65536));
  const b=Buffer.from(mem.buffer);
  b.fill(1+random()%255);
  ptr.forEach((p,i)=>b.writeUInt32LE(lengths[i],p-4));
  return [b,ptr];
}
function same(b,want,where) {
  images++;
  if (b.equals(want)) return;
  const at=b.findIndex((v,i)=>v!==want[i]);
  throw Error(JSON.stringify({where,at,got:b[at],want:want[at]}));
}
function rejection(b,call,status) {
  const before=Buffer.from(b);
  check(call()===status,"error precedence "+status);
  same(b,before,"error writes");
  errors++;
}
for (const order of cfg.orders) {
  const [b,[w,s,d,t,h]]=layout(enc,[459104,7,10,8192,3],order);
  const init=(f,m,has=0)=>enc.deflate_init(w,f,m,h,has);
  const step=(i=0,n=7,j=0,c=10,a=0)=>enc.deflate_step(w,s,i,n,d,j,c,t,a);
  for (const [len,f,m,has,status] of [[0,9,5,1,-8],[98655,0,0,0,-8],
       [98656,3,2,0,-1],[98656,-1,1,0,-1],[98656,0,3,0,-1],[98656,1,-1,1,-1],
       [98656,2,2,1,-1],[295263,0,1,0,-8],[459103,1,2,1,-8]]) {
    b.writeUInt32LE(len,w-4);
    rejection(b,()=>init(f,m,has),status);
  }
  b.writeUInt32LE(459104,w-4);
  b.fill(0,w,w+256);
  rejection(b,()=>step(),-1);
  check(init(2,2)===0,"gzip init");
  b.writeUInt32LE(8191,t-4);
  rejection(b,()=>step(-1,7),-4);
  for (let m=0;m<3;m++) {
    check(init(1,m)===0,"init");
    b.writeUInt32LE(sizes[m]-1,w-4);
    rejection(b,()=>step(),-8);
    b.writeUInt32LE(459104,w-4);
  }
  for (const [off,value] of [[12,0],[12,4],[24,3],[28,3],[56,32769],[60,-1],[64,7],[68,32801],[work+12,8]]) {
    const prev=b.readUInt32LE(w+off);
    b.writeUInt32LE(value>>>0,w+off);
    rejection(b,()=>step(),-1);
    b.writeUInt32LE(prev,w+off);
  }
  for (const a of [[-1],[1], [8,0],[0,-1],[0,2147483647],[0,7,-1],[0,7,1],
       [0,7,0,-1],[0,7,0,2147483647],[0,7,0,10,-1],[0,7,0,10,2],[0,7,0,10,3]]) {
    rejection(b,()=>step(...a),-1);
  }
}
function crc(c,x) {
  c=~c;
  for (const v of x) c=table.readUInt32LE(4*((c^v)&255))^(c>>>8);
  return (~c)>>>0;
}
function adler(c,x) {
  let a=c&65535, b=c>>>16;
  for (const v of x) {a=(a+v)%65521; b=(b+a)%65521;}
  return ((b<<16)|a)>>>0;
}
for (const [label,fmt,mode,input,preset,ref,commits,bound,sfx,rawScratch] of cfg.cases) {
  const f=["flate","zlib","gzip"].indexOf(fmt), data=unpack(input), n=data.length;
  const dict=unpack(preset||""), has=preset===null?0:-1, aux=f===2?table:dict;
  const expected=unpack(ref), suffix=unpack(sfx), head=commits[1][1], size=sizes[mode];
  const scratch=rawScratch.map(([x,y,z,regions])=>[unzip(x),unzip(y),unzip(z),
      regions.map(([off,bytes])=>[off,unzip(bytes)])]);
  const [ob,[os,od,oa,ow]]=layout(one,[n,bound,aux.length,size-work],[0,1,2,3]);
  data.copy(ob,os); aux.copy(ob,oa);
  const out=f===2 ? one.gzip_deflate(os,od,mode,oa,ow) :
    (f?one.zlib_deflate:one.deflate_raw)(os,od,mode,oa,has,ow);
  check(out===expected.length && ob.subarray(od,od+out).equals(expected),"one-shot mismatch");
  const schedules=["random","whole","boundary"];
  if (n<=1000 || n===65536 || label==="window") schedules.push("byte");
  // Exhaust all five-object permutations on small and cross-window cases.
  if (n===7 || label==="window") schedules.push(...cfg.orders);
  for (const schedule of schedules) {
    const tiny=schedule==="byte", detailed=schedule==="random" || schedule==="boundary";
    const order=Array.isArray(schedule)?schedule:cfg.orders[runs%cfg.orders.length];
    const [b,[w,s,d,t,h]]=layout(enc,[size+13,n+9,bound+19,f===2?8192:0,dict.length],order,true);
    const src=s+3, dst=d+5, wp=w+work, pendingPtr=w+pending;
    data.copy(b,src); dict.copy(b,h); if(f===2) table.copy(b,t);
    const want=Buffer.from(b);
    const put=(off,x)=>want.writeUInt32LE(x>>>0,w+off);
    const field=off=>want.readUInt32LE(w+off);
    want.fill(0,w,w+256); want.fill(0,wp,wp+24);
    const hist=dict.subarray(-block);
    hist.copy(want,w+current-hist.length);
    expected.copy(want,pendingPtr,0,head);
    put(8,f===1 && has?adler(1,dict):0); put(12,1); put(16,+!!has); put(24,f); put(28,mode);
    put(36,+(f===1)); put(44,block); put(56,hist.length); put(68,head);
    check(enc.deflate_init(w,f,mode,h,has)===0,"init");
    same(b,want,"init");
    let i=0,j=0,next=0,action=0,iter=0,chunk=0,blockNo=0,done=false,latched=false;
    function emit(final) {
      const from=commits[1+blockNo][1], ctl=commits[2+blockNo];
      const end=final?expected.length:ctl[1];
      expected.copy(want,pendingPtr,from,end);
      ctl.forEach((v,k)=>want.writeUInt32LE(k===1?v-head:v,wp+4*k));
      if (mode) {
        const [tokens,heads,links,regions]=scratch[blockNo];
        tokens.copy(want,wp+64); heads.copy(want,wp+131136); links.copy(want,wp+196672);
        for (const [off,bytes] of regions) bytes.copy(want,wp+327744+off);
      }
      put(48,ctl[2]); put(52,ctl[3]); put(60,0); put(68,end-from);
      if (final) { put(12,2); put(20,1); }
      else { want.copy(want,w+256,w+current,w+pending); put(56,block); }
      blockNo++;
    }
    function model(cap) {
      const start=i, base=j;
      while (true) {
        const left=field(68)-field(64);
        const k=Math.min(cap-(j-base),left);
        if(k) { want.copy(want,dst+j,pendingPtr+field(64),pendingPtr+field(64)+k); j+=k; }
        if (left>k) {put(64,field(64)+k); put(32,2); break;}
        put(64,0); put(68,0);
        if (field(12)===2) {put(12,3); put(32,0); break;}
        const pos=field(60), accepted=Math.min(next-i,block-pos);
        if (accepted) {
          const part=data.subarray(i,i+accepted);
          part.copy(want,w+current+pos);
          if(f) put(36,(f===1?adler:crc)(field(36),part));
          put(40,field(40)+accepted); put(60,pos+accepted); i+=accepted;
        }
        if (i===next && !action) {put(32,1); break;}
        emit(i===next);
      }
      put(0,i-start); put(4,j-base);
    }
    let request=true;
    while (!done) {
      if(request) {
        const step=tiny?1:schedule==="boundary"?block:schedule==="random"?
          (chunk%5===0?0:1+random()%40000):n;
        next=Math.min(n,i+step);
        action=+(i===n && chunk>0 || next===n && schedule!=="boundary" && !tiny);
        chunk++;
      }
      const cap=iter===0 || (detailed && iter%7===3)?0:
        Math.min(bound-j,tiny?1:detailed?1+random()%7000:bound);
      const rc=enc.deflate_step(w,s,3+i,next-i,d,5+j,cap,t,action);
      const ii=i,jj=j;
      model(cap);
      check(rc===field(32) && b.readUInt32LE(w)===i-ii && b.readUInt32LE(w+4)===j-jj,
        "step "+[label,fmt,mode,schedule,ii,jj,rc,field(32)]);
      if(detailed || rc===0 || !iter) same(b,want,[label,fmt,mode,schedule,iter,w]);
      if (field(12)===2 && !latched) {
        rejection(b,()=>enc.deflate_step(w,s,0,1,d,0,1,t,1),-1);
        rejection(b,()=>enc.deflate_step(w,s,0,0,d,0,1,t,0),-1);
        latched=true;
      }
      check(++iter<=2*(bound+n+chunk+4),"no progress");
      calls++;
      done=rc===0;
      request=rc===1;
    }
    check(i===n && j===expected.length && j<=bound && b.subarray(dst,dst+j).equals(expected),"wire");
    rejection(b,()=>enc.deflate_step(w,s,0,1,d,0,1,t,1),-1);
    rejection(b,()=>enc.deflate_step(w,s,0,0,d,0,1,t,0),-1);
    check(enc.deflate_step(w,s,0,0,d,0,0,t,1)===0,"repeat");
    put(0,0); put(4,0); same(b,want,"repeat");
    const dec=modules[fmt];
    const [db,[a,o,u,v]]=layout(dec,[j+suffix.length,n,aux.length,4096],order.filter(k=>k<4));
    b.copy(db,a,dst,dst+j); suffix.copy(db,a+j); aux.copy(db,u);
    const count=f===2?dec.gzip_inflate_member(a,o,u,v):f===1?
        dec.zlib_inflate_dict(a,o,u,has,v):dec.flate_inflate_dict(a,o,u,v);
    check(count===n && db.readUInt32LE(v)===j && db.subarray(o,o+n).equals(data),"prefix");
    runs++;
  }
}
console.log(JSON.stringify({runs,calls,images,errors,pythonWires:cfg.cases.length}));
"""


def check_release():
    expected = {
        BUILD / "deflate/deflate.wasm": "2bb4f13f4b32a039f5845630fec7f29eee910e9bff97c626f90303b8148a0a73",
        WASM: "401cf23b5c97b0d8619967c616c20cf9dc1bdc13367bf616695c04ec20813e9a",
    }
    for path, digest in expected.items():
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"unexpected release binary: {path}")
    subprocess.run(["wasm-tools", "validate", WASM], check=True)
    wat = subprocess.check_output(["wasm-tools", "print", WASM], text=True)
    forbidden = ["(import ", "br_table", "call_indirect", "call_ref", "memory.grow",
                 "(table ", "(global "]
    for instruction in forbidden:
        if instruction in wat:
            raise ValueError(f"unexpected release instruction: {instruction}")
    if wat.count("(data ") != 1 or wat.count("(func (;") != 35:
        raise ValueError("unexpected release closure or data segments")


def main():
    check_release()
    modules = {name: b64(expose_memory((BUILD / name / (name + ".wasm")).read_bytes()))
               for name in ("stream_encode", "deflate", "flate", "zlib", "gzip")}
    cfg = dict(modules=modules, orders=list(permutations(range(5))),
               cases=list(vectors()), table=b64(TABLE))
    subprocess.run(["node", "-e", RUN], input=json.dumps(cfg), text=True, check=True)


if __name__ == "__main__":
    main()

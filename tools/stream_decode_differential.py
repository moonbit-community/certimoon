"""Compare incremental Raw/Zlib/FDICT/Gzip inflate with Python and one-shot release Wasm kernels."""
from base64 import b64decode
import gzip
from itertools import permutations
import json
from pathlib import Path
import random
import struct
import subprocess
import zlib

from flate_differential import EXTRA_DISTANCES
from zlib_differential import (ENCODE, b64, dynamic, dynamic_cases, expose_memory,
                               fixed_match, packed, stored_block)

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / "_build/wasm/release/build/moonbit-community/certimoon/binverify"
WASM = BUILD / "stream_decode/stream_decode.wasm"
ONE = BUILD / "flate/flate.wasm"
CRC_WASM = BUILD / "crc32/crc32.wasm"


def compress(data, level=6, strategy=zlib.Z_DEFAULT_STRATEGY, seed=None):
    kw = {} if seed is None else {"zdict": seed}
    enc = zlib.compressobj(level, wbits=-15, strategy=strategy, **kw)
    return enc.compress(data) + enc.flush()


def zlib_wrap(raw, data, cinfo=7, seed=None):
    cmf = (cinfo << 4) | 8
    flg = 0x20 if seed is not None else 0x00
    rem = ((cmf << 8) | flg) % 31
    if rem:
        flg += 31 - rem
    hdr = bytes([cmf, flg])
    if seed is not None:
        hdr += struct.pack(">I", zlib.adler32(seed) & 0xffffffff)
    return hdr + raw + struct.pack(">I", zlib.adler32(data) & 0xffffffff)


def gzip_wrap(raw, data, extra=None, name=None, comment=None, fhcrc=False, ftext=False):
    flg = (1 if ftext else 0) | (2 if fhcrc else 0) | (4 if extra is not None else 0) | (
        8 if name is not None else 0) | (16 if comment is not None else 0)
    hdr = bytearray(b"\x1f\x8b\x08" + bytes([flg]) + b"\x11\x22\x33\x44\x00\xff")
    if extra is not None:
        hdr.extend(struct.pack("<H", len(extra)))
        hdr.extend(extra)
    if name is not None:
        hdr.extend(name + b"\x00")
    if comment is not None:
        hdr.extend(comment + b"\x00")
    if fhcrc:
        hdr.extend(struct.pack("<H", zlib.crc32(hdr) & 0xffff))
    return bytes(hdr) + raw + struct.pack("<II", zlib.crc32(data) & 0xffffffff, len(data) & 0xffffffff)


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


def zlib_vectors():
    rng = random.Random(195021)
    cases = []
    source = (ROOT / "internal/stream_decode/frame.wasm.mbt").read_bytes()
    for label, data in [("empty", b""), ("one", b"Z"), ("short", b"hello zlib M21!"),
                        ("source", source), ("repeat", b"xyz" * 12000),
                        ("random", rng.randbytes(40000))]:
        for level, strategy in [(0, 0), (6, zlib.Z_FIXED), (6, 0)]:
            raw = compress(data, level, strategy)
            wire = zlib_wrap(raw, data)
            assert zlib.decompress(wire) == data
            cases.append((label, wire, None, 0, data, rng.randbytes(11)))
    # Strict CINFO = 0..7 window boundary tests: dist == window succeeds, dist == window+1 fails!
    for cinfo in range(8):
        win = 1 << (cinfo + 8)
        prefix = rng.randbytes(win + 4)
        ok_raw = stored_block(prefix, False) + packed("110" + fixed_match(4, win) + ENCODE[256])
        ok_data = prefix + prefix[-win:][:4]
        cases.append((f"cinfo-ok-{cinfo}", zlib_wrap(ok_raw, ok_data, cinfo=cinfo), None, 0, ok_data, b"tail"))
        if cinfo < 7:
            bad_raw = stored_block(prefix, False) + packed("110" + fixed_match(4, win + 1) + ENCODE[256])
            bad_data = prefix + prefix[-(win + 1):][:4]
            cases.append((f"cinfo-far-{cinfo}", zlib_wrap(bad_raw, bad_data, cinfo=cinfo), None, -1, None, b""))
    # FDICT cases (empty, small, exact 32 KiB, >32 KiB, CINFO < 7 with large dict)
    for n in [0, 1, 17, 256, 32768, 41000]:
        seed = rng.randbytes(n)
        data = (seed[-200:] + b"fdict!") * 5
        wire = zlib_wrap(compress(data, seed=seed), data, seed=seed)
        assert zlib.decompressobj(zdict=seed).decompress(wire) == data
        cases.append((f"fdict-{n}", wire, seed, 0, data, b"AFTER_FDICT"))
    # FDICT with CINFO=0 (window=256) and large dict (5000 B): dist=256 ok, dist=257 rejected!
    big_seed = rng.randbytes(5000)
    raw_ok = packed("110" + fixed_match(5, 256) + ENCODE[256])
    cases.append(("fdict-cinfo0-ok", zlib_wrap(raw_ok, big_seed[-256:-251], cinfo=0, seed=big_seed),
                  big_seed, 0, big_seed[-256:-251], b"ok"))
    raw_far = packed("110" + fixed_match(5, 257) + ENCODE[256])
    cases.append(("fdict-cinfo0-far", zlib_wrap(raw_far, big_seed[-257:-252], cinfo=0, seed=big_seed),
                  big_seed, -1, None, b""))
    # Bad headers, truncated headers, bad Adler-32 checksum (-7)
    for label, wire, rc in [
        ("empty-input", b"", -1),
        ("short-hdr-1", b"\x78", -1),
        ("bad-cm", b"\x79\x00\x03\x00\x00\x00\x00\x01", -1),
        ("bad-cinfo", b"\x88\x00\x03\x00\x00\x00\x00\x01", -1),
        ("bad-fcheck", b"\x78\x02\x03\x00\x00\x00\x00\x01", -1),
        ("trunc-dictid", b"\x78\xbb\x01\x02\x03", -1),
        ("trunc-trailer", b"\x78\x01\x03\x00\x00\x00\x00", -1),
        ("bad-adler", b"\x78\x01\x03\x00\x00\x00\x00\x02", -7),
    ]:
        cases.append((label, wire, None, rc, None, b""))
    # Corrupted Adler on non-empty stream
    good_z = zlib.compress(b"adler mismatch check" * 200)
    bad_z = good_z[:-1] + bytes([good_z[-1] ^ 1])
    cases.append(("bad-adler-body", bad_z, None, -7, None, b""))
    return [[lbl, b64(w), None if s is None else b64(s), rc, None if d is None else b64(d), b64(t)]
            for lbl, w, s, rc, d, t in cases]


def gzip_vectors():
    rng = random.Random(195221)
    cases = []
    source = (ROOT / "internal/stream_decode/decode.wasm.mbt").read_bytes()
    # All 16 combinations of FTEXT / FHCRC / FEXTRA / FNAME / FCOMMENT + XLEN=0 + large optional fields!
    for flags in range(32):
        ftext = bool(flags & 1)
        fhcrc = bool(flags & 2)
        extra = (b"" if flags == 4 else rng.randbytes(1 + (flags * 37) % 600)) if (flags & 4) else None
        name = (b"" if flags == 8 else b"file_" + b"n" * ((flags * 19) % 300)) if (flags & 8) else None
        comment = (b"" if flags == 16 else b"cmt_" + b"c" * ((flags * 23) % 300)) if (flags & 16) else None
        data = (b"flg-" + bytes([65 + flags]) * 50) if flags % 3 else b""
        raw = compress(data, 6 if flags % 2 else 0)
        wire = gzip_wrap(raw, data, extra=extra, name=name, comment=comment, fhcrc=fhcrc, ftext=ftext)
        assert gzip.decompress(wire) == data
        cases.append((f"flg-{flags}", wire, 0, data, rng.randbytes(7)))
    # Large source + repetitive + random + large FEXTRA (>1500 B)
    for label, data, lvl in [("source", source, 6), ("repeat", b"G" * 70000, 6), ("random", rng.randbytes(40000), 0)]:
        wire = gzip_wrap(compress(data, lvl), data, extra=rng.randbytes(1500), name=b"large.bin",
                         comment=b"unbounded comment " * 30, fhcrc=True)
        assert gzip.decompress(wire) == data
        cases.append((label, wire, 0, data, b"NEXT_MEMBER"))
    # Invalid headers, FHCRC mismatch (-7), CRC32 mismatch (-7), ISIZE mismatch (-7), truncations (-1)
    valid_hcrc = gzip_wrap(compress(b"hcrc"), b"hcrc", extra=b"ab", name=b"n", comment=b"c", fhcrc=True)
    bad_hcrc = bytearray(valid_hcrc)
    # FHCRC is at offset 10 + 2 + 2 + 2 + 2 = 18..19
    bad_hcrc[18] ^= 0x01
    cases.append(("bad-fhcrc", bytes(bad_hcrc), -7, None, b""))
    valid_g = gzip_wrap(compress(b"trailer check" * 100), b"trailer check" * 100)
    cases.append(("bad-crc32", valid_g[:-8] + bytes([valid_g[-8] ^ 1]) + valid_g[-7:], -7, None, b""))
    cases.append(("bad-isize", valid_g[:-1] + bytes([valid_g[-1] ^ 1]), -7, None, b""))
    for label, wire in [
        ("empty", b""),
        ("bad-id1", b"\x1e\x8b\x08\x00" + b"\x00" * 16),
        ("bad-id2", b"\x1f\x8a\x08\x00" + b"\x00" * 16),
        ("bad-cm", b"\x1f\x8b\x09\x00" + b"\x00" * 16),
        ("reserved-flg-32", b"\x1f\x8b\x08\x20" + b"\x00" * 16),
        ("reserved-flg-64", b"\x1f\x8b\x08\x40" + b"\x00" * 16),
        ("reserved-flg-128", b"\x1f\x8b\x08\x80" + b"\x00" * 16),
        ("trunc-fixed", b"\x1f\x8b\x08\x00\x00\x00\x00"),
        ("trunc-xlen", b"\x1f\x8b\x08\x04\x00\x00\x00\x00\x00\xff\x05"),
        ("trunc-extra", b"\x1f\x8b\x08\x04\x00\x00\x00\x00\x00\xff\x05\x00abc"),
        ("trunc-name", b"\x1f\x8b\x08\x08\x00\x00\x00\x00\x00\xffno_nul"),
        ("trunc-comment", b"\x1f\x8b\x08\x10\x00\x00\x00\x00\x00\xffno_nul"),
        ("trunc-hcrc", valid_hcrc[:19]),
        ("trunc-trailer", valid_g[:-1]),
    ]:
        cases.append((label, wire, -1, None, b""))
    # Concatenated multi-member streams
    m1 = gzip_wrap(compress(b"member-1 " * 100), b"member-1 " * 100, extra=b"ex", name=b"m1", fhcrc=True)
    m2 = gzip_wrap(compress(b""), b"", comment=b"empty-middle", fhcrc=True)
    m3 = gzip_wrap(compress(b"member-3!" * 50, 0), b"member-3!" * 50, ftext=True)
    m4 = gzip_wrap(compress(rng.randbytes(4096), 6), rng.randbytes(4096))
    # Fix m4 payload match:
    p4 = rng.randbytes(4096)
    m4 = gzip_wrap(compress(p4, 6), p4, name=b"m4.dat")
    concat = [
        ("concat-3", [m1, m2, m3], b"member-1 " * 100 + b"member-3!" * 50),
        ("concat-4", [m1, m2, m3, m4], b"member-1 " * 100 + b"member-3!" * 50 + p4),
    ]
    for _, ms, exp in concat:
        assert gzip.decompress(b"".join(ms)) == exp
    return (
        [[lbl, b64(w), rc, None if d is None else b64(d), b64(t)] for lbl, w, rc, d, t in cases],
        [[lbl, [b64(m) for m in ms], b64(exp)] for lbl, ms, exp in concat],
    )


RUN = r"""
const cfg = JSON.parse(require("node:fs").readFileSync(0));
const bytes = s => Buffer.from(s || "", "base64");
const load = code => {
  const mod = new WebAssembly.Module(bytes(code));
  if (WebAssembly.Module.imports(mod).length) throw Error("imports");
  return new WebAssembly.Instance(mod).exports;
};
const a=load(cfg.stream), one=load(cfg.one), crcMod=load(cfg.crc);
let rng=195120, calls=0, schedules=0, cuts=0, rejected=0, invalid=0;
let referenceCuts=0, zlibCalls=0, gzipCalls=0, concatCalls=0;
const random = () => rng = (Math.imul(1664525,rng)+1013904223)>>>0;
let context;
function check(b,reason) { if (!b) throw Error(JSON.stringify({reason,context})); }
// Build real 8192-byte IEEE CRC-32 table via verified crc32_init_table.
const crcTableBuf = (() => {
  const mem = Buffer.from(crcMod.memory.buffer);
  const p = 16384;
  mem.writeUInt32LE(8192, p - 4);
  if (crcMod.crc32_init_table(p) !== 0) throw Error("crc init");
  return Buffer.from(mem.subarray(p, p + 8192));
})();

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
// 1. Atomic rejection & short CRC table (-4) across all 120 placements.
for (const order of cfg.orders) {
  const [b,[w,s,d,h,t]]=layout(a,[40960,8,8,4,8192],order);
  crcTableBuf.copy(b, t);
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
  for(const f of [3,4,-1,0x7fffffff]) reject(()=>a.inflate_init(w,f));
  // Short CRC table rejection (-4) for Gzip (format=2), atomic!
  check(a.inflate_init(w,2)===0,"init gzip");
  for (const tlen of [0, 1, 8191]) {
    b.writeUInt32LE(tlen, t-4);
    reject(()=>step(),-4);
  }
  b.writeUInt32LE(8192, t-4);
  check(a.inflate_init(w,0)===0,"init raw");
  for(const args of [[-1],[1],[9,0],[0,-1],[0,0x7fffffff],[0,8,-1],[0,8,1],
      [0,8,0,-1],[0,8,0,0x7fffffff],[0,8,0,8,-1],[0,8,0,8,2]]) reject(()=>step(...args));
  for(const [off,v] of [[8,1],[12,0],[12,23],[16,2],[20,2],[24,3],[28,1],[32,3],
      [36,1],[44,256],[48,1],[52,8],[56,32769],[60,32768],[68,16],[76,15]]) {
    const old=b.readUInt32LE(w+off);
    b.writeUInt32LE(v,w+off);
    reject(()=>step());
    b.writeUInt32LE(old,w+off);
  }
}

// 2. Raw DEFLATE differential (all M20 checks preserved!).
for (const [label,wire,seed,data,trailing] of cfg.cases) {
  const raw=bytes(wire), dict=bytes(seed), has=seed===null?0:-1, expect=bytes(data);
  const src=Buffer.concat([raw,bytes(trailing)]), good=data!==null;
  const cap=good?expect.length:65536;
  context=["raw",label,raw.length,cap,has];
  const [m,[is,id,ih,iw]]=layout(one,[src.length,cap,dict.length,4096],[0,1,2,3]);
  src.copy(m,is); dict.copy(m,ih);
  const ref=()=>one.flate_inflate_dict(is,id,ih,iw);
  const rc=ref();
  check(good?rc===cap && m.readUInt32LE(iw)===raw.length && m.subarray(id,id+rc).equals(expect):
        rc===-1,"one-shot "+rc);
  if (!good) invalid++;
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
      context=["raw",label,raw.length,cap,mode,i,j,word(12),word(108)];
      if(++iter>10*(src.length+cap+4)) throw Error("stalled");
      if(good && tiny && (first || result===1) && i<raw.length) {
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

// 3. Zlib + FDICT + strict CINFO differential (all modes including interactive NeedDictionary/WrongDictionary).
for (const [label,wire64,seed64,expectRc,data64,tail64] of cfg.zlibCases) {
  const wire=bytes(wire64), dict=bytes(seed64), hasFdict=seed64!==null, expect=bytes(data64);
  const src=Buffer.concat([wire,bytes(tail64)]), cap=expectRc===0?expect.length:65536;
  const modes=hasFdict?["whole-pre","whole-interactive","byte-interactive","random-interactive"]:["whole","byte","random"];
  for (const mode of modes) {
    const order=cfg.orders[schedules%cfg.orders.length];
    const wrongDict=Buffer.from("wrong-dict-payload");
    const [b,[w,s,d,h,t]]=layout(a,[40973,src.length+7,cap+13,Math.max(dict.length,wrongDict.length)+4,19],order);
    src.copy(b,s+3);
    const image=Buffer.from(b), word=k=>b.readUInt32LE(w+k);
    check(a.inflate_init(w,1)===0,"zlib init");
    let i=0,j=0,end=0,result=1,iter=0;
    let dictStage=mode==="whole-pre"?2:0; // 0=no dict, 1=wrong dict, 2=right dict
    if (dictStage===2 && hasFdict) dict.copy(b,h);
    const tiny=mode.startsWith("byte"), rand=mode.startsWith("random");
    while (true) {
      context=["zlib",label,mode,i,j,word(12),dictStage];
      if (++iter > 12*(src.length+cap+16)) throw Error("zlib stalled");
      if (i===end && result!==2 && result!==3 && result!==-6) {
        end=Math.min(src.length,i+(tiny?1:rand?1+random()%37:src.length));
      }
      const n=end-i;
      const k=Math.min(cap-j,tiny?1:rand?(iter%7===2?0:1+random()%199):cap);
      const eof=+(i+n===src.length);
      let curHas=0;
      if (hasFdict) {
        if (dictStage===1) { wrongDict.copy(b,h); b.writeUInt32LE(wrongDict.length,h-4); curHas=1; }
        else if (dictStage===2) { dict.copy(b,h); b.writeUInt32LE(dict.length,h-4); curHas=1; }
        else { b.writeUInt32LE(0,h-4); curHas=0; }
      } else {
        // When FDICT=0, passing has_dict=1 must be ignored!
        wrongDict.copy(b,h); b.writeUInt32LE(wrongDict.length,h-4); curHas=1;
      }
      result=a.inflate_step(w,s,3+i,n,d,5+j,k,h,curHas,t,eof);
      zlibCalls++;
      const used=word(0), out=word(4);
      check(used<=n && out<=k && b.readInt32LE(w+32)===result,"zlib progress");
      i+=used; j+=out;
      if (result===3) {
        check(hasFdict && dictStage===0 && word(12)===14 && out===0,"need dict");
        check(word(8)===wire.readUInt32BE(2),"dictid");
        dictStage=1;
        continue;
      }
      if (result===-6) {
        check(hasFdict && dictStage===1 && word(12)===14 && out===0 && used===0,"wrong dict");
        check(word(8)===wire.readUInt32BE(2),"dictid wrong");
        dictStage=2;
        continue;
      }
      if (result<=0) break;
    }
    check(result===expectRc,"zlib rc "+result+" vs "+expectRc);
    if (expectRc===0) {
      check(i===wire.length && j===expect.length && b.subarray(d+5,d+5+j).equals(expect),"zlib output/boundary");
      check(word(12)===10,"zlib done phase");
    } else {
      check(word(12)===11,"zlib fail phase");
    }
    // Terminal stability check (including -7 ChecksumMismatch!).
    check(a.inflate_step(w,s,3,src.length,d,5,cap,h,0,t,0)===expectRc && !word(0) && !word(4),"zlib terminal retry");
    schedules++;
  }
}

// 4. Gzip single-member differential (all 32 FLG combinations, FHCRC, CRC32, ISIZE, truncations).
for (const [label,wire64,expectRc,data64,tail64] of cfg.gzipCases) {
  const wire=bytes(wire64), expect=bytes(data64);
  const src=Buffer.concat([wire,bytes(tail64)]), cap=expectRc===0?expect.length:65536;
  for (const mode of ["whole","byte","random"]) {
    const order=cfg.orders[schedules%cfg.orders.length];
    const [b,[w,s,d,h,t]]=layout(a,[40973,src.length+7,cap+13,4,8192],order);
    src.copy(b,s+3); crcTableBuf.copy(b,t);
    const image=Buffer.from(b), word=k=>b.readUInt32LE(w+k);
    check(a.inflate_init(w,2)===0,"gzip init");
    let i=0,j=0,end=0,result=1,iter=0;
    const tiny=mode==="byte", rand=mode==="random";
    while (true) {
      context=["gzip",label,mode,i,j,word(12)];
      if (++iter > 12*(src.length+cap+16)) throw Error("gzip stalled");
      if (i===end && result!==2) {
        end=Math.min(src.length,i+(tiny?1:rand?1+random()%37:src.length));
      }
      const n=end-i;
      const k=Math.min(cap-j,tiny?1:rand?(iter%7===2?0:1+random()%199):cap);
      const eof=+(i+n===src.length);
      result=a.inflate_step(w,s,3+i,n,d,5+j,k,h,0,t,eof);
      gzipCalls++;
      const used=word(0), out=word(4);
      check(used<=n && out<=k && b.readInt32LE(w+32)===result,"gzip progress");
      i+=used; j+=out;
      if (result<=0) break;
    }
    check(result===expectRc,"gzip rc "+result+" vs "+expectRc);
    if (expectRc===0) {
      check(i===wire.length && j===expect.length && b.subarray(d+5,d+5+j).equals(expect),"gzip output/boundary");
      check(word(12)===10,"gzip done phase");
    } else {
      check(word(12)===11,"gzip fail phase");
    }
    // Check zero writes outside state[0..40960) and dst[5..5+j).
    b.copy(image,w,w,w+40960); b.copy(image,d+5,d+5,d+5+j);
    check(b.equals(image),"gzip outside memory");
    // Terminal stability check (including -7 ChecksumMismatch!).
    check(a.inflate_step(w,s,3,src.length,d,5,cap,h,0,t,0)===expectRc && !word(0) && !word(4),"gzip terminal retry");
    schedules++;
  }
}

// 5. Concatenated multi-member Gzip streaming with zero input loss across 1-byte and random chunks!
for (const [label,members64,expect64] of cfg.gzipConcat) {
  const members=members64.map(bytes), src=Buffer.concat(members), expect=bytes(expect64);
  for (const mode of ["whole","byte","random"]) {
    const order=cfg.orders[schedules%cfg.orders.length];
    const [b,[w,s,d,h,t]]=layout(a,[40960,src.length+7,expect.length+13,4,8192],order);
    src.copy(b,s+3); crcTableBuf.copy(b,t);
    const word=k=>b.readUInt32LE(w+k);
    let i=0,j=0,mIdx=0,mStart=0;
    const tiny=mode==="byte", rand=mode==="random";
    check(a.inflate_init(w,2)===0,"concat init");
    let end=0,result=1,iter=0;
    while (true) {
      context=["concat",label,mode,mIdx,i,j,word(12)];
      if (++iter > 12*(src.length+expect.length+16)) throw Error("concat stalled");
      if (i===end && result!==2) {
        end=Math.min(src.length,i+(tiny?1:rand?1+random()%29:src.length));
      }
      const n=end-i;
      const k=Math.min(expect.length-j,tiny?1:rand?(iter%5===2?0:1+random()%127):expect.length);
      const eof=+(i+n===src.length);
      result=a.inflate_step(w,s,3+i,n,d,5+j,k,h,0,t,eof);
      concatCalls++;
      i+=word(0); j+=word(4);
      if (result===0) {
        check(i-mStart===members[mIdx].length,"exact member boundary "+mIdx);
        mStart=i; mIdx++;
        if (mIdx===members.length) {
          check(i===src.length && j===expect.length && b.subarray(d+5,d+5+j).equals(expect),"concat output");
          break;
        }
        check(a.inflate_init(w,2)===0,"concat re-init");
        result=1;
      } else {
        check(result===1 || result===2,"concat status "+result);
      }
    }
    schedules++;
  }
}

console.log(JSON.stringify({
  rawVectors: cfg.cases.length,
  zlibVectors: cfg.zlibCases.length,
  gzipVectors: cfg.gzipCases.length,
  gzipConcat: cfg.gzipConcat.length,
  invalid, schedules, calls, zlibCalls, gzipCalls, concatCalls,
  totalCalls: calls + zlibCalls + gzipCalls + concatCalls,
  cuts, referenceCuts, rejected, placements: cfg.orders.length,
}));
"""


def main():
    gz_cases, gz_concat = gzip_vectors()
    cfg = dict(
        stream=b64(expose_memory(WASM.read_bytes())),
        one=b64(expose_memory(ONE.read_bytes())),
        crc=b64(expose_memory(CRC_WASM.read_bytes())),
        orders=list(permutations(range(5))),
        cases=list(vectors()),
        zlibCases=zlib_vectors(),
        gzipCases=gz_cases,
        gzipConcat=gz_concat,
    )
    subprocess.run(["node", "-e", RUN], input=json.dumps(cfg), text=True, check=True)


if __name__ == "__main__":
    main()

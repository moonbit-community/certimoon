"""Compare all three release modes with an independent, bit-exact Python model."""
import base64
from bisect import bisect_right
import gzip
from itertools import permutations
import json
from pathlib import Path
import random
import struct
import subprocess
import zlib

from crc32_differential import reference_table
from deflate_dynamic import adversarial, dynamic, helper_exports
from zlib_differential import b64, expose_memory

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / "_build/wasm/release/build/moonbit-community/certimoon/binverify"
WASM = BUILD / "deflate/deflate.wasm"
LENGTHS = (0, 1, 2, 31, 32, 33, 255, 256, 32767, 32768, 32769, 65535, 65536, 100000)
LBASE = [3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258]
DBASE = [1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577]
CODES = [(int(f"{c:0{w}b}"[::-1], 2), w)
         for w, codes in [(8, range(48,192)), (9, range(400,512)),
                          (7, range(24)), (8, range(192,200)), (5, range(30))]
         for c in codes]


def tokenize(history, block, standard=False):
    """Price canonical fields using the RFC tables, independently of Wasm clz."""
    buf = history + block
    heads = {}
    fields = []
    tokens = []
    links = []

    # Insert online. The binary saves each prior head in a forward pass.
    def index(i):
        key = (int.from_bytes(buf[i:i+3], "little") * 506832829 >> 18) & 16383
        previous = heads.get(key, -1)
        if standard:
            assert i == len(links)
            links.append(previous & 65535)
        heads[key] = i
        return previous

    def search(i, j):
        best, source = 0, -1
        for _ in range(64 if standard else 1):
            if not 0 <= j < i or i-j > 32768:
                break
            length = 0
            while length < min(258, len(buf)-i) and buf[j+length] == buf[i+length]:
                length += 1
            if length > best:
                best, source = length, j
            if not standard or best >= 128 or i+best == len(buf):
                break
            j = links[j]
        if standard and best == 3 and i-source > 4096:
            return 0, -1
        return best, source

    def literal(i):
        tokens.append(buf[i])
        fields.append(CODES[buf[i]])

    if standard or len(block) >= 3:
        for i in range(min(len(history), len(buf)-2)):
            index(i)
    i = len(history)
    while i < len(buf):
        length, j = search(i, index(i) if i+3 <= len(buf) else -1)
        if standard and 3 <= length < 32 and i+4 <= len(buf):
            second, k = search(i+1, index(i+1))
            if second > length:
                literal(i)
                i += 1
                length, j = second, k
        if standard and length >= 3:
            for h in range(len(links), min(i+length, len(buf)-2)):
                index(h)
        if length < 3:
            literal(i)
            i += 1
        else:
            li, di = bisect_right(LBASE, length)-1, bisect_right(DBASE, i-j)-1
            tokens.append(257+li | (length-LBASE[li]) << 9 | di << 14 | (i-j-DBASE[di]) << 19)
            fields.extend([CODES[257+li], (length-LBASE[li], 0 if li == 28 else max(0, li//4-1)),
                           CODES[288+di], (i-j-DBASE[di], max(0, di//2-1))])
            i += length
    return fields, tokens, heads, links


def scratch_image(tokens, heads, links, block_length, standard):
    """Only the token prefix is replaced. Only Fast skips clearing heads for short blocks."""
    def words(values):
        raw = struct.pack(f"<{len(values)}I", *values)
        return b64(zlib.compress(raw, 1))

    table = [0] * 16384 if standard or block_length >= 3 else []
    for slot, position in heads.items():
        table[slot] = position + 1
    return words(tokens), words(table), b64(zlib.compress(struct.pack(f"<{len(links)}H", *links), 1))


def stream(fmt, data, dictionary, mode):
    header = tail = b""
    if fmt == "zlib":
        header = b"\x78\x01" if dictionary is None else (
            b"\x78\x20" + struct.pack(">I", zlib.adler32(dictionary)))
        tail = struct.pack(">I", zlib.adler32(data))
    elif fmt == "gzip":
        header = bytes.fromhex("1f8b08000000000000ff")
        tail = struct.pack("<II", zlib.crc32(data), len(data))
    encoded = bytearray(header)
    scratch = []
    commits = [(0, 0, 0, 0, 0, 0), (0, len(header), 0, 0, 0, 0)]
    hold = nb = 0

    def put(value, width):
        nonlocal hold, nb
        assert 0 <= value < 1 << width
        hold |= value << nb
        nb += width
        while nb >= 8:
            encoded.append(hold & 255)
            hold >>= 8
            nb -= 8

    for i in range(0, max(1, len(data)), 32768):
        block = data[i:i+32768]
        n = len(block)
        final = int(i+n == len(data))
        history = data[i-32768:i] if i else (dictionary or b"")[-32768:]
        fields, tokens, heads, links = tokenize(history, block, mode == 2) if mode else ([], [], {}, [])
        count = len(tokens)
        bits = 10 + sum(w for _, w in fields)
        tag = int(bool(mode))
        regions = []
        if mode == 2:
            candidate, regions = dynamic(tokens, bits)
            price = 3 + sum(w for _, w in candidate)
            if price < bits:
                fields, bits, tag = candidate, price, 2
        if mode:
            scratch.append((*scratch_image(tokens, heads, links, n, mode == 2), regions))
        if bits >= 8*(n+5) or nb+bits >= 8*(n+5+(nb > 5)):
            tag = 0
        put(final + tag*2, 3)
        if tag:
            for value, width in fields:
                put(value, width)
            if tag == 1:
                put(*CODES[256])
        if not tag or final:
            put(0, -nb % 8)
        if not tag:
            encoded += struct.pack("<HH", n, 65535-n) + block
        commits.append((i+n, len(encoded), hold, nb, count, tag))
        assert len(encoded)*8 + nb <= (len(header)+i+n+5*(1+i//32768))*8
    encoded += tail
    commits.append((len(data), len(encoded), 0, 0, count, tag))
    bound = len(data) + 5*max(1, (len(data)+32767)//32768) + len(header) + len(tail)
    assert len(encoded) <= bound and (mode or len(encoded) == bound)
    return bytes(encoded), commits, bound, scratch


def corpora(rng):
    for n in LENGTHS:
        data = rng.randbytes(n)
        for fmt, size in [("flate", None), ("flate", 40000), ("gzip", None),
                          *(("zlib", d) for d in (None, 0, 1, 256, 32768, 40000))]:
            yield "random", fmt, data, None if size is None else rng.randbytes(size)
    code = (ROOT / "internal/deflate/deflate.wasm.mbt").read_bytes()
    page = rng.randbytes(32768)
    for fmt in ["flate", "zlib", "gzip"]:
        for label, data in [("text", code*7), ("overlap", b"Z"*131073),
                            ("window", page*4), ("short", b"abcdefabc"),
                            ("longest", b"X"*259), ("single", b"A"*10000),
                            ("two", bytes(rng.randrange(2) for _ in range(30000))),
                            ("alphabet", bytes(range(256))), ("all", bytes(range(256))*420),
                            ("no-distance", bytes(x for i in range(32) for j in range(32)
                                                  for x in (i, j+32))),
                            ("three-way", page + b"Q"*32768 + b"z"), ("tie", bytes(range(144,174)))]:
            yield label, fmt, data, None
        # Exercise all bit offsets, including two-byte stored headers.
        for i in range(16):
            yield "mixed", fmt, bytes(range(160,160+i)) + b"B"*(32768-i) + page, None
        if fmt != "gzip":
            for d in [1, 2, 3, 4, 5, 17, 257, 8193, 32768, 40000]:
                seed = rng.randbytes(d)
                yield "dictionary", fmt, (seed[-32768:]*260)[:259], seed
            for length in LBASE:
                yield "length", fmt, page[-length:] + b"\xff", page[-512:]


def match_limits():
    """Force both ends of every length and distance range into a single token."""
    rng = random.Random(32768258)
    lengths = sorted(set(LBASE + [n-1 for n in LBASE[1:]]))
    distances = sorted(set(DBASE + [n-1 for n in DBASE[1:]] + [32768]))
    for i in range(max(len(lengths), len(distances))):
        length, dist = lengths[i % len(lengths)], distances[i % len(distances)]
        if length == 3 and dist > 4096:
            length = 4  # Both modes can emit this distance despite the short-match cutoff.
        li = bisect_right(LBASE, length)-1
        di = bisect_right(DBASE, dist)-1
        # Regenerate a dictionary if a later hash collision hid position zero.
        for _ in range(100):
            seed = rng.randbytes(dist)
            data = (seed * ((length+dist-1)//dist))[:length]
            fields, tokens, _, _ = tokenize(seed, data)
            if len(tokens) == 1 and fields[2] == CODES[288+di] and fields[3][0] == dist-DBASE[di]:
                assert fields[0] == CODES[257+li] and fields[1][0] == length-LBASE[li]
                break
        else:
            raise AssertionError((length, dist))
        token = 257+li | (length-LBASE[li]) << 9 | di << 14 | (dist-DBASE[di]) << 19
        yield "limit", "flate" if i % 2 == 0 else "zlib", data, seed, token


def chain_cases():
    """Pin exact tokens, including the last affordable probe and the next one."""
    def match(n, d):
        li, di = bisect_right(LBASE, n)-1, bisect_right(DBASE, d)-1
        return 257+li | (n-LBASE[li]) << 9 | di << 14 | (d-DBASE[di]) << 19

    for count in (1, 63, 64):
        seed = b"ABCxy!" + b"ABCx?" * count
        want = [match(5, len(seed))] if count < 64 else [match(4, 5), 121]
        yield f"chain-{count+1}", b"ABCxy", seed, want
    for distance in (4096, 4097):
        seed = b"ABC" + b"!" * (distance-3)
        yield "cutoff", b"ABC", seed, [match(3, distance)] if distance == 4096 else list(b"ABC")
    yield "lazy-fixed", b"ABCDEFG", b"BCDEFG!ABC?", [65, match(6, 12)]
    # The second match starts in the first one's interior. Its distance
    # distinguishes a complete index from a token-start-only index.
    yield "interior", b"ABCDEFG!BCDE", b"ABCDEFG?", [match(7, 8), 33, match(4, 7)]
    yield "seam", b"AB"*129, b"AB", [match(258, 2)]


def vectors():
    rng = random.Random(195119521950)
    carries = set()
    def probes():
        for name, data, seed, expected in chain_cases():
            _, ts, _, _ = tokenize(seed, data, True)
            assert ts == expected, (name, ts, expected)
            yield name, "flate", data, seed, None
            yield name, "zlib", data, seed, None
        for case in corpora(rng):
            yield (*case, None)
        yield from match_limits()

    for label, fmt, data, dictionary, token in probes():
        for mode in [0, 1, 2]:
            encoded, commits, bound, scratch = stream(fmt, data, dictionary, mode)
            if mode:
                if label in ("text", "overlap", "window", "dictionary"):
                    assert len(encoded) < len(data)//2, (fmt, label, len(encoded))
                if label == "random" and len(data) >= 255:
                    assert commits[2][-1] == 0
                if label == "mixed":
                    carries.add(commits[2][3])
                    assert commits[3][-1] == 0
                if label == "tie" and mode == 1:
                    assert commits[2][-1] == 0
                if mode == 2:
                    if label in ("text", "single", "two", "overlap", "no-distance"):
                        assert commits[2][-1] == 2, (label, commits)
                    if label == "no-distance":
                        assert commits[2][4] == len(data)
                    if len(data) <= 2:
                        assert commits[2][-1] == 1
                    if label in ("lazy-fixed", "interior", "chain-64", "chain-65"):
                        assert commits[2][-1] == 1
                    if label == "three-way":
                        assert [c[-1] for c in commits[2:-1]] == [0, 2, 1]
            suffix = rng.randbytes(1+rng.randrange(50))
            yield [fmt, b64(data), None if dictionary is None else b64(dictionary),
                   b64(encoded), commits, b64(suffix), mode, bound, token if mode else None, scratch]
    assert carries == set(range(8)), carries


RUNNER = r"""
const cfg = JSON.parse(require("fs").readFileSync(0, "utf8"));
if (process.versions.node.split(".")[0] !== "22") throw Error("use Node.js v22");
const unpack = x => Buffer.from(x, "base64");
const {inflateSync} = require("node:zlib");
const modules = {};
for (const [name, wasm] of Object.entries(cfg.modules)) {
  const mod = new WebAssembly.Module(unpack(wasm));
  if (WebAssembly.Module.imports(mod).length) throw Error(name + " has imports");
  modules[name] = new WebAssembly.Instance(mod).exports;
}
function layout({memory}, sizes, order, salt, shareEmpty = false) {
  let end = 16387;
  const p = [];
  let empty;
  for (const i of order) {
    if (shareEmpty && sizes[i] === 0) {
      if (empty !== undefined) {
        p[i] = empty;
        continue;
      }
      empty = end;
    }
    p[i] = end;
    end += sizes[i] + 17 + 2*i;
  }
  if (memory.buffer.byteLength < end)
    memory.grow(Math.ceil((end - memory.buffer.byteLength) / 65536));
  const b = Buffer.from(memory.buffer);
  b.fill((salt % 255) + 1);
  p.forEach((ptr, i) => b.writeUInt32LE(sizes[i], ptr - 4));
  return [b, p];
}
function* placements(sizes) {
  const canShare = sizes.filter(n => n === 0).length >= 2;
  for (const order of cfg.orders) {
    yield [order, false];
    if (canShare) yield [order, true];
  }
}
const enc = modules.deflate, table = unpack(cfg.table);
// Probe the same private functions with histograms and invalid proposals
// that would be difficult or impossible to force through the matcher.
{
  const [b,[w]]=layout(enc,[360512],[0],0);
  const a=w+327744;
  const put=(p,arr)=>arr.forEach((v,i)=>b.writeUInt32LE(v,p+4*i));
  const check=(p,arr)=>arr.forEach((v,i)=>{
    if (b.readUInt32LE(p+4*i)!==v) throw Error(JSON.stringify({p,i,v,got:b.readUInt32LE(p+4*i)}));
  });
  for (const [freq,depth,lens,scaled] of cfg.probes.builds) {
    put(a+64,freq);
    if (enc.build(a+64,a+1536,freq.length,depth,a+8192)!==1) throw Error("tree builder");
    check(a+1536,lens);
    check(a+64,scaled);
  }
  for (const [ll,dd,runs] of cfg.probes.runs) {
    put(a+1536,ll);
    put(a+2688,dd);
    b.fill(0,a+1344,a+1420);
    if (enc.rle(a,ll.length,dd.length)!==runs.length) throw Error("run count");
    check(a+3072,runs);
  }
  for (const [lens,d,empty,ok] of [
      [[1],7,0,0], [[1,1],7,0,1], [[1,1,1],15,0,0], [[2],15,0,0],
      [[1],15,0,1], [[0],15,1,1], [[0],15,0,0], [[16],15,0,0], [[8],7,0,0]]) {
    put(a+1536,lens);
    if (enc.assign(a+1536,lens.length,d,empty,a+6144)!==ok) throw Error("Kraft check");
  }
  put(a+2816,Array(19).fill(1));
  put(a+1536,Array(257).fill(0));
  put(a+2688,[0]);
  for (const bad of [[16], [19], [0x100], [18 | 128<<8], [17 | 8<<8], [18], [18 | 127<<8,18 | 127<<8]]) {
    put(a+3072,bad);
    if (enc.runs(a,257,1,4,bad.length)!==0) throw Error("invalid RLE accepted");
  }
  // The same valid run stream must fail if its last output width changes,
  // if a CL symbol is uncovered, or if a symbol 16 starts the stream.
  const zeros=[18 | 127<<8,18 | 109<<8];
  put(a+3072,zeros);
  if (enc.runs(a,257,1,4,2)!==16) throw Error("exact RLE expansion");
  put(a+2688,[1]);
  if (enc.runs(a,257,1,4,2)!==0) throw Error("mismatched last distance");
  put(a+2688,[0]);
  put(a+2816+18*4,[0]);
  if (enc.runs(a,257,1,4,2)!==0) throw Error("uncovered run");
  put(a+2816,Array(19).fill(0));
  put(a+2816,[1]);
  put(a+2816+18*4,[1]);
  if (enc.order(a)!==4 || enc.header(a,257,1,4)!==0) throw Error("missing EOB");
  put(a+2560,[1]);
  if (enc.header(a,257,1,4)!==1) throw Error("minimal header");
  check(a+4608,[14,3,3,259,259]);
  put(a+2816+15*4,[1]);
  if (enc.order(a)!==19 || enc.header(a,257,1,18)!==0) throw Error("omitted CL suffix");

  // A maximum match uses zero length extra bits and 13 distance extra
  // bits. Test positive pricing before perturbing one condition at a time.
  put(w+12,[0]);
  put(a,[49]);
  put(a+1536+285*4,[1]);
  put(a+2688+29*4,[1]);
  const price=(s,ds,nl=286,nd=30)=>{
    put(w+64,[s | ds<<14]);
    return enc.price(w,1,258,nl,nd,32,1);
  };
  if (price(285,29)!==6) throw Error("maximum-match price");
  for (const args of [[285,29,285],[285,29,286,29],[256,0],[0,0],[284,29],[285,30]]) {
    if (price(...args)!==0) throw Error("invalid token coverage");
  }
  put(a+2688+29*4,[0]);
  if (price(285,29)!==0) throw Error("uncovered distance");
  put(a+2688+29*4,[1]);
  put(a,[48]);
  if (price(285,29)!==0) throw Error("fixed tie");
  put(a,[1000]);
  for (const carry of [0,1,5,6,7]) {
    put(w+12,[carry]);
    for (const n of [1,2,4]) {
      const stored=8*(n+5+(carry>5));
      for (const bits of [8*(n+5)-1,8*(n+5),stored-carry-1,stored-carry]) {
        const ok=bits<8*(n+5) && bits+carry<stored;
        for (const last of [0,1]) {
          const want=ok ? (bits+carry+7*last)>>3 : 0;
          if (enc.price(w,0,n,257,1,bits-1,last)!==want) throw Error("stored tie");
        }
      }
    }
  }
}
// Exercise the actual fallback in isolation after dynamic rejection. Poison
// both lookup tables to catch any attempt to rebuild the index or rescan.
for (const tag of [0,1]) {
  const [,input,seed,ref,commits]=cfg.cases.find(([fmt,input,seed,,cs,,mode])=>
    fmt==="flate" && mode===2 && cs.length===4 && cs[2][5]===tag &&
    (tag ? unpack(input).equals(Buffer.from("ABCDEFG")) : seed===null));
  const src=unpack(input), hist=unpack(seed || ""), expected=unpack(ref);
  const n=src.length, size=expected.length;
  const [b,[s,h,d,w]]=layout(enc,[n,hist.length,size,360512],[0,1,2,3],5);
  src.copy(b,s);
  hist.copy(b,h);
  b.fill(0,w,w+24);
  const count=enc.scan(h,hist.length,s,n,w);
  const price=b.readUInt32LE(w+327744);
  if (count!==commits[2][4] || enc.propose(w,count,n,d,size,1)!==0 ||
      b.readUInt32LE(w+327744)!==price) throw Error("rejected proposal");
  b.fill(0xa5,w+131136,w+327744);
  const image=Buffer.from(b);
  if (enc.basic(h,count,s,n,d,size-1,2,1,w)!==-2 || !b.equals(image))
    throw Error("short fallback");
  expected.copy(image,d);
  commits[2].forEach((value,i)=>image.writeUInt32LE(value,w+4*i));
  if (enc.basic(h,count,s,n,d,size,2,1,w)!==size || !b.equals(image))
    throw Error("fallback did not reuse the scan");
}
let checks = 0, decodes = 0;
for (const [fmt,input,seed,ref,commits,extra,mode,bound,token,images] of cfg.cases) {
  const unzip = s => inflateSync(unpack(s));
  const scratch = images.map(([t,h,l,regions]) => [unzip(t),unzip(h),unzip(l),
    regions.map(([off,raw])=>[off,unzip(raw)])]);
  const data = unpack(input), wire = unpack(ref), suffix = unpack(extra);
  const gz = fmt === "gzip", raw = fmt === "flate", has = seed === null ? 0 : 1;
  const aux = gz ? table : unpack(seed || "");
  const n = data.length, work = [64,196672,360512][mode];
  const caps = new Set([bound, bound-1, 0, bound+37]);
  for (const [, k] of commits) if (k) { caps.add(k-1); caps.add(k); }
  const cases = [...caps].map(cap => [cap,mode,work+(cap===bound ? 0 : 17),
                                     aux.length+(gz && cap>bound ? 13 : 0)]);
  if (has) cases.push([bound,mode,work,aux.length,-1]);
  if (!has && !gz) cases.push([bound,mode,work,32768,0]);
  if (mode) {
    for (const [m,nw] of [[0,0],[0,63],[-1,63],[-1,64],[2,64],[99,196671],
                           [1,0],[1,63],[1,64],[1,196671],[2,63],[2,196672],[2,360511],
                           [3,63],[3,64],[-1,360512],[3,360512],[99,360512]])
      cases.push([bound,m,nw,aux.length]);
    if (gz) cases.push([bound,0,64,8191],[bound,2,64,0],[bound,1,196672,8191],[bound,2,360512,8191],[bound,3,360512,8191]);
  }
  let successes = 0;
  for (const [cap,m,nw,nt,flag=has] of cases) {
    const status = nw < 64 || (gz && nt < 8192) ? -4 : ![0,1,2].includes(m) ? -1 :
                   nw<[64,196672,360512][m] ? -4 : cap<wire.length ? -2 : wire.length;
    const ctl = commits.filter(([, k]) => k<=cap).at(-1);
    const sizes = [n,cap,nt,nw];
    for (const [order,share] of placements(sizes)) {
      const [b,[s,d,t,w]] = layout(enc,sizes,order,checks++,share);
      data.copy(b,s);
      aux.copy(b,t,0,Math.min(nt,aux.length));
      for (let j=0;j<Math.min(nw,64);j++) b[w+j] = (checks*17+j*73)&255;
      const want = Buffer.from(b);
      const result = gz ? enc.gzip_deflate(s,d,m,t,w) :
        (raw ? enc.deflate_raw : enc.zlib_deflate)(s,d,m,t,flag,w);
      if (status>=0 || status===-2) {
        wire.copy(want,d,0,ctl[1]);
        ctl.forEach((v,i)=>want.writeUInt32LE(v,w+4*i));
        // Tokenization runs before preflight. Include the first failed block,
        // stopping at the first uncommitted predecessor (header or block).
        for (let i=0; i<scratch.length && cap>=commits[i+1][1]; i++) {
          scratch[i][0].copy(want,w+64);
          scratch[i][1].copy(want,w+131136);
          scratch[i][2].copy(want,w+196672);
          for (const [off,bytes] of scratch[i][3]) bytes.copy(want,w+327744+off);
        }
      }
      if (result!==status || !b.equals(want)) {
        const at=b.findIndex((v,i)=>v!==want[i]);
        throw Error(JSON.stringify({fmt,n,cap,m,nw,nt,flag,order,share,result,status,at,
            actual:b[at],expected:want[at],s,d,t,w,ctl}));
      }
      if (status<0) continue;
      if (token !== null && (b.readUInt32LE(w+16) !== 1 || b.readUInt32LE(w+64) !== token))
        throw Error(JSON.stringify({fmt,n,nt,token,actual:b.readUInt32LE(w+64)}));
      successes++;
      const dec=modules[fmt], len=result;
      const [buf,[a,o,u,v]]=layout(dec,[len+suffix.length,n,aux.length,4096],order,checks);
      b.copy(buf,a,d,d+len);
      suffix.copy(buf,a+len);
      aux.copy(buf,u);
      const out=gz ? dec.gzip_inflate_member(a,o,u,v) : raw ?
        dec.flate_inflate_dict(a,o,u,v) : dec.zlib_inflate_dict(a,o,u,flag,v);
      if (out!==n || buf.readUInt32LE(v)!==len || !buf.subarray(o,o+n).equals(data))
        throw Error(JSON.stringify({fmt,n,out,len,consumed:buf.readUInt32LE(v),nt,m}));
      decodes++;
    }
  }
  if (!successes) throw Error("no successful encoding");
}
process.stdout.write(JSON.stringify({checks,decodes}));
"""


def main():
    cases = list(vectors())
    # Every successful buffer is compared byte-for-byte with this Python-
    # decoded wire image, even when capacities or placements differ.
    for fmt, data, seed, encoded, _, suffix, mode, _, _, _ in cases:
        original, wire, rest = map(base64.b64decode, (data, encoded, suffix))
        kw = {} if seed is None else {"zdict": base64.b64decode(seed)}
        decoder = zlib.decompressobj({"flate": -15, "zlib": 15, "gzip": 31}[fmt], **kw)
        assert decoder.decompress(wire + rest) + decoder.flush() == original, (fmt, mode)
        assert decoder.eof and decoder.unused_data == rest
        if fmt == "gzip":
            assert gzip.decompress(wire) == original
    modules = {m: b64(expose_memory((BUILD / m / f"{m}.wasm").read_bytes()))
               for m in ("deflate", "flate", "zlib", "gzip")}
    # Resolve private functions from the extracted direct-call graph.
    from extract_wasm_export import (disassemble_wasm, extract_export_closure,
                                     find_wasm_tools, parse_module_wat)
    binary = WASM.read_bytes()
    parsed = parse_module_wat(disassemble_wasm(WASM, binary, find_wasm_tools()))
    funcs, _, _, _ = extract_export_closure(parsed, ["deflate_raw", "zlib_deflate", "gzip_deflate"])
    by_id = {f.orig_index: f for f in funcs}
    def calls(i):
        return [int(line.split()[1]) for line in by_id[i].wat.splitlines()
                if line.strip().startswith("call ")]
    entry, = calls(parsed.exports["deflate_raw"])
    block = calls(calls(entry)[-1])[-1]
    scan, _, propose, retry, basic = calls(block)
    assert retry == basic and scan != basic
    helper = calls(propose)
    ids = dict(scan=scan, propose=propose, basic=basic,
               build=helper[1], rle=helper[5], order=helper[7], assign=helper[8],
               header=helper[11], runs=helper[12], price=helper[13])
    modules["deflate"] = b64(helper_exports(expose_memory(binary), ids))
    orders = list(permutations(range(4)))
    random.Random(1951).shuffle(orders)
    config = dict(modules=modules, cases=cases, probes=adversarial(), orders=orders, table=b64(b"".join(reference_table())))
    result = json.loads(subprocess.check_output(["node", "-e", RUNNER], input=json.dumps(config).encode()))
    print(f"{result['checks']} memory comparisons, {result['decodes']} Wasm prefix "
          f"decodes and {len(cases)} Python wire-image round trips passed")


if __name__ == "__main__":
    main()

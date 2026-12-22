"""Check M15's release binaries, including partial commits and every memory byte."""
import base64
import gzip
from itertools import permutations
import json
from pathlib import Path
import random
import struct
import subprocess
import zlib

from crc32_differential import reference_table
from zlib_differential import b64, expose_memory

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / "_build/wasm/release/build/moonbit-community/certimoon/binverify"
WASM = BUILD / "deflate/deflate.wasm"
LENGTHS = (0, 1, 2, 31, 32, 33, 255, 256, 32767, 32768, 32769, 65535, 65536, 100000)


def stream(fmt, data, dictionary):
    """Reference bytes and all transaction boundaries, including framing."""
    header = tail = b""
    if fmt == "zlib":
        header = b"\x78\x01" if dictionary is None else (
            b"\x78\x20" + struct.pack(">I", zlib.adler32(dictionary)))
        tail = struct.pack(">I", zlib.adler32(data))
    elif fmt == "gzip":
        header = bytes.fromhex("1f8b08000000000000ff")
        tail = struct.pack("<II", zlib.crc32(data), len(data))
    encoded = bytearray(header)
    commits = [(0, 0), (0, len(header))]
    for i in range(0, max(1, len(data)), 32768):
        block = data[i:i + 32768]
        n = len(block)
        encoded += struct.pack("<BHH", i + n == len(data), n, 65535 - n) + block
        commits.append((i + n, len(encoded)))
    encoded += tail
    commits.append((len(data), len(encoded)))
    framing = {"flate": 0, "zlib": 6 if dictionary is None else 10, "gzip": 18}[fmt]
    assert len(encoded) == len(data) + 5 * max(1, (len(data) + 32767) // 32768) + framing
    return bytes(encoded), commits


def vectors():
    rng = random.Random(195119521950)
    for n in LENGTHS:
        data = rng.randbytes(n)
        for fmt, size in [("flate", None), ("flate", 40000), ("gzip", None),
                          *(("zlib", d) for d in (None, 0, 1, 256, 32768, 40000))]:
            dictionary = None if size is None else rng.randbytes(size)
            encoded, commits = stream(fmt, data, dictionary)
            suffix = rng.randbytes(1 + rng.randrange(50))
            yield [fmt, b64(data), None if dictionary is None else b64(dictionary),
                   b64(encoded), commits, b64(suffix)]


RUNNER = r"""
const cfg = JSON.parse(require("fs").readFileSync(0, "utf8"));
if (process.versions.node.split(".")[0] !== "22") throw Error("use Node.js v22");
const unpack = x => Buffer.from(x, "base64");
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
const enc = modules.deflate, table = unpack(cfg.table), results = [];
let checks = 0, decodes = 0;
for (const [fmt, input, seed, ref, commits, extra] of cfg.cases) {
  const data = unpack(input), wire = unpack(ref), suffix = unpack(extra);
  const gz = fmt === "gzip", raw = fmt === "flate", has = seed === null ? 0 : 1;
  const aux = gz ? table : unpack(seed || "");
  const n = data.length, bound = wire.length;
  const caps = new Set([bound, bound-1, 0, bound+37]);
  for (const [, k] of commits) if (k) { caps.add(k-1); caps.add(k); }
  const cases = [...caps].map(cap => [cap, 0, cap === bound ? 64 : 79,
                                     aux.length + (gz && cap > bound ? 13 : 0)]);
  for (const [mode, work] of [[0,0],[0,63],[-1,63],[-1,64],[1,95],[2147483647,64]])
    cases.push([bound, mode, work, aux.length]);
  if (gz) cases.push([bound,0,64,8191],[bound,7,64,0]);
  let actual;
  // A noncanonical nonzero dictionary flag must select the same framing.
  if (has) cases.push([bound,0,64,aux.length,-1]);
  for (const [cap, mode, nw, nt, flag = has] of cases) {
    const status = nw < 64 || (gz && nt < 8192) ? -4 : mode !== 0 ? -1 :
                   cap < bound ? -2 : bound;
    const [consumed, produced] = commits.filter(([, k]) => k <= cap).at(-1);
    const sizes = [n,cap,nt,nw];
    for (const [order, shareEmpty] of placements(sizes)) {
      const [b, [src, dst, t, w]] = layout(enc, sizes, order, checks++, shareEmpty);
      data.copy(b, src);
      aux.copy(b, t, 0, Math.min(nt, aux.length));
      // Arbitrarily different dirty bytes in all control words and the unused tail.
      for (let j=0; j<nw; j++) b[w+j] = (checks*17 + j*73) & 255;
      const want = Buffer.from(b);
      if (status >= 0 || status === -2) {
        wire.copy(want, dst, 0, produced);
        [consumed,produced,0,0,0,0].forEach((v,i)=>want.writeUInt32LE(v,w+4*i));
      }
      const result = gz ? enc.gzip_deflate(src,dst,mode,t,w) :
        (raw ? enc.deflate_raw : enc.zlib_deflate)(src,dst,mode,t,flag,w);
      if (result !== status || !b.equals(want)) {
        const at = b.findIndex((v,i) => v !== want[i]);
        throw Error(JSON.stringify({fmt,n,cap,mode,nw,nt,flag,order,shareEmpty,result,status,at,
                                    actual:b[at],expected:want[at],src,dst,t,w}));
      }
      if (result === bound && !actual) actual = Buffer.from(b.subarray(dst,dst+bound));
    }
  }
  const dec = modules[fmt];
  for (const z of [Buffer.alloc(0), suffix]) {
    const [b,[s,d,t,w]] = layout(dec,[bound+z.length,n,aux.length,4096],[3,1,0,2],checks);
    actual.copy(b,s);
    z.copy(b,s+bound);
    aux.copy(b,t);
    const result = gz ? dec.gzip_inflate_member(s,d,t,w) : raw ?
      dec.flate_inflate_dict(s,d,t,w) : dec.zlib_inflate_dict(s,d,t,has,w);
    if (result !== n || b.readUInt32LE(w) !== bound || !b.subarray(d,d+n).equals(data))
      throw Error(JSON.stringify({fmt,n,result,bound,consumed:b.readUInt32LE(w),nt:aux.length}));
    decodes++;
  }
  results.push(actual.toString("base64"));
}
process.stdout.write(JSON.stringify({checks,decodes,results}));
"""


def main():
    cases = list(vectors())
    modules = {m: b64(expose_memory((BUILD / m / f"{m}.wasm").read_bytes()))
               for m in ("deflate", "flate", "zlib", "gzip")}
    config = dict(modules=modules, cases=cases, orders=list(permutations(range(4))),
                  table=b64(b"".join(reference_table())))
    result = json.loads(subprocess.check_output(["node", "-e", RUNNER], input=json.dumps(config).encode()))
    assert len(result["results"]) == len(cases)
    for vector, actual in zip(cases, result["results"]):
        fmt, data, seed, _, _, suffix = vector
        original, wire, suffix = map(base64.b64decode, (data, actual, suffix))
        kw = {} if seed is None else {"zdict": base64.b64decode(seed)}
        decoder = zlib.decompressobj({"flate": -15, "zlib": 15, "gzip": 31}[fmt], **kw)
        assert decoder.decompress(wire + suffix) + decoder.flush() == original
        assert decoder.eof and decoder.unused_data == suffix
        if fmt == "gzip":
            assert gzip.decompress(wire) == original
    print(f"{result['checks']} whole-memory comparisons, {result['decodes']} Wasm prefix "
          f"decodes and {len(cases)} Python round trips passed")


if __name__ == "__main__":
    main()

// Integration test for js/certimoon.mjs across all 7 verified Wasm codecs.

import assert from "node:assert/strict";
import zlib from "node:zlib";
import { loadCodecs } from "./certimoon.mjs";

const codecs = loadCodecs();
const te = new TextEncoder();

// 1. CRC-32 and Adler-32
const sample = te.encode("123456789");
assert.equal(codecs.crc32(sample), 0xcbf43926);
assert.equal(
  codecs.crc32(sample.subarray(4), codecs.crc32(sample.subarray(0, 4))),
  0xcbf43926,
);
assert.equal(codecs.adler32(sample), 0x091e01de);
assert.equal(
  codecs.adler32(sample.subarray(4), codecs.adler32(sample.subarray(0, 4))),
  0x091e01de,
);

// 2. One-shot flate / zlib / gzip deflate & inflate (all 3 modes + preset dict + concat gzip)
const payload = te.encode(
  "CertiMoon formally verified WebAssembly compression! ".repeat(800),
);
const dict = te.encode("preset dictionary CertiMoon WebAssembly ".repeat(64));

for (const mode of ["store", "fast", "standard"]) {
  // Raw DEFLATE
  const rawWire = codecs.flateDeflate(payload, { mode });
  assert.deepEqual(new Uint8Array(zlib.inflateRawSync(rawWire)), payload);
  const rawOut = codecs.flateInflate(rawWire, payload.length);
  assert.deepEqual(rawOut.data, payload);
  assert.equal(rawOut.consumed, rawWire.length);

  // Raw DEFLATE with preset dictionary
  const rawDictWire = codecs.flateDeflate(payload, { mode, dict });
  const rawDictOut = codecs.flateInflate(rawDictWire, payload.length, dict);
  assert.deepEqual(rawDictOut.data, payload);

  // Zlib (with and without FDICT)
  const zWire = codecs.zlibDeflate(payload, { mode });
  assert.deepEqual(new Uint8Array(zlib.inflateSync(zWire)), payload);
  assert.deepEqual(codecs.zlibInflate(zWire, payload.length).data, payload);

  const zDictWire = codecs.zlibDeflate(payload, { mode, dict });
  assert.deepEqual(
    new Uint8Array(zlib.inflateSync(zDictWire, { dictionary: dict })),
    payload,
  );
  assert.deepEqual(codecs.zlibInflate(zDictWire, payload.length, dict).data, payload);

  // Gzip single member & concatenated two-member
  const g1 = codecs.gzipDeflate(payload.subarray(0, 5000), { mode });
  const g2 = codecs.gzipDeflate(payload.subarray(5000), { mode });
  const concatGzip = new Uint8Array(g1.length + g2.length);
  concatGzip.set(g1, 0);
  concatGzip.set(g2, g1.length);
  assert.deepEqual(new Uint8Array(zlib.gunzipSync(concatGzip)), payload);

  const firstMember = codecs.gzipInflateMember(concatGzip, payload.length);
  assert.deepEqual(firstMember.data, payload.subarray(0, 5000));
  assert.equal(firstMember.consumed, g1.length);

  const allGzip = codecs.gzipInflate(concatGzip, payload.length);
  assert.deepEqual(allGzip.data, payload);
  assert.equal(allGzip.consumed, concatGzip.length);
}

// 3. IncrementalEncoder with SyncFlush (mid-stream interactive decode) + IncrementalDecoder
for (const format of ["flate", "zlib", "gzip"]) {
  for (const mode of ["store", "fast", "standard"]) {
    const enc = codecs.createIncrementalEncoder({ format, mode, chunkCap: 1024 });
    const dec = codecs.createIncrementalDecoder({ format, chunkCap: 777 });

    const p1 = te.encode("message one before sync flush! ".repeat(50));
    const p2 = te.encode("message two after first sync flush! ".repeat(400));
    const p3 = te.encode("final message after empty sync flush!");

    const w1 = enc.syncFlush(p1);
    const out1 = dec.push(w1);
    assert.deepEqual(out1, p1, `${format}/${mode} mid-stream syncFlush #1`);

    const w2a = enc.push(p2.subarray(0, 3000));
    const w2b = enc.syncFlush(p2.subarray(3000));
    const out2a = dec.push(w2a);
    const out2b = dec.push(w2b);
    const got2 = new Uint8Array(out2a.length + out2b.length);
    got2.set(out2a, 0);
    got2.set(out2b, out2a.length);
    assert.deepEqual(got2, p2, `${format}/${mode} mid-stream syncFlush #2`);

    // Empty SyncFlush
    const wEmpty = enc.syncFlush();
    assert.equal(dec.push(wEmpty).length, 0);

    const w3 = enc.finish(p3);
    const out3 = dec.push(w3, { eof: true });
    assert.deepEqual(out3, p3, `${format}/${mode} finish after syncFlush`);
    assert.equal(dec.eof, true);
    assert.equal(dec.unusedInput.length, 0);

    // Cross-check complete wire against Node's native zlib
    const wireParts = [w1, w2a, w2b, wEmpty, w3];
    const totalLen = wireParts.reduce((a, b) => a + b.length, 0);
    const fullWire = new Uint8Array(totalLen);
    let pos = 0;
    for (const part of wireParts) {
      fullWire.set(part, pos);
      pos += part.length;
    }
    const expected = new Uint8Array(p1.length + p2.length + p3.length);
    expected.set(p1, 0);
    expected.set(p2, p1.length);
    expected.set(p3, p1.length + p2.length);
    const nativeDecoded =
      format === "flate"
        ? zlib.inflateRawSync(fullWire)
        : format === "zlib"
          ? zlib.inflateSync(fullWire)
          : zlib.gunzipSync(fullWire);
    assert.deepEqual(new Uint8Array(nativeDecoded), expected);
  }
}

// 4. Incremental zlib FDICT resumable NeedDictionary flow
{
  const zDictWire = codecs.zlibDeflate(payload.subarray(0, 4096), {
    mode: "standard",
    dict,
  });
  const dec = codecs.createIncrementalDecoder({ format: "zlib", chunkCap: 512 });
  const firstOut = dec.push(zDictWire);
  assert.equal(firstOut.length, 0);
  assert.equal(dec.needsDictionary, true);
  assert.equal(dec.dictId, codecs.adler32(dict));
  dec.setDictionary(dict);
  const rest = dec.push(dec.unusedInput, { eof: true });
  assert.equal(dec.eof, true);
  assert.deepEqual(rest, payload.subarray(0, 4096));
}

console.log(
  JSON.stringify({
    status: "OK",
    codecs: 7,
    node: process.version,
  }),
);

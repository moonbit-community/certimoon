# CertiMoon JS / Node WebAssembly ABI

CertiMoon's formally verified release `.wasm` binaries (`zlib.wasm/exports/*`) keep
linear memory private so every proof theorem covers the exact untouched
MoonBit release artifact. For JavaScript / Node.js consumers,
[`tools/export_js_abi.py`](../tools/export_js_abi.py) emits explicit
memory-export artifacts (`(export "memory" (memory 0))`) for all 7 codecs and
mechanically verifies that every non-export Wasm section (code, data, types,
functions, memories) is byte-for-byte identical to the verified binary.

## Generating the artifacts

```sh
# 1. Build the 7 release Wasm binaries (if not already built)
for pkg in crc32 flate zlib gzip deflate stream_encode stream_decode; do
  moon build "zlib.wasm/exports/$pkg" --target wasm --release
done

# 2. Export explicit memory-export .wasm artifacts + manifest.json to _build/js-abi/
python3 -B tools/export_js_abi.py

# 3. Run the zero-dependency Node.js v22 integration test suite
node js/certimoon_test.mjs
```

## Usage

```js
import { loadCodecs } from "./js/certimoon.mjs";

const codecs = loadCodecs(); // defaults to _build/js-abi/

const compressed = codecs.gzipDeflate("hello certimoon", { mode: "standard" });
const { data } = codecs.gzipInflate(compressed, 64);

const enc = codecs.createIncrementalEncoder({ format: "zlib", mode: "fast" });
const frame1 = enc.syncFlush("interactive message 1");
const frame2 = enc.finish("final message");
```

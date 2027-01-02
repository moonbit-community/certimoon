# `moonbit-community/zlib.wasm`

Formally verified RFC 1950 (`zlib`), RFC 1951 (`flate` / DEFLATE), RFC 1952 (`gzip`), IEEE `crc32` (8-way slicing-by-8), and SIMD `adler32` for MoonBit's `--target wasm` backend, extracted from [CertiMoon](https://github.com/moonbit-community/certimoon).

Every release Wasm kernel is verified from scratch in HOL Light (`hol-light.mbt`) for memory safety, termination, exact RFC compliance, and round-trip invertibility with zero trusted axioms beyond HOL Light's three standard axioms.

## Target Requirement

This module compiles inline WebAssembly linear-memory, bulk-memory, and SIMD128 kernels and targets **`--target wasm` only** (zero external dependencies beyond `moonbitlang/core`).

## Packages

| Package | Contents |
|---|---|
| `moonbit-community/zlib.wasm` | **RFC 1950 zlib** one-shot and incremental streaming encode/decode (Store / Fast / Standard, `SyncFlush`, preset `FDICT` dictionaries, SIMD Adler-32) |
| `moonbit-community/zlib.wasm/flate` | **RFC 1951 raw DEFLATE** one-shot and incremental streaming encode/decode (shared `FlushAction`, `StreamStatus`, `StreamProgress`, `StreamError`) |
| `moonbit-community/zlib.wasm/gzip` | **RFC 1952 gzip** one-shot and incremental streaming encode/decode (multi-member concatenation, 4 GiB+ `ISIZE` wraparound, slice-by-8 CRC-32) |
| `moonbit-community/zlib.wasm/crc32` | Reusable 8 KiB slice-by-8 IEEE CRC-32 (`Table`, `checksum`, `update`, `update_bytes`) |
| `moonbit-community/zlib.wasm/adler32` | SIMD128 Adler-32 (`checksum`, `update`, `update_bytes`) |
| `moonbit-community/zlib.wasm/raw/*` | Low-level `#borrow` linear-memory kernel packages (`raw/crc32`, `raw/adler32`, `raw/inflate`, `raw/deflate`, `raw/stream_encode`, `raw/stream_decode`) used directly by `exports/*` and zero-allocation callers |
| `moonbit-community/zlib.wasm/exports/*` | Standalone `foreign_library` Wasm export shims (`crc32`, `flate`, `zlib`, `gzip`, `deflate`, `stream_encode`, `stream_decode`) for JS/Node and standalone `.wasm` consumers |

## Quick Usage (`--target wasm`)

Add `"moonbit-community/zlib.wasm"` to your `moon.mod`, then import the root package as `@zlib` (or subpackages `/flate`, `/gzip`, `/crc32`, `/adler32`):

```moonbit
// One-shot zlib encode / decode
let compressed = @zlib.encode(b"hello zlib.wasm", mode=Standard).unwrap()
let plain = @zlib.decode(compressed, 64).unwrap()

// Incremental streaming with SyncFlush
let enc = @zlib.IncrementalEncoder::new(mode=Fast)
let chunk1 = enc.push(b"frame 1 ", action=SyncFlush).unwrap()
let chunk2 = enc.finish(b"frame 2").unwrap()

let dec = @zlib.IncrementalDecoder::new()
let out1 = dec.push(chunk1).unwrap()
let out2 = dec.push(chunk2, eof=true).unwrap()
```

## Verification

All formal specifications, proofs, differential test suites, and independent release verifiers live in the parent [CertiMoon](https://github.com/moonbit-community/certimoon) repository.

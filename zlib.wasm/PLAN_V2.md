# CertiMoon Compression Suite V2 Plan (`flate` · `zlib` · `gzip` · inline-WAT `crc32`)

> **Current status:** **M10–M21** are **Done** — **all one-shot codecs (`flate`, `zlib` + `FDICT`, `gzip` + concatenation, inline-WAT slice-by-8 CRC-32, seeded SIMD Adler-32, and `Store`/`Fast`/`Standard` encoders within +0.88% of `zlib -6`), the full incremental streaming encoder (`Continue`/`Finish`), AND the full incremental streaming decoder across all three formats (`Raw`, `Zlib` + `FDICT`, and `Gzip` RFC 1952 with exact member-boundary stop) are completely verified end-to-end!** Next milestone: **M22** (`SyncFlush` & production hardening). Milestones **M0–M9** are complete in [PLAN.md](PLAN.md).

This plan extends CertiMoon's completed M0–M9 verified `zlib` `inflate` (5,240-byte pure Wasm binary, 664–716 MB/s text, 12.7 GB/s repetitive, 31.1 GB/s stored, `cmd/zlib verify` `axioms: 0, trusted: 0`) into a **complete, production-grade, formally verified compression library** covering:

1. **Hand-written inline-WAT CRC-32** (slice-by-8, compiler-upgrade-resilient, replacing compiled `binverify/crc32_table` as the library kernel),
2. **Raw `flate` (RFC 1951), `FDICT` preset dictionaries (RFC 1950), and `gzip` (RFC 1952)** sharing one verified DEFLATE core,
3. **Verified inline-WAT `deflate` compressor** (`Store` / `Fast` / `Standard`, proved by suffix-parametric round-trip inversion against `spec_decode_prefix`), and
4. **Verified streaming / incremental I/O** (`IncrementalDecoder` and `IncrementalEncoder`, proved chunk-invariant under arbitrary 1-byte input/output schedules).

> [!IMPORTANT]
> **Permanent M9 regression gate:** The existing 3-argument `zlib_inflate(src, dst, work)` ABI, 4 KiB workspace, `zlib_inflate_total` guarantee, and Node v22 throughput (≥97% per corpus, ≥99% geometric mean vs frozen M9 SHA-256 `059e4b4f3387f2c7924772fb9c7d697a6501ef9ba25631c06c90ee817d88459f`) are preserved throughout V2.

---

## 1. System Architecture & Locked Decisions

```mermaid
flowchart TD
    subgraph API["Public MoonBit APIs (outside kernel theorem)"]
        P1["flate"]
        P2["zlib"]
        P3["gzip"]
        P4["checksum/crc32"]
    end
    subgraph ABI["Verified Allocation-Free Wasm ABI (#borrow, zero RC/alloc)"]
        OS["One-shot Framing Dispatchers"]
        ST["Streaming State Machines"]
        IR["inflate_raw (shared WAT leaf)"]
        DR["encode_block (shared 2-span WAT leaf)"]
        IS["inflate_step (Protocol A + 32 KiB ring)"]
        DS["deflate_step (64 KiB shift window)"]
        CHK["SIMD adler32_update · Slice-by-8 crc32_update"]
    end
    subgraph HOL["CertiMoon HOL Proof Stack (0 added axioms, 0 trusted .holi in release)"]
        SPEC["compressspec (source-only, ~0.3s replay)"]
        CRCT["crc32 (existing reflected-register algebra)"]
        LOG["logic (unordered layout, bulk memory, SIMD, termination)"]
        WASM["wasm (WasmCert 2.0 + concrete SIMD)"]
    end
    P1 & P2 & P3 & P4 --> OS & ST
    OS --> IR & DR
    ST --> IS & DS
    DS --> DR
    OS & ST --> CHK
    IR & DR & IS & DS & CHK -. "extracted & verified in" .-> SPEC & CRCT
    SPEC & CRCT --> LOG --> WASM
```

### Summary of Locked Design Decisions (from 2-round Codex `ultra` review + experiments)

| Area | Locked Decision | Measured / Structural Rationale |
|---|---|---|
| **CRC-32 algorithm** | **Slice-by-8 using two `i32.load`s** (`T0..T7`, 8 KiB caller-owned table) + verified `crc32_init_table` | Measured on arm64 Node v22: **2,437 MB/s** vs slice-by-4's 1,378 MB/s (**1.77× faster**), tied with `i64.load` (2,427 MB/s) while avoiding mixed-width `i64`/`i32.wrap_i64` proof machinery. Table init takes **1.40 µs**; reuses `crc32/spec.mbt` linearity without a new GF(2) library. |
| **Shared `inflate_raw`** | Extract middle DEFLATE loop into one shared `inflate_raw` WAT leaf; keep MoonBit framing dispatchers (`flate`, `zlib`, `gzip`) | Prototyped from extracted M9 WAT: **0.998×–1.044×** vs M9 across all 4 corpora (zero regression) and passed all 8,639 differential checks. Private raw end-cursor lives at `work+4092` (beyond M9's highest scratch byte 3432). |
| **Preset dictionaries (`FDICT`)** | Separate logical seed suffix $S = \operatorname{suffix}_{\min(|D|, W)}(D)$ from produced output $O$ ($H = S \mathbin{++} O$); strict `CINFO` window enforcement; full-dict `DICTID = Adler32(D)` | Keeps `produced = LENGTH(O)`, output capacity, and Adler-32 unchanged; cross-boundary match splices $k = \min(n, d - p)$ bytes from $S$ once, then reuses M9's verified overlap copy unchanged. |
| **Gzip (RFC 1952)** | Single-member verified kernel `gzip_inflate_member` with external reusable 8 KiB `crc_table` + 4 KiB `work`; verify `FLG & 0xe0 == 0`, `FHCRC`, `CRC32`, `ISIZE mod 2^32`; verified concatenation loop for multi-member `gzip.decode` | Zero input copying across concatenated members; clean separation between 2.4 GB/s CRC-32-bound gzip targets and 31.1 GB/s SIMD-Adler-32 zlib targets. |
| **Compressor (`deflate`)** | 32 KiB byte-bounded blocks; 3 modes (`Store`, `Fast`, `Standard`); **untrusted LZ77 matcher** + **two-queue Huffman + $\lceil f/2 \rceil$ rescaling behind a verified Kraft-completeness & coverage validator**; exact stored fallback | Proved via suffix-parametric inversion $\operatorname{decode\_prefix}(E \mathbin{++} Z) = \operatorname{Ok}(X, |E|)$. Avoids package-merge and hash-collision proofs; guarantees clean bound $n + 5\max(1, \lceil n/32768 \rceil) + F$. Emits strictly interoperable RFC encodings (symbol `285` for len 258, ≤30 dist lengths). |
| **Streaming `deflate`** | **Contiguous 64 KiB shift-down window** (32 KiB history + 32 KiB block) calling the **exact same verified 2-span `encode_block` leaf**; pending output buffer (`32,800` B) drained across calls | Eliminates circular ring buffer from encoder completely; full-block slide is one disjoint `memory.copy`; partial `SyncFlush` slides via two disjoint copies through the drained pending buffer. |
| **Streaming `inflate`** | **Modified S2 + Protocol A (exact-demand staging, zero over-consumption, no `unused_input()`)**; 40 KiB state (32 KiB ring + 4 KiB Huffman + 320 B dynamic-header staging + header); incremental gzip `FEXTRA`/`FNAME`/`FCOMMENT` | Prevents speculative lookahead from claiming caller bytes past member boundaries; keeps chunk-invariance theorem $\forall Z.\ D(C \mathbin{++} Z) = \operatorname{lift}_{C,O}(R(S, Z))$ clean and compositional. |
| **Proof modularity & replay** | Source-only `compressspec` (**0.27 s** measured replay!), dev-only `.holi` for heavy mid-layer proofs (`inflateproof`, `deflateproof`), parallel zero-trusted CI roots | Profiling M9 (`445.55 s`) showed **91% (`407 s`)** is in `member_block()` symbolic construction, while `compressspec` is **0.27 s**. Instrumenting `fragment()` and removing print/parse round trips in `loops.mbt` are the top replay speedups. |

---

## 2. Locked Low-Level Verified ABIs & Layouts

All low-level parameters and returns are Wasm `i32`. `src`/`dict` are `#borrow Bytes`; `dst`/`work`/`state`/`table` are `#borrow FixedArray[Byte]`. Lengths/capacities are $< 2^{31}$. All offsets are byte offsets (little-endian `u32` fields). Writable regions must be disjoint when nonempty; empty payloads may share a static zero-length object.

### Global Status Codes

| Code | Name | Meaning |
|---:|---|---|
| `n ≥ 0` | `Ok(n)` | Produced byte count (one-shot codecs) / `0` = `Ok` or `Done` (init / streaming) |
| `1` | `NeedInput` | Streaming: supply more input |
| `2` | `NeedOutput` | Streaming: supply output capacity and resubmit unconsumed input |
| `3` | `NeedDictionary` | Streaming: supply dictionary matching `state[8..11]` |
| `4` | `Flushed` | Streaming encoder: one `SyncFlush` completed |
| `-1` | `Invalid` | Malformed data, truncation, invalid config (also legacy zlib bad checksum) |
| `-2` | `OutputFull` | One-shot destination capacity insufficient (committed prefix preserved) |
| `-3` | `UnsupportedDictionary` | Legacy `zlib_inflate` only when `FDICT = 1` |
| `-4` | `WorkspaceTooSmall` | Short workspace or CRC table (zero writes) |
| `-5` | `NeedDictionary` | Dictionary-aware one-shot zlib when `FDICT = 1` and `has_dict == 0` |
| `-6` | `WrongDictionary` | Dictionary `Adler32(dict) != DICTID` (resumable in streaming) |
| `-7` | `ChecksumMismatch` | New framed decoders: bad Adler-32, CRC-32, FHCRC, or ISIZE |
| `-8` | `StateTooSmall` | Short streaming state buffer (zero writes) |

### Track 1: Checksums (`crc32` & seeded SIMD `adler32`)

```text
crc32_init_table(table)                       -> i32   // 0 or -4 (requires 8,192 B)
crc32_update(crc, src, off, len, table)       -> i32   // all 32-bit values valid; requires crc_table_ok(table)
adler32_update(adler, src, off, len)          -> i32   // normalizes s1=(a&0xffff)%65521, s2=(a>>>16)%65521; returns (s2<<16)|s1
```

- **CRC table layout (8,192 B):** `T_k[j]` at `table + 1024*k + 4*j` for $k \in [0,7], j \in [0,255]$, where $T_k[j] = \operatorname{crc\_bits}(8(k+1), j)$ (reflected IEEE `0xEDB88320`).
- **Slice-by-8 recurrence:** $F(F(c \oplus A) \oplus B) = F^2(c \oplus A) \oplus F(B)$ using `T7..T4` on $c \oplus A$ and `T3..T0` on $B$ via two `i32.load`s; public streaming convention $U(c, X) = \neg\operatorname{crc\_upd}(\neg c, X)$ with seed `0`.
- **Seeded SIMD Adler-32:** Retains M9's 32-byte SIMD rows (`chunks32 <= 173`, `NMAX = 5552`) and unconditionally reduces both 16-bit halves at entry so any arbitrary 32-bit `adler` seed preserves the overflow bounds.

### Track 2: One-Shot Inflate (`flate`, `zlib`, `gzip`)

```text
// Shared internal WAT leaf (window in {256, 512, ..., 32768}; raw end byte cursor at work+4092):
inflate_raw(src, src_off, src_len, dst, dst_off, dst_cap, dict, dict_len, window, work, work_len) -> i32

// Exported MoonBit dispatchers (all require 4,096 B work; gzip also takes initialized 8,192 B crc_table):
flate_inflate(src, dst, work) -> i32
flate_inflate_dict(src, dst, dict, work) -> i32
zlib_inflate(src, dst, work) -> i32                          // legacy M9 ABI preserved bit-for-bit
zlib_inflate_dict(src, dst, dict, has_dict, work) -> i32
gzip_inflate_member(src, dst, crc_table, work) -> i32        // single member; multi-member via range-taking loop
```

- **4 KiB `work` layout:** `+0` consumed bytes, `+4` expected Adler-32/CRC-32, `+8` requested `DICTID` or gzip `ISIZE` (overlays dead scratch at return), `+12` gzip header-end offset (overlays dead scratch at return), `+8..4091` private Huffman/root scratch (unchanged from M9!), `+4092` private raw end cursor.

### Track 3: One-Shot Deflate (`flate`, `zlib`, `gzip`)

```text
// Shared internal 2-span WAT block leaf (reused by both one-shot and streaming encoders):
encode_block(hist_ptr, hist_len, block_ptr, block_len, dst_ptr, dst_cap, mode, final, work) -> i32

// Exported dispatchers (mode: 0=Store, 1=Fast, 2=Standard):
deflate_raw(src, dst, mode, dict, has_dict, work) -> i32
zlib_deflate(src, dst, mode, dict, has_dict, work) -> i32
gzip_deflate(src, dst, mode, crc_table, work) -> i32         // deterministic minimal header: 1f 8b 08 00 00 00 00 00 00 ff
```

| Mode | Code | Algorithm | Exact `work` bytes | Workspace regions |
|---|---:|---|---:|---|
| `Store` | `0` | 32 KiB stored blocks (`memory.copy`) | **64** | `[0,64)` control words |
| `Fast` | `1` | Greedy 1-candidate hash matcher, fixed/stored | **196,672** | + `[64,131136)` 32K `u32` tokens + `[131136,196672)` 16K `u32` hash heads |
| `Standard` | `2` | Bounded hash chain (≤64 probes), dynamic/fixed/stored | **360,512** | + `[196672,327744)` 64K `u16` prev links (`0xffff` sentinel) + `[327744,360512)` tree/RLE scratch |

- **Output bound:** $\operatorname{deflateBound}(n) = n + 5\max(1, \lceil n/32768 \rceil) + F$, where $F = 0$ (raw), $6$ (zlib), $10$ (zlib + FDICT), $18$ (minimal gzip). Each block preflights its exact byte footprint before writing; `-2` preserves the previously committed prefix.

### Track 4: Streaming (`IncrementalDecoder` & `IncrementalEncoder`)

```text
inflate_init(state, format) -> i32
inflate_step(state, src, src_off, src_len, dst, dst_off, dst_cap, dict, has_dict, crc_table, eof) -> i32

deflate_init(state, format, mode, dict, has_dict) -> i32
deflate_step(state, src, src_off, src_len, dst, dst_off, dst_cap, crc_table, action) -> i32
```

- `format`: `0=Raw`, `1=Zlib`, `2=Gzip`. `action`: `0=Continue`, `1=Finish`, `2=SyncFlush`.
- **Common `[0,256)` state header:** `+0 consumed` (current call), `+4 produced` (current call), `+8 dictid`, `+12 phase`, `+16 flags`, `+20 control` (latched EOF / action), `+24 format`, `+28 mode`, `+32 status`, `+36 checksum`, `+40 size32`, `+44 window`, `+48 hold`, `+52 nbits`, `+56 history_len`, `+60 position`, `+64..255` private continuation fields.
- **Decoder state (40,960 B for all formats):** `[0,256)` header, `[256,576)` 320 B bounded staging, `[576,4096)` continuation, `[4096,8192)` 4 KiB Huffman scratch, `[8192,40960)` 32 KiB circular history ring. (Gzip uses external reusable 8 KiB `crc_table`.)
- **Encoder state:** `[0,256)` header, `[256,65792)` 64 KiB contiguous shift-down window (`history` right-aligned in `[0,32768)` + current block in `[32768,65536)`), `[65792,98592)` 32,800 B pending compressed block buffer, `[98592,end)` identical one-shot encoder workspace — totaling **98,656 B** (`Store`), **295,264 B** (`Fast`), or **459,104 B** (`Standard`).

---

## 3. Package & Proof Extension Topology

```text
Runtime (zero HOL dependencies):
  flate/ · zlib/ · gzip/ · checksum/crc32/
  internal/{inflate,deflate,adler32,crc32,stream}/

Proofs (existing logic/extension.mbt + review_site.py already support multi-level chains):
  wasm -> logic -> compressspec (always replay source: ~0.3s)
                     ├── crc32 (existing) -> crc32proof
                     ├── adlerproof
                     ├── inflateproof (dev .holi) -> zlibproof, gzipproof
                     ├── deflateproof (dev .holi) -> streamencodeproof
                     └── streamdecodeproof

Fresh-process zero-trusted CI roots (run in parallel, < 15 min each):
  cmd/{crc32,flate,zlib,gzip,deflate,stream_encode,stream_decode}/
```

- **Replay audit rule (fixed in M10):** Every release verifier disables fast loading before `@words.load()`, audits `@wasm.names()` + the full global `@logic.names()` registry (including all loaded extensions), checks `aconv` against independently specified expected root theorem terms, and reports foundational (3) vs added (0) axioms separately.

---

## 4. Milestone Roadmap (`M10` – `M22`)

| Milestone | Status | Scope | Hard Acceptance Gate |
|---|---|---|---|
| **M10 — Reusable closure, layout & audit infra** | **Done** | Strictly 3 deliverables (no codec changes): (1) unordered multi-region memory layout + arbitrary-order reconstruction (`logic/regions.mbt`, `zlibproof/placement.mbt`, `zlib_inflate_total_any_layout`), (2) non-positional closure manifest in `extract_wasm_export.py` & role-driven proof consumers (`closure.mbt`/`binary.mbt`/`module.mbt`/`bounds.mbt`), (3) transitive zero-trusted audit helper (`logic/audit.mbt`) + per-section/fragment timing + LEB128 section-aware `expose_memory` in `zlib_differential.py`. | Frozen 5,240 B M9 binary (`059e4b4f...`) unchanged; `zlib_inflate_total` unchanged + `zlib_inflate_total_any_layout` proved; 51,852 6-placement differential checks; sparse-index & mutation tests pass; transitive `cmd/zlib verify` (`2,011` decls, `axioms: 0, hol_axioms: 3, trusted: 0`). |
| **M11 — Inline-WAT Slice-by-8 CRC-32** | **Done** | Hand-written `crc32_init_table` & `crc32_update` (two `i32.load`s, 8 KiB `T0..T7` table) in `internal/crc32/`, safe `checksum/crc32/` API, `binverify/crc32/`, `crc32proof/` extending `crc32/spec.mbt` algebra, transitive `cmd/crc32 verify`, and `review_site.py` registration. | 827 B release Wasm (`6023f224...`); **2.44–3.11 GB/s** on Node v22 (**0.97 µs** cold init, [tools/benchmarks/crc32-m11.md](../tools/benchmarks/crc32-m11.md)); 63,372 differential + 21,124 streaming checks; `crc32_init_total`, `crc32_update_total`, `crc32_public_append`; transitive `cmd/crc32 verify` (`1,587` decls, `axioms: 0, hol_axioms: 3, trusted: 0`, ~39 s). |
| **M12 — Shared `inflate_raw` & `compressspec`** | **Done** | Extracted source-only `compressspec/` (~0.3 s replay, empty-seed equivalence + `spec_flate_into`), shared `internal/inflate/` & `internal/adler32/`, public `flate/` API, `binverify/flate/`, modular `inflateproof/` + `zlibproof/`, and `cmd/flate` + `cmd/zlib` verifiers. | `flate.wasm` 4,402 B (`7ef70ed8...`), `zlib.wasm` 5,329 B (`2d158223...`); M9 paired Node v22 gate passed (**1.0074×** geomean, all corpora ≥99.7% in 19×64 MiB run, [tools/benchmarks/zlib-m12.md](../tools/benchmarks/zlib-m12.md)); 69,810 `flate` + 51,852 `zlib` differential checks; `cmd/flate verify` (`1,983` decls, 461 s) & `cmd/zlib verify` (`2,069` decls, 462 s), both `axioms: 0, hol_axioms: 3, trusted: 0`. |
| **M13 — Seeded SIMD Adler-32 & `FDICT`** | **Done** | Generalized seeded SIMD `adler32_update` (arbitrary 32-bit seed normalization), cross-boundary dictionary history in `inflate_raw`, `flate_inflate_dict`, `zlib_inflate_dict` (full-dict `DICTID`, strict `CINFO`, `-5`/`-6`/`-7` status & metadata), and 6 certified theorem roots across `inflateproof/` & `zlibproof/`. | `flate.wasm` 4,584 B (`3bc0b4fc...`), `zlib.wasm` 5,803 B (`facedb0e...`); M9 paired Node v22 gate passed (**1.0016×** geomean, all corpora ≥97.9%, [tools/benchmarks/zlib-m13.md](../tools/benchmarks/zlib-m13.md)); **212,240** differential cases (24-placement dict + 45,602 Adler + legacy); `cmd/flate verify` (`2,053` decls, 2 roots, 613 s) & `cmd/zlib verify` (`2,234` decls, 4 roots, 646 s), both `axioms: 0, hol_axioms: 3, trusted: 0`. |
| **M14 — `gzip` (RFC 1952) one-member & concatenation** | **Done** | `gzip_inflate_member` & zero-copy concatenated `gzip_inflate` in `gzip/internal/kernel/` reusing shared `inflate_raw` & slice-by-8 `crc32_update`, public `gzip/` API, `binverify/gzip/`, `compressspec/spec_gzip.mbt`, `gzipproof/`, `cmd/gzip verify`, and `review_site.py` registration. | `gzip.wasm` 5,506 B (`4ec2c765...`, zero imports/RC/`br_table`); **568 MB/s** text, **2,145 MB/s** repetitive, **473 MB/s** fixed, **2,383 MB/s** stored, **1,108 MB/s** concatenated ([tools/benchmarks/gzip-m14.md](../tools/benchmarks/gzip-m14.md)); **101,616** 24-placement differential checks; `cmd/gzip verify` (`2,400` decls, roots `gzip_inflate_member_total` & `gzip_inflate_total`, `axioms: 0, hol_axioms: 3, trusted: 0`, 585 s). |
| **M15 — Stored-only encoder (`flate`/`zlib`/`gzip`)** | **Done** | Shared 2-span `encode_block` leaf + `deflate_raw`, `zlib_deflate`, `gzip_deflate` (`Store` mode, 64 B workspace, `memory.copy`, SIMD Adler-32, slice-by-8 CRC-32) in `internal/deflate/`, public `flate`/`zlib`/`gzip` `encode`/`deflate_into`/`deflate_bound` APIs, `binverify/deflate/`, `compressspec/spec_deflate_encode.mbt` + suffix-parametric inversion proofs, `deflateproof/`, `cmd/deflate verify`, and `review_site.py` registration. | `deflate.wasm` 2,366 B (`d86d589f...`, 17 fns, zero imports/RC/`br_table`); **70.6–101.5 GiB/s** raw, **27.0–31.8 GiB/s** zlib, **2.25–2.30 GiB/s** gzip on Node v22 ([tools/benchmarks/deflate-m15.md](../tools/benchmarks/deflate-m15.md)); **48,048** whole-memory differential + **252** Wasm prefix + **126** Python round-trip checks; `cmd/deflate verify` (`2,174` decls, roots `deflate_raw_total`, `zlib_deflate_total`, `gzip_deflate_total`, `axioms: 0, hol_axioms: 3, trusted: 0`, 56.1 s). |
| **M16 — Fast fixed-Huffman encoder** | **Done** | Verified `i32` LSB-first bit writer + cross-block carry, canonical fixed-Huffman & extra-bit inverse theorems (`compressspec/fixed_*.mbt`), 2-span greedy single-candidate hash matcher with history seeding & overlapping matches (`len ≤ 258` via symbol `285`, `dist ≤ 32768`), exact stored fallback (196,672 B workspace), `EncodeMode::Fast` in `flate`/`zlib`/`gzip`, and full untrusted-matcher binary proofs in `deflateproof/fast_*.mbt`. | `deflate.wasm` 3,682 B (`a1cb0f2c...`, 19 fns, zero imports/RC/`br_table`); **511.8 MiB/s** source (40.84%), **917.9 MiB/s** repetitive (1.07%), **786.5 MiB/s** repeated 32 KiB pages (14.39%), **306.3 MiB/s** random stored fallback (100.02%) on Node v22 ([tools/benchmarks/deflate-m16.md](../tools/benchmarks/deflate-m16.md)); **233,136** whole-memory differential + **57,960** Wasm prefix + **652** Python round-trip checks; `cmd/deflate verify` (`2,730` decls, 4 roots `deflate_raw_total`, `zlib_deflate_total`, `gzip_deflate_total`, `deflate_fast_total`, `axioms: 0, hol_axioms: 3, trusted: 0`, 115.5 s). |
| **M17 — Dynamic-Huffman encoder** | **Done** | Two-queue unrestricted Huffman + $\lceil f/2 \rceil$ frequency rescaling (untrusted builder) + verified Kraft/completeness/coverage/RLE validator & canonical bit-reversed code assigner + complete CL tree + RLE 16/17/18 emission + exact 3-way dynamic/fixed/stored cost selection (360,512 B workspace) in `internal/deflate/{standard.mbt,trees.wasm.mbt,dynamic.wasm.mbt}`, `EncodeMode::Standard` in `flate`/`zlib`/`gzip`, general canonical Huffman & dynamic-block inverse in `compressspec/`, and 5-root binary proofs in `deflateproof/standard_*.mbt`. | `deflate.wasm` 6,925 B (`66221586...`, 34 fns, zero imports/RC/`br_table`); Standard beats Fast by **15.88%** on source (`19,605` B, 34.36% @ **338.5 MiB/s**) and **44.82%** on repetitive (`1,551` B, 0.59% @ **765.4 MiB/s**), exact stored fallback on random ([tools/benchmarks/deflate-m17.md](../tools/benchmarks/deflate-m17.md)); **561,168** whole-memory differential + **98,472** Wasm prefix + **1,032** Python round-trip checks (incl. adversarial skew/singleton/empty-dist/RLE suites); `cmd/deflate verify` (`3,479` decls, 5 roots `deflate_raw_total`, `zlib_deflate_total`, `gzip_deflate_total`, `deflate_fast_total`, `deflate_standard_total`, `axioms: 0, hol_axioms: 3, trusted: 0`, 351.7 s). |
| **M18 — Standard compressor tuning** | **Done** | Dedicated inline-WAT `standard_scan` (`internal/deflate/matcher.wasm.mbt`) using reserved `work[196672..327744)` (65,536 `u16` prev links, `0xffff` sentinel) for ≤64-probe bounded hash chains, full interior trigram insertion, 1-byte lazy matching (`len < 32`), nice-match cutoff (`128`), distance >4,096 filter on len-3 matches, and zero-rescan fixed/stored fallback — with zero workspace expansion (`360,512` B) and zero theorem weakening (`deflateproof/standard_{links,seed,probe,extend,lazy,tokenize,retry}.mbt`). | `deflate.wasm` 7,716 B (`2bb4f13f...`, 35 fns, zero imports/RC/`br_table`); aggregate compressed size **+0.83%** (real-world, 1.52 MiB) / **+0.88%** (representative, 1.79 MiB) / **-44.06%** (all compressible) / **-29.14%** (full suite) vs `Python zlib -6` — decisively inside the 5% gate and beating `moonbitlang/core/compress/zlib -6` in size on 4 of 5 real-world corpora ([tools/benchmarks/deflate-m18.md](../tools/benchmarks/deflate-m18.md)); **584,160** whole-memory differential + **103,032** Wasm prefix + **1,080** Python round-trip checks; `cmd/deflate verify` (`3,522` decls, all 5 roots `deflate_raw_total`, `zlib_deflate_total`, `gzip_deflate_total`, `deflate_fast_total`, `deflate_standard_total`, `axioms: 0, hol_axioms: 3, trusted: 0`, 255.3 s). |
| **M19 — Incremental encoder (`Continue` / `Finish`)** | **Done** | `deflate_init` / `deflate_step` (`internal/stream/`, `binverify/stream_encode/`) using 64 KiB contiguous shift-down window + 32,800 B pending output buffer + identical one-shot workspace (`98,656` / `295,264` / `459,104` B), reusing the verified 2-span `encode_block` leaves directly from `deflateproof/` (`22` shared functions with identical code & call edges), public `IncrementalEncoder` APIs across `flate`/`zlib`/`gzip`, `streamencodeproof/`, `cmd/stream_encode verify`, and `review_site.py` registration. | `stream_encode.wasm` 8,124 B (`401cf23b...`, 35 fns, zero imports/RC/`br_table`; `deflate.wasm` SHA-256 unchanged `2bb4f13f...`); streaming matches one-shot bytes & speed (`~299 MiB/s` Standard Raw/Zlib, `~640 MiB/s` Fast, `~22.4 GiB/s` Store @ 32 KiB, [tools/benchmarks/stream-encode-m19.md](../tools/benchmarks/stream-encode-m19.md)); **5,130** differential schedules (**5,840,351** calls, incl. 1-byte backpressure & 0-cap probes); `cmd/stream_encode verify` (`4,632` decls, roots `deflate_init_total`, `deflate_step_total`, `stream_encode_roundtrip` — chunk-independent suffix inversion + per-step & driver termination, `axioms: 0, hol_axioms: 3, trusted: 0`, 233.8 s). |
| **M20 — Incremental raw DEFLATE decoder** | **Done** | Reusable 32 KiB circular ring-buffer theory (`compressspec/ring.mbt`), Protocol A exact-demand bit/Huffman staging (`compressspec/stream_{bits,decode}.mbt`, `0 <= nbits < 8`, zero over-consumption, 320 B dynamic-header stage, 40,960 B state), `inflate_init` / `inflate_step` (`internal/stream_decode/`, `binverify/stream_decode/`), public `flate.IncrementalDecoder` API, standalone `streamdecodeproof/`, `cmd/stream_decode verify`, and `review_site.py` registration. | `stream_decode.wasm` 4,680 B (`14cfee51...`, 27 fns, zero imports/RC/`br_table`/indirect calls); **289 MiB/s** source/fixed, **1,511 MiB/s** repetitive, **43.2 GiB/s** stored @ 32 KiB on Node v22 ([tools/benchmarks/stream-decode-m20.md](../tools/benchmarks/stream-decode-m20.md)); **1,634,000** differential calls + **779,171** truncation cuts + 1-byte backpressure & zero-overconsumption checks; `cmd/stream_decode verify` (`4,044` decls, roots `inflate_init_total`, `inflate_step_total`, `stream_decode_chunk_invariance`, `axioms: 0, hol_axioms: 3, trusted: 0`, 177.7 s). |
| **M21 — Incremental `zlib`, `FDICT`, and `gzip`** | **Done** | Streaming SIMD Adler-32 & slice-by-8 CRC-32, incremental zlib (`FDICT`, strict `CINFO` window, resumable `3`/`-6`) and unbounded gzip (`FEXTRA`/`FNAME`/`FCOMMENT`/`FHCRC`, `CRC32`, `ISIZE mod 2³²`, short `crc_table` → `-4` zero writes, exact member-boundary stop) in `internal/stream_decode/` + public `zlib`/`gzip` `IncrementalDecoder` APIs, `compressspec/stream_framed.mbt`, `streamdecodeproof/frame_*.mbt`, and 5-root `cmd/stream_decode verify`. | `stream_decode.wasm` 8,448 B (`21eff21e...`, 37 fns, zero imports/RC/`br_table`/indirect calls); @ 32 KiB on Node v22: Raw **287.9 / 289.5 / 1,514.7 / 44,526.6** MiB/s, Zlib **286.7 / 286.4 / 1,487.4 / 21,164.0** MiB/s, Gzip **258.3 / 261.5 / 968.3 / 2,313.7** MiB/s ([tools/benchmarks/stream-decode-m21.md](../tools/benchmarks/stream-decode-m21.md)); **2,190,652** differential calls (2,180 schedules, 779,171 truncation cuts, concatenated gzip zero-loss, 0 failures); `cmd/stream_decode verify` (`5,157` decls, 5 roots `inflate_init_total`, `inflate_step_total`, `stream_decode_chunk_invariance`, `zlib_stream_decode_total`, `gzip_stream_decode_total`, `axioms: 0, hol_axioms: 3, trusted: 0`, 569.6 s). |
| **M22 — `SyncFlush` & production hardening** | **Done** | Encoder `SyncFlush` (`action == 2`, phase `4 = Flushing`, status `4 = Flushed`, byte-aligned `00 00 ff ff` sync marker, two-disjoint-copy history slide through drained pending buffer) in `internal/stream/` + public `FlushAction::SyncFlush` / `StreamStatus::Flushed` / `IncrementalEncoder::sync_flush` across `flate`/`zlib`/`gzip`, `compressspec/stream_sync.mbt` (sync markers, flush schedules, and 4 GiB+ `ISIZE` wraparound proofs), `streamencodeproof/` 4-root proof (`stream_encode_sync_roundtrip`), explicit memory-export JS ABI (`tools/export_js_abi.py`, `js/certimoon.mjs`), CI verification workflow (`.github/workflows/verify.yml`), cross-platform benchmark (`tools/v2_m22_bench.py` → [tools/benchmarks/v2-m22.md](../tools/benchmarks/v2-m22.md)), and review site update. | `stream_encode.wasm` 8,446 B (`a3e6abe7...`, 35 fns, zero imports/RC/`br_table`); differential tests pass (**5,130** Continue/Finish runs / **5,840,351** calls + **60** `SyncFlush` runs / **145,529** calls + **3** 4 GiB+ ISIZE checks + **2,190,652** `stream_decode` calls + **94** tool unittests + **7-codec** Node v22 JS ABI suite); full 7-codec verification matrix all `VERIFIED` with `axioms: 0, hol_axioms: 3, trusted: 0` well under 15 min each: `cmd/crc32` (`1,587` decls, 3 roots, 33.1 s), `cmd/flate` (`2,584` decls, 2 roots, 315.1 s), `cmd/zlib` (`2,765` decls, 4 roots, 320.3 s), `cmd/gzip` (`2,819` decls, 2 roots, 321.7 s), `cmd/deflate` (`3,694` decls, 5 roots, 173.3 s), `cmd/stream_encode` (`4,221` decls, 4 roots, 325.5 s), `cmd/stream_decode` (`3,859` decls, 5 roots, 245.7 s); `review_site.py` renders 940 file pages & 1,221 review pages. |

> [!TIP]
> **Parallelism & prioritization:** Once **M10** lands, **M11 (CRC-32)** and **M12 (shared `inflate_raw`)** are independent. Similarly, **M15–M18 (`deflate`)** depend only on `compressspec` (from M12) and CRC-32 (from M11), so compression does not have to wait for streaming decode (M20–M21).

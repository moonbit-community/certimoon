# Formally Verified `zlib` (`inflate`) in CertiMoon via Inline WAT

This document specifies the architecture, formal specification, termination strategy, CertiMoon prerequisites, and milestone roadmap for a formally verified RFC 1950 (`zlib`) + RFC 1951 (`DEFLATE`) decompressor (`inflate`) targeting MoonBit's linear WebAssembly backend (`--target wasm`).

> **Current status:** Milestones **M0–M9** are **Done** — **full RFC 1950 + RFC 1951 `inflate` with verified WebAssembly Bulk Memory (`memory.copy` / `memory.fill`) and concrete Wasm SIMD (`v128`) is complete end-to-end!** `wasm/` concretizes `V128` serialization and integer SIMD ops over `Word[128]` with zero extra axioms; `logic/` proves general separation-logic and bounded-termination rules for bulk memory and SIMD; `zlib/internal/kernel/` combines verified 8-bit/6-bit root lookup tables (in the 4 KiB workspace), opportunistic refill, unrolled fixed-Huffman prefixes, `memory.copy`/`memory.fill` stored & LZ77 copy, and a 32-byte/iter factored-weights SIMD Adler-32 (5,240-byte pure Wasm binary with zero imports/RC/allocations; **664–716 MB/s** text, **12.73 GB/s** repetitive, **527–536 MB/s** fixed, **31.10 GB/s** stored on Node v22 in [tools/benchmarks/zlib-m9.md](../tools/benchmarks/zlib-m9.md), outperforming `moonbitlang/core/compress` across all 4 corpora); `cmd/zlib verify` replays `wasm` + `logic` + `zlibproof` (618 declarations) from scratch with `axioms: 0, trusted: 0`. See [PLAN_V2.md](PLAN_V2.md) for the Phase 2 (`M10–M22`) roadmap covering inline-WAT slice-by-8 CRC-32, shared raw `flate`/`FDICT`/`gzip`, verified `deflate`, and verified streaming I/O.

---

## 1. Summary of Locked Design Decisions

| Area | Decision | Rationale |
|---|---|---|
| **Scope (v1)** | One-shot `inflate`: stored (`BTYPE=00`), fixed Huffman (`BTYPE=01`), dynamic Huffman (`BTYPE=10`), multi-block history, RFC 1950 header & Adler-32 trailer, bounded caller-provided output, explicit errors. Defer streaming, `deflate`, `gzip`, SIMD. | One-shot output buffer *is* the LZ77 history (no separate circular sliding window in separation logic), while still exercising every hard RFC 1950/1951 mechanism. |
| **Runtime structure** | **Two coarse `extern "wasm"` WAT leaves** (`inflate_member`, `adler32_finish`) behind a trivial `#export_name` MoonBit dispatcher with `#borrow` on all managed buffers. | Works cleanly within `moonc`'s inline-WAT single-function & call-whitelist rules while keeping DEFLATE loops free of compiler-generated scratch locals, parameterized loops, and `br_table`. |
| **Proof modularity** | Decompose `inflate_member` into ~10 verified HOL fragments via occurrence-path-indexed chunk composition in [logic/sym_g_chunks.mbt](../logic/sym_g_chunks.mbt). | Separates proof boundaries from machine-level call boundaries and keeps the bit buffer in Wasm locals. |
| **First-version perf** | Scalar `i32` bit buffer, compact canonical Huffman (`puff`-style), forward bytewise LZ77 copy, separate Adler-32 pass. Optimize later by refinement against the same HOL spec. | Avoids `i64` mixed-width extraction/proof friction and 2-level table allocation complexity on v1, with a clean refinement path to 9-bit/6-bit root tables and wide copies in M7. |
| **RFC constant tables** | Compute **all 5 RFC 1951 tables arithmetically** in WAT (`len_base`, `len_extra`, `dist_base`, `dist_extra`, `cl_order`), proved in HOL against literal RFC 1951 lists. | Eliminates static data segments from the v1 kernel and prevents duplicating arithmetic mistakes between specification and implementation. |
| **Pure HOL spec** | Single primitive-recursive two-phase state machine (`Header` / `Tokens`) over fuel `1 + remaining_bits` with `walk_never_exhausted`, reverse-order LZ77 history, and first-error atomic `OutputFull` semantics. | Zero WF-recursion obligations in `hol-light.mbt`; ~265 lines of readable equations; rules out trivial always-reject or spurious-`OutputFull` decoders. |
| **Termination** | Thin bounded-reduction companion `bounded(B, C)` + `sl_term` + ranked-loop rule over Wasm's existing `reduce` relation. | Establishes `zlib_inflate_total` (safety + functional correctness + termination) without duplicating [logic/sym.mbt](../logic/sym.mbt) or introducing a second semantics. |
| **Assurance target** | **Level B** binary correspondence (automated `wasm-tools validate` + hardened extraction checking full module closure, signatures, locals, globals, and active data segments against HOL terms, plus fresh-process `cmd/zlib verify` with zero trusted `.holi` interfaces and zero extra axioms). | Honest, auditable claim with explicit documentation of the remaining trusted binary-extraction and wrapper boundaries. |

---

## 2. `moonc` Inline-WAT Constraints & Runtime Architecture

Source inspection of `moonc` (`v1.0.0-rc2+ca74ebe6d`) establishes five hard rules for MoonBit `--target wasm` inline WAT:

1. **Single `(func ...)` per `extern "wasm"` stub:** Cannot declare sibling helpers, globals, or data segments inside one stub.
2. **No arbitrary sibling `call` inside inline WAT:** `moonc` renames the stub function and checks named `call` operands against a tiny runtime whitelist (`$moonbit.malloc`, `$moonbit.gc.malloc`, `$moonbit.decref`, `$moonbit.cycle_test`).
3. **FFI parameters default to owned:** Every managed buffer parameter (`Bytes`, `FixedArray[Byte]`) passed to `extern "wasm"` **must** be annotated with `#borrow` to avoid reference-count instructions or leaks.
4. **No `match` with ≥3 contiguous integer cases in verified MoonBit code:** `moonc` lowers them to `br_table`. Use simple conditionals in the dispatcher.
5. **Private memory by default:** A `foreign_library` package has private linear memory unless memory export/import is explicitly configured in `moon.pkg`.

### Runtime Topology

```text
Public MoonBit API (zlib/api.mbt)              -- outside kernel theorem (allocation + typed errors)
    decode(input, max_output)
    decode_prefix(input, max_output)
                │
                ▼
Exported MoonBit Dispatcher (#export_name, #borrow)
    zlib_inflate(src, dst, work) -> Int
        │
        ├── inflate_member   (extern "wasm")   -- RFC 1950 header, DEFLATE loop, Huffman, LZ77, trailer
        │
        └── adler32_finish   (extern "wasm")   -- compute & compare Adler-32 over dst[0..n]
```

### Dispatcher ABI

```moonbit
#export_name("zlib_inflate")
#borrow(src, dst, work)
pub fn zlib_inflate(
  src : Bytes,
  dst : FixedArray[Byte],
  work : FixedArray[Byte],
) -> Int {
  let n = inflate_member(
    src, src.length(), dst, dst.length(), work, work.length(),
  )
  if n < 0 {
    n
  } else {
    adler32_finish(dst, n, work)
  }
}
```

- **Return value:** `n >= 0` = produced bytes; negative constants (`STATUS_INVALID`, `STATUS_OUTPUT_FULL`, `STATUS_UNSUPPORTED_DICTIONARY`, `STATUS_WORKSPACE_TOO_SMALL`) on failure.
- **Workspace (4 KiB = 1,024 `i32` words, caller-provided, no zeroing required):**

| Byte offset | Word range | Purpose |
|---:|---:|---|
| `0..3` | `0` | Consumed input bytes (including 4-byte Adler-32 trailer) |
| `4..7` | `1` | Expected Adler-32 (`u32`; **never** use `0` as a sentinel — valid stream `789cfbff7f40c0f71f03632f26000000000000` has Adler-32 `== 0`) |
| `8..15` | `2..3` | Reserved |
| `16..4095` | `4..1023` | Decoder scratch: combined lit/len+dist code lengths (320 words), code-length alphabet lengths (32), sorted lit/len symbols (288), sorted dist symbols (32), sorted cl symbols (32), canonical counts/first-codes/offsets (144), cursors & spare (172) |

- **Memory layout & ownership:** On linear Wasm, managed arrays use payload pointers `p` with an 8-byte header (`[RC at p-8][len at p-4][payload at p]`), and empty arrays may share a static zero-length object. Lengths are passed explicitly into the WAT leaves; headers, RC words, static objects, and allocator metadata stay untouched in the separation-logic frame `F`:
  ```text
  pts(src, I) * pts(dst, O ++ U) * arr(work, W) * F
  ```

### Planned Package Organization

```text
zlib/
  PLAN.md                      This design & milestone tracker
  moon.pkg                     Public package manifest
  api.mbt                      Public API & status/error types
  internal/kernel/             (M1+) Dispatcher + inline WAT leaves (wasm target)
    entry.mbt
    inflate.wasm.mbt
    adler.wasm.mbt

binverify/zlib/                (M1+) foreign_library build root + extracted code bindings
zlibproof/                     (M3+) Pure HOL specs, chunk proofs, closed & total theorems
cmd/zlib/                      (M4+) Fresh-process zero-trusted full replay verifier
```

---

## 3. Pure HOL Specification (`RFC 1950` + `RFC 1951`)

Defined with `@recursion.new_recursive_definition` (`num_RECURSION`) using natural numbers and `Word[8]` (no Wasm words, bit-buffer widths, or workspace offsets), budgeted at ~265 lines of readable equations:

1. **Bit stream:** `bit(I, p) = (val(I[p DIV 8]) DIV 2^(p MOD 8)) MOD 2`; `readLE(I, p, k)` checks `p + k <= 8 * LENGTH(I)` and reads `k` LSB-first bits.
2. **Canonical Huffman:** MSB-first accumulation `c_(d+1) = 2*c_d + bit(I, p + d)` against `count(0)=0`, `first(0)=0`, `first(d+1) = 2*(first(d) + count(d))`, bounded primitive recursion up to depth 7 or 15.
3. **LZ77 overlap via reversed history `R`:**
   ```text
   copy(0, d, R)     = R
   copy(SUC n, d, R) = copy(n, d, CONS(EL(d - 1, R), R))
   ```
   requiring `1 <= d && d <= LENGTH(R) && d <= window`.
4. **Two-phase nonrecursive `step(state)`:**
   - `Phase = Header | Tokens(final, litlen_tree, dist_tree)` eliminates mutual recursion.
   - `Header` handles a complete stored block, fixed header + tree setup, or dynamic header + length expansion + tree validation.
   - `Tokens` handles one literal, one validated match expansion, or EOB (finishing with trailer check or returning to `Header`).
   - Every `Next(s')` strictly advances `cursor(s) < cursor(s') <= 8 * LENGTH(I)`.
   - Top-level `walk(fuel, s)` runs with `fuel = 1 + (8 * LENGTH(I) - initial_cursor)` and proves `walk_never_exhausted`.
5. **First-error atomic `OutputFull` semantics:**
   - Decode and validate the entire next output-producing command first; check `k > cap - produced` before emitting (never reject merely because `produced == cap`, since EOB may follow).
   - Define `spec_decode_prefix(I) = decode(NONE, I)` and `spec_decode_into(I, C) = decode(SOME(C), I)`.
   - Prove the capacity theorem (`spec_decode_prefix(I) = Ok(O, k) ==> spec_decode_into(I, C) = if LENGTH(O) <= C then Ok(O, k) else OutputFull`) **and** an overflow-witness theorem preventing spurious `OutputFull`.

### Explicit RFC Compatibility Policy

| Rule | Specification & Implementation Policy |
|---|---|
| Code-length tree | Nonempty and complete (`left = 0`). |
| Literal/length tree | Complete, or 1-bit singleton; symbol `256` (EOB) required; oversubscribed or other incomplete trees rejected; unassigned branch of singleton rejected if decoded. |
| Distance tree | Complete, 1-bit singleton, or **empty** (valid for literal-only blocks; any match fails). Accept `HDIST + 1 <= 32` (RFC 1951); reject reserved symbols `286–287` and `30–31` when decoded. |
| Length 258 | Accept both symbol `285` and zlib compatibility encoding `symbol 284 + extra 31` (explicitly documented). |
| Dynamic repeats | Combined lit/len + dist length sequence; repeats 16–18 may cross alphabet boundary; symbol 16 requires a previous length (may be 0); reject overruns. |
| Zlib header & trailer | Require `CM = 8`, `CINFO <= 7`, `(256*CMF + FLG) mod 31 = 0`; enforce `window = 2^(CINFO + 8)` (`<= 32768`); report `FDICT = 1` as `UnsupportedDictionary`; verify 4-byte big-endian Adler-32; return consumed bytes `pos - floor(b / 8)` (preserving trailing bytes). |

### Table-Free RFC 1951 Arithmetic Formulas

HOL defines the 5 literal RFC 1951 tables for auditability and proves finite equivalence to these WAT formulas (exhaustively checked across all 137 entries and 33,025 symbol/extra pairs):

- **Length (`257 <= s <= 285`, `i = s - 257`, `e = (i >> 2) - 1`):**
  - `i < 8`: `(3 + i, 0)`
  - `i == 28`: `(258, 0)`
  - otherwise: `(3 + ((4 + (i mod 4)) << e), e)`
- **Distance (`0 <= d <= 29`, `e = (d >> 1) - 1`):**
  - `d < 4`: `(1 + d, 0)`
  - otherwise: `(1 + ((2 + (d mod 2)) << e), e)`
- **Code-length order (`0 <= i < 19`):**
  - `i < 3`: `16 + i`
  - `i == 3`: `0`
  - `i >= 4`, even: `6 + (i >> 1)`
  - `i >= 4`, odd: `9 - (i >> 1)`

---

## 4. Termination (`zlib_inflate_total`)

Keep existing `safe`, `safer`, `sl_triple_g`, and [logic/sym.mbt](../logic/sym.mbt) intact, and add a thin bounded-reduction companion (`logic/termination.mbt`, `logic/termination_control.mbt`, `logic/termination_tac.mbt`):

1. **Bounded reduction over Wasm's `reduce`:**
   ```text
   bounded(0, C)     = ∀ C'. ¬reduce(C, C')
   bounded(SUC n, C) = ∀ C'. reduce(C, C') ⇒ bounded(n, C')
   ```
2. **Companion judgment:** `sl_total_g = sl_triple_g ∧ sl_term`, where `sl_term` states every frame-lifted initial configuration satisfies `bounded(B, C0)`.
3. **Ranked parameterless loop rule (`sl_loop_term`):** With frozen rank `r <= R`, `I_r = I ∧ V = r`, `I_<r = I ∧ V < r`, proving `sl_triple_g(..., I_r, body, Q, I_<r :: L)` and `sl_term(..., I_r, body, B)` yields `sl_total_g(..., P, [Loop(Tbv(NONE), body)], Q, L, (R + 1) * (B + 2))`. The rank decrease `V < r` is discharged as an ordinary VC by `sym_prove`.
4. **Structural bound prover** for constants, scalar ops, loads/stores, sequences, `if`, `block`, ranked loops, and acyclic direct calls, plus an open-fragment adequacy lemma for `safer`.
5. **Loop variants:** missing bits (refill), `len - copied` (stored/match copy), `max_bits - depth` (Huffman search), `target - generated` (dynamic lengths), remaining symbols/entries (tree build), remaining logical input bits `8*N - (8*ip - nbits)` (token & block loops), remaining output bytes (Adler-32).

### Target Final Theorem (`zlib_inflate_total`)

```text
∀ initial input cap.
  ABI_PRE(initial, input, cap)
  ⇒ ∃ B.
       (∀ k final. run_k(initial, k, final) ⇒ k ≤ B)
     ∧ (∃ final. reduce_trans(initial, final) ∧ FINAL_OK(input, cap, final))
     ∧ (∀ final. reduce_trans(initial, final) ∧ irreducible(final) ⇒ FINAL_OK(input, cap, final))
```

No precondition assumes `input` is a valid zlib stream. `FINAL_OK` connects every return status (`Ok(n, k)`, `Invalid`, `OutputFull`, `UnsupportedDictionary`, `WorkspaceTooSmall`) to `spec_decode_into` and proves preservation of input, untouched output suffix, frame memory, memory size, globals, functions, tables, and caller locals.

---

## 5. CertiMoon & Tooling Prerequisites

| Priority | Area | Concrete Work |
|---|---|---|
| **P0** | Baseline & audit | Regenerate [logic/interface.mbt](../logic/interface.mbt) (`python3 tools/gen_interface.py logic`); fix cross-extension definitions in [logic/extension.mbt](../logic/extension.mbt); expose an extension datatype-registration helper; require fresh-process zero-trusted `cmd/zlib verify`. |
| **P0** | Extractor ([tools/extract_wasm_export.py](../tools/extract_wasm_export.py)) | Run `wasm-tools validate` first; always extract active data segments unconditionally; preserve original function indices (or prove relocation); emit full global types/mutability + memory/start metadata; verify signatures, locals, and bodies against `theory.md`; record release binary SHA-256 + toolchain versions. |
| **P1** | Byte memory & arithmetic (`logic/`) | Indexed `i32.load8_u`/`i32.store8`, `has_byte`, generic shifted+offset array access (`j << 2 + off`), prefix-append + unchanged-suffix lemmas, multi-array frame-focusing tactic; `st_rem_u` / `int_rem_u` normalization (for `% 31` and `% 65521`), unsigned bit/shift/reversal lemmas. |
| **P2** | Symbolic execution ([logic/sym.mbt](../logic/sym.mbt), [logic/sym_g_chunks.mbt](../logic/sym_g_chunks.mbt)) | Occurrence-path-indexed loop/join/chunk annotations (fixes ambiguous matching on repeated bit-refill loops); subtree-consuming chunk matches; named VCs; generated dead-local hiding. |

---

## 6. Milestone Roadmap & Status

| Milestone | Status | Deliverable | Acceptance Gate |
|---|---|---|---|
| **M0 — Repair baseline** | **Done** | Fresh `logic/interface.mbt`, passing `binverify/*`, hardened `extract_wasm_export.py`, cross-extension `dependencies.md` fix | All `binverify/*` & `logic` tests pass; constant-address data-segment drift test fails extraction |
| **M1 — Runtime & chunk spike** *(Gate A)* | **Done** | `#export_name` `#borrow` MoonBit dispatcher + 2 `extern "wasm"` leaves; 2 identical refill loops in different contexts; early error return; occurrence-path chunk composition | Zero RC/allocator calls in extracted closure; closed theorem on exported call |
| **M2 — Termination infra** *(Gate B)* | **Done** | `logic/termination*.mbt` (`bounded`, `sl_term`, `sl_loop_term`, structural bound prover) + `zlib_inflate_total` on M1 spike | Nested countdown loop + direct call proved total; `loop { br 0 }` passes safety but fails termination; `zlib_inflate_total` proved within 174 reductions |
| **M3 — Byte/arith library & Pure HOL spec** | **Done** | `logic/` byte/slice/`rem_u`/`datatype` library + `zlibproof/` primitive-recursive RFC 1950/1951 spec | `walk_never_exhausted`, capacity & overflow-witness theorems, exhaustive equivalence for all 137 RFC table entries, kernel regression vectors |
| **M4 — Stored-only `zlib_inflate_total`** | **Done** | Vertical slice: zlib header, deferred-modulo Adler-32 (`NMAX=5552`), stored blocks, trailer, all error paths, `zlib/` safe API, `cmd/zlib verify` | End-to-end `zlib_inflate_total` binary theorem + 13 `@wasm.run` witnesses + 67 differential engine cases + zero-trusted `cmd/zlib verify` |
| **M5 — Fixed Huffman & LZ77 overlap** | **Done** | Real `i32` bit-buffer, compact canonical fixed-Huffman decoder, table-free length/distance arithmetic, forward bytewise LZ77 overlap copy, CINFO window check | Multi-block fixed+stored streams refine `spec_decode_into` + terminate (`zlib_inflate_total`, 19 `@wasm.run` witnesses, 2,078 differential checks, zero-trusted `cmd/zlib verify`) |
| **M6 — Dynamic Huffman & full `inflate`** | **Done** | Code-length permutation (`cl_formula`), RLE 16/17/18 expansion, 4 KiB canonical tree builder/validator/decoder (complete, singleton, empty distance, oversubscribed/incomplete), unconditional `zlib_inflate_total` | Complete `zlib_inflate_total` via `cmd/zlib verify` (523 declarations, `axioms: 0, trusted: 0`), 10 `@wasm.run` witnesses, 2,782 differential + 6,800 fuzz checks, snapshots, review site |
| **M7 — Verified optimizations** | **Done** | 8-bit lit/len + 6-bit dist root lookup tables in existing 4 KiB workspace with canonical fallback, opportunistic refill, unrolled fixed-Huffman prefixes, 4-byte stored/LZ77 copy + `dist == 1` broadcast, benchmark harness (`tools/zlib_bench.py`) | **1.24×–1.52×** paired Node v22 Wasm JIT speedups across all 4 corpora (`tools/benchmarks/zlib-m7.md`); exact `zlib_inflate_total` retained via `cmd/zlib verify` (592 declarations, `axioms: 0, trusted: 0`), 5,393 differential checks, snapshots & review site |
| **M8 — Bulk Memory (`memory.copy` / `memory.fill`)** | **Done** | General `logic/` safety & linear termination rules (`2n+1` fill, `3n+1` copy), WAT & extractor support, `memory.copy` stored blocks, `memory.fill` `dist == 1` RLE, and prefix-doubling `memory.copy` LZ77 matches (≥16B threshold) | **1.05×–1.43×** additional paired Node v22 speedups over M7 (`tools/benchmarks/zlib-m8.md`; 4,686B binary, beating C `zlib` on repetitive), 8,174 differential checks, `cmd/zlib verify` (`axioms: 0, trusted: 0`), all 108 MoonBit + 26 Python tests & snapshots |
| **M9 — Concrete Wasm SIMD (`v128`)** | **Done** | Concrete `V128` serialization & 8 integer SIMD ops over `Word[128]` in `wasm/`, WAT/eval/extractor support, `logic/` SIMD safety & termination rules, and 32-byte/iter factored-weights SIMD Adler-32 in `adler.wasm.mbt` | **1.09×–9.85×** paired Node v22 speedups over M8 (**31.1 GB/s** stored, **12.7 GB/s** repetitive, **664–716 MB/s** text, **527–536 MB/s** fixed; `tools/benchmarks/zlib-m9.md`; 5,240B binary beating `core/compress` on all 4 corpora), 8,639 differential checks, `cmd/zlib verify` (618 decls, `axioms: 0, trusted: 0`), all 114 MoonBit + 28 Python tests & snapshots |

---

## 7. Mandatory Regression Vectors (Verified Against `zlib 1.2.12`)

| Raw hex stream | Expected behavior |
|---|---|
| `03 00` | Empty fixed block |
| `03 fc` | Empty fixed block with nonzero final padding |
| `01 00 00 ff ff` | Empty stored block |
| `07` | Invalid block type (`BTYPE=11`) |
| `03 02 00` | Invalid backward distance (`dist > out_pos`) |
| `73 1c 05 00` | 259×`'A'` via distance-1 RLE overlap (symbol `285`) |
| `73 1c f9 00 00` | 259×`'A'` via distance-1 RLE overlap (compatibility `284 + 31`) |
| `05 c0 81 08 00 00 00 00 20 7f eb 03` | Valid dynamic EOB-only tree, absent distance alphabet |
| `05 c0 81 08 00 00 00 00 20 7f eb 07` | Valid dynamic EOB-only tree, 1-bit singleton distance tree |
| `05 c0 81 08 00 00 00 00 20 7f eb 0b` | Invalid unassigned branch of singleton tree |
| `78 9c fb ff 7f 40 c0 f7 1f 03 63 2f 26 00 00 00 00 00 00` | Valid zlib stream with 257 output bytes whose Adler-32 is literally `0` |

Test every successful vector across all truncation points, exact capacity, capacity − 1, oversized capacity, dirty workspace, appended trailing bytes, and corrupted Adler-32 across three layers: `@wasm.run` kernel non-vacuity witnesses, real Wasm engine runs with memory canaries, and differential testing against `zlib`.

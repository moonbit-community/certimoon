# Incremental raw DEFLATE, zlib, and gzip on linear Wasm

The [two exports](export.mbt) decode one RFC 1951 raw DEFLATE, RFC 1950 zlib
(including `FDICT` preset dictionaries and strict `CINFO` windows), or
RFC 1952 gzip member incrementally. The caller owns all buffers. Stored,
fixed and dynamic blocks may occur in any order. Use the MoonBit wrappers in
[`flate/stream_decode.mbt`](../../flate/stream_decode.mbt),
[`zlib/stream_decode.mbt`](../../zlib/stream_decode.mbt), and
[`gzip/stream_decode.mbt`](../../gzip/stream_decode.mbt) to manage the state
and reusable 8 KiB CRC-32 table automatically.

```mbt
let decoder = @flate.IncrementalDecoder::new()
let first = decoder.push(b"\x73").unwrap()
let rest = decoder.push(b"\x04\x02\x00", eof=true).unwrap()
assert_eq(first + rest, b"AAAA")
```

`push` collects the bytes produced by one call and can return empty bytes.
`finish()` supplies empty input with EOF. Both stop at the first member.
Use `step(src, src_off, src_len, dst, dst_off, dst_cap, eof~)` when the
unconsumed suffix matters. It returns
`Result[StreamProgress, StreamDecodeError]`. The progress fields are
`status`, `consumed` and `produced`. Output written before a data error
can be partial. Discard it if the application needs an atomic decode.

## Wire contract

```text
inflate_init(state, format) -> i32
inflate_step(state, src, src_off, src_len, dst, dst_off, dst_cap,
             dict, has_dict, crc_table, eof) -> i32
```

All operands and results are i32. A buffer pointer addresses byte zero of
its payload. The little-endian i32 at pointer minus four is its nonnegative
length. Supply valid, disjoint payloads and length headers in the module's
linear memory. For each of the five buffers, the unsigned pointer must be
at least 4, the length must be less than 2³¹, and the mathematical sum of
the pointer and length must be at most 2³². These bounds also apply to
empty slices and the reserved CRC table.

The two mutable buffers are `state` and `dst`. The other
three are borrowed read-only. Raw and zlib calls ignore the contents of
`crc_table`; gzip calls require an initialized 8,192-byte slice-by-8 CRC-32
table (`crc32_init_table`) and return `-4` with zero writes if `crc_table`
is shorter than 8,192 bytes. The release module keeps memory private. The
Node test harness exposes memory in a separate in-memory copy.

`inflate_init` checks the size first, then the format. It requires at least
40,960 bytes and accepts formats `0` (raw DEFLATE), `1` (zlib), and `2`
(gzip). Success clears bytes `[0,256)` and initializes:

- format `0`: phase `1`, window `32,768`, checksum `0`;
- format `1`: phase `12`, window `32,768`, checksum `1` (Adler-32 seed);
- format `2`: phase `15`, window `32,768`, checksum `0` (CRC-32 seed).

Rejection leaves all memory unchanged. Reinitialize to start a new member
(for concatenated gzip streams, advance past `consumed` and call
`inflate_init(..., 2)` again).

For raw format (`0`), the first valid step copies the last
`min(dict.length(), 32768)` dictionary bytes when `has_dict != 0` and later
calls ignore `dict`. For zlib format (`1`) when `FDICT = 1`, the decoder
reads the 4-byte `DICTID` into `state[8..11]`, returns `3` (`NeedDictionary`)
if `has_dict == 0`, checks `Adler32(dict) == DICTID` (returning resumable
`-6` `WrongDictionary` on mismatch without latching failure), and seeds the
ring with the last `min(dict.length(), window)` bytes on match. Seeding does
not count as output.

| Result | Meaning and caller action |
| --- | --- |
| 0 | Done. The member ended cleanly (including verified Adler-32 or CRC-32/ISIZE), even if the output buffer filled exactly. Keep the unconsumed input suffix for the next member or parser. |
| 1 | NeedInput. The whole slice was consumed. Offer another slice or signal EOF. |
| 2 | NeedOutput. At least one byte awaits output. Advance by `consumed`, retain the suffix and retry with space. The suffix may be empty. |
| 3 | NeedDictionary. Zlib `FDICT = 1` header parsed; `state[8..11]` holds the requested `DICTID`. Retry with matching `dict` and `has_dict = 1`. |
| −1 | Invalid. Bad arguments and rejected state headers change no bytes. Syntax errors, reserved flags/windows, and truncation latch phase 11. |
| −4 | WorkspaceTooSmall. Gzip `crc_table` is shorter than 8,192 bytes. No writes occur. |
| −6 | WrongDictionary. Zlib `FDICT = 1` dictionary has `Adler32(dict) != DICTID`. Resumable: phase stays at 14 so the caller may retry with another dictionary. |
| −7 | ChecksumMismatch. Framed zlib Adler-32 or gzip FHCRC / CRC-32 / ISIZE mismatch. Latches phase 11 with status `-7`. |
| −8 | StateTooSmall. The state payload is shorter than 40,960 bytes. No writes occur. |

Offsets and lengths must be nonnegative and each slice must fit its
payload. Empty slices are valid. EOF is 0 or 1 and describes the end of
the **offered slice**. A caller splitting an unconsumed EOF suffix should
mark only its last part with EOF. A valid call in phase 10 or 11 returns
the same terminal result and clears just the two per-call counters.

Only `dst[dst_off..dst_off+produced)` receives output. Read the two counters
after active calls. Argument errors leave the previous counters in place.
The decoder can still consume a header or EOB with zero capacity. It
waits for space as soon as the next literal, match or available stored
byte must be emitted.

## State layout

Offsets are bytes from `state`. Every header field occupies one
little-endian u32. Ranges are half-open.

| Offset or range | Contents |
| --- | --- |
| 0, 4 | Bytes consumed and produced in the current call |
| 8 | DICTID (`0` for raw/gzip or zlib `FDICT = 0`; big-endian u32 for zlib `FDICT = 1`) |
| 12 | Phase |
| 16, 20 | BFINAL and the current slice's EOF flag |
| 24, 28 | Format (`0` raw, `1` zlib, `2` gzip) and mode (`0`) |
| 32 | Last active status, signed i32 (`0`, `1`, `2`, `3`, `-1`, `-6`, `-7`) |
| 36, 40 | Running checksum (Adler-32 for zlib, CRC-32 for gzip, `0` for raw) and total output modulo 2³² |
| 44 | Window size (`32,768` for raw/gzip; `2^(CINFO+8)` in `{256, …, 32768}` for zlib) |
| 48, 52 | Low-order reservoir `hold` and bit count `nbits` |
| 56, 60 | Valid history length and next write position |
| 64, 68 | Partial little-endian field and number of bits read |
| 72, 76 | Partial canonical Huffman code and depth |
| 80, 84 | Stored or match bytes left and match distance |
| 88, 92, 96 | Dynamic literal/length, distance and code-length alphabet sizes |
| 100, 104 | Width-vector index and suspended repeat symbol |
| 108 | Stored half or token subphase |
| 112, 116 | Pending literal or numeric base and extra-bit width |
| 120 | Framing byte/flags register (zlib CMF or gzip FLG) |
| 124 | Framing counter (`0..10` for headers, `0..8` for trailers, remaining `XLEN` in phase 17) |
| 128 | Framing accumulator (DICTID, XLEN, FHCRC, Adler-32, or CRC-32) |
| 132 | Secondary framing accumulator (gzip `ISIZE` in phase 22) |
| 136 | Running gzip header CRC-32 (for `FHCRC` verification in phase 20) |
| [140,256) | Reserved, cleared by initialization |
| [256,576) | 320 widths. Dynamic headers use at most 286 + 32. Fixed blocks use all 320. |
| [576,4096) | Continuation scratch. The 19 code-length widths start at 576 and their canonical table at 640. |
| [4096,8192) | Huffman scratch. Literal/length table at 4096 and distance table at 5120. |
| [8192,40960) | 32 KiB circular history |
| [40960,end) | Untouched |

The phase values are `0` uninitialized, `1` raw start, `2` block header,
`3` stored header, `4` stored payload, `5` dynamic counts, `6` code-length
widths, `7` width runs, `8` tokens, `9` match copy, `10` done, `11` failed,
`12` zlib CMF/FLG, `13` zlib DICTID, `14` zlib wait dictionary, `15` gzip
10-byte fixed header, `16` gzip XLEN, `17` gzip FEXTRA skip, `18` gzip FNAME
NUL scan, `19` gzip FCOMMENT NUL scan, `20` gzip FHCRC, `21` zlib 4-byte
Adler-32 trailer, and `22` gzip 8-byte CRC-32/ISIZE trailer. Stored subphase
`0` reads LEN and `1` reads NLEN. Token subphases `0` through `4` read a
symbol, emit a pending literal, read length extra bits, read a distance
symbol and read distance extra bits respectively.

Each canonical table stores its search limit at +0, counts for depths
1 to 15 at +4 through +60, first codes at +64, offsets at +128 and
stable, ordered u16 symbols at +192. The decoder rejects a reserved
symbol when selected. Like the one-shot decoder, it permits transmitted
distance alphabets of size 31 or 32 with unused reserved codes. Python
zlib rejects those two legal alphabet sizes. The differential harness
records those cases separately.

## Exact demand

[Field reads](../../internal/stream_decode/bits.wasm.mbt) accumulate low bits
first. [Huffman searches](../../internal/stream_decode/huffman.wasm.mbt)
extend the prefix with one bit at a time. Both claim another byte only
when the reservoir is empty. At every valid suspension, block boundary
and terminal return, `nbits < 8` and `hold < 2^nbits`. Stored blocks discard
padding to the next byte boundary. If `p` is the logical cursor including
discarded padding, then `8 * total_consumed = p + nbits`. No lookahead
needs to be returned to a previous chunk. The first byte beyond
`(p + 7) div 8` remains available to the caller.

Each match reads the ring at `(position - distance) & 32767` before
writing to `position`. The new byte is immediately visible to the next
iteration. This covers overlap, a distance of 32,768 and copies crossing
from dictionary history into newly decoded bytes.

## Release closure

The 8,448-byte release binary was built with
`moonc v1.0.0-rc3+59b6157b9` and checked with `wasm-tools 1.243.0`.
Its SHA-256 is `21eff21e7c9b88818037bc3600da36e204adb4a93117faea9454216d97e9c1a6`.
It declares one memory with a one-page minimum and no maximum. The sole
data segment is the compiler's four-byte marker `e0 ff ff ff` at 10008.
There are no imports, globals, indirect calls, `br_table` instructions,
reference-counting helpers or allocator calls.

The [generated manifest](../../zlibproof/stream_decode/decoder_code.mbt)
records signatures, locals, every call site and the instruction bodies for
all 37 functions. The table lists distinct callees by original function index.

| Index | Role | Direct callees |
| ---: | --- | --- |
| 0–13 | Length, field, symbol, table build, ring emission, copy, fill, NUL scan, width, put, read, init body, raw slice-by-8 CRC-32, SIMD Adler-32 | None |
| 14 | `inflate_step` | 16 |
| 15 | `inflate_init` | 11 |
| 16 | Step body (framing + raw dispatch) | 0, 10, 13, 17, 25, 26, 28, 30, 31, 35, 36 |
| 17 | Raw DEFLATE body | 10, 18, 19, 23, 24, 29, 32, 33, 35 |
| 18 | Tokens | 1, 2, 10, 23, 35 |
| 19 | Block headers | 1, 2, 3, 10, 20, 21, 22, 23, 34, 35 |
| 20 | Expand code lengths | 8, 10, 21, 34, 35 |
| 21 | Build both alphabets | 3, 8 |
| 22 | Code-length order | None |
| 23 | End block | 10 |
| 24 | Advance history and output | 10, 35 |
| 25 | Zlib and gzip trailer verifier | 8, 10, 29, 35 |
| 26 | Gzip header parser (phases 15–20) | 7, 8, 10, 27, 29, 35, 36 |
| 27 | Gzip next-header phase selector | None |
| 28 | Zlib header and `FDICT` parser (phases 12–14) | 0, 8, 10, 13, 29, 30, 35 |
| 29 | Report status and counters | 35 |
| 30 | Seed circular ring from dictionary | 0, 33, 35 |
| 31 | Check state | 10 |
| 32–36 | Emit, copy, fill, put, and CRC-32 entry wrappers | 4, 5, 6, 9, and 12 respectively |

## Proof status

The release verifier checks five unconditional theorems against
[independently stated goals](../../streamdecodeproof/release.mbt). The
audit reports `VERIFIED` across 3,846 declarations (`wasm: 489`, `logic: 886`,
`crc32: 59`, `compressspec: 631`, `crc32proof: 153`,
`streamdecodeproof: 1,628`) with `axioms: 0`, `hol_axioms: 3` and
`trusted: 0`.

| Release root | What the proof establishes |
| --- | --- |
| `inflate_init_total` | The initialization export terminates with the specified return code and memory image for formats `0`, `1`, and `2` (and rejects short states or other formats with zero writes). |
| `inflate_step_total` | The step export handles all control paths (`-8`, `-1`, `-4`, latched `10`/`11`) and active raw DEFLATE decoding with a common representation of saved state. |
| `stream_decode_chunk_invariance` | Initialization and the raw DEFLATE driver satisfy the RFC 1951 specification for every finite input chunk list, positive output capacity schedule, and dictionary seed. |
| `zlib_stream_decode_total` | Initialization and the framed zlib driver satisfy `spec_zlib_dict` (including `FDICT`, strict `CINFO` window enforcement, resumable `NeedDictionary`/`WrongDictionary`, and Adler-32 verification) across arbitrary input chunkings and positive output capacities. |
| `gzip_stream_decode_total` | Initialization and the framed gzip driver satisfy `spec_gzip_member` (including incremental `FEXTRA`/`FNAME`/`FCOMMENT`/`FHCRC`, slice-by-8 CRC-32, `ISIZE mod 2³²`, and exact member-boundary stop for zero-loss concatenation) across arbitrary input chunkings and positive output capacities. |

The `components` command separately checks initialization, the short-state
return and two intermediate implications used to compose the driver.

[The pure theory](../../compressspec/stream_decode.mbt) defines a
continuation by its observations on every remaining suffix and capacity.
Its composition result requires local demand, reservoir and progress
conditions. [Ring proofs](../../compressspec/ring.mbt) relate circular
copies to `seed_copy`. [Prefix proofs](../../compressspec/stream_bits.mbt)
justify resuming a partial field or canonical search.

The [ABI predicates](../../streamdecodeproof/protocol.mbt) separate control
paths from active decoding. [`sd_borrowed_ranges`](../../streamdecodeproof/borrowed.mbt)
derives the five memory-size bounds from the region image. For an empty
buffer, the preceding four-byte length cell establishes the bound.
[`sd_controls_total`](../../streamdecodeproof/control_call.mbt)
proves whole-memory execution with finite reduction bounds for short states,
invalid calls and both terminal phases. The proof checks the order of the
early returns, preservation of all borrowed regions and the two counter
stores. [`sd_verdict_correct`](../../streamdecodeproof/validity.mbt) relates
the extracted validator at index 22 to `sd_valid` for every header.

[`sd_module_specs`](../../streamdecodeproof/link.mbt) links contracts for
all 23 helpers (indices 0–9 and 14–26) and the control paths of index 13.
The call proofs carry finite reduction bounds.
[`sd_field_correct`](../../streamdecodeproof/field_bits.mbt) tracks a
resumable little-endian field of up to 16 bits.
[`sd_build_native`](../../streamdecodeproof/build.mbt) checks the
three passes that count widths, assign first codes and write symbols.
[`sd_tables_native` and `sd_tables_correct`](../../streamdecodeproof/tables.mbt)
check the end-of-block width and both alphabet builds against
`valid_litlen_tree` and `valid_distance_tree`.
[`sd_expand_native`](../../streamdecodeproof/expand.mbt) checks the run
length before filling the staging area. [`sd_repeat_correct`](../../streamdecodeproof/repeat.mbt)
relates the width and repetition count to `read_run`.
[`sd_symbol_correct`](../../streamdecodeproof/search_observe.mbt) relates
the bounded search to `decode_symbol` for every suffix and specifies
the saved prefix when more input is needed.
[The reader proofs](../../streamdecodeproof/reader_entry.mbt) restrict
both results to the bytes consumed. A fresh zero-bit extra field can
finish immediately. A lookup in an empty distance tree fails before
another bit is read.
[The header dispatcher](../../streamdecodeproof/header.mbt) has six
contracts covering the block tag, stored header, dynamic counts,
[code-length widths](../../streamdecodeproof/header_widths.mbt) and
[fresh or saved repeat symbols](../../streamdecodeproof/header_runs.mbt).
The caller supplies the staging and table bounds for the relevant path.
[`sd_token_native`](../../streamdecodeproof/token.mbt) checks the token
dispatcher, including its early returns. The base values and extra-bit
counts match the RFC tables for all 29 length and 30 distance codes.
[`sd_emit_match` and `sd_emit_literal`](../../streamdecodeproof/ring_machine.mbt)
cover the output slice and circular history, including overlapping copies.

The [representation relation](../../streamdecodeproof/representation.mbt)
records the current command, partial fields and codes, pending output,
and the [live ring and tables](../../streamdecodeproof/layout.mbt).
The [three active entry proofs](../../streamdecodeproof/entry.mbt)
cover the exact instruction prefix of index 13 up to the outer loop.
They check a fresh start with or without a dictionary and a resumed call.
The [dictionary proof](../../streamdecodeproof/seed_copy.mbt) covers
the suffix copy, including an empty dictionary. The [resumption proof](../../streamdecodeproof/preserve.mbt)
shows that the counter and EOF stores preserve the saved command.

[Command-boundary lemmas](../../streamdecodeproof/resume.mbt) relate a
one-shot walk to the residual decoder. A [successful walk](../../streamdecodeproof/history_prefix.mbt)
preserves previously delivered bytes. [Output accounting](../../streamdecodeproof/accounting.mbt)
bounds a partial command by the bits consumed. The [loop rank](../../streamdecodeproof/progress.mbt)
counts unread bits and remaining output capacity, with a phase term
for zero-width extra fields.

The [loop dispatch proofs](../../streamdecodeproof/dispatch.mbt) check the
counter loads and the choice between pending output and parsing.
[Output passes](../../streamdecodeproof/output_pass.mbt) cover stored
bytes, literals and matches. [Parser passes](../../streamdecodeproof/parse_pass.mbt)
cover tokens and the six header paths, including the [seven branches
to the starvation suffix](../../streamdecodeproof/parse_exit.mbt).
[The path selection rule](../../streamdecodeproof/pass_join.mbt) combines
these with the five exit paths under a common finite reduction bound.
[Ranked induction](../../streamdecodeproof/active_loop.mbt) composes
the entry, loop and suffix over the entire extracted step body.

The [loop invariant](../../streamdecodeproof/point.mbt) relates local 10,
the saved phase, the input and output prefixes, and the physical buffers.
[Entry proofs](../../streamdecodeproof/entry_rank.mbt) establish it for
resumption and both initialization paths. [Command accounting](../../streamdecodeproof/loop_account.mbt)
composes successive transitions. It covers [literals and overlapping
matches](../../streamdecodeproof/emit_account.mbt) and [stored payloads](../../streamdecodeproof/stored_account.mbt)
given the output bytes and updated state fields. [Return proofs](../../streamdecodeproof/return_frame.mbt)
restore the full memory image from the published state and output prefix.

[Dispatch selection](../../streamdecodeproof/select_pass.mbt) discharges
the two terminal exits, both output-full exits and stored input starvation.
[The shared suffix](../../streamdecodeproof/suffix_cover.mbt) returns
status 1 for a non-final slice and reports a truncated final slice when
the residual rejects that prefix. [The back-edge rule](../../streamdecodeproof/point.mbt)
restores the full machine assertion at a smaller rank from two decoder
points and a proof of progress.

The five cases of [`sd_active_from_passes`](../../streamdecodeproof/pass_obligations.mbt)
connect the concrete memory updates to this invariant.
[Stored copy](../../streamdecodeproof/stored_cover.mbt) and
[match copy and literal emission](../../streamdecodeproof/output_cover.mbt)
account for the bytes written to the destination and the ring.
[Token dispatch](../../streamdecodeproof/token_cover.mbt) and
[header dispatch](../../streamdecodeproof/header_cover.mbt) establish the
reader and table bounds, then prove progress, rejection or input starvation.
For [dynamic width runs](../../streamdecodeproof/rle_cover.mbt), the word
at offset 104 tells the decoder whether to look up a new symbol or resume
reading extra bits for a saved repeat.

Together these cases prove `sd_raw_body_total` for function 17 (`raw_body`).
[Framed step composition](../../streamdecodeproof/frame_step.mbt) lifts
`raw_body` through function 16 (`step_body`) and export 14 (`inflate_step`),
proving `sd_active(sd_raw_rep)`, `inflate_step_total`, and
`stream_decode_chunk_invariance`.

For framed formats, [`frame_checksum.mbt`](../../streamdecodeproof/frame_checksum.mbt),
[`frame_helpers.mbt`](../../streamdecodeproof/frame_helpers.mbt),
[`frame_zlib.mbt`](../../streamdecodeproof/frame_zlib.mbt),
[`frame_gzip.mbt`](../../streamdecodeproof/frame_gzip.mbt), and
[`frame_trailer.mbt`](../../streamdecodeproof/frame_trailer.mbt) verify the
SIMD Adler-32 helper, slice-by-8 CRC-32 helper, NUL scanner, dictionary ring
seeder, zlib header + `FDICT` state machine, gzip header state machine, and
both trailer verifiers. [`frame_active.mbt`](../../streamdecodeproof/frame_active.mbt)
and [`frame_driver.mbt`](../../streamdecodeproof/frame_driver.mbt) lift all
six framed step paths (header, body, and trailer for zlib and gzip) into
export 14, and [`frame_zlib_driver.mbt`](../../streamdecodeproof/frame_zlib_driver.mbt)
and [`frame_gzip_driver.mbt`](../../streamdecodeproof/frame_gzip_driver.mbt)
compose arbitrary multi-chunk schedules against
[`compressspec/stream_framed.mbt`](../../compressspec/stream_framed.mbt) to
establish `zlib_stream_decode_total` and `gzip_stream_decode_total`.

## Replay

Run from the repository root. The differential and timing scripts also
read the existing release `flate.wasm`, `zlib.wasm`, and `gzip.wasm`
binaries in the build tree.

```sh
export PATH=/Users/whitepie/.moon/bin:/Users/whitepie/.nvm/versions/node/v22.0.0/bin:$PATH
ulimit -s 65520
moon build zlib.wasm/exports/stream_decode --target wasm --release
wasm=_build/wasm/release/build/moonbit-community/zlib.wasm/exports/stream_decode/stream_decode.wasm
wasm-tools validate "$wasm"
shasum -a 256 "$wasm"
programs=sd_length_code,sd_field_code,sd_symbol_code,sd_build_code,sd_emit_code,sd_copy_code,sd_fill_code,sd_scan_nul_code,sd_width_code,sd_put_code,sd_read_code,sd_init_body_code,sd_crc32_update_raw_code,sd_adler32_update_code,sd_step_code,sd_init_code,sd_step_body_code,sd_raw_body_code,sd_token_code,sd_header_code,sd_expand_code,sd_tables_code,sd_cl_order_code,sd_end_block_code,sd_advance_code,sd_trailer_code,sd_gzip_header_code,sd_gzip_next_code,sd_zlib_header_code,sd_report_code,sd_seed_ring_code,sd_valid_code,sd_emit_entry_code,sd_copy_entry_code,sd_fill_entry_code,sd_put_entry_code,sd_crc32_update_code
python3 -B tools/extract_wasm_export.py --wasm "$wasm" \
  --export inflate_init --export inflate_step --prefix decoder \
  --check zlibproof/stream_decode/decoder_code.mbt \
  --theory zlibproof/stream_decode/__snapshot__/theory.md --theory-programs "$programs"
moon test -p moonbit-community/zlib.wasm/flate --target wasm --release
moon test -p moonbit-community/zlib.wasm --target wasm --release
moon test -p moonbit-community/zlib.wasm/gzip --target wasm --release
moon test -p moonbit-community/zlib.wasm/exports/stream_decode --target wasm --release
python3 -B tools/stream_decode_differential.py
python3 -B tools/stream_decode_bench.py
moon test -p moonbit-community/certimoon/zlibproof/spec --target wasm-gc --release
moon test -p moonbit-community/certimoon/zlibproof/stream_decode --target wasm-gc --release
moon run cmd/stream_decode --target wasm-gc --release -- components
moon run cmd/stream_decode --target wasm-gc --release -- verify
```

The [benchmark report](../../tools/benchmarks/stream-decode-m21.md) gives
Node v22 throughput for 4 KiB and 32 KiB input and output slices across
raw DEFLATE, zlib, and gzip.

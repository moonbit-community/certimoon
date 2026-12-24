# Incremental raw DEFLATE on linear Wasm

The [two exports](export.mbt) decode one RFC 1951 stream. The caller owns
all buffers. Stored, fixed and dynamic blocks may occur in any order. Raw
preset dictionaries are optional. Use the [MoonBit wrapper](../../flate/stream_decode.mbt)
to manage the state automatically.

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
three are borrowed read-only. The raw kernel ignores `crc_table`. The
release module keeps memory private. The Node test harness exposes memory
in a separate in-memory copy.

`inflate_init` checks the size first, then the format. It requires at least
40,960 bytes and accepts only format 0. Success clears bytes [0,256), sets
phase 1 and window 32,768, and returns 0. Formats 1 and 2 are reserved.
Rejection leaves all memory unchanged. Reinitialize to start a new member.

The first valid step copies the last `min(dict.length(), 32768)` dictionary
bytes when `has_dict != 0`. Set `has_dict` to zero for an unseeded stream.
Later calls ignore the dictionary. Seeding does not count as output.

| Result | Meaning and caller action |
| --- | --- |
| 0 | Done. The member ended, even if the buffer filled exactly. Keep the unconsumed input for the next parser. |
| 1 | NeedInput. The whole slice was consumed. Offer another slice or signal EOF. |
| 2 | NeedOutput. At least one byte awaits output. Advance by `consumed`, retain the suffix and retry with space. The suffix may be empty. |
| −1 | Invalid. Bad arguments and rejected state headers change no bytes. Syntax errors and truncation latch phase 11. |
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
| 8 | DICTID, zero for raw |
| 12 | Phase |
| 16, 20 | BFINAL and the current slice's EOF flag |
| 24, 28 | Format and mode, both zero |
| 32 | Last active status, signed i32 |
| 36, 40 | Checksum, zero for raw, and total output modulo 2³² |
| 44 | Window size 32,768 |
| 48, 52 | Low-order reservoir `hold` and bit count `nbits` |
| 56, 60 | Valid history length and next write position |
| 64, 68 | Partial little-endian field and number of bits read |
| 72, 76 | Partial canonical Huffman code and depth |
| 80, 84 | Stored or match bytes left and match distance |
| 88, 92, 96 | Dynamic literal/length, distance and code-length alphabet sizes |
| 100, 104 | Width-vector index and suspended repeat symbol |
| 108 | Stored half or token subphase |
| 112, 116 | Pending literal or numeric base and extra-bit width |
| [120,256) | Reserved, cleared by initialization |
| [256,576) | 320 widths. Dynamic headers use at most 286 + 32. Fixed blocks use all 320. |
| [576,4096) | Continuation scratch. The 19 code-length widths start at 576 and their canonical table at 640. |
| [4096,8192) | Huffman scratch. Literal/length table at 4096 and distance table at 5120. |
| [8192,40960) | 32 KiB circular history |
| [40960,end) | Untouched |

The phase values are 0 uninitialized, 1 start, 2 block header, 3 stored
header, 4 stored payload, 5 dynamic counts, 6 code-length widths, 7 width
runs, 8 tokens, 9 match copy, 10 done and 11 failed. Stored subphase 0
reads LEN and 1 reads NLEN. Token subphases 0 through 4 read a symbol,
emit a pending literal, read length extra bits, read a distance symbol and
read distance extra bits respectively.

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

The 4,680-byte release binary was built with
`moonc v1.0.0-rc3+59b6157b9` and checked with `wasm-tools 1.243.0`.
Its SHA-256 is `14cfee516f276077e07ab0f39ec3834bbd2068d70e3127f539e771e55583847b`.
It declares one memory with a one-page minimum and no maximum. The sole
data segment is the compiler's four-byte marker `e0 ff ff ff` at 10008.
There are no imports, globals, indirect calls, `br_table` instructions,
reference-counting helpers or allocator calls.

The [generated manifest](../../streamdecodeproof/decoder_code.mbt)
records signatures, locals, every call site and the instruction bodies.
The table lists distinct callees by original function index.

| Index | Role | Direct callees |
| ---: | --- | --- |
| 0–4 | Length, field, symbol, table build, ring emission | None |
| 5–10 | Copy, fill, width, put, read, init body | None |
| 11 | `inflate_step` | 13 |
| 12 | `inflate_init` | 10 |
| 13 | Step body | 0, 9, 22, 26, 24, 16, 18, 17, 23, 15, 14 |
| 14 | Block headers | 1, 26, 25, 21, 9, 17, 20, 3, 2, 19 |
| 15 | Tokens | 9, 2, 26, 1, 17 |
| 16 | Report | 26 |
| 17 | End block | 9 |
| 18 | Advance history and output | 9, 26 |
| 19 | Expand code lengths | 9, 7, 25, 26, 21 |
| 20 | Code-length order | None |
| 21 | Build both alphabets | 7, 3 |
| 22 | Check state | 9 |
| 23–26 | Emit, copy, fill and put entry points | 4, 5, 6 and 8 respectively |

## Proof status

The release verifier checks three unconditional theorems against
[independently stated goals](../../streamdecodeproof/release.mbt). The
audit reports `VERIFIED` with `axioms: 0`, `hol_axioms: 3` and `trusted: 0`.

| Release root | What the proof establishes |
| --- | --- |
| `inflate_init_total` | The initialization export terminates with the specified return code and memory image. |
| `inflate_step_total` | The step export handles control paths and active decoding with a common representation of saved state. |
| `stream_decode_chunk_invariance` | Initialization and the driver satisfy the decoder specification for every input chunk list and dictionary seed. |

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

Together these cases prove `sd_active(sd_rep)`. Using `sd_rep` as the
witness for the active contract and combining it with `sd_controls_total`
gives `inflate_step_total`. Applying `sd_chunk_from_step` to this theorem
proves `stream_decode_chunk_invariance`.

## Replay

Run from the repository root. The differential and timing scripts also
read the existing release `binverify/flate/flate.wasm` in the build tree.

```sh
export PATH=/Users/whitepie/.moon/bin:/Users/whitepie/.nvm/versions/node/v22.0.0/bin:$PATH
ulimit -s 65520
moon build binverify/stream_decode --target wasm --release
wasm=_build/wasm/release/build/moonbit-community/certimoon/binverify/stream_decode/stream_decode.wasm
wasm-tools validate "$wasm"
shasum -a 256 "$wasm"
programs=sd_length_code,sd_field_code,sd_symbol_code,sd_build_code,sd_emit_code,sd_copy_code,sd_fill_code,sd_width_code,sd_put_code,sd_read_code,sd_init_body_code,sd_step_code,sd_init_code,sd_step_body_code,sd_header_code,sd_token_code,sd_report_code,sd_end_block_code,sd_advance_code,sd_expand_code,sd_cl_order_code,sd_tables_code,sd_valid_code,sd_emit_entry_code,sd_copy_entry_code,sd_fill_entry_code,sd_put_entry_code
python3 -B tools/extract_wasm_export.py --wasm "$wasm" \
  --export inflate_init --export inflate_step --prefix decoder \
  --check streamdecodeproof/decoder_code.mbt \
  --theory streamdecodeproof/__snapshot__/theory.md --theory-programs "$programs"
moon test -p moonbit-community/certimoon/flate --target wasm --release
moon test -p moonbit-community/certimoon/binverify/stream_decode --target wasm --release
python3 -B tools/stream_decode_differential.py
python3 -B tools/stream_decode_bench.py
moon test -p moonbit-community/certimoon/compressspec --target wasm-gc --release
moon test -p moonbit-community/certimoon/streamdecodeproof --target wasm-gc --release
moon run cmd/stream_decode --target wasm-gc --release -- components
moon run cmd/stream_decode --target wasm-gc --release -- verify
```

The [benchmark report](../../tools/benchmarks/stream-decode-m20.md) gives
Node v22 throughput for 4 KiB and 32 KiB input and output slices.

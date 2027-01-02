# Incremental DEFLATE on linear Wasm

The two [release exports](export.mbt) encode one raw stream, zlib stream or
gzip member. The caller owns all memory. For the MoonBit interface see
[flate](../../flate/stream.mbt), [zlib](../../zlib/stream.mbt) and
[gzip](../../gzip/stream.mbt).

```mbt
let enc = @zlib.IncrementalEncoder::new(mode=Standard, dict=b"prefix")
let a = enc.push(b"prefix: ").unwrap()
let b = enc.finish(src=b"data").unwrap()
let member = a + b
```

Store is the default mode. An explicitly supplied empty dictionary
enables FDICT in zlib. Gzip accepts an optional reusable CRC table.
Use `step` for caller-owned destination slices. It returns a
`Result[StreamProgress, StreamError]` with a status and per-call byte
counts. The allocating convenience methods collect exactly the bytes
delivered during that call. A push may return empty bytes.

## Wire contract

```text
deflate_init(state, format, mode, dict, has_dict) -> i32
deflate_step(state, src, src_off, src_len, dst, dst_off, dst_cap, crc_table, action) -> i32
```

All arguments are i32. A borrowed buffer points to its first payload
byte, with the little-endian byte length at pointer minus four. Supply
valid lengths below 2³¹ and disjoint objects, including their length
headers, in any order. The whole-memory theorems assume separate length
headers even for empty buffers. Input, dictionary, CRC table and length
headers are read-only. The dictionary
is needed only for initialization. Preserve the state between calls.
The gzip table must start with the 8,192 bytes of the standard slicing-by-eight
CRC-32 table. Its contents are a caller precondition.

| Format | Header staged by init | Trailer appended at Finish |
| --- | --- | --- |
| 0 Raw | Empty | Empty |
| 1 Zlib, no dictionary | `78 01` | Big-endian Adler-32 |
| 1 Zlib, nonzero has_dict | `78 20` and big-endian DICTID | Big-endian Adler-32 |
| 2 Gzip | `1f 8b 08 00 00 00 00 00 00 ff` | Little-endian CRC-32 and ISIZE |

DICTID covers the **whole** dictionary. Raw and zlib use its final
32 KiB as match history. Trailer checksums and ISIZE cover accepted
input only. Gzip rejects dictionaries.

| Mode | Workspace bytes | Required state bytes |
| --- | ---: | ---: |
| 0 Store | 64 | 98,656 |
| 1 Fast | 196,672 | 295,264 |
| 2 Standard | 360,512 | 459,104 |

Initialization returns 0 on success. Step accepts 0 (`Continue`), 1
(`Finish`), or 2 (`SyncFlush`). Pass source and destination offsets
relative to their payloads. Both lengths may be zero. The only
destination writes are the produced bytes starting at `dst_off`.

| Return | Meaning and next action |
| ---: | --- |
| 0 | Done. Further empty Finish calls return 0 with both counts zero. |
| 1 | NeedInput. The complete slice was accepted. Supply another chunk, SyncFlush, or Finish. |
| 2 | NeedOutput. Read both counts, advance the slices, and retry the unconsumed suffix with the same action, possibly with no input. |
| 4 | Flushed. All accepted input and a byte-aligned RFC 1951 empty stored sync marker (`00 00 ff ff`) have been delivered, and history has been slid for subsequent blocks. Supply another chunk, SyncFlush, or Finish. |
| -1 | Invalid format, mode, action, slice, header or post-Finish/in-flight-SyncFlush request. |
| -4 | Gzip CRC table shorter than 8,192 bytes. |
| -8 | State below the minimum size or too small for its mode. |

Rejected calls leave **all** memory unchanged, including the previous
counts. The minimum state check precedes all other reads of state. Init
then checks the configuration and mode-specific size. Step checks
mode-specific size, header, table, slices, action and continuation
offsets before writing. `SyncFlush` emits any buffered partial block
(non-final) plus an empty stored block (`00 00 ff ff`) aligned to a byte
boundary, enters phase 4 (`Flushing`) while pending bytes drain (during
which only empty `SyncFlush` calls are legal), then slides history via
two disjoint `memory.copy` passes through the drained pending buffer,
returns to phase 1 (`Running`), and reports status 4 (`Flushed`). Finish
latches when the final block is staged. From then on, only empty Finish
calls are legal. A pending header or earlier block may cause NeedOutput
before the latch.

### Block boundary decision

A full 32,768-byte block at the end of Continue remains buffered until
the next input byte or Finish. More input makes the block nonfinal.
Finish can mark that block final even after empty pushes. This differs
from eager emission at the end of Continue. The distinction is necessary
for the bound and byte-for-byte equivalence with the one-shot writer.
With 32,768 raw Store bytes, eager emission would write 32,773 bytes
with BFINAL clear, then require five additional bytes for an empty final
block. The exact bound is 32,773 bytes.

For input length n the bound is `n + 5 * max(1, ceil(n / 32768)) + F`.
F is 0, 6, 10 or 18 for the four rows of the format table. The last
eight bytes of pending are reserved for a trailer. A block uses at most
32,774 bytes even with a partial byte carried from the prior block.

## State

Header words are little-endian u32 values. All byte ranges are half-open.

| Offset | Meaning |
| --- | --- |
| 0, 4 | Consumed and produced in the last successful call |
| 8 | DICTID for zlib with FDICT, otherwise zero |
| 12 | Phase 1 Running, 2 DrainingFinish, 3 Done, 4 Flushing |
| 16, 20 | Normalized dictionary flag and latched Finish flag |
| 24, 28, 32 | Format, mode and last nonnegative status |
| 36, 40 | Running checksum (seed 1 for zlib, 0 otherwise) and input size modulo 2³² |
| 44 | Window size 32,768 |
| 48, 52 | Bit buffer and count mirrored from work +8 and +12 |
| 56, 60 | History length and buffered block length, both at most 32,768 |
| 64, 68 | Pending read offset and exclusive end |
| [72, 256) | Reserved and zeroed at init |
| [256, 33024) | History, right-aligned at 33024 minus history length |
| [33024, 65792) | Current block, left-aligned |
| [65792, 98592) | Pending bytes, drained before the next block is written |
| [98592, end) | Original one-shot workspace. Init clears its first 24 bytes. |

One disjoint `memory.copy` slides a complete nonfinal block into history.
The [interior-pointer bridge](../../internal/deflate/standard.mbt)
borrows the workspace for the original block writer. No object header
is accessed at the interior address.

## Closure and proof scope

The release artifact is 8,446 bytes, compiled with
`moonc v1.0.0-rc3+59b6157b9` and checked with wasm-tools 1.243.0.

- stream_encode.wasm SHA-256 `a3e6abe77d72636d71f078c996a6f3dc64ce6587a510ed097d4cc76d9947e029`
- deflate.wasm SHA-256 `2bb4f13f4b32a039f5845630fec7f29eee910e9bff97c626f90303b8148a0a73`

The [extracted manifest](../../zlibproof/stream_encode/stream_code.mbt)
lists every signature, local, repeated call edge and instruction. One
linear memory starts at one page with no maximum. The only data is the
same four-byte MoonBit marker `e0 ff ff ff` at offset 10008.
The module contains zero imports, globals, tables, indirect calls,
`br_table`, memory growth, allocation or reference-count functions.

| Indices | Role |
| --- | --- |
| 0–7 | Length, write16, copy, clear, big-endian write, write, read, pointer |
| 8–21 | Standard scan, basic block and dynamic Huffman leaves |
| 22–23 | CRC fold and Adler update |
| 24–25 | Exported step and init, calling 26 and 29 |
| 26–30 | Step entry, progress report, emit, init entry and raw block bridge |
| 31–34 | Original encode_block, try_dynamic, Huffman lengths and CRC update |

## Verified release theorems

The [release checker](../../cmd/stream_encode/main.mbt) replays the proofs
in a fresh process and compares each closed kernel theorem with its
[independent statement](../../streamencodeproof/release.mbt). The statements
select the two exported function indices from the extracted manifest.
The M22 cold replay verified 4,221 declarations, including 1,144 in
`streamencodeproof`, with zero added axioms, the three upstream HOL axioms
and zero trusted interfaces. It uses the specification decoders from
`compressspec` and loads no binary inflate proof package.

| Release root | Guarantee |
| --- | --- |
| `deflate_init_total` | All seven initialization cases terminate. Success establishes the live state and the exact initial array. Rejection preserves the whole memory image. |
| `deflate_step_total` | Every admitted call terminates, preserves the invariant and reports the actual consumed and produced counts. Only the state and the delivered destination slice can change. Rejection preserves all memory. |
| `stream_encode_roundtrip` | Initialization and a finite schedule of Continue/Finish steps reach Done within the call bound. The emitted stream meets `deflate_bound(N, F)` and its decoder recovers exactly the input while leaving every trailing suffix untouched. |
| `stream_encode_sync_roundtrip` | Initialization and any finite schedule interleaving `Continue`, `SyncFlush`, and `Finish` steps reach Done within the flush-adjusted call bound. The emitted stream meets `sync_deflate_bound(N, flushes, F)` and its decoder recovers exactly the input while leaving every trailing suffix untouched. |

For both exports, [whole-memory adequacy](../../streamencodeproof/adequacy.mbt)
bounds every `run_k` prefix, proves that a returning execution exists,
and checks the result of every irreducible execution. The `region_image`
postcondition includes the caller's outside heap, the allocation headers
and the read-only payloads. A successful step replaces exactly
`[dst_off, dst_off + produced)` in the destination and records the same
counts and status in the state header.

The [module linker](../../streamencodeproof/link.mbt) verifies the contracts
for all 35 indices. It reuses the native proofs of the 22 shared functions
after checking their instruction lists, signatures, locals and call
operands. The streaming module supplies its own contracts for the other
13 indices. The [entry proof](../../streamencodeproof/tick_close.mbt)
checks the complete step loop, including calls that traverse it repeatedly.

### One iteration and its bound

The [loop invariant](../../streamencodeproof/cursor.mbt) ties local 9
to accepted bytes and local 11 to delivered bytes. The proof splits the
extracted loop at six empty operand stacks and composes the following
seven instruction ranges into `se_iteration`.

| Theorem | Effect |
| --- | --- |
| [`se_traverse_0`](../../streamencodeproof/tick_drain.mbt) | Drain pending bytes, return NeedOutput on a partial copy, or reset both offsets. This includes zero output capacity. |
| [`se_traverse_1`](../../streamencodeproof/tick_sync.mbt) | Complete `Flushing` (phase 4): slide the short buffered block into history via two disjoint `memory.copy` passes through drained pending space, return to phase 1 (`Running`), and report `Flushed` (status 4). |
| [`se_traverse_2`](../../streamencodeproof/tick_path.mbt) | Advance DrainingFinish to Done or repeat Done with zero progress. |
| [`se_traverse_3`](../../streamencodeproof/tick_fill.mbt) | Copy the accepted prefix, [update the checksum and wrapping size](../../streamencodeproof/tick_checksum.mbt), and emit a full nonfinal block only when more input remains. |
| [`se_traverse_4`](../../streamencodeproof/tick_path.mbt) | Return NeedInput on Continue after consuming the entire slice. |
| [`se_traverse_5`](../../streamencodeproof/tick_sync.mbt) | On `SyncFlush` (`action == 2`), emit any buffered block plus the byte-aligned empty stored sync marker (`00 00 ff ff`), enter phase 4 (`Flushing`), and return to the loop head. |
| [`se_traverse_6`](../../streamencodeproof/tick_edges.mbt) | Emit the final block and format trailer, set DrainingFinish and return to the loop head. |

All sixteen emission cases ([`tick_packet.mbt`](../../streamencodeproof/tick_packet.mbt)
and [`tick_sync_packet.mbt`](../../streamencodeproof/tick_sync_packet.mbt))
cover the three modes with a history slide, one of the three final
formats, or `SyncFlush` (empty or nonempty buffered block). The three
backward branches strictly decrease the [rank](../../streamencodeproof/rank.mbt).
In Running it is the sum of remaining input bytes, buffered block bytes
and one. In the other phases it is zero. The proof uses a uniform bound
of `b = 35,000,000,000,000` Wasm reductions per traversal. Including the
prologue and export, an accepted step has the conservative bound
`(src_len + 32770) * (b + 254)`. This bound proves termination. The
benchmark report measures throughput.

### Driver and decoder guarantees

The [driver proof](../../streamencodeproof/composition.mbt) allows any
finite partition of the input into ABI-sized chunks, including empty
and one-byte chunks. Finish can accompany the last chunk or arrive as
a separate empty call. The destination capacity may vary at every
step and may be as small as one byte. On NeedOutput the driver retries
the unconsumed suffix with the same action. This preserves the byte
that justified making a full block nonfinal.

For `C` chunks, total input length `N` and framing overhead `F`, the
driver makes at most `C + deflate_bound(N,F) + 1` step calls. If the
emitted bytes are `wire`, the proof gives
`LENGTH(wire) <= deflate_bound(N,F)`. For every suffix `z` and
`limit >= N`, decoding `wire ++ z` with `spec_flate_dict_into`,
`spec_zlib_dict_into` or `spec_gzip_member_into` as appropriate gives
`Ok(total_input, LENGTH(wire))`. The result holds for Store, Fast and
Standard, including zlib with and without FDICT.

## Replay

Run the four-root audit from the repository root with the release toolchain
on your path.

```sh
ulimit -s 65520
moon run cmd/stream_encode --target wasm-gc --release -- verify
```

The JSON report lists all four release roots with `status` set to
`VERIFIED`, `axioms` and `trusted` set to zero, and `hol_axioms` set to three.
The separate `components` command checks 23 intermediate conclusions.

### Reproduction and regression checks

The [differential test](../../tools/stream_encode_differential.py) compares
against the one-shot encoder, Python decoders, `node:zlib` SyncFlush
streams, and release Wasm decoders. The M22 run matched all 5,130
Continue/Finish schedules (5,840,351 calls, 472,253 memory images),
60 SyncFlush schedules (145,529 calls), and 3 4 GiB+ ISIZE wrap checks.
The cross-codec benchmark writes [tools/benchmarks/v2-m22.md](../../tools/benchmarks/v2-m22.md).

```sh
export PATH=/Users/whitepie/.moon/bin:/Users/whitepie/.nvm/versions/node/v22.0.0/bin:$PATH
ulimit -s 65520
for name in flate zlib gzip deflate stream_encode; do
  moon build zlib.wasm/exports/$name --target wasm --release
done
build=_build/wasm/release/build/moonbit-community/zlib.wasm/exports
wasm-tools validate "$build/stream_encode/stream_encode.wasm"
shasum -a 256 "$build/deflate/deflate.wasm" "$build/stream_encode/stream_encode.wasm"
programs=se_length_code,se_write16_code,se_copy_code,se_clear_code,se_write_be_code,se_write_code,se_read_code,se_pointer_code,se_standard_scan_code,se_basic_block_code,se_validate_runs_code,se_validate_and_assign_codes_code,se_price_dynamic_code,se_prepare_header_code,se_emit_dynamic_block_code,se_rle_encode_lengths_code,se_cl_order_size_code,se_trim_lengths_code,se_add_cl_leaf_code,se_merge_queues_code,se_sort_leaves_code,se_count_symbols_code,se_fold_code,se_update_code,se_step_code,se_init_code,se_step_entry_code,se_report_code,se_emit_code,se_init_entry_code,se_block_raw_code,se_encode_block_code,se_try_dynamic_code,se_build_huffman_lengths_code,se_crc_code
python3 -B tools/extract_wasm_export.py --wasm "$build/stream_encode/stream_encode.wasm" \
  --export deflate_init --export deflate_step --prefix stream \
  --check zlibproof/stream_encode/stream_code.mbt \
  --theory zlibproof/stream_encode/__snapshot__/theory.md --theory-programs "$programs"
for name in flate zlib gzip zlib.wasm/exports/deflate zlib.wasm/exports/stream_encode; do
  moon test -p moonbit-community/certimoon/$name --target wasm --release
done
python3 -B tools/stream_encode_differential.py
python3 -B tools/stream_encode_bench.py
for name in compressspec deflateproof streamencodeproof; do
  moon test -p moonbit-community/certimoon/$name --target wasm-gc --release
done
moon run cmd/stream_encode --target wasm-gc --release -- components
```

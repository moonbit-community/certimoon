# Store and Fast DEFLATE on linear Wasm

The [release exports](export.mbt) write a raw DEFLATE stream, a zlib
stream or one deterministic gzip member. The public [flate](../../flate/encode.mbt),
[zlib](../../zlib/encode.mbt) and [gzip](../../gzip/encode.mbt) packages offer
`encode` for a newly allocated result and `deflate_into` for caller-owned buffers.
Store remains the default. Pass `mode=Fast` to either API for greedy fixed
Huffman coding. Use `encode_workspace_bytes(mode)` when supplying scratch.
The `deflate_bound` functions return the exact Store size, or `-1` for a
negative input length or a result above `Int::MAX`.

## ABI

Every machine argument and result is an i32. A buffer address points to
the first payload byte. Its little-endian byte length is at address minus
four. Lengths must be below 2³¹. Supply disjoint buffers in any order.
Empty objects may share one length header. All parameters are borrowed.
Source, dictionary, table and length headers are read-only.

| Export | Ordered parameters | Framing bytes |
| --- | --- | ---: |
| `deflate_raw` | `src: Bytes, dst: FixedArray[Byte], mode: Int, dict: Bytes, has_dict: Int, work: FixedArray[Byte]` | 0 |
| `zlib_deflate` | `src: Bytes, dst: FixedArray[Byte], mode: Int, dict: Bytes, has_dict: Int, work: FixedArray[Byte]` | 6 or 10 |
| `gzip_deflate` | `src: Bytes, dst: FixedArray[Byte], mode: Int, crc_table: FixedArray[Byte], work: FixedArray[Byte]` | 18 |

Pass `mode = 0` for Store or `mode = 1` for Fast. Store ignores history.
For raw Fast with a nonzero dictionary flag, the decoder must be given
the same dictionary. Raw streams contain no dictionary ID. Zlib uses
`78 01` when `has_dict = 0`. Any nonzero value selects `78 20` followed by
the big-endian Adler-32 of the **entire** dictionary, including the
empty dictionary when explicitly supplied. The trailer is the big-endian
Adler-32 of the source alone. The low-level zlib entry computes the
dictionary checksum even when the flag is clear. Pass empty bytes when
no dictionary is needed.

Gzip writes `1f 8b 08 00 00 00 00 00 00 ff`, then the blocks and little-endian
CRC-32 and ISIZE. Initialize the first 8,192 table bytes with the
[verified CRC initializer](../crc32) or use `@crc32.Table::new()`.
Table contents are a precondition. The entry checks the table length.

| Return | Condition and effects |
| --- | --- |
| `-4` | Work has fewer than 64 bytes or the gzip table has fewer than 8,192 bytes. No writes. This takes precedence over the mode check. |
| `-1` | Any mode other than 0 and 1. No writes. |
| `-4` | After mode validation, Fast with fewer than 196,672 work bytes. No writes. |
| `-2` | The next complete header, block or trailer would exceed capacity. Earlier transactions remain committed and the destination suffix is unchanged. |
| `n ≥ 0` | Exactly `n` bytes committed to the start of `dst`. |

## Workspace and block boundaries

Store uses `ENCODE_WORKSPACE_BYTES = 64`. Fast uses
`ENCODE_FAST_WORKSPACE_BYTES = 196672`. The first six words are little-endian
u32 values. The encoder never touches bytes 24 through 63 or bytes past the
requested mode's workspace.

| Byte offset | Field | Meaning after a commit |
| ---: | --- | --- |
| 0 | committed_input | Source bytes in completed blocks |
| 4 | committed_output | Bytes delivered to the destination, including framing |
| 8 | bitbuf | Low pending bits, with zero high bits |
| 12 | nbits | Number of pending bits, 0 through 7 |
| 16 | token_count | Tokens priced for the most recently committed block |
| 20 | selected_block_type | 0 for stored, 1 for fixed |

Store leaves the last four words zero. Fast uses bytes `[64, 131136)` for
32,768 tokens and `[131136, 196672)` for 16,384 hash heads. Each token
stores a 9-bit literal or length symbol, 5 length extra bits, a 5-bit
distance symbol and 13 distance extra bits, starting at the low end.
Hash heads are one-based positions. Zero means no candidate.

The private leaf takes
`encode_block(hist_ptr, hist_len, block_ptr, block_len, dst_ptr, dst_cap, mode, final, work)`.
It processes up to 32,768 bytes. The first history span is the last 32 KiB
of the supplied dictionary, or empty for gzip. Later spans are the preceding
32 KiB of the source. Fast seeds a three-byte hash from the history, then
checks a single candidate byte by byte across both spans. A match may
overlap its own output. The maximum length is 258, encoded with symbol
285. Distances range from 1 through 32,768.

The fixed price includes three header bits, all code and extra bits, and
seven EOB bits. For a payload of `n` bytes and `r` pending bits the stored
size is `n + 5 + (r > 5)`. Fast selects fixed when its bit count is strictly
below `8 * (n + 5)` and the count plus `r` is strictly below eight times
the stored size. A final fixed block pads its last byte with zeros.
A stored block aligns after the header and writes LEN, NLEN and its payload.
Empty input produces `01 00 00 ff ff` in Store and `03 00` in Fast.

A header, each complete block and the trailer have separate capacity
checks. On `-2`, read the first two control words for the committed prefix.
A rejected block preserves all six control words and the destination.
Its private tokens and hash heads may have changed. On a trailer failure
the output contains the header and all blocks, without a partial trailer.

For input length `n` and framing size `F`, the Store size and Fast upper
bound are `n + 5 * max(1, ceil(n / 32768)) + F`. A nonzero carry implies
at least one byte of headroom under that bound, which covers a stored
header crossing a byte boundary.

## Binary verification

The [source theory](../../compressspec/__snapshot__/theory.md) proves
canonical symbol and extra-bit inversion, byte packing, replay of validated
overlapping copies, the fixed block inverse, mixed-block traversal and the
output budget. The framing results allow arbitrary trailing bytes.

The [release audit](../../deflateproof/release.mbt) checks four theorems
against independently stated contracts. `deflate_raw_total`,
`zlib_deflate_total` and `gzip_deflate_total` cover every mode, workspace
length and table length. `deflate_fast_total` combines the three active
Fast export proofs. Each export terminates, and every successful return
decodes to the source and consumes exactly the reported number of bytes
for any trailing suffix and any decode limit at least the source length.

The [block proof](../../deflateproof/fast_block.mbt) treats the matcher
as untrusted. It obtains a token list from the actual instructions,
checks that its literals and overlapping matches replay the block, and
uses that same list for pricing and emission. The proof allows hash
collisions and makes no assumption about the quality of the match.

| Fast operation | Kernel-checked result |
| --- | --- |
| [Hash lookup](../../deflateproof/fast_hash.mbt) | The address stays in the head table. The checked candidate points back by 1 to 32,768 bytes. |
| [Match extension](../../deflateproof/fast_match.mbt) | Both spans are readable at each comparison. The loop terminates within 258 iterations. |
| [Match pricing](../../deflateproof/fast_code.mbt) | The match arm computes a packed token and its RFC bit cost, including the length-258 case. |
| [Field selection](../../deflateproof/fast_fields.mbt) | Both readers recover the symbol, width and extra field from a packed token. |
| [Code reversal](../../deflateproof/fast_reverse.mbt) and [append](../../deflateproof/fast_writer.mbt) | The mask and shift sequence reverses the code. Each joined field fits the i32 reservoir. |
| [Byte drain](../../deflateproof/fast_reservoir.mbt) and [alignment](../../deflateproof/fast_edges.mbt) | The loop drains complete bytes and preserves carry. Stored headers align immediately. The final flush resets the reservoir. |
| [Block pricing](../../deflateproof/fast_price.mbt) and [commit](../../deflateproof/fast_committed.mbt) | The price comparison and capacity check implement the stated thresholds. The commit writes the six control words. |
| [Tokenization](../../deflateproof/fast_greedy.mbt) | The scanner validates each candidate and writes at most one token per source byte. |
| [Block transaction](../../deflateproof/fast_transaction.mbt) | Fixed emission, EOB, final flush and stored fallback implement the price decision. A failed preflight preserves the destination and all six control words. |
| [Block loop](../../deflateproof/fast_iteration.mbt) | The loop carries the bit reservoir, the 32 KiB history window, the output budget and the decode prefix across block boundaries. |
| [Framing](../../deflateproof/fast_tail.mbt) | The returned length, optional dictionary, checksums and trailers agree with the selected format. |

The [termination proof](../../deflateproof/closed.mbt) bounds every
execution by `2,000,000,000,000 × (n + 1)` Wasm reductions for raw and gzip.
Zlib adds `200,000 × (dict_len + 1)`. These conservative bounds count
administrative reductions and bulk-memory operations. The
[workspace layout](../../deflateproof/fast_layout.mbt) separates the
token tape and hash heads from the control gap and any workspace suffix.
The same outside heap appears in the initial and final memory images.

## Release closure

The 3,682-byte binary has SHA-256
`a1cb0f2c7b3416dd3372497f9a99f0af94f1e99ee058afb013126cc2f4a54f0d`.
It uses SIMD and bulk memory. The 19 direct-call functions below account
for the entire module. It has no imports, allocator, reference-counting
calls, indirect calls or `br_table`. The only active data is the four-byte
MoonBit marker at address 10008.

| Index | Theory program | Role |
| ---: | --- | --- |
| 0 | `enc_length_code` | Read borrowed length |
| 1 | `enc_gtail_code` | Commit CRC-32 and ISIZE |
| 2 | `enc_ztail_code` | Commit Adler-32 |
| 3 | `enc_header_code` | Initialize control words and commit framing |
| 4 | `enc_encode_block_code` | Two-span matcher and stored or fixed block writer |
| 5 | `enc_size_code` | Clamp remaining length to 32 KiB |
| 6 | `enc_history_size_code` | Clamp the history length |
| 7 | `enc_history_ptr_code` | Select a dictionary or source suffix |
| 8 | `enc_pointer_code` | Borrow payload address |
| 9 | `enc_fold_code` | Slice-by-8 CRC-32 |
| 10 | `enc_update_code` | Seeded SIMD Adler-32 |
| 11 | `enc_gzip_code` | Export `gzip_deflate` |
| 12 | `enc_zlib_code` | Export `zlib_deflate` |
| 13 | `enc_raw_code` | Export `deflate_raw` |
| 14 | `enc_gzip_entry_code` | Gzip dispatcher |
| 15 | `enc_zlib_entry_code` | Zlib dispatcher |
| 16 | `enc_raw_entry_code` | Raw dispatcher |
| 17 | `enc_blocks_code` | Ranked block loop |
| 18 | `enc_crc_code` | CRC-32 update entry |

The proof reuses the generic CRC fold from `crc32proof`. Four source links
reuse the Adler proofs against this module's extracted update function.
The verifier loads no binary decoder theory. The test-only memory evaluator
uses the standalone `inflateproof/witness` utilities.

## Replay

Run from the repository root with MoonBit, wasm-tools and Node.js v22
on PATH. The differential suite uses the three release decoders.

```sh
ulimit -s 65520
moon build binverify/deflate --target wasm --release
moon build binverify/flate --target wasm --release
moon build binverify/zlib --target wasm --release
moon build binverify/gzip --target wasm --release
moon build binverify/crc32 --target wasm --release
wasm-tools validate _build/wasm/release/build/moonbit-community/certimoon/binverify/deflate/deflate.wasm
python3 -B tools/extract_wasm_export.py \
  --wasm _build/wasm/release/build/moonbit-community/certimoon/binverify/deflate/deflate.wasm \
  --export deflate_raw --export zlib_deflate --export gzip_deflate --prefix deflate \
  --check deflateproof/deflate_code.mbt --theory deflateproof/__snapshot__/theory.md \
  --theory-programs enc_length_code,enc_gtail_code,enc_ztail_code,enc_header_code,enc_encode_block_code,enc_size_code,enc_history_size_code,enc_history_ptr_code,enc_pointer_code,enc_fold_code,enc_update_code,enc_gzip_code,enc_zlib_code,enc_raw_code,enc_gzip_entry_code,enc_zlib_entry_code,enc_raw_entry_code,enc_blocks_code,enc_crc_code
moon run cmd/deflate --target wasm-gc --release -- verify
moon test -p moonbit-community/certimoon/deflateproof --target wasm-gc --release
moon test -p moonbit-community/certimoon/compressspec --target wasm-gc --release
moon test -p moonbit-community/certimoon/crc32proof --target wasm-gc --release
for pkg in flate zlib gzip binverify/deflate; do
  moon test -p "moonbit-community/certimoon/$pkg" --target wasm --release
done
python3 -B tools/deflate_differential.py
python3 -B tools/deflate_bench.py
```

The differential suite checks every successful output against the
corresponding Wasm decoder with a trailing suffix and against a byte-exact
wire image decoded by Python. It varies buffer order, capacity and initial
memory and tests all eight incoming bit offsets. The model predicts the
whole memory image, including tokens and hash heads written before a
failed capacity check. Single-match cases exercise both ends of every
length and distance range.

The [benchmark report](../../tools/benchmarks/deflate-m16.md) records the
host, repetitions, throughput and sizes for both modes and Python levels 0, 1 and 6.

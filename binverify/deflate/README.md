# Stored DEFLATE on linear Wasm

The [release exports](export.mbt) write a raw DEFLATE stream, a zlib
stream or one deterministic gzip member. The public [flate](../../flate/encode.mbt),
[zlib](../../zlib/encode.mbt) and [gzip](../../gzip/encode.mbt) packages offer
`encode` for a newly allocated result and `deflate_into` for caller-owned buffers.
Their `deflate_bound` functions return the exact stored size, or `-1` for a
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

Pass `mode = 0` for Store. Raw output is independent of history. Zlib uses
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
| `-1` | Unsupported mode. No writes. |
| `-2` | The next complete header, block or trailer would exceed capacity. Earlier transactions remain committed and the destination suffix is unchanged. |
| `n ≥ 0` | Exactly `n` bytes committed to the start of `dst`. |

On `-2` or success the work buffer contains these little-endian u32 fields.
The remaining work bytes, including offsets 24 through 63, are unchanged.

| Offset | Field | Store value |
| ---: | --- | --- |
| 0 | committed_input | Source bytes in completed blocks |
| 4 | committed_output | Destination bytes committed, including framing |
| 8 | bitbuf | 0 |
| 12 | nbits | 0 |
| 16 | token_count | 0 |
| 20 | selected_block_type | 0 |

The shared private leaf takes
`encode_block(hist_ptr, hist_len, block_ptr, block_len, dst_ptr, dst_cap, mode, final, work)`.
The loop emits at most 32,768 payload bytes per block and exactly one
final block. Empty input emits `01 00 00 ff ff`. Each block has a one-byte
BFINAL field, little-endian LEN and NLEN, and a bulk copy for nonempty
payloads. The final trailer uses a separate capacity check. For example,
a zlib destination one byte short of the bound retains the header and
all blocks, with no partial checksum.

For input length `n` and framing size `F`, the exact bound is
`n + 5 * max(1, ceil(n / 32768)) + F`. At that capacity the three
[total-correctness roots](../../deflateproof/__snapshot__/theory.md)
give the encoded bytes, the final memory image and the inverse on every
suffix with sufficient decode capacity. The [pure definitions](../../compressspec/spec_deflate_encode.mbt)
also model the prefix on failure.

The [termination proof](../../deflateproof/closed.mbt) bounds every
execution by `13,000,000,000 × (n + 1)` Wasm reductions for raw and gzip.
Zlib adds `200,000 × (dict_len + 1)`. These conservative bounds include
the core semantics of `memory.copy` and all checksum calls.

## Release closure

The 2,366-byte binary has SHA-256
`d86d589f62833d8411be27fd3d5904f6d37d38f7e4105cf4a4e74000d34357c0`.
It uses SIMD and bulk memory. The 17 direct-call functions below account
for the entire module. It has no imports, allocator, reference-counting
calls, indirect calls or `br_table`. The only active data is the four-byte
MoonBit marker at address 10008.

| Index | Theory program | Role |
| ---: | --- | --- |
| 0 | `enc_length_code` | Read borrowed length |
| 1 | `enc_gtail_code` | Commit CRC-32 and ISIZE |
| 2 | `enc_ztail_code` | Commit Adler-32 |
| 3 | `enc_header_code` | Initialize control words and commit framing |
| 4 | `enc_encode_block_code` | Two-span stored block writer |
| 5 | `enc_size_code` | Clamp remaining length to 32 KiB |
| 6 | `enc_pointer_code` | Borrow payload address |
| 7 | `enc_fold_code` | Slice-by-8 CRC-32 |
| 8 | `enc_update_code` | Seeded SIMD Adler-32 |
| 9 | `enc_gzip_code` | Export `gzip_deflate` |
| 10 | `enc_zlib_code` | Export `zlib_deflate` |
| 11 | `enc_raw_code` | Export `deflate_raw` |
| 12 | `enc_gzip_entry_code` | Gzip dispatcher |
| 13 | `enc_zlib_entry_code` | Zlib dispatcher |
| 14 | `enc_raw_entry_code` | Raw dispatcher |
| 15 | `enc_blocks_code` | Ranked block loop |
| 16 | `enc_crc_code` | CRC-32 update entry |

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
python3 -B tools/extract_wasm_export.py \
  --wasm _build/wasm/release/build/moonbit-community/certimoon/binverify/deflate/deflate.wasm \
  --export deflate_raw --export zlib_deflate --export gzip_deflate --prefix deflate \
  --check deflateproof/deflate_code.mbt --theory deflateproof/__snapshot__/theory.md \
  --theory-programs enc_length_code,enc_gtail_code,enc_ztail_code,enc_header_code,enc_encode_block_code,enc_size_code,enc_pointer_code,enc_fold_code,enc_update_code,enc_gzip_code,enc_zlib_code,enc_raw_code,enc_gzip_entry_code,enc_zlib_entry_code,enc_raw_entry_code,enc_blocks_code,enc_crc_code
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

The [benchmark report](../../tools/benchmarks/deflate-m15.md) records the
host, repetition counts and level-zero Python comparisons.

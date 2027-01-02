# Gzip on linear Wasm

The two release exports decode RFC 1952 streams into caller-owned buffers.
Both require bulk memory and SIMD. The runtime packages have no HOL
dependencies. The [MoonBit API](../../gzip/decode.wasm.mbt) provides
`decode_prefix` for the first member and `decode` for the whole input.
Each allocates the requested output capacity up front. A negative limit
returns `OutputFull`. The borrowed alternatives are `inflate_member_into`
and `inflate_into`, which reuse a `@crc32.Table` and dirty workspace.

## ABI

| Export | Parameters, all i32 payload addresses | Successful i32 result |
| --- | --- | --- |
| `gzip_inflate_member` | `src, dst, crc_table, work` | Bytes produced by the first member. Unconsumed input is allowed. |
| `gzip_inflate` | `src, dst, crc_table, work` | Total output of a nonempty sequence consuming all input. |

Each MoonBit payload has a little-endian byte length at address minus four.
Use disjoint buffers in any order. Source and table are read-only.
The first 8,192 table bytes must contain the eight reflected IEEE CRC-32
slices produced by the [CRC-32 initializer](../crc32). Each member starts
with empty history, window 32,768 and public CRC seed zero. A match cannot
refer to a preceding member. The decoder uses the destination as history.

| Status | Meaning | Effect |
| --- | --- | --- |
| `-4` | Work shorter than 4,096 or table shorter than 8,192 bytes | No writes. This check takes precedence over framing errors. |
| `-1` | Invalid header, malformed DEFLATE or truncated input | Previously committed output remains. Empty input fails. |
| `-2` | A complete command exceeds the remaining capacity | Earlier commands remain. The overflowing command writes nothing. |
| `-7` | FHCRC, CRC32 or ISIZE mismatch | A bad FHCRC stops before the body. A complete trailer publishes metadata even on mismatch. |
| `n >= 0` | Success | The first `n` bytes of `dst` hold the output. |

The decoder accepts FTEXT and arbitrary MTIME, XFL and OS. It rejects
reserved flags and checks FEXTRA, FNAME, FCOMMENT and FHCRC in that order.
FHCRC covers the current header through the byte before the checksum.
Trailing garbage causes the whole-input entry point to fail on the next
header. No zero padding is skipped.

| Work offset | Little-endian word after a complete trailer |
| --- | --- |
| 0 | Absolute input position after the trailer |
| 4 | Expected CRC-32 of this member |
| 8 | Expected uncompressed size modulo 2³² |
| 12 | Absolute offset of the first DEFLATE byte of this member |
| 4092 | Private raw end cursor at the first trailer byte |

The first two words remain unchanged on an incomplete trailer. Bytes 8
through 4091 are private scratch while decoding, so offsets 8 and 12 only
become metadata once the trailer is complete. The output tail, length
headers, workspace tail beyond byte 4095 and surrounding memory are preserved.

## Release closure

The [extracted module](../../zlibproof/gzip/gzip_code.mbt) has no imports,
allocator or reference-count calls, globals, or `br_table`. It contains
one four-byte MoonBit sentinel at 10008. The reusable table resides
outside the module. See the [M14 measurements](../../tools/benchmarks/gzip-m14.md).

| Index | Program | Role |
| ---: | --- | --- |
| 0 | `gzip_length_code` | Read a MoonBit length |
| 1 | `gzip_consumed_code` | Read the next input position |
| 2 | `gzip_trailer_code` | Check and publish the trailer |
| 3 | `gzip_check_code` | Verify the low 16 bits of the header CRC |
| 4 | `gzip_count_code` | Determine the header checksum span |
| 5 | `gzip_string_code` | Scan a flagged NUL-terminated field |
| 6 | `gzip_fixed_code` | Validate fixed fields and skip FEXTRA |
| 7 | `gzip_gate_code` | Check workspace and table lengths |
| 8 | `gzip_raw_code` | Decode DEFLATE at absolute offsets |
| 9 | `gzip_fold_code` | Slice-by-eight CRC-32 and byte tail |
| 10 | `gzip_inflate_code` | Whole-input export |
| 11 | `gzip_inflate_member_code` | First-member export |
| 12 | `gzip_concat_code` | Accumulate output across members |
| 13 | `gzip_single_code` | Set both offsets to zero |
| 14 | `gzip_range_code` | Decode one member at the supplied offsets |
| 15 | `gzip_crc_code` | Borrow an input or output slice for CRC-32 |

## What the proofs cover

The [source specification](../../compressspec/spec_gzip.mbt) uses absolute
byte offsets. `gzip_inflate_member_total` refines `spec_gzip_member_into`.
`gzip_inflate_total` refines `spec_gzip_into` and ranks the loop by the
remaining input bytes. The symbol `dict` in the latter theorem denotes
the original destination contents. Every DEFLATE invocation gets an empty
dictionary and only the remaining destination capacity.

The [whole-memory contracts](../../gzipproof/closed.mbt) use the same
outside heap before and after the call. The step bounds cover every
execution, including malformed streams. The [release verifier](../../cmd/gzip)
replays the proofs from scratch and checks both conclusions against
[independently stated roots](../../gzipproof/release.mbt).

## Replay from the repository root

Use Node 22 and the MoonBit toolchain on PATH.

```sh
ulimit -s 65520
moon build zlib.wasm/exports/gzip --target wasm --release
wasm=_build/wasm/release/build/moonbit-community/zlib.wasm/exports/gzip/gzip.wasm
python3 -B tools/extract_wasm_export.py --wasm "$wasm" \
  --export gzip_inflate_member --export gzip_inflate --prefix gzip \
  --check zlibproof/gzip/gzip_code.mbt --theory zlibproof/gzip/__snapshot__/theory.md \
  --theory-programs gzip_length_code,gzip_consumed_code,gzip_trailer_code,gzip_check_code,gzip_count_code,gzip_string_code,gzip_fixed_code,gzip_gate_code,gzip_raw_code,gzip_fold_code,gzip_inflate_code,gzip_inflate_member_code,gzip_concat_code,gzip_single_code,gzip_range_code,gzip_crc_code
python3 -B tools/gzip_differential.py
python3 -B tools/gzip_bench.py
moon test -p moonbit-community/zlib.wasm/gzip --target wasm --release
moon test -p moonbit-community/zlib.wasm/exports/gzip --target wasm --release
moon test -p moonbit-community/certimoon/zlibproof/spec --target wasm-gc --release
moon test -p moonbit-community/certimoon/zlibproof/gzip --target wasm-gc --release
moon run cmd/gzip --target wasm-gc --release -- verify
python3 -B tools/review_site.py --out /tmp/certimoon_m14_review
```

For a changed release artifact use `--write zlibproof/gzip/gzip_code.mbt` in
place of `--check` and omit the theory options. Review the new closure and
hash, replay the proofs and refresh the package snapshots before repeating
the checks. Compilation and extraction are outside the HOL kernel.

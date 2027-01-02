# Zlib and DEFLATE on linear Wasm

The MoonBit foreign library provides `zlib_inflate(src, dst, work) -> Int`.
It decodes the first RFC 1950 member containing any sequence of stored,
fixed-Huffman and dynamic-Huffman DEFLATE blocks. The output buffer serves
as the LZ77 history across all block boundaries. A forward copy can read a byte that the same
match just wrote, so distance 1 can expand a single byte into a long run.

The library and its engine tests have no HOL Light dependencies. The
[binary proof](../../zlibproof/binary.mbt) and [extracted release
programs](../../zlibproof/zlib/zlib_code.mbt) live in `zlibproof`.
The release module requires WebAssembly SIMD and bulk memory. See the
[paired Node 22 measurements](../../tools/benchmarks/zlib-m13.md) for throughput.

## Calling the decoder

MoonBit callers can use [`decode` and `decode_prefix`](../../zlib/decode.wasm.mbt)
on the `wasm` target. Both accept trailing input. The latter also returns the
first unconsumed byte offset. Choose a feasible output limit. The wrapper
allocates `max_output` bytes up front because a member can expand well beyond
its input length. A negative limit gives `OutputFull`. Allocation, conversion
to `Bytes` and the typed error wrapper are outside the binary theorem.

The legacy export takes three disjoint MoonBit payloads, each with a
little-endian length at pointer minus four. The export and the safe API
both require 4,096 workspace bytes. The fixed decoder keeps its canonical ranges in
locals. The dynamic decoder builds its tables in the workspace and initializes
each slot it reads, so callers can reuse dirty memory.

| Return | Meaning | Effect |
| --- | --- | --- |
| `-4` | Workspace smaller than 4,096 bytes | No writes, even for malformed input |
| `-3` | Valid header with FDICT set | No writes |
| `-2` | A complete command would exceed capacity | Earlier commands remain, current command untouched |
| `-1` | Invalid framing, reserved block type, malformed command or checksum mismatch | Complete commands remain |
| `n >= 0` | Valid member | The first `n` destination bytes hold the output |

A command writes one stored payload, literal or match. The decoder checks
LEN, NLEN and the entire stored payload before capacity. For a match it
reads both extra fields, rejects reserved symbols 286–287 and 30–31, and
checks the distance against both the output length and the advertised
window `2^(CINFO + 8)` before checking capacity. Both 285 and 284 with
extra value 31 encode 258 bytes. The reserved block type
`11` returns `-1`. The legacy export returns `-3` on FDICT before reading DICTID.

A dynamic header describes up to 286 literal/length widths and 32 distance
widths. The decoder first builds a complete code-length tree. Repeat codes
16, 17 and 18 expand into one array, so a run can cross the alphabet
boundary. A literal/length tree must include symbol 256. Either data tree
can be complete or have a single one-bit code. An empty distance tree is
valid until a match needs a distance. The decoder rejects missing branches,
oversubscribed trees and all other incomplete trees.

The low bits of the buffer hold the next unread bits. With `ip` the next
byte to fetch, the cursor is `8 * ip - nbits`. Speculative refills keep at most 31 bits live. Fixed codes use 9-bit
literal and 15-bit distance refill targets. A stored block and the final trailer start at byte
`ip - (nbits >> 3)` after discarding padding. If all four trailer bytes are
available, the kernel writes the consumed count (trailer offset plus four)
and the expected Adler-32 at workspace offsets 0 and 4, little-endian.
These writes also occur on checksum mismatch. A short trailer leaves both
metadata words unchanged. Bytes 8 through 4,095 are private scratch. On raw
success the final word holds the absolute offset of the trailer. The output tail, source, headers, bytes beyond the
workspace minimum and all surrounding bytes are preserved.

## Preset dictionaries and seeded checksums

`zlib_inflate_dict(src, dst, dict, has_dict, work)` uses the same buffer
convention. When FDICT is clear the decoder ignores the dictionary. When
FDICT is set it requires four more input bytes for the big-endian DICTID.
A truncated identifier gives `-1` before any request. A nonzero presence
flag supplies the entire dictionary, including an empty dictionary with
identifier 1. Only the final `2^(CINFO + 8)` bytes can contribute to history.

| Return | Meaning | Effect |
| --- | --- | --- |
| `-5` | FDICT and zero presence flag | Write only the requested DICTID at work + 8, little-endian |
| `-6` | Adler-32 of the supplied dictionary differs from DICTID | Same as `-5` |
| `-7` | Output checksum differs from the trailer | Preserve output and publish consumed length and expected checksum |

The remaining `-4`, `-2` and malformed-input `-1` cases work as above.
MoonBit callers can pass `None` to `decode_with_dict(input, dict, max_output)`
or `decode_prefix_with_dict` to discover the requested identifier, and
`Some(bytes)` to supply a dictionary. `inflate_into_dict` takes caller buffers
and the presence flag.

`adler32_update(adler, src, off, len)` reads the specified slice. Both
16-bit components are reduced modulo 65,521 at entry, including for an
empty slice. Use seed 1 for a new checksum and the previous result for a
continuation. The caller must supply an in-bounds slice.

## Binary correspondence and termination

| Index | Release program | Role |
| --- | --- | --- |
| 0 | `zlib_length_code` | Read a length header |
| 1 | `zlib_check_dict_code` | Check DICTID and publish it on a request or mismatch |
| 2 | `zlib_trailer_code` | Check and publish count and expected checksum |
| 3 | `zlib_header_code` | Check workspace and header, then return the window |
| 4 | `zlib_raw_code` | Decode from offset 2 or 6 and save the end at work + 4092 |
| 5 | `zlib_expected_code` | Read the expected checksum |
| 6 | `zlib_update_code` | Accumulate a normalized seeded SIMD checksum |
| 7 | `zlib_adler32_update_code` | Export the update |
| 8 | `zlib_inflate_dict_code` | Export the dictionary decoder |
| 9 | `zlib_inflate_code` | Export the legacy decoder |
| 10 | `zlib_dispatch_dict_code` | Apply FDICT policy, decode and check the trailer |
| 11 | `zlib_dispatch_code` | Sequence legacy framing, raw and checksum calls |
| 12 | `zlib_finish_code` | Compare the output checksum with the trailer |

[`zlib_inflate_total`](../../inflateproof/closed.mbt) covers the extracted
`Call(9)` without a stream-validity premise. Its whole-memory layout puts
the three buffers in address order with arbitrary intervening bytes. Input
length and capacity are below 2³¹. The input, destination and any required
4 KiB of workspace must fit in the 32-bit address space.
`zlib_inflate_total_any_layout` permits any disjoint placement and shared
static empty objects. [`zlib_inflate_dict_total`](../../zlibproof/dictionary.mbt)
covers all four buffers, including the requested identifier and the cost
of hashing the full dictionary. [`adler32_update_total`](../../zlibproof/adler_closed.mbt)
gives a linear step bound for every 32-bit seed and in-bounds slice, and
proves equality of the entire Wasm store before and after the call.

For input length `n` and capacity `c`, every execution takes at most
`zlib_step_bound(n,c)` reductions. The [bound proof](../../inflateproof/bounds.mbt)
combines the ranked loop costs and the maximum cost of each dispatch branch.
A final state exists and every reachable irreducible state has the specified
result and memory contents outside private scratch. The
[member scan](../../zlibproof/member_spec.mbt) tracks the committed prefix
even on error. The [ABI relation](../../zlibproof/refinement.mbt) connects
the legacy status, output and consumed count to `spec_decode_into`. The
dictionary-aware export refines `spec_zlib_dict_into`.
This correspondence holds for every byte sequence when the workspace is
large enough. A shorter workspace always gives `-4` with no writes.

The [command loop](../../inflateproof/stored_proof.mbt) shares one rank,
the remaining number of input bits, between header and token phases.
The [bit-buffer proof](../../inflateproof/bitbuf_proof.mbt) ranks refills
by missing bits. The [canonical search](../../inflateproof/huffman_loop.mbt)
extends a prefix in transmission order until it reaches a code. The
[fixed ranges](../../inflateproof/huffman_proof.mbt) are derived from the
specification's runs of code lengths using `first`, `count` and `symbol_at`.
The fixed distance alphabet is a single run at depth five. The
[field proofs](../../inflateproof/fields.mbt) use the length and distance
formula equivalences. The [match proof](../../inflateproof/lz77_proof.mbt)
uses the [bulk memory rules](../../inflateproof/bulk_proof.mbt) for distance-one
fills, disjoint copies and overlapping matches that double the committed prefix.

The [Adler-32 loop](../../zlibproof/adler_proof.mbt) reads 32 bytes at a
time with two unaligned vector loads. The [row proof](../../zlibproof/adler_rows.mbt)
derives the weights 32 through 1 from the bytewise checksum. The
[accumulator invariant](../../zlibproof/adler_accum.mbt) accounts for
earlier rows by adding 32 times their prefix sums. At most 173 rows fit
in a 5,552-byte chunk, so each unsigned 16-bit column sums to at most
44,115. The [lane proofs](../../zlibproof/adler_simd.mbt) establish the
32-bit bounds before folding the columns. The remaining 0–31 bytes use
the scalar loop, then both sums are reduced modulo 65,521.

For dynamic blocks, the [header proof](../../inflateproof/dynamic_header.mbt)
uses the verified code-length permutation. The
[builder](../../inflateproof/tree_build_proof.mbt) counts widths, computes
the first code and offset at each depth, and
[scatters symbols](../../inflateproof/tree_sort_proof.mbt) in numeric order.
The [validation proof](../../inflateproof/tree_validate.mbt) relates the final
code space and singleton checks to the reference predicates.
[Table lookup](../../inflateproof/tree_decode_proof.mbt) consumes at most
seven or fifteen bits. The [expansion loop](../../inflateproof/repeat_proof.mbt)
decreases the number of missing widths, with a separate counter for copies
inside one run. Both compressed block types share the token and copy proofs.

[Kernel witnesses](../../zlibproof/kernel_wbtest.mbt) execute real members
with `@wasm.run` and discharge the closed and total theorem premises.
A [balanced byte list](../../inflateproof/witness/cells.mbt) keeps the 4 KiB
workspace shallow. The evaluator instantiates cached context rules and
checks each load and store as an ordinary HOL reduction. The cases include
the dynamic EOB streams ending in `03` and `07`, the invalid singleton
branch ending in `0b`, an overlapping match encoded with dynamic trees,
and a 259-byte run that exercises eight SIMD rows and three scalar bytes.
[Engine tests](zlib_test.mbt) include both 258 encodings, a zero checksum,
12,000-byte expansions and non-byte-aligned block changes. The
[differential test](../../tools/zlib_differential.py) exposes memory in a
copy of the release binary for Node. Python zlib supplies the expected
output and member boundary for compression levels 0 through 9. Explicit
RFC cases cover the 31- and 32-slot distance headers that Python zlib
rejects, and strict CINFO checks that some builds omit. A separate parser
tracks command boundaries for whole-memory checks on truncation and overflow. The code section and
on-disk Wasm stay unchanged.

## Replay from the repository root

```sh
ulimit -s 65520
moon build zlib.wasm/exports/zlib --target wasm --release
wasm=_build/wasm/release/build/moonbit-community/zlib.wasm/exports/zlib/zlib.wasm
python3 -B tools/extract_wasm_export.py --wasm "$wasm" \
  --export zlib_inflate --export zlib_inflate_dict --export adler32_update --prefix zlib --check zlibproof/zlib/zlib_code.mbt \
  --theory zlibproof/zlib/__snapshot__/theory.md \
  --theory-programs zlib_length_code,zlib_check_dict_code,zlib_trailer_code,zlib_header_code,zlib_raw_code,zlib_expected_code,zlib_update_code,zlib_adler32_update_code,zlib_inflate_dict_code,zlib_inflate_code,zlib_dispatch_dict_code,zlib_dispatch_code,zlib_finish_code
python3 -B tools/zlib_differential.py --wasm "$wasm"
moon test -p moonbit-community/zlib.wasm/exports/zlib --target wasm --release
moon test -p moonbit-community/zlib.wasm --target wasm --release
moon test -p moonbit-community/certimoon/zlibproof/zlib --target wasm-gc --release
moon run cmd/zlib --target wasm-gc --release -- verify
python3 -B tools/review_site.py --out /tmp/certimoon-zlib-review \
  --theory wasm/__snapshot__/theory.json \
  --theory logic/__snapshot__/theory.json \
  --theory zlibproof/spec/__snapshot__/theory.json \
  --theory zlibproof/inflate/__snapshot__/common.json \
  --theory zlibproof/zlib/__snapshot__/theory.json
```

The verifier disables fast loading before loading HOL Light. Its JSON
reports `hol_axioms` for the audited HOL foundations, `axioms` for additions
during the Wasm, logic and zlib replay, and `trusted` for fast-loaded
interfaces. Both additions and trusted interfaces must be zero.

After an intentional compiler or kernel change, regenerate the bindings with
`--write zlibproof/zlib/zlib_code.mbt` in place of `--check` and omit both theory
options. Refresh the [snapshots](../../zlibproof/zlib/__snapshot__) with
`moon test -p moonbit-community/certimoon/zlibproof/zlib --target wasm-gc --release --update`,
then rerun the checks above. The extractor and the compiler-to-Wasm
translation remain outside HOL.

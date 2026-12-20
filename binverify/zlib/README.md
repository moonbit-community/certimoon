# Stored and fixed-Huffman zlib on linear Wasm

The MoonBit foreign library exports `zlib_inflate(src, dst, work) -> Int`.
It decodes the first RFC 1950 member containing any sequence of stored
and fixed-Huffman DEFLATE blocks. The output buffer is the LZ77 history
across all block boundaries. A forward copy can read a byte that the same
match just wrote, so distance 1 can expand a single byte into a long run.

The library and its engine tests have no HOL Light dependencies. The
[binary proof](../../zlibproof/binary.mbt) and [extracted release
programs](../../zlibproof/zlib_code.mbt) live in `zlibproof`.

## Calling the decoder

MoonBit callers can use [`decode` and `decode_prefix`](../../zlib/decode.wasm.mbt)
on the `wasm` target. Both accept trailing input. The latter also returns the
first unconsumed byte offset. Choose a feasible output limit. The wrapper
allocates `max_output` bytes up front because a member can expand well beyond
its input length. A negative limit gives `OutputFull`. Allocation, conversion
to `Bytes` and the typed error wrapper are outside the binary theorem.

The borrowed export takes three disjoint MoonBit payloads, each with a
little-endian length at pointer minus four. The fixed alphabets use compact
canonical ranges in locals. The export therefore retains the 16-byte minimum
workspace, and the safe API reserves 4 KiB for future dynamic tables. No
caller initialization is needed.

| Return | Meaning | Effect |
| --- | --- | --- |
| `-4` | Workspace smaller than 16 bytes | No writes, even for malformed input |
| `-3` | Valid header with FDICT set | No writes |
| `-2` | A complete command would exceed capacity | Earlier commands remain, current command untouched |
| `-1` | Invalid framing, unsupported block type, malformed command or checksum mismatch | Complete commands remain |
| `n >= 0` | Valid member | The first `n` destination bytes hold the output |

A command writes one stored payload, literal or match. The decoder checks
LEN, NLEN and the entire stored payload before capacity. For a match it
reads both extra fields, rejects reserved symbols 286–287 and 30–31, and
checks the distance against both the output length and the advertised
window `2^(CINFO + 8)` before checking capacity. Both 285 and 284 with
extra value 31 encode 258 bytes. Dynamic and reserved headers return
`-1` as soon as they are reached.

The low bits of the buffer hold the next unread bits. With `ip` the next
byte to fetch, the cursor is `8 * ip - nbits`. Refills stop as soon as a
field is available. At most 20 bits are live, and fewer than eight remain
after a field. A stored block and the final trailer start at byte
`ip - (nbits >> 3)` after discarding padding. If all four trailer bytes are
available, the kernel writes the consumed count (trailer offset plus four)
and the expected Adler-32 at workspace offsets 0 and 4, little-endian.
These writes also occur on checksum mismatch. The remaining workspace,
output tail, source, headers and surrounding bytes are preserved.

## Binary correspondence and termination

| Index | Release program | Role |
| --- | --- | --- |
| 0 | `zlib_length_code` | Read a length header |
| 1 | `zlib_finish_code` | Accumulate up to 5,552 bytes, reduce modulo 65,521, repeat and compare |
| 2 | `zlib_member_code` | Validate framing, decode stored and fixed blocks and read the big-endian trailer |
| 3 | `zlib_inflate_code` | Exported call to function 4 |
| 4 | `zlib_dispatch_code` | Read lengths, call 2, then call 1 on structural success |

[`zlib_inflate_total`](../../zlibproof/closed.mbt) covers the extracted
`Call(3)` without a stream-validity premise. Its whole-memory layout puts
the three buffers in address order with arbitrary intervening bytes. Input
length and capacity are below 2³¹ and the two byte ranges do not wrap.
The underlying separation-logic call theorem permits any disjoint placement.

For input length `n` and capacity `c`, every execution takes at most
`161 + (8*n + 1) * (2157 + 45*c) + 155497 * (c + 1)` reductions.
A final state exists and every reachable irreducible state has the specified
result and exact memory. The [member scan](../../zlibproof/member_spec.mbt)
tracks the committed prefix even on error. The [ABI relation](../../zlibproof/refinement.mbt)
connects the status, output and consumed count to `spec_decode_into`.
It handles a short workspace and the first dynamic header explicitly.

The [command loop](../../zlibproof/stored_proof.mbt) shares one rank,
the remaining number of input bits, between header and token phases.
The [bit-buffer proof](../../zlibproof/bitbuf_proof.mbt) ranks refills
by missing bits. The [canonical search](../../zlibproof/huffman_loop.mbt)
extends a prefix in transmission order until it reaches a code. The
[fixed ranges](../../zlibproof/huffman_proof.mbt) are derived from the
specification's runs of code lengths using `first`, `count` and `symbol_at`.
The distance alphabet is a single run at depth five. The [field proofs](../../zlibproof/fields.mbt)
use the length and distance formula equivalences. Both [copy loops](../../zlibproof/lz77_proof.mbt)
decrease the number of remaining bytes.

[Kernel witnesses](../../zlibproof/kernel_wbtest.mbt) execute real members
with `@wasm.run` and discharge the closed and total theorem premises.
[Engine tests](zlib_test.mbt) include both 258 encodings, a zero checksum,
12,000-byte expansions and non-byte-aligned block changes. The
[differential test](../../tools/zlib_differential.py) exposes memory in a
copy of the release binary for Node. Python zlib supplies the expected
output and member boundary. A separate parser tracks command boundaries
for whole-memory checks on truncation and overflow. The code section and
on-disk Wasm stay unchanged.

## Replay from the repository root

```sh
ulimit -s 65520
moon build binverify/zlib --target wasm --release
wasm=_build/wasm/release/build/moonbit-community/certimoon/binverify/zlib/zlib.wasm
python3 -B tools/extract_wasm_export.py --wasm "$wasm" \
  --export zlib_inflate --prefix zlib --check zlibproof/zlib_code.mbt \
  --theory zlibproof/__snapshot__/theory.md \
  --theory-programs zlib_length_code,zlib_finish_code,zlib_member_code,zlib_inflate_code,zlib_dispatch_code
python3 -B tools/zlib_differential.py --wasm "$wasm"
moon test -p moonbit-community/certimoon/binverify/zlib --target wasm --release
moon test -p moonbit-community/certimoon/zlib --target wasm --release
moon test -p moonbit-community/certimoon/zlibproof --target wasm-gc --release
moon run cmd/zlib --target wasm-gc --release -- verify
python3 -B tools/review_site.py --out /tmp/certimoon-zlib-review \
  --theory wasm/__snapshot__/theory.json \
  --theory logic/__snapshot__/theory.json \
  --theory zlibproof/__snapshot__/theory.json
```

The verifier disables fast loading before loading HOL Light. Its JSON
reports `hol_axioms` for the audited HOL foundations, `axioms` for additions
during the Wasm, logic and zlib replay, and `trusted` for fast-loaded
interfaces. Both additions and trusted interfaces must be zero.

After an intentional compiler or kernel change, regenerate the bindings with
`--write zlibproof/zlib_code.mbt` in place of `--check` and omit both theory
options. Refresh the [snapshots](../../zlibproof/__snapshot__) with
`moon test zlibproof/zlibproof_test.mbt --target wasm-gc --release --update`,
then rerun the checks above. The extractor and the compiler-to-Wasm
translation remain outside HOL.

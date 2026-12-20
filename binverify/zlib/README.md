# Stored-block zlib on linear Wasm

This foreign library exports `zlib_inflate(src, dst, work) -> Int`. It decodes
one RFC 1950 member containing only RFC 1951 stored blocks. The library and
its engine tests have no HOL Light dependencies. The [binary proof](../../zlibproof/binary.mbt)
and [extracted release programs](../../zlibproof/zlib_code.mbt) live in
`zlibproof`.

## Calling the decoder

MoonBit callers can use [`decode` and `decode_prefix`](../../zlib/decode.wasm.mbt)
on the `wasm` target. Both accept trailing input. The latter also returns the
first unconsumed byte offset. A negative output limit gives `OutputFull`.
Allocation, conversion to `Bytes` and the typed error wrapper are outside the
binary theorem.

The borrowed export takes three disjoint MoonBit payloads, each with a
little-endian length at pointer minus four. The stored decoder requires 16
workspace bytes. The safe API reserves the full 4 KiB workspace. No caller
initialization is needed.

| Return | Meaning | Effect |
| --- | --- | --- |
| `-4` | Workspace too small | No writes, even for malformed input |
| `-3` | Valid header with FDICT set | No writes |
| `-2` | A complete stored block would exceed capacity | Earlier blocks remain, current block untouched |
| `-1` | Invalid framing, unsupported block type, malformed block or checksum mismatch | Complete blocks remain |
| `n >= 0` | Valid member | The first `n` destination bytes hold the output |

Each block's LEN, NLEN and entire payload are checked before capacity.
BTYPE 1, 2 and 3 all return `-1`. Once the final block and four trailer
bytes are available, the member writes the consumed count at workspace offset
0 and the expected Adler-32 at offset 4, both little-endian. These writes
also occur on checksum mismatch. The remaining workspace, output tail,
source, headers and surrounding bytes are preserved.

## Binary correspondence and termination

| Index | Release program | Role |
| --- | --- | --- |
| 0 | `zlib_length_code` | Read a length header |
| 1 | `zlib_finish_code` | Accumulate up to 5,552 bytes, reduce modulo 65,521, repeat and compare |
| 2 | `zlib_member_code` | Validate the header, copy stored blocks and read the big-endian trailer |
| 3 | `zlib_inflate_code` | Exported call to function 4 |
| 4 | `zlib_dispatch_code` | Read lengths, call 2, then call 1 on structural success |

[`zlib_inflate_total`](../../zlibproof/closed.mbt) covers the extracted
`Call(3)` without a stream-validity premise. Its whole-memory layout puts
the three buffers in address order with arbitrary intervening bytes. Input
length and capacity are below 2³¹ and the two byte ranges do not wrap.
The underlying separation-logic call theorem permits any disjoint placement.

For input length `n` and capacity `c`, the proof bounds every execution by
`148 + (n + 1) * (93 + 23 * c) + 155497 * (c + 1)` reductions. It proves a
final state exists and every reachable irreducible state has the specified
result and exact memory. [The stored scan](../../zlibproof/stored_spec.mbt)
refines the bit-level decoder up to the first unsupported block.
[The ABI relation](../../zlibproof/refinement.mbt) connects the status,
output and consumed count to `spec_decode_into`. A short workspace and the
first non-stored block have explicit error cases.

[Kernel witnesses](../../zlibproof/kernel_wbtest.mbt) execute real members
with `@wasm.run` and discharge the closed and total theorem premises.
[Engine tests](zlib_test.mbt) include 12,000 maximal bytes. The differential
test adds a memory export to a copy of the release binary in memory so Node
can check every byte against Python zlib and the ABI. The code section and
the on-disk Wasm stay unchanged.

## Replay from the repository root

```sh
ulimit -s 65520
moon build binverify/zlib --target wasm --release
wasm=_build/wasm/release/build/moonbit-community/certimoon/binverify/zlib/zlib.wasm
python3 tools/extract_wasm_export.py --wasm "$wasm" \
  --export zlib_inflate --prefix zlib --check zlibproof/zlib_code.mbt \
  --theory zlibproof/__snapshot__/theory.md \
  --theory-programs zlib_length_code,zlib_finish_code,zlib_member_code,zlib_inflate_code,zlib_dispatch_code
python3 tools/zlib_differential.py --wasm "$wasm"
moon test -p moonbit-community/certimoon/binverify/zlib --target wasm --release
moon test -p moonbit-community/certimoon/zlib --target wasm --release
moon test -p moonbit-community/certimoon/zlibproof --target wasm-gc --release
moon run cmd/zlib --target wasm-gc --release -- verify
python3 tools/review_site.py --out /tmp/certimoon-zlib-review \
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

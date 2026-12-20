# Gates A and B · two-leaf Wasm spike

This package exercises the [planned ABI](../../zlib/PLAN.md) with a fixed
12-byte test member. It does not decode DEFLATE. Use three disjoint buffers.
The first two little-endian input words are the payload. The third is their
expected XOR. Any later bytes are ignored.

| First applicable condition | Result | Writes |
| --- | --- | --- |
| Workspace below 16 bytes | `-4` | None |
| Input below 12 bytes | `-1` | None |
| Output below 8 bytes | `-2` | None |
| Tag mismatch | `-1` | Output and metadata |
| Tag match | `8` | Output and metadata |

The member copies the first eight input bytes to `dst` and stores 12 and the
expected tag as little-endian words at workspace offsets 0 and 4. The second
leaf reads back both output words and checks the tag. A zero tag is valid.

## Release closure

MoonBit's internal visibility rules require the Wasm-only re-export in
[`zlib/kernel.mbt`](../../zlib/kernel.mbt). The foreign library exports a
borrowed wrapper. The release compiler keeps that call and shares a length
reader across all three buffers.

| Wasm index | Program | Role |
| --- | --- | --- |
| 0 | `zlib_length_code` | Read the length word at payload pointer minus four |
| 1 | `zlib_finish_code` | Check the XOR tag |
| 2 | `zlib_member_code` | Check lengths, refill twice, write output and metadata |
| 3 | `zlib_inflate_code` | Exported entry, calls 4 |
| 4 | `zlib_dispatch_code` | Read lengths, call 2, call 1 only on success |

The [proof](zlib_proof_test.mbt) verifies the member twice. The module uses
the proof that applies `zlib_refill_chunk` twice. The second proof supplies
different loop invariants and joins at the two occurrences.

[`zlib_inflate_closed`](__snapshot__/theory.md) proves safety and partial
correctness for `Call(3)`. It presents whole memory in source, destination,
workspace order with arbitrary bytes before, between, and after the owned
regions. The underlying `zlib_inflate_call` separation-logic theorem allows
any disjoint placement.

[`zlib_inflate_total`](__snapshot__/theory.md) proves that every run of
`Call(3)` takes at most **174 Wasm reductions** under the same initial
conditions. A final state exists and every reachable irreducible state
satisfies the result and whole-memory postcondition. Both refills use the
same rank proof. Each starts with one possible back edge and has none left
after the first iteration. The bound includes native call and return steps.

The five concrete kernel runs use small Wasm memories with explicit headers
and canaries. Each discharges the premises of both the partial and total
theorems. The RFC checksum belongs to a later milestone.

## Replay from the repository root

```sh
ulimit -s 65520
moon build binverify/zlib --target wasm --release
moon test binverify/zlib --target wasm --release
moon test binverify/zlib --target wasm-gc --release

wasm=_build/wasm/release/build/moonbit-community/certimoon/binverify/zlib/zlib.wasm
wasm-tools print "$wasm"
python3 tools/extract_wasm_export.py --wasm "$wasm" \
  --export zlib_inflate --prefix zlib \
  --check binverify/zlib/zlib_code_test.mbt \
  --theory binverify/zlib/__snapshot__/theory.md \
  --theory-programs zlib_length_code,zlib_finish_code,zlib_member_code,zlib_inflate_code,zlib_dispatch_code

python3 tools/review_site.py --out _site/zlib \
  --theory wasm/__snapshot__/theory.json \
  --theory logic/__snapshot__/theory.json \
  --theory binverify/zlib/__snapshot__/theory.json
```

To regenerate after an intentional binary change, replace `--check` with
`--write` and omit the two theory options. Refresh the snapshots with
`moon test binverify/zlib --target wasm-gc --update`, then replay the checks.
The proof suite uses the upstream Wasm and logic interfaces. The release
library has no proof dependencies.

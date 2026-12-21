# M8 zlib decompression throughput

Measured on 2026-12-21 on macOS with an Apple M6, arm64 Node.js v22.0.0
(V8 12.4.254.14-node.10), and Python 3.10.6 with zlib 1.2.12.
Both release modules were built with moon 0.1.20261218 and moonc
v1.0.0-rc3+4f581611f. M7 was built at `ffebadb9b26d5e3dc4922005b344487898ad41f9`.

The initial M7 run preceded any kernel changes. For the paired comparison,
the harness alternates the saved M7 module and M8 in the same Node process.
Each number is the median of seven batches, with at least 16 MiB of decoded
output per batch. MB/s uses decimal megabytes. Speedup is the ratio of the
unrounded paired medians. Python's `zlib.decompress` allocates its result and
is included for context.

| Input | M7 initial | M7 paired | M8 paired | Paired speedup | Python zlib |
| --- | ---: | ---: | ---: | ---: | ---: |
| Text | 542.17 | 476.91 | 582.24 | 1.221× | 1283.62 |
| Repetitive | 1985.42 | 1897.35 | 2697.16 | 1.422× | 2538.09 |
| Fixed | 478.42 | 433.82 | 466.77 | 1.076× | 1366.28 |
| Stored | 2728.19 | 2643.14 | 2973.37 | 1.125× | 7649.04 |

## Inputs and timing

| Input | Decoded bytes | Compressed bytes | DEFLATE blocks |
| --- | ---: | ---: | --- |
| Text | 81,827 | 30,805 | 2 dynamic |
| Repetitive | 262,144 | 468 | 1 dynamic |
| Fixed | 81,827 | 36,046 | 10 fixed |
| Stored | 262,144 | 262,175 | 5 stored |

Text concatenates `README.md` and `zlib/PLAN.md` at the M7 revision.
Its SHA-256 is `b614b9345be0063c7b94197f728afceb8c7ae778a7eb2a5abb1df8417f484878`.
The fixed stream uses the same bytes with `Z_FIXED` and `Z_BLOCK` every
8,192 bytes. The repetitive input alternates 16 KiB runs of A with 16 KiB
runs of an eight-byte pattern. Stored data repeats the byte range 0 through
255 at compression level zero.

Only the call loop and return-length checks are timed. Each module gets
its own memory, an exact-size destination, and a dirty 4 KiB workspace.
The harness adds a memory export to a copy in memory so Node can set up
the buffers. All Wasm instructions are unchanged. Each case warms up for
at least 128 calls and a full batch. Output bytes, consumed length, and
Adler-32 are checked after each batch. The measurements include building
both dynamic roots and checking the trailer.

## Measurements during implementation

Each row compares a candidate against the saved M7 binary in its own
paired run. The first candidates retain the four-byte fallback. Copying
every match in bulk slowed down text. A shared 16-byte threshold kept
short matches bytewise and allowed removal of both wide match loops.
The table above uses the final run after the proof replay. During threshold
selection the same binary measured 1.076× on text, so the size of the
text gain varies between runs.

| Cumulative change | Corpus | M7 MB/s | Changed MB/s | Speedup |
| --- | --- | ---: | ---: | ---: |
| Stored `memory.copy` | Stored | 2,761.47 | 3,165.99 | 1.146× |
| Add distance-one fill at all lengths | Repetitive | 1,978.85 | 2,617.57 | 1.323× |
| Limit fill to 8 bytes or more | Repetitive | 1,949.68 | 2,591.99 | 1.329× |
| Add disjoint copy at all lengths | Text | 570.20 | 507.86 | 0.891× |
| Disjoint copy from 16 bytes | Fixed | 435.56 | 435.40 | 1.000× |
| Disjoint copy from 32 bytes | Fixed | 436.05 | 421.39 | 0.966× |
| Prefix doubling at all lengths | Text | 587.81 | 487.46 | 0.829× |
| Prefix doubling at all lengths | Repetitive | 1,963.34 | 2,749.76 | 1.401× |
| Prefix doubling from 16 bytes, wide fallback | Repetitive | 1,940.20 | 2,736.27 | 1.410× |
| Shared 8-byte threshold, byte fallback | Fixed | 431.91 | 455.19 | 1.054× |
| Shared 16-byte threshold, byte fallback | Fixed | 432.40 | 472.79 | 1.093× |

M8 copies each nonempty stored block in one instruction. For matches of at
least 16 bytes it fills distance-one runs and copies disjoint matches once.
When the match overlaps, each full copy doubles the committed period at
the same source address. One final copy handles the remainder.

## Reproduction

Build each revision with `moon build binverify/zlib --target wasm --release`.
Save the M7 artifact before rebuilding M8. The default artifact path is
`_build/wasm/release/build/moonbit-community/certimoon/binverify/zlib/zlib.wasm`.
Run `python3 -B tools/zlib_bench.py --baseline /tmp/zlib-m8/m7.wasm` at the
repository root with the same input files and Node 22 on PATH. Omit
`--baseline` for a single build. To repeat the run after the source
documents change, supply the original bytes with `--text`.

```sh
rev=ffebadb9b26d5e3dc4922005b344487898ad41f9
corpus=$(mktemp)
git show "$rev:README.md" > "$corpus"
git show "$rev:zlib/PLAN.md" >> "$corpus"
python3 -B tools/zlib_bench.py --text "$corpus" --baseline /tmp/zlib-m8/m7.wasm
rm "$corpus"
```

| Release | Bytes | SHA-256 of the unmodified artifact |
| --- | ---: | --- |
| M7 | 4,731 | `9a1963d0cf404fe4ad1452170d5a0b0a7a58f320b8f8acd64d37843143305d3e` |
| M8 | 4,686 | `b8bae882257fa6c2606913dfa9fe36cb250d5ed58ab2a9b674a9b984aa05fcbe` |

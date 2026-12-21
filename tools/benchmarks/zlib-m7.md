# M7 zlib decompression throughput

Measured on 2026-12-21 on macOS with an Apple M6, arm64 Node.js v22.0.0
(V8 12.4.254.14-node.10), and Python 3.10.6 with zlib 1.2.12.
Both release modules were built with moon 0.1.20261218 and moonc
v1.0.0-rc3+4f581611f. M6 was built at `bf2fa1b033aad3194df1743aa3fd150d9144d4e9`.

The initial M6 run preceded any kernel changes. For the paired comparison,
the harness alternates the saved M6 module and M7 in the same Node process.
Each number is the median of seven batches, with at least 16 MiB of decoded
output per batch. MB/s uses decimal megabytes. Speedup is the ratio of the
unrounded paired medians. Python's `zlib.decompress` allocates its result and
is included for context.

| Input | M6 initial | M6 paired | M7 paired | Paired speedup | Python zlib |
| --- | ---: | ---: | ---: | ---: | ---: |
| Text | 319.72 | 296.94 | 442.20 | 1.489× | 1186.26 |
| Repetitive | 1336.35 | 1247.10 | 1766.39 | 1.416× | 2344.71 |
| Fixed | 361.88 | 304.13 | 376.88 | 1.239× | 1268.76 |
| Stored | 1685.67 | 1517.72 | 2305.64 | 1.519× | 7148.62 |

## Inputs and timing

| Input | Decoded bytes | Compressed bytes | DEFLATE blocks |
| --- | ---: | ---: | --- |
| Text | 81,431 | 30,664 | 2 dynamic |
| Repetitive | 262,144 | 468 | 1 dynamic |
| Fixed | 81,431 | 35,883 | 10 fixed |
| Stored | 262,144 | 262,175 | 5 stored |

Text concatenates `README.md` and `zlib/PLAN.md` at the M6 revision.
Its SHA-256 is `0c7676b1c912b49584a5433215261bb876f7f476aed66ed8f8b08b453237bd15`.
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
both dynamic roots and checking the trailer. Tiny dynamic blocks can spend
a larger fraction of their time building the tables.

## Measurements during implementation

Each row compares a cumulative build against the saved M6 binary in its
own paired run. These runs informed the choice of the fixed prefix shortcut
and the distance-one broadcast. Throughput varies between runs.

| Cumulative change | Corpus | M6 MB/s | Changed MB/s | Speedup |
| --- | --- | ---: | ---: | ---: |
| Four-byte stored and match loops | Stored | 1,586.38 | 2,439.72 | 1.538× |
| Four-byte stored and match loops | Repetitive | 1,276.32 | 1,650.67 | 1.293× |
| Add dynamic roots and speculative refill | Text | 339.45 | 568.63 | 1.675× |
| Add unrolled fixed prefixes | Fixed | 301.26 | 406.17 | 1.348× |
| Add distance-one broadcast | Repetitive | 1,258.92 | 1,809.13 | 1.437× |

## Reproduction

Build each revision with `moon build binverify/zlib --target wasm --release`.
Save the M6 artifact before rebuilding M7. The default artifact path is
`_build/wasm/release/build/moonbit-community/certimoon/binverify/zlib/zlib.wasm`.
Run `python3 -B tools/zlib_bench.py --baseline /path/to/m6.wasm` at the
repository root with the same input files and Node 22 on PATH. Omit
`--baseline` for a single build. To repeat the run after the source
documents change, supply the original bytes with `--text`.

```sh
rev=bf2fa1b033aad3194df1743aa3fd150d9144d4e9
corpus=$(mktemp)
git show "$rev:README.md" > "$corpus"
git show "$rev:zlib/PLAN.md" >> "$corpus"
python3 -B tools/zlib_bench.py --text "$corpus" --baseline /path/to/m6.wasm
rm "$corpus"
```

| Release | Bytes | SHA-256 of the unmodified artifact |
| --- | ---: | --- |
| M6 | 3,705 | `29d8ff6dcbe145bf179bd321fc4ae1b8174ec70378c9b90e982668cc36de81df` |
| M7 | 4,731 | `9a1963d0cf404fe4ad1452170d5a0b0a7a58f320b8f8acd64d37843143305d3e` |

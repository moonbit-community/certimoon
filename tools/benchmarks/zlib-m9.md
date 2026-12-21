# M9 zlib decompression throughput

Measured on 2026-12-21 on macOS with an Apple M6, arm64 Node.js v22.0.0
(V8 12.4.254.14-node.10), and Python 3.10.6 with zlib 1.2.12.
Both modules use moon 0.1.20261218 and moonc v1.0.0-rc3+4f581611f.
The baseline is the M8 release saved before changing the kernel at
`6c184d0c63a04b024b61ee00ab22e1dd69f85a39`.

M9 checks Adler-32 in 32-byte rows. It accumulates columns with unsigned
16-bit lanes, then multiplies by weights 32 through 1 once per chunk of
up to 5,552 bytes. Short outputs and the final partial row use the scalar
loop. The LZ77 and stored-block paths retain M8's bulk memory operations.

| Input | M8 MB/s | M9 MB/s | Paired speedup | Python zlib MB/s |
| --- | ---: | ---: | ---: | ---: |
| Text | 575.96 | 663.71 | 1.152× | 1264.95 |
| Repetitive | 2761.30 | 12728.09 | 4.609× | 2625.92 |
| Fixed | 483.11 | 527.09 | 1.091× | 1340.93 |
| Stored | 3156.50 | 31100.08 | 9.853× | 7678.65 |

## Inputs and timing

| Input | Decoded bytes | Compressed bytes | DEFLATE blocks |
| --- | ---: | ---: | --- |
| Text | 82,956 | 31,217 | 2 dynamic |
| Repetitive | 262,144 | 468 | 1 dynamic |
| Fixed | 82,956 | 36,533 | 11 fixed |
| Stored | 262,144 | 262,175 | 5 stored |

Text concatenates `README.md` and `zlib/PLAN.md` at the baseline revision.
Its SHA-256 is `46cb71590f6362c2937e07940c13fd1788d35369a9f376cef3ba31bd4aa7ba9c`.
Fixed uses the same bytes with `Z_FIXED` and `Z_BLOCK` every 8,192 bytes.
Repetitive alternates 16 KiB of A with 16 KiB of an eight-byte pattern.
Stored repeats bytes 0 through 255 at compression level zero.

The harness alternates the two modules in one Node process. Each rate is
the median of seven batches of at least 16 MiB of decoded output. MB/s
means decimal megabytes per second. Ratios use the unrounded medians.
Each implementation warms up for at least 128 calls and a full batch.

Each Wasm instance has its own memory, exact-size destination and dirty
4 KiB workspace. The harness exports memory on an in-memory copy without
changing any instructions. Timing includes the call, decoding, checksum
and return-length check. The harness checks output bytes, consumed length
and trailer after each batch. Python's `zlib.decompress` allocates its
result. These are repeated calls on warm buffers.

## Implementation measurements

With the same Node runner on small stored streams, the 32-byte threshold
won over a guard requiring 64 bytes remaining. Each rate is the median
of 13 batches of at least 2 MiB. The input is bytes 0 through length − 1.

| Output bytes | 32-byte guard MB/s | 64-byte guard MB/s |
| ---: | ---: | ---: |
| 16 | 904.48 | 905.73 |
| 31 | 1306.89 | 1313.03 |
| 32 | 2024.28 | 1397.98 |
| 48 | 2280.36 | 1697.14 |
| 63 | 2254.55 | 1841.47 |
| 64 | 4006.02 | 2518.85 |

A separate candidate used `v128.load` and `v128.store` for matches of
16–64 bytes at distances of at least 16, then copied the remainder with
the existing bulk path. Both builds in this comparison had SIMD Adler-32.
The table gives candidate throughput divided by M9 throughput in three
paired runs with seven batches of at least 32 MiB per input.

| Input | Run 1 | Run 2 | Run 3 |
| --- | ---: | ---: | ---: |
| Text | 1.050× | 1.045× | 0.998× |
| Repetitive | 1.017× | 1.010× | 0.978× |
| Fixed | 0.983× | 0.977× | 0.979× |

Fixed slowed down in all three runs. Text and repetitive gains varied
and disappeared in the third run, so the release keeps M8's copy code.

## Reproduction

Run from the repository root with the saved M8 module. Check both
hashes against the table below before comparing throughput.

```sh
export PATH=/Users/whitepie/.nvm/versions/node/v22.0.0/bin:/Users/whitepie/.moon/bin:$PATH
moon build binverify/zlib --target wasm --release
shasum -a 256 /tmp/zlib-m9/m8.wasm _build/wasm/release/build/moonbit-community/certimoon/binverify/zlib/zlib.wasm
python3 -B tools/zlib_bench.py --baseline /tmp/zlib-m9/m8.wasm
```

To reproduce the input after the source documents change, supply the
original text explicitly.

```sh
rev=6c184d0c63a04b024b61ee00ab22e1dd69f85a39
corpus=$(mktemp)
git show "$rev:README.md" > "$corpus"
git show "$rev:zlib/PLAN.md" >> "$corpus"
python3 -B tools/zlib_bench.py --text "$corpus" --baseline /tmp/zlib-m9/m8.wasm
rm "$corpus"
```

| Release | Bytes | SHA-256 of the unmodified artifact |
| --- | ---: | --- |
| M8 | 4,686 | `b8bae882257fa6c2606913dfa9fe36cb250d5ed58ab2a9b674a9b984aa05fcbe` |
| M9 | 5,240 | `059e4b4f3387f2c7924772fb9c7d697a6501ef9ba25631c06c90ee817d88459f` |

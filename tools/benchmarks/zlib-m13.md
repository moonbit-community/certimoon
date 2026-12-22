# M13 paired zlib measurements

On 2026-12-22, Node v22.0.0 (V8 12.4.254.14-node.10) ran 19
alternating pairs of at least 64 MiB each on the legacy three-argument
export. Both instances used a dirty 4 KiB workspace. The throughput
columns are medians in decoded MB/s. The ratio is the median of the 19
within-pair ratios. Each batch checks the exact output, consumed count
and expected checksum. The text and fixed corpora use `README.md` followed
by `zlib/PLAN.md` (SHA-256 `5249cf9da6dc45cac574aae76cd9142a5fd34afc6f191411d4737b7a8bc98f80`).
Python zlib 1.2.12 generated the compressed input.

| Corpus | Frozen M9 | M13 | Paired M13 / M9 |
| --- | ---: | ---: | ---: |
| Text | 725.46 | 721.37 | 0.986 |
| Repetitive | 12570.54 | 12399.25 | 0.994 |
| Fixed | 552.33 | 566.24 | 1.007 |
| Stored | 30854.05 | 31269.78 | 1.014 |
| Geometric mean | | | **1.0001** |

The minimum paired ratio clears 0.970 and the mean clears 0.990.
Earlier variants that checked the combined history length on every
match reached only 0.960 on repetitive input. This build handles
dictionary distances in a separate branch before the existing window,
capacity and overlap path.

| Binary | Bytes | SHA-256 |
| --- | ---: | --- |
| Frozen M9 zlib | 5240 | `059e4b4f3387f2c7924772fb9c7d697a6501ef9ba25631c06c90ee817d88459f` |
| M13 zlib | 5803 | `facedb0e5fc6306bb2764569dd85c7726367dbc9aa1c1dd5d5ba41e6fd051df6` |
| M13 flate | 4584 | `3bc0b4fc33eab300a012a6afdfe33e5a370db8cbd2c46a791e253f8120855a7b` |

Both modules have zero imports, zero allocation or reference-count calls
and zero `br_table` instructions. Each retains one four-byte data segment
at 10008. The raw module contains seven functions and the zlib module
contains thirteen.

## Differential coverage

Python zlib and the Node harness checked 69,810 legacy raw calls and
51,852 legacy zlib calls across six buffer orders. The dictionary tests
covered 15,936 raw calls and 29,040 zlib calls across 24 orders. A further
45,602 Adler cases compared whole and split updates, including every
length from 0 to 12,000.

## Proof replay

The fresh-process release audits ran concurrently with the proof tests.
Both returned `VERIFIED` and checked the expected conclusions by alpha
equivalence. Each reported three HOL axioms, zero added axioms and zero
trusted declarations.

| Verifier | Roots | Declarations | Elapsed |
| --- | ---: | ---: | ---: |
| [flate](../../binverify/flate/README.md) | 2 | 2,053 | 742.2 s |
| [zlib](../../binverify/zlib/README.md) | 4 | 2,234 | 750.5 s |

## Reproduction

```sh
ulimit -s 65520
export PATH="$HOME/.nvm/versions/node/v22.0.0/bin:$HOME/.moon/bin:$PATH"
moon build binverify/flate --target wasm --release
moon build binverify/zlib --target wasm --release
python3 -B tools/zlib_bench.py --baseline /tmp/zlib-m12/m9.wasm --samples 19 --batch-mib 64
```

# M20 incremental raw DEFLATE decoding

Apple M6 · Darwin 27.0.0 · Node v22.0.0

Each cell gives the median output MiB/s across seven rotating 4 MiB batches after warmup. Each 256 KiB stream includes initialization. Both input and output slices are capped at the indicated chunk size. The harness reuses memory and compares all three outputs with the original bytes before timing.

Source repeats the inline-WAT one-shot decoder. Python zlib compresses at level 6 except for the seeded random corpus (seed 1951, level 0).

| Corpus | Wire bytes | One-shot | 4 KiB | 32 KiB |
| --- | ---: | ---: | ---: | ---: |
| Source | 20,462 | 3278.4 | 285.3 | 289.3 |
| Fixed source | 23,094 | 2781.2 | 284.7 | 289.1 |
| Repetitive | 272 | 30094.0 | 1503.5 | 1511.1 |
| Random stored | 262,174 | 112280.7 | 19797.9 | 43204.5 |

Run `python3 -B tools/stream_decode_bench.py` to regenerate the report.

- stream_decode.wasm SHA-256 `14cfee516f276077e07ab0f39ec3834bbd2068d70e3127f539e771e55583847b`
- flate.wasm SHA-256 `c287187ae5fc23a461089829dda4ecf47c27c471ae9b5c8d75fd871232bfe3aa`

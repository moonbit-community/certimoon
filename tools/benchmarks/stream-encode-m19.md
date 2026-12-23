# M19 incremental encoder throughput

Apple M6 · Darwin 27.0.0 · Node v22.0.0

Throughput in MiB/s is the median of seven rotating 4 MiB batches after one warmup. Each 256 KiB stream includes initialization, checksums, block copies and Finish. Input and output slices have the indicated cap. Buffers and the CRC table are reused. Both streaming schedules must match the one-shot bytes before timing.

Source repeats the block writer. Random uses Python seed 1951.

| Input | Format | Mode | Output bytes | One-shot | 4 KiB | 32 KiB |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| Source | Raw | Store | 262,184 | 88397.8 | 12212.2 | 22367.1 |
| Source | Raw | Fast | 35,651 | 655.7 | 642.2 | 647.1 |
| Source | Raw | Standard | 7,097 | 298.7 | 299.7 | 299.1 |
| Source | Zlib | Store | 262,190 | 31239.7 | 10719.1 | 15691.4 |
| Source | Zlib | Fast | 35,657 | 646.7 | 633.6 | 639.3 |
| Source | Zlib | Standard | 7,103 | 298.8 | 297.0 | 297.2 |
| Source | Gzip | Store | 262,202 | 2351.6 | 2058.2 | 2241.6 |
| Source | Gzip | Fast | 35,669 | 505.0 | 507.7 | 508.5 |
| Source | Gzip | Standard | 7,115 | 264.4 | 265.2 | 266.3 |
| Random | Raw | Store | 262,184 | 101910.8 | 15286.7 | 24066.2 |
| Random | Raw | Fast | 262,184 | 313.2 | 305.4 | 316.7 |
| Random | Raw | Standard | 262,184 | 79.2 | 78.9 | 79.6 |
| Random | Zlib | Store | 262,190 | 31568.6 | 11133.0 | 15841.6 |
| Random | Zlib | Fast | 262,190 | 308.7 | 305.3 | 315.0 |
| Random | Zlib | Standard | 262,190 | 79.0 | 79.3 | 79.8 |
| Random | Gzip | Store | 262,202 | 2300.1 | 2141.5 | 2150.0 |
| Random | Gzip | Fast | 262,202 | 270.2 | 277.6 | 284.6 |
| Random | Gzip | Standard | 262,202 | 76.3 | 76.8 | 77.3 |

Run `python3 -B tools/stream_encode_bench.py` to regenerate this report.

- stream_encode.wasm SHA-256 `401cf23b5c97b0d8619967c616c20cf9dc1bdc13367bf616695c04ec20813e9a`
- deflate.wasm SHA-256 `2bb4f13f4b32a039f5845630fec7f29eee910e9bff97c626f90303b8148a0a73`

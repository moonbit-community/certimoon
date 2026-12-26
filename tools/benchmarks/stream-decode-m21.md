# M21 incremental Raw / Zlib / Gzip decoding

Apple M6 · Darwin 27.0.0 · Node v22.0.0

Each cell gives the median output MiB/s across seven rotating 4 MiB batches after warmup. Each 256 KiB stream includes initialization. Both input and output slices are capped at the indicated chunk size. All outputs are compared byte-for-byte with the original payload before timing.

| Format / Corpus | Wire bytes | One-shot | 4 KiB | 32 KiB |
| --- | ---: | ---: | ---: | ---: |
| Raw / Source | 20,462 | 3232.6 | 281.1 | 287.9 |
| Raw / Fixed source | 23,094 | 2818.5 | 286.7 | 289.5 |
| Raw / Repetitive | 272 | 30284.0 | 1484.0 | 1514.7 |
| Raw / Random stored | 262,174 | 120300.8 | 18916.3 | 44526.6 |
| Zlib / Source | 20,468 | 3158.7 | 282.0 | 286.7 |
| Zlib / Fixed source | 23,100 | 2599.0 | 283.8 | 286.4 |
| Zlib / Repetitive | 278 | 20020.8 | 1446.9 | 1487.4 |
| Zlib / Random stored | 262,180 | 29693.9 | 12810.2 | 21164.0 |
| Gzip / Source | 20,480 | 1441.1 | 257.1 | 258.3 |
| Gzip / Fixed source | 23,112 | 1331.3 | 254.7 | 261.5 |
| Gzip / Repetitive | 290 | 2286.9 | 956.9 | 968.3 |
| Gzip / Random stored | 262,192 | 2402.6 | 2176.2 | 2313.7 |

Run `python3 -B tools/stream_decode_bench.py` to regenerate the report.

- stream_decode.wasm SHA-256 `21eff21e7c9b88818037bc3600da36e204adb4a93117faea9454216d97e9c1a6`
- flate.wasm SHA-256 `c287187ae5fc23a461089829dda4ecf47c27c471ae9b5c8d75fd871232bfe3aa`
- zlib.wasm SHA-256 `5d89d099ac55d8f593127c939cc3af040338c49ed22fa015df624e240bc7756f`
- gzip.wasm SHA-256 `d1369cda02cc327b7a24ad515ea78fa836a6734a565cbba9e4c5e464d778228c`

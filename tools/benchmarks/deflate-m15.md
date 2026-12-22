# M15 stored DEFLATE throughput

Node.js v22.0.0 on Apple M6 (Darwin, x86_64). Python 3.10.6 uses zlib 1.2.12.

Release `deflate.wasm` SHA-256 `d86d589f62833d8411be27fd3d5904f6d37d38f7e4105cf4a4e74000d34357c0`.

Median input MiB/s over seven batches, after warming up the Wasm calls. Node reuses preallocated buffers at the exact bound and a prepared CRC table. The Python level-zero calls allocate their own output. Input byte i is `(73*i + 193) mod 256`. Both runtimes use the same batch sizes.

| Input | Calls/batch | Raw | Zlib | Gzip | Python zlib | Python gzip |
|---|---:|---:|---:|---:|---:|---:|
| 32 B | 250000 | 2,312.0 | 1,370.1 | 1,196.9 | 21.2 | 6.3 |
| 1 KiB | 16384 | 40,336.1 | 19,886.1 | 2,264.0 | 599.2 | 192.2 |
| 83 KiB | 197 | 101,517.4 | 31,848.0 | 2,302.6 | 5,106.1 | 4,974.1 |
| 256 KiB | 64 | 64,278.7 | 27,040.4 | 2,250.2 | 6,279.6 | 7,340.6 |
| 1 MiB | 32 | 70,646.6 | 27,568.4 | 2,261.3 | 7,058.1 | 9,320.6 |

Reproduce from the repository root with Node.js v22 on PATH.

```sh
moon build binverify/deflate --target wasm --release
python3 -B tools/deflate_bench.py
```

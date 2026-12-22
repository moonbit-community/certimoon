# M16 DEFLATE throughput and output size

Node.js v22.0.0 on Apple M6 (Darwin, x86_64). Python 3.10.6 uses zlib 1.2.12.

Release `deflate.wasm` SHA-256 `a1cb0f2c7b3416dd3372497f9a99f0af94f1e99ee058afb013126cc2f4a54f0d`.

Throughput is the median input MiB/s of seven batches. Each Wasm call reuses preallocated buffers sized at the stored bound and an initialized CRC table. A warm-up batch precedes timing. Python allocates its output on each call. The ratio is compressed bytes divided by input bytes, including framing.

Source joins the sorted `compressspec/spec_*.mbt` files with newlines. Repetitive cycles through `abcde`. Random is 256 KiB of pseudorandom bytes. Repeated pages copies a single pseudorandom 32 KiB page eight times to exercise the maximum match distance. The random seed is 1951.

## Source (57,060 bytes, 36 calls per batch)

| Encoder | MiB/s | Output bytes | Ratio |
|---|---:|---:|---:|
| Wasm Store raw | 95,949.4 | 57,070 | 100.02% |
| Wasm Store zlib | 30,870.8 | 57,076 | 100.03% |
| Wasm Store gzip | 2,301.0 | 57,088 | 100.05% |
| Wasm Fast raw | 518.5 | 23,305 | 40.84% |
| Wasm Fast zlib | 514.4 | 23,311 | 40.85% |
| Wasm Fast gzip | 428.7 | 23,323 | 40.87% |
| Python zlib -0 | 5,041.4 | 57,071 | 100.02% |
| Python zlib -1 | 449.1 | 17,470 | 30.62% |
| Python zlib -6 | 103.8 | 14,405 | 25.25% |
| Python gzip -0 | 4,055.9 | 57,088 | 100.05% |
| Python gzip -1 | 444.7 | 17,482 | 30.64% |
| Python gzip -6 | 105.0 | 14,417 | 25.27% |

## Repetitive (262,140 bytes, 8 calls per batch)

| Encoder | MiB/s | Output bytes | Ratio |
|---|---:|---:|---:|
| Wasm Store raw | 92,484.1 | 262,180 | 100.02% |
| Wasm Store zlib | 30,018.3 | 262,186 | 100.02% |
| Wasm Store gzip | 2,260.7 | 262,198 | 100.02% |
| Wasm Fast raw | 913.7 | 2,811 | 1.07% |
| Wasm Fast zlib | 899.6 | 2,817 | 1.07% |
| Wasm Fast gzip | 660.0 | 2,829 | 1.08% |
| Python zlib -0 | 6,164.0 | 262,171 | 100.01% |
| Python zlib -1 | 963.9 | 1,428 | 0.54% |
| Python zlib -6 | 497.7 | 409 | 0.16% |
| Python gzip -0 | 6,812.3 | 262,183 | 100.02% |
| Python gzip -1 | 1,018.5 | 1,440 | 0.55% |
| Python gzip -6 | 512.0 | 421 | 0.16% |

## Random (262,144 bytes, 8 calls per batch)

| Encoder | MiB/s | Output bytes | Ratio |
|---|---:|---:|---:|
| Wasm Store raw | 91,253.4 | 262,184 | 100.02% |
| Wasm Store zlib | 30,207.8 | 262,190 | 100.02% |
| Wasm Store gzip | 2,286.7 | 262,202 | 100.02% |
| Wasm Fast raw | 320.8 | 262,184 | 100.02% |
| Wasm Fast zlib | 304.6 | 262,190 | 100.02% |
| Wasm Fast gzip | 275.4 | 262,202 | 100.02% |
| Python zlib -0 | 6,078.3 | 262,175 | 100.01% |
| Python zlib -1 | 80.3 | 262,230 | 100.03% |
| Python zlib -6 | 81.2 | 262,230 | 100.03% |
| Python gzip -0 | 7,082.8 | 262,192 | 100.02% |
| Python gzip -1 | 80.6 | 262,242 | 100.04% |
| Python gzip -6 | 81.2 | 262,242 | 100.04% |

## Repeated pages (262,144 bytes, 8 calls per batch)

| Encoder | MiB/s | Output bytes | Ratio |
|---|---:|---:|---:|
| Wasm Store raw | 95,429.0 | 262,184 | 100.02% |
| Wasm Store zlib | 29,574.9 | 262,190 | 100.02% |
| Wasm Store gzip | 2,297.2 | 262,202 | 100.02% |
| Wasm Fast raw | 762.6 | 37,722 | 14.39% |
| Wasm Fast zlib | 777.4 | 37,728 | 14.39% |
| Wasm Fast gzip | 594.0 | 37,740 | 14.40% |
| Python zlib -0 | 6,275.3 | 262,175 | 100.01% |
| Python zlib -1 | 136.2 | 262,230 | 100.03% |
| Python zlib -6 | 125.9 | 262,230 | 100.03% |
| Python gzip -0 | 6,966.6 | 262,192 | 100.02% |
| Python gzip -1 | 137.9 | 262,242 | 100.04% |
| Python gzip -6 | 134.5 | 262,242 | 100.04% |

Reproduce from the repository root with Node.js v22 on PATH.

```sh
moon build binverify/deflate --target wasm --release
python3 -B tools/deflate_bench.py
```

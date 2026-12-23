# M17 DEFLATE throughput and output size

Node.js v22.0.0 on Apple M6 (Darwin, x86_64). Python 3.10.6 uses zlib 1.2.12.

Release `deflate.wasm` SHA-256 `662215869f346fb9cbf51866ec85004b872f6716b0998cd8038dce113b0fcf5e`.

## Raw DEFLATE comparison

| Corpus | Fast bytes | Standard bytes | Size reduction | Fast MiB/s | Standard MiB/s |
|---|---:|---:|---:|---:|---:|
| Source | 23,305 | 19,605 | 15.88% | 467.7 | 337.5 |
| Repetitive | 2,811 | 1,551 | 44.82% | 848.1 | 807.1 |
| Random | 262,184 | 262,184 | 0.00% | 291.8 | 123.2 |
| Repeated pages | 37,722 | 36,973 | 1.99% | 733.7 | 536.2 |

Standard builds and validates a tree for each block. When fixed or stored wins, Standard repeats the Fast scan before writing that block.

Throughput is the median input MiB/s of seven batches. Each Wasm call reuses preallocated buffers sized at the stored bound and an initialized CRC table. A warm-up batch precedes timing. Python allocates its output on each call. The ratio is compressed bytes divided by input bytes, including framing.

Source joins the sorted `compressspec/spec_*.mbt` files with newlines. Repetitive cycles through `abcde`. Random is 256 KiB of pseudorandom bytes. Repeated pages copies a single pseudorandom 32 KiB page eight times to exercise the maximum match distance. The random seed is 1951.

## Source (57,060 bytes, 36 calls per batch)

| Encoder | MiB/s | Output bytes | Ratio |
|---|---:|---:|---:|
| Wasm Store raw | 93,660.3 | 57,070 | 100.02% |
| Wasm Store zlib | 22,746.0 | 57,076 | 100.03% |
| Wasm Store gzip | 2,280.3 | 57,088 | 100.05% |
| Wasm Fast raw | 467.7 | 23,305 | 40.84% |
| Wasm Fast zlib | 461.6 | 23,311 | 40.85% |
| Wasm Fast gzip | 400.3 | 23,323 | 40.87% |
| Wasm Standard raw | 337.5 | 19,605 | 34.36% |
| Wasm Standard zlib | 344.9 | 19,611 | 34.37% |
| Wasm Standard gzip | 306.0 | 19,623 | 34.39% |
| Python zlib -0 | 5,024.1 | 57,071 | 100.02% |
| Python zlib -1 | 445.5 | 17,470 | 30.62% |
| Python zlib -6 | 95.5 | 14,405 | 25.25% |
| Python gzip -0 | 4,271.5 | 57,088 | 100.05% |
| Python gzip -1 | 430.1 | 17,482 | 30.64% |
| Python gzip -6 | 94.7 | 14,417 | 25.27% |

## Repetitive (262,140 bytes, 8 calls per batch)

| Encoder | MiB/s | Output bytes | Ratio |
|---|---:|---:|---:|
| Wasm Store raw | 92,484.1 | 262,180 | 100.02% |
| Wasm Store zlib | 30,056.2 | 262,186 | 100.02% |
| Wasm Store gzip | 2,267.5 | 262,198 | 100.02% |
| Wasm Fast raw | 848.1 | 2,811 | 1.07% |
| Wasm Fast zlib | 834.7 | 2,817 | 1.07% |
| Wasm Fast gzip | 658.6 | 2,829 | 1.08% |
| Wasm Standard raw | 807.1 | 1,551 | 0.59% |
| Wasm Standard zlib | 820.9 | 1,557 | 0.59% |
| Wasm Standard gzip | 637.0 | 1,569 | 0.60% |
| Python zlib -0 | 6,194.3 | 262,171 | 100.01% |
| Python zlib -1 | 982.3 | 1,428 | 0.54% |
| Python zlib -6 | 500.0 | 409 | 0.16% |
| Python gzip -0 | 6,981.7 | 262,183 | 100.02% |
| Python gzip -1 | 1,017.8 | 1,440 | 0.55% |
| Python gzip -6 | 518.0 | 421 | 0.16% |

## Random (262,144 bytes, 8 calls per batch)

| Encoder | MiB/s | Output bytes | Ratio |
|---|---:|---:|---:|
| Wasm Store raw | 88,397.8 | 262,184 | 100.02% |
| Wasm Store zlib | 28,673.8 | 262,190 | 100.02% |
| Wasm Store gzip | 2,271.3 | 262,202 | 100.02% |
| Wasm Fast raw | 291.8 | 262,184 | 100.02% |
| Wasm Fast zlib | 281.7 | 262,190 | 100.02% |
| Wasm Fast gzip | 263.2 | 262,202 | 100.02% |
| Wasm Standard raw | 123.2 | 262,184 | 100.02% |
| Wasm Standard zlib | 111.1 | 262,190 | 100.02% |
| Wasm Standard gzip | 118.7 | 262,202 | 100.02% |
| Python zlib -0 | 5,685.9 | 262,175 | 100.01% |
| Python zlib -1 | 79.2 | 262,230 | 100.03% |
| Python zlib -6 | 79.4 | 262,230 | 100.03% |
| Python gzip -0 | 7,167.4 | 262,192 | 100.02% |
| Python gzip -1 | 79.1 | 262,242 | 100.04% |
| Python gzip -6 | 84.5 | 262,242 | 100.04% |

## Repeated pages (262,144 bytes, 8 calls per batch)

| Encoder | MiB/s | Output bytes | Ratio |
|---|---:|---:|---:|
| Wasm Store raw | 88,237.9 | 262,184 | 100.02% |
| Wasm Store zlib | 28,486.8 | 262,190 | 100.02% |
| Wasm Store gzip | 2,272.5 | 262,202 | 100.02% |
| Wasm Fast raw | 733.7 | 37,722 | 14.39% |
| Wasm Fast zlib | 701.0 | 37,728 | 14.39% |
| Wasm Fast gzip | 563.1 | 37,740 | 14.40% |
| Wasm Standard raw | 536.2 | 36,973 | 14.10% |
| Wasm Standard zlib | 504.2 | 36,979 | 14.11% |
| Wasm Standard gzip | 442.8 | 36,991 | 14.11% |
| Python zlib -0 | 6,320.8 | 262,175 | 100.01% |
| Python zlib -1 | 154.3 | 262,230 | 100.03% |
| Python zlib -6 | 138.4 | 262,230 | 100.03% |
| Python gzip -0 | 7,443.0 | 262,192 | 100.02% |
| Python gzip -1 | 152.6 | 262,242 | 100.04% |
| Python gzip -6 | 138.0 | 262,242 | 100.04% |

Reproduce from the repository root with Node.js v22 on PATH.

```sh
moon build binverify/deflate --target wasm --release
python3 -B tools/deflate_bench.py
```

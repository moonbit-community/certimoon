# M18 DEFLATE throughput and output size

Node.js v22.0.0 on Apple M6 (Darwin, x86_64). Python 3.10.6 uses zlib 1.2.12.

Release `deflate.wasm` SHA-256 `2bb4f13f4b32a039f5845630fec7f29eee910e9bff97c626f90303b8148a0a73`.

## Standard zlib versus Python zlib -6

| Corpus | Input bytes | Standard bytes | zlib -6 bytes | Difference |
|---|---:|---:|---:|---:|
| MoonBit | 225,264 | 51,464 | 51,038 | +0.83% |
| Python | 204,800 | 59,159 | 58,877 | +0.48% |
| Documentation | 155,956 | 55,096 | 54,897 | +0.36% |
| Theory JSON | 912,658 | 77,857 | 76,692 | +1.52% |
| Wasm | 24,436 | 7,630 | 7,626 | +0.05% |
| **Real world** | 1,523,114 | 251,206 | 249,130 | +0.83% |
| Repetitive | 262,140 | 523 | 409 | +27.87% |
| **Representative** | 1,785,254 | 251,729 | 249,539 | +0.88% |
| Repeated pages | 262,144 | 34,569 | 262,230 | -86.82% |
| **All compressible** | 2,047,398 | 286,298 | 511,769 | -44.06% |
| Random | 262,144 | 262,190 | 262,230 | -0.02% |
| **Full suite** | 2,309,542 | 548,488 | 773,999 | -29.14% |

Each aggregate sums bytes through the preceding row, counting each input once. Representative includes the five real-world inputs and repetitive data. All compressible adds the maximum-distance workload. The full suite also includes random data. The gate compares the integer totals before rounding.

**PASS** — Standard stays within the 5% ceiling on all four aggregates.

## Raw DEFLATE comparison

| Corpus | Fast bytes | Standard bytes | Size reduction | Fast MiB/s | Standard MiB/s |
|---|---:|---:|---:|---:|---:|
| MoonBit | 89,559 | 51,458 | 42.54% | 230.7 | 53.9 |
| Python | 93,946 | 59,153 | 37.04% | 168.1 | 44.3 |
| Documentation | 90,570 | 55,090 | 39.17% | 175.3 | 35.8 |
| Theory JSON | 154,759 | 77,851 | 49.70% | 315.1 | 98.2 |
| Wasm | 11,049 | 7,624 | 31.00% | 544.9 | 118.4 |
| Repetitive | 2,811 | 517 | 81.61% | 560.8 | 354.1 |
| Repeated pages | 37,722 | 34,563 | 8.37% | 691.7 | 240.3 |
| Random | 262,184 | 262,184 | 0.00% | 235.8 | 64.9 |

Standard indexes all trigrams and searches at most 64 links per position. It stops at 128 matched bytes, drops three-byte matches beyond distance 4,096, and tries one byte of lookahead for matches shorter than 32. Fixed and stored fallback reuse the scan and its price.

The installed `moonbitlang/core/compress/zlib` runs its allocating one-shot `compress` with `Standard(level=6)` in a separate release Wasm instance.

Throughput is the median input MiB/s of seven batches. Each Certimoon call reuses preallocated buffers sized at the stored bound and an initialized CRC table. Node decodes each Certimoon output before timing. A warm-up batch precedes timing. Python allocates its output on each call. The ratio is compressed bytes divided by input bytes, including framing.

MoonBit joins sorted `compressspec/*.mbt`. Python takes the first 200 KiB of sorted `tools/*.py`. Documentation joins the root README, both zlib plans and sorted `binverify/*/README.md`. Theory JSON joins the compressspec and crc32proof theory snapshots. Text files use newline separators. Wasm concatenates the deflate, flate, zlib, gzip and crc32 release binaries. Repetitive cycles through `abcde`. Random is 256 KiB of pseudorandom bytes. Repeated pages copies a single pseudorandom 32 KiB page eight times to exercise the maximum match distance. The random seed is 1951.

## MoonBit (225,264 bytes, 9 calls per batch)

| Encoder | MiB/s | Output bytes | Ratio |
|---|---:|---:|---:|
| Wasm Store raw | 61,787.6 | 225,299 | 100.02% |
| Wasm Store zlib | 17,180.0 | 225,305 | 100.02% |
| Wasm Store gzip | 1,923.1 | 225,317 | 100.02% |
| Wasm Fast raw | 230.7 | 89,559 | 39.76% |
| Wasm Fast zlib | 277.4 | 89,565 | 39.76% |
| Wasm Fast gzip | 254.6 | 89,577 | 39.77% |
| Wasm Standard raw | 53.9 | 51,458 | 22.84% |
| Wasm Standard zlib | 50.7 | 51,464 | 22.85% |
| Wasm Standard gzip | 47.2 | 51,476 | 22.85% |
| MoonBit core zlib -6 | 50.7 | 51,874 | 23.03% |
| Python raw -0 | 9,059.6 | 225,289 | 100.01% |
| Python raw -1 | 172.9 | 65,812 | 29.22% |
| Python raw -6 | 60.3 | 51,032 | 22.65% |
| Python zlib -0 | 5,724.5 | 225,290 | 100.01% |
| Python zlib -1 | 170.9 | 65,818 | 29.22% |
| Python zlib -6 | 54.4 | 51,038 | 22.66% |
| Python gzip -0 | 5,157.0 | 225,307 | 100.02% |
| Python gzip -1 | 163.6 | 65,830 | 29.22% |
| Python gzip -6 | 50.0 | 51,050 | 22.66% |

## Python (204,800 bytes, 10 calls per batch)

| Encoder | MiB/s | Output bytes | Ratio |
|---|---:|---:|---:|
| Wasm Store raw | 77,098.1 | 204,835 | 100.02% |
| Wasm Store zlib | 27,001.9 | 204,841 | 100.02% |
| Wasm Store gzip | 2,002.4 | 204,853 | 100.03% |
| Wasm Fast raw | 168.1 | 93,946 | 45.87% |
| Wasm Fast zlib | 208.5 | 93,952 | 45.88% |
| Wasm Fast gzip | 177.0 | 93,964 | 45.88% |
| Wasm Standard raw | 44.3 | 59,153 | 28.88% |
| Wasm Standard zlib | 43.0 | 59,159 | 28.89% |
| Wasm Standard gzip | 42.6 | 59,171 | 28.89% |
| MoonBit core zlib -6 | 48.3 | 59,884 | 29.24% |
| Python raw -0 | 8,558.5 | 204,825 | 100.01% |
| Python raw -1 | 139.0 | 69,995 | 34.18% |
| Python raw -6 | 48.4 | 58,871 | 28.75% |
| Python zlib -0 | 5,343.7 | 204,826 | 100.01% |
| Python zlib -1 | 178.5 | 70,001 | 34.18% |
| Python zlib -6 | 55.7 | 58,877 | 28.75% |
| Python gzip -0 | 6,247.5 | 204,843 | 100.02% |
| Python gzip -1 | 158.1 | 70,013 | 34.19% |
| Python gzip -6 | 47.4 | 58,889 | 28.75% |

## Documentation (155,956 bytes, 13 calls per batch)

| Encoder | MiB/s | Output bytes | Ratio |
|---|---:|---:|---:|
| Wasm Store raw | 59,340.9 | 155,981 | 100.02% |
| Wasm Store zlib | 19,555.1 | 155,987 | 100.02% |
| Wasm Store gzip | 1,921.9 | 155,999 | 100.03% |
| Wasm Fast raw | 175.3 | 90,570 | 58.07% |
| Wasm Fast zlib | 164.1 | 90,576 | 58.08% |
| Wasm Fast gzip | 143.9 | 90,588 | 58.09% |
| Wasm Standard raw | 35.8 | 55,090 | 35.32% |
| Wasm Standard zlib | 32.9 | 55,096 | 35.33% |
| Wasm Standard gzip | 34.5 | 55,108 | 35.34% |
| MoonBit core zlib -6 | 36.4 | 55,106 | 35.33% |
| Python raw -0 | 6,502.8 | 155,976 | 100.01% |
| Python raw -1 | 136.7 | 64,158 | 41.14% |
| Python raw -6 | 38.7 | 54,891 | 35.20% |
| Python zlib -0 | 4,897.0 | 155,977 | 100.01% |
| Python zlib -1 | 127.6 | 64,164 | 41.14% |
| Python zlib -6 | 39.2 | 54,897 | 35.20% |
| Python gzip -0 | 5,909.8 | 155,994 | 100.02% |
| Python gzip -1 | 127.6 | 64,176 | 41.15% |
| Python gzip -6 | 37.6 | 54,909 | 35.21% |

## Theory JSON (912,658 bytes, 8 calls per batch)

| Encoder | MiB/s | Output bytes | Ratio |
|---|---:|---:|---:|
| Wasm Store raw | 58,718.6 | 912,798 | 100.02% |
| Wasm Store zlib | 19,429.4 | 912,804 | 100.02% |
| Wasm Store gzip | 1,974.1 | 912,816 | 100.02% |
| Wasm Fast raw | 315.1 | 154,759 | 16.96% |
| Wasm Fast zlib | 330.5 | 154,765 | 16.96% |
| Wasm Fast gzip | 269.1 | 154,777 | 16.96% |
| Wasm Standard raw | 98.2 | 77,851 | 8.53% |
| Wasm Standard zlib | 98.8 | 77,857 | 8.53% |
| Wasm Standard gzip | 96.6 | 77,869 | 8.53% |
| MoonBit core zlib -6 | 99.6 | 78,583 | 8.61% |
| Python raw -0 | 8,966.7 | 912,733 | 100.01% |
| Python raw -1 | 332.5 | 116,290 | 12.74% |
| Python raw -6 | 128.1 | 76,686 | 8.40% |
| Python zlib -0 | 4,893.2 | 912,739 | 100.01% |
| Python zlib -1 | 327.1 | 116,296 | 12.74% |
| Python zlib -6 | 122.9 | 76,692 | 8.40% |
| Python gzip -0 | 8,693.8 | 912,751 | 100.01% |
| Python gzip -1 | 316.1 | 116,308 | 12.74% |
| Python gzip -6 | 123.8 | 76,704 | 8.40% |

## Wasm (24,436 bytes, 85 calls per batch)

| Encoder | MiB/s | Output bytes | Ratio |
|---|---:|---:|---:|
| Wasm Store raw | 88,529.1 | 24,441 | 100.02% |
| Wasm Store zlib | 27,197.0 | 24,447 | 100.05% |
| Wasm Store gzip | 2,022.1 | 24,459 | 100.09% |
| Wasm Fast raw | 544.9 | 11,049 | 45.22% |
| Wasm Fast zlib | 404.6 | 11,055 | 45.24% |
| Wasm Fast gzip | 412.0 | 11,067 | 45.29% |
| Wasm Standard raw | 118.4 | 7,624 | 31.20% |
| Wasm Standard zlib | 107.7 | 7,630 | 31.22% |
| Wasm Standard gzip | 112.0 | 7,642 | 31.27% |
| MoonBit core zlib -6 | 51.3 | 7,617 | 31.17% |
| Python raw -0 | 7,014.9 | 24,441 | 100.02% |
| Python raw -1 | 300.6 | 8,320 | 34.05% |
| Python raw -6 | 97.3 | 7,620 | 31.18% |
| Python zlib -0 | 3,335.7 | 24,447 | 100.05% |
| Python zlib -1 | 268.1 | 8,326 | 34.07% |
| Python zlib -6 | 92.9 | 7,626 | 31.21% |
| Python gzip -0 | 1,916.6 | 24,459 | 100.09% |
| Python gzip -1 | 224.6 | 8,338 | 34.12% |
| Python gzip -6 | 90.2 | 7,638 | 31.26% |

## Repetitive (262,140 bytes, 8 calls per batch)

| Encoder | MiB/s | Output bytes | Ratio |
|---|---:|---:|---:|
| Wasm Store raw | 81,771.6 | 262,180 | 100.02% |
| Wasm Store zlib | 27,011.3 | 262,186 | 100.02% |
| Wasm Store gzip | 2,030.8 | 262,198 | 100.02% |
| Wasm Fast raw | 560.8 | 2,811 | 1.07% |
| Wasm Fast zlib | 819.1 | 2,817 | 1.07% |
| Wasm Fast gzip | 619.3 | 2,829 | 1.08% |
| Wasm Standard raw | 354.1 | 517 | 0.20% |
| Wasm Standard zlib | 350.3 | 523 | 0.20% |
| Wasm Standard gzip | 331.5 | 535 | 0.20% |
| MoonBit core zlib -6 | 328.5 | 453 | 0.17% |
| Python raw -0 | 9,113.2 | 262,165 | 100.01% |
| Python raw -1 | 854.9 | 1,422 | 0.54% |
| Python raw -6 | 432.4 | 403 | 0.15% |
| Python zlib -0 | 4,377.9 | 262,171 | 100.01% |
| Python zlib -1 | 786.2 | 1,428 | 0.54% |
| Python zlib -6 | 447.5 | 409 | 0.16% |
| Python gzip -0 | 5,066.4 | 262,183 | 100.02% |
| Python gzip -1 | 953.2 | 1,440 | 0.55% |
| Python gzip -6 | 410.8 | 421 | 0.16% |

## Repeated pages (262,144 bytes, 8 calls per batch)

| Encoder | MiB/s | Output bytes | Ratio |
|---|---:|---:|---:|
| Wasm Store raw | 81,357.0 | 262,184 | 100.02% |
| Wasm Store zlib | 27,397.3 | 262,190 | 100.02% |
| Wasm Store gzip | 1,922.1 | 262,202 | 100.02% |
| Wasm Fast raw | 691.7 | 37,722 | 14.39% |
| Wasm Fast zlib | 682.4 | 37,728 | 14.39% |
| Wasm Fast gzip | 471.0 | 37,740 | 14.40% |
| Wasm Standard raw | 240.3 | 34,563 | 13.18% |
| Wasm Standard zlib | 275.2 | 34,569 | 13.19% |
| Wasm Standard gzip | 268.9 | 34,581 | 13.19% |
| MoonBit core zlib -6 | 144.7 | 34,673 | 13.23% |
| Python raw -0 | 7,600.9 | 262,174 | 100.01% |
| Python raw -1 | 93.8 | 262,224 | 100.03% |
| Python raw -6 | 88.4 | 262,224 | 100.03% |
| Python zlib -0 | 4,163.8 | 262,175 | 100.01% |
| Python zlib -1 | 83.3 | 262,230 | 100.03% |
| Python zlib -6 | 81.0 | 262,230 | 100.03% |
| Python gzip -0 | 6,551.1 | 262,192 | 100.02% |
| Python gzip -1 | 91.0 | 262,242 | 100.04% |
| Python gzip -6 | 89.2 | 262,242 | 100.04% |

## Random (262,144 bytes, 8 calls per batch)

| Encoder | MiB/s | Output bytes | Ratio |
|---|---:|---:|---:|
| Wasm Store raw | 83,187.8 | 262,184 | 100.02% |
| Wasm Store zlib | 27,303.8 | 262,190 | 100.02% |
| Wasm Store gzip | 2,054.4 | 262,202 | 100.02% |
| Wasm Fast raw | 235.8 | 262,184 | 100.02% |
| Wasm Fast zlib | 198.4 | 262,190 | 100.02% |
| Wasm Fast gzip | 222.8 | 262,202 | 100.02% |
| Wasm Standard raw | 64.9 | 262,184 | 100.02% |
| Wasm Standard zlib | 63.6 | 262,190 | 100.02% |
| Wasm Standard gzip | 54.8 | 262,202 | 100.02% |
| MoonBit core zlib -6 | 34.7 | 262,172 | 100.01% |
| Python raw -0 | 10,145.9 | 262,174 | 100.01% |
| Python raw -1 | 69.4 | 262,224 | 100.03% |
| Python raw -6 | 65.9 | 262,224 | 100.03% |
| Python zlib -0 | 4,366.0 | 262,175 | 100.01% |
| Python zlib -1 | 64.4 | 262,230 | 100.03% |
| Python zlib -6 | 37.4 | 262,230 | 100.03% |
| Python gzip -0 | 4,299.9 | 262,192 | 100.02% |
| Python gzip -1 | 18.5 | 262,242 | 100.04% |
| Python gzip -6 | 16.8 | 262,242 | 100.04% |

Reproduce from the repository root with Node.js v22 on PATH.

```sh
for p in deflate flate zlib gzip crc32; do moon build binverify/$p --target wasm --release; done
python3 -B tools/deflate_bench.py
```

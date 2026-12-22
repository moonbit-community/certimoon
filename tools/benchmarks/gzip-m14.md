# M14 gzip throughput

The release module had SHA-256
`4ec2c7658d80f829970a521be237fb09841b359e2c2c9452bf1bb64407a15e73`.
These measurements used Darwin x86_64, Node v22.0.0, V8 12.4.254.14-node.10,
Python 3.10.6 and zlib 1.2.12. Each rate is the median of seven batches,
each decoding at least 16 MiB. MB/s counts 1,000,000 decoded bytes per second.

| Corpus | Decoded bytes | Gzip bytes | Python gzip.decompress MB/s | Wasm gzip_inflate MB/s |
| --- | ---: | ---: | ---: | ---: |
| text | 83,413 | 31,355 | 1,035.02 | 475.49 |
| repetitive | 262,144 | 480 | 2,643.24 | 2,017.78 |
| fixed | 83,413 | 36,690 | 1,045.15 | 398.80 |
| stored | 262,144 | 262,187 | 4,045.51 | 2,312.30 |
| concatenated | 691,114 | 330,712 | 2,106.68 | 910.09 |

The first four rows use the [zlib benchmark](../zlib_bench.py) payloads
with gzip headers and trailers. The last row concatenates the four streams
in that order. The [driver](../gzip_bench.py) exposes memory in a copy
of the module and warms up V8 before timing. It checks the decoded bytes,
consumed length and final CRC-32 and ISIZE outside the timed loop.
Wasm reuses destination, table and workspace. The Python call includes
allocation and returns a fresh byte string, so its rate provides context
for the end-to-end operation.

Run from the repository root with Node 22 on PATH.

```sh
moon build binverify/gzip --target wasm --release
python3 -B tools/gzip_bench.py --samples 7 --batch-mib 16
```

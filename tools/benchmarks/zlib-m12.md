# M12 raw DEFLATE and zlib measurements

Both release modules use the same [inline-WAT decoder](../../internal/inflate/inflate.wasm.mbt).
The raw export starts at byte zero with a 32 KiB window. The zlib export
starts at byte two, honors CINFO and checks the trailer using the shared
32-byte SIMD Adler-32 loop. The compiler specializes the two calls and
eliminates the unused dictionary and zero destination offset. Neither
module imports functions, calls an allocator or reference-count helper,
or uses `br_table`. Each has the original four data bytes at offset 10008.

| Module | Bytes | SHA-256 |
| --- | ---: | --- |
| Frozen M9 zlib | 5,240 | `059e4b4f3387f2c7924772fb9c7d697a6501ef9ba25631c06c90ee817d88459f` |
| M12 zlib | 5,329 | `2d158223668dcd25ba32bed1f21785937a578fe317459758badd2bcda956e600` |
| M12 flate | 4,402 | `7ef70ed88414271a5c618a007b41e250728b6c8703044a1eedeb5d2f0f290ce5` |

## Paired throughput gate

**Pass** on both extended runs after the proof jobs finished. The smallest
median paired ratio in the 31-pair run was 0.978× on text. Its geometric
mean was **0.9972×**. The limits are 0.970× per corpus and 0.990× overall.
The two throughput columns show median decoded MB/s for the 31-pair run.
The ratios use each pair's two measurements before taking the median.

| Corpus | M9 MB/s | M12 MB/s | 31 × 128 MiB paired | 19 × 64 MiB paired |
| --- | ---: | ---: | ---: | ---: |
| Text | 719.08 | 702.57 | 0.978× | 0.987× |
| Repetitive | 12,514.52 | 12,526.20 | 1.001× | 0.985× |
| Fixed | 552.76 | 567.12 | 1.013× | 1.010× |
| Stored | 31,175.07 | 31,079.11 | 0.997× | 1.004× |
| **Geometric mean** | | | **0.9972×** | **0.9963×** |

The default command uses seven pairs of at least 16 MiB per corpus.
Four of five runs after proof replay passed. The first missed on text.
The table includes all five in chronological order.

| Run | Text | Repetitive | Fixed | Stored | Geometric mean |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 0.871× | 0.992× | 1.017× | 0.998× | 0.9676× |
| 2 | 0.978× | 1.001× | 1.015× | 0.997× | 0.9980× |
| 3 | 1.013× | 1.009× | 1.025× | 0.995× | 1.0106× |
| 4 | 0.986× | 1.010× | 1.090× | 0.996× | 1.0198× |
| 5 | 1.012× | 1.003× | 1.027× | 1.000× | 1.0104× |

Concurrent HOL replays also affected timings. A separate 19-pair run
during replay measured 0.960× on stored and 0.9922× overall. For an
independent check, run the longer commands below with proof jobs stopped.

## Before the binary proofs

The M9 module was copied to `/tmp/zlib-m12/m9.wasm` before editing the
kernel. These are the original harness results on 2026-12-22 with Node
v22.0.0, V8 12.4.254.14-node.10, Python zlib 1.2.12 and moonc
v1.0.0-rc3+4f581611f. Speeds are decoded MB/s. The speedup column divides
the two median throughputs from alternating batches.

| Corpus | Decoded bytes | Compressed bytes | M9 | M12 | Speedup |
| --- | ---: | ---: | ---: | ---: | ---: |
| Text | 83,413 | 31,343 | 671.26 | 673.31 | 1.003× |
| Repetitive | 262,144 | 468 | 11,408.87 | 11,463.76 | 1.005× |
| Fixed | 83,413 | 36,678 | 493.55 | 493.78 | 1.000× |
| Stored | 262,144 | 262,175 | 30,098.20 | 30,245.08 | 1.005× |

An initial seven-batch run returned 0.909× on fixed. The seven-batch
repeat shown above gave a geometric mean of **1.0033×**.
The longer 19 × 64 MiB check gave 1.008×, 0.978×, 1.052× and 1.021× in
the same order, with a geometric mean of **1.0143×**. These clear the
0.97× minimum per corpus and 0.99× geometric mean gates. Fixed-code
refill targets are 9 bits for literals and 15 bits for distances.
The dynamic table paths retain their 24-bit targets.

## Proof replay

The final fresh-process audits verified `flate_inflate_total` in 483.2 s
and both `zlib_inflate_total` and `zlib_inflate_total_any_layout` in one
572.8 s replay. Both reports counted three HOL axioms, zero added axioms
and zero trusted declarations. These are the verifiers' elapsed times,
including foundation loading and the root audit. Other proof jobs were
running concurrently. The respective release guides contain the
[flate](../../binverify/flate/README.md) and
[zlib](../../binverify/zlib/README.md) extraction and verification commands.

## Reproduction

Run from the repository root with the saved baseline. Each instance has
a separate memory, an exact-size destination and a dirty 4 KiB workspace.
Each pair measures both modules on the same input in one Node process,
alternating which module runs first. The harness checks output bytes,
return length, consumed bytes and checksum. Its `paired` column takes
the median of the within-pair M12/M9 throughput ratios. It also retains
the original ratio of medians in `speedup`.

The text and fixed inputs use `README.md` followed by `zlib/PLAN.md`,
SHA-256 `5249cf9da6dc45cac574aae76cd9142a5fd34afc6f191411d4737b7a8bc98f80`.
The other inputs are the unchanged repetitive pattern and level-zero
stored corpus from [the benchmark harness](../zlib_bench.py).

```sh
ulimit -s 65520
export PATH="$HOME/.nvm/versions/node/v22.0.0/bin:$HOME/.moon/bin:$PATH"
moon build binverify/flate --target wasm --release
moon build binverify/zlib --target wasm --release
W=_build/wasm/release/build/moonbit-community/certimoon/binverify
wc -c /tmp/zlib-m12/m9.wasm "$W/flate/flate.wasm" "$W/zlib/zlib.wasm"
shasum -a 256 /tmp/zlib-m12/m9.wasm "$W/flate/flate.wasm" "$W/zlib/zlib.wasm"
python3 -B tools/zlib_bench.py --baseline /tmp/zlib-m12/m9.wasm
python3 -B tools/zlib_bench.py --baseline /tmp/zlib-m12/m9.wasm --samples 19 --batch-mib 64
python3 -B tools/zlib_bench.py --baseline /tmp/zlib-m12/m9.wasm --samples 31 --batch-mib 128
```

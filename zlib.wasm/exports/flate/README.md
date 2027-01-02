# Raw DEFLATE on linear Wasm

The export `flate_inflate(src, dst, work)` decodes the first RFC 1951 stream.
The second export, `flate_inflate_dict(src, dst, dict, work)`, seeds the
history with the last 32 KiB of the supplied dictionary, or all of it if
shorter. Each pointer addresses a disjoint MoonBit payload with a little-endian
length word immediately before it. Empty objects may share a header.

Success returns the output length and writes the consumed byte count to
`work[0..4]` in little-endian order, rounding the final bit position up to
a byte boundary. Trailing input is allowed. The second word stays unchanged.
Scratch occupies bytes 8 through 4095, with the private cursor at offset 4092.

| Status | Meaning | Writes |
| --- | --- | --- |
| `-4` | Fewer than 4096 workspace bytes | None |
| `-1` | Invalid or incomplete stream | Earlier complete commands and private scratch |
| `-2` | Next complete command exceeds capacity | Earlier complete commands and private scratch |

MoonBit callers can use [decode and decode_prefix](../../flate/decode.wasm.mbt)
or supply buffers to `inflate_into`. The corresponding dictionary entry points
are `decode_with_dict(input, dict, max_output)`, `decode_prefix_with_dict`
and `inflate_into_dict`. The output capacity and returned byte count exclude
the dictionary. The safe wrappers allocate the requested output capacity
up front. The certification covers both borrowed Wasm exports.

The [RFC specification](../../compressspec/spec_flate.mbt) replays from source.
[Shared proof rules](../../inflateproof/shared.mbt) support both raw and zlib
decoding. Each verifier builds the loop proof with its own extracted code,
including the optimizer's choice of parameters and local indices.
[flate_inflate_total](../../inflateproof/closed.mbt) covers all six buffer
orders, arbitrary dirty workspace, the whole memory frame and a finite bound
derived from the release instructions. `flate_inflate_dict_total` covers all
24 placements of the four buffers. The [dictionary proof](../../inflateproof/dictionary.mbt)
first checks capacity for the entire command. It then copies the prefix from
the dictionary and reuses the output-only overlap proof for any remainder.

## Replay

```sh
ulimit -s 65520
moon build zlib.wasm/exports/flate --target wasm --release
wasm=_build/wasm/release/build/moonbit-community/zlib.wasm/exports/flate/flate.wasm
python3 -B tools/extract_wasm_export.py --wasm "$wasm" \
  --export flate_inflate --export flate_inflate_dict --prefix flate --check zlibproof/inflate/flate_code.mbt \
  --theory zlibproof/inflate/__snapshot__/theory.md \
  --theory-programs flate_length_code,flate_publish_code,flate_raw_code,flate_inflate_dict_code,flate_inflate_code,flate_dispatch_dict_code,flate_dispatch_code
python3 -B tools/flate_differential.py
moon test -p moonbit-community/zlib.wasm/flate --target wasm --release
moon test -p moonbit-community/zlib.wasm/exports/flate --target wasm --release
moon test -p moonbit-community/certimoon/zlibproof/inflate --target wasm-gc --release
moon run cmd/flate --target wasm-gc --release -- verify
```

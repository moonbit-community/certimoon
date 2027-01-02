# Raw DEFLATE source-WAT kernel proofs

This package verifies the `#hol.wat` inline-WAT kernels of
`zlib.wasm/raw/inflate/` directly from their lifted `@wasm.WasmFunc` terms in
[inflate_source_wat.mbt](inflate_source_wat.mbt) against the functional RFC 1951
specifications in [zlibproof/spec](../spec/init.mbt).

| Kernel | Source | Release roots |
| --- | --- | --- |
| `publish` | `zlib.wasm/raw/inflate/entry.mbt` | `publish_source_code`, `publish_source_total` |
| `inflate_raw` | `zlib.wasm/raw/inflate/inflate.wasm.mbt` | `inflate_raw_source_code`, `inflate_raw_source_total` |

The [common extension](shared.mbt) proves the framing-independent rules for
command progress, committed prefixes, the bit buffer, canonical Huffman table
construction and root lookup, stored blocks, overlap LZ77 copies, preset
dictionaries and workspace ownership.

[source.mbt](source.mbt) proves total correctness (`sl_total_g`) for `publish`
and the 11-parameter `inflate_raw` kernel over arbitrary source subranges,
destination offsets, preset dictionaries, window limits up to 32 KiB and
workspace sizes. [release.mbt](release.mbt) states the four audit roots
independently of the proof builders, and [cmd/flate](../../cmd/flate/main.mbt)
replays the full transitive closure in a fresh process.

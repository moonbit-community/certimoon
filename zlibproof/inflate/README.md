# Replaying the shared DEFLATE proof

Both verifiers load [compressspec](../compressspec/init.mbt) from source.
The [common extension](shared.mbt) then proves the rules for command
progress, committed prefixes, the bit buffer, canonical tables, overlap
copies and workspace ownership. It does not load either release program.

| Verifier | Extracted programs | Raw start | Window | Release roots |
| --- | --- | ---: | --- | --- |
| [flate](../cmd/flate/main.mbt) | [flate_code.mbt](flate_code.mbt) | 0 | 32,768 | `flate_inflate_total`, `flate_inflate_dict_total` |
| [zlib](../cmd/zlib/main.mbt) | [zlib_code.mbt](../zlibproof/zlib_code.mbt) | 2 or 6 | From CMF | `zlib_inflate_total`, `zlib_inflate_total_any_layout`, `zlib_inflate_dict_total`, `adler32_update_total` |

The compiler specializes the same [inline Wasm](../internal/inflate/inflate.wasm.mbt)
for both libraries. The flate leaf takes eight parameters, including the
dictionary pointer and length. The zlib leaf adds the raw start offset and
window size. Each verifier calls [`prove_raw`](block.mbt) once with
its own extracted instruction term. [The ABI](abi.mbt) selects the local
indices and entry conditions. [The loop rules](loops.mbt) substitute
instruction terms directly into proof goals and combine safety proofs
with decreasing ranks. A zlib replay never needs to prove the flate export.

The [dictionary proof](dictionary.mbt) checks the distance against the
window and the combined history. For a match starting before the output,
[`copy_dict_splice`](../compressspec/seed.mbt) separates the bytes from
the dictionary suffix. The existing output copy proof handles the rest,
including overlap. Capacity is checked before either part is written.

The [cursor proof](cursor.mbt) separates the last scratch word at byte
4092 from the other 1,021 words. On raw success it holds the absolute
offset of the first unread byte. [Flate](flate.mbt) publishes it directly.
[Zlib](../zlibproof/framing.mbt) first checks for four trailer bytes, then
publishes the member length and expected checksum before running Adler-32.
A missing or incorrect dictionary instead exposes the requested identifier
at offset 8. The public memory assertions preserve the destination tail,
headers, dictionary and arbitrary memory outside the buffers.

[Call bounds](bounds.mbt) follow the extracted call graph from leaves to
export. [The final proof](closed.mbt) establishes a finite bound and the
observable result for every irreducible execution. The verifiers check
the conclusions against independently constructed [flate](release.mbt)
and [zlib](../zlibproof/release.mbt) statements. The concrete kernel tests
also execute each closure using [shared memory witnesses](witness).

The two release guides give the build, extraction and replay commands for
[flate](../binverify/flate/README.md) and [zlib](../binverify/zlib/README.md).
The six snapshots in this directory cover the common extension and flate.
Zlib records its own instantiation in [its snapshots](../zlibproof/__snapshot__).

# Store, Fast and Standard DEFLATE on linear Wasm

The [release exports](export.mbt) write a raw DEFLATE stream, a zlib
stream or one deterministic gzip member. The public [flate](../../flate/encode.mbt),
[zlib](../../zlib/encode.mbt) and [gzip](../../gzip/encode.mbt) packages offer
`encode` for a newly allocated result and `deflate_into` for caller-owned buffers.
Store remains the default. Pass `mode=Fast` to either API for greedy fixed
Huffman coding or `mode=Standard` to let each block compete with a dynamic
Huffman encoding. Use `encode_workspace_bytes(mode)` when supplying scratch.
The `deflate_bound` functions return the exact Store size, or `-1` for a
negative input length or a result above `Int::MAX`.

## ABI

Every machine argument and result is an i32. A buffer address points to
the first payload byte. Its little-endian byte length is at address minus
four. Lengths must be below 2³¹. Supply disjoint buffers in any order.
Empty objects may share one length header. All parameters are borrowed.
Source, dictionary, table and length headers are read-only.

| Export | Ordered parameters | Framing bytes |
| --- | --- | ---: |
| `deflate_raw` | `src: Bytes, dst: FixedArray[Byte], mode: Int, dict: Bytes, has_dict: Int, work: FixedArray[Byte]` | 0 |
| `zlib_deflate` | `src: Bytes, dst: FixedArray[Byte], mode: Int, dict: Bytes, has_dict: Int, work: FixedArray[Byte]` | 6 or 10 |
| `gzip_deflate` | `src: Bytes, dst: FixedArray[Byte], mode: Int, crc_table: FixedArray[Byte], work: FixedArray[Byte]` | 18 |

Pass `mode = 0` for Store, `mode = 1` for Fast or `mode = 2` for Standard.
Store ignores history.
For raw Fast or Standard with a nonzero dictionary flag, the decoder must be given
the same dictionary. Raw streams contain no dictionary ID. Zlib uses
`78 01` when `has_dict = 0`. Any nonzero value selects `78 20` followed by
the big-endian Adler-32 of the **entire** dictionary, including the
empty dictionary when explicitly supplied. The trailer is the big-endian
Adler-32 of the source alone. The low-level zlib entry computes the
dictionary checksum even when the flag is clear. Pass empty bytes when
no dictionary is needed.

Gzip writes `1f 8b 08 00 00 00 00 00 00 ff`, then the blocks and little-endian
CRC-32 and ISIZE. Initialize the first 8,192 table bytes with the
[verified CRC initializer](../crc32) or use `@crc32.Table::new()`.
Table contents are a precondition. The entry checks the table length.

| Return | Condition and effects |
| --- | --- |
| `-4` | Work has fewer than 64 bytes or the gzip table has fewer than 8,192 bytes. No writes. This takes precedence over the mode check. |
| `-1` | Any mode outside 0 through 2. No writes. |
| `-4` | After mode validation, Fast with fewer than 196,672 work bytes or Standard with fewer than 360,512. No writes. |
| `-2` | The next complete header, block or trailer would exceed capacity. Earlier transactions remain committed and the destination suffix is unchanged. |
| `n ≥ 0` | Exactly `n` bytes committed to the start of `dst`. |

## Workspace and block boundaries

Store uses `ENCODE_WORKSPACE_BYTES = 64`. Fast uses
`ENCODE_FAST_WORKSPACE_BYTES = 196672` and Standard uses
`ENCODE_STANDARD_WORKSPACE_BYTES = 360512`. The first six words are little-endian
u32 values. The encoder never touches bytes 24 through 63 or bytes past the
requested mode's workspace.

| Byte offset | Field | Meaning after a commit |
| ---: | --- | --- |
| 0 | committed_input | Source bytes in completed blocks |
| 4 | committed_output | Bytes delivered to the destination, including framing |
| 8 | bitbuf | Low pending bits, with zero high bits |
| 12 | nbits | Number of pending bits, 0 through 7 |
| 16 | token_count | Tokens priced for the most recently committed block |
| 20 | selected_block_type | 0 for stored, 1 for fixed, 2 for dynamic |

Store leaves the last four words zero. Fast and Standard use bytes `[64, 131136)` for
32,768 tokens and `[131136, 196672)` for 16,384 hash heads. Each token
stores a 9-bit literal or length symbol, 5 length extra bits, a 5-bit
distance symbol and 13 distance extra bits, starting at the low end.
Hash heads are one-based positions. Zero means no candidate.

Standard uses `[196672, 327744)` for 65,536 little-endian u16 predecessors.
Each entry points to the previous position with the same hash, or `0xffff`.
The largest possible three-byte start is 65,533, so this sentinel is distinct
from every indexed position. Standard uses `[327744, 360512)`
for frequencies, sorted leaves, the merge queues, lengths, reversed canonical
codes, RLE fields and the price of the fixed candidate.

The private block function takes
`encode_block(hist_ptr, hist_len, block_ptr, block_len, dst_ptr, dst_cap, mode, final, work)`.
It processes up to 32,768 bytes. The first history span is the last 32 KiB
of the supplied dictionary, or empty for gzip. Later spans are the preceding
32 KiB of the source. Fast checks one candidate per hash lookup. Both
matchers compare bytes across the two spans and allow overlapping copies.
The maximum length is 258, encoded with symbol 285. Distances range from
1 through 32,768.

The [Standard matcher](../../internal/deflate/matcher.wasm.mbt) indexes every
trigram in increasing order, including those crossing the span boundary
and those inside matches. Each position saves the hash head it would have
seen just before insertion. This lets the scanner start at that predecessor
even after it has indexed the whole block.

Each search examines at most 64 predecessors. It stops at the end of the
chain, an invalid distance, the available length or a match of at least
128 bytes. A byte check at the current best length rules out candidates
that cannot improve it. The matcher discards three-byte matches farther
than 4,096 bytes away. For matches shorter than 32 bytes, it also checks
the next position when a trigram remains. A strictly longer match there
wins and the current byte becomes a literal.

The fixed price includes three header bits, all code and extra bits, and
seven EOB bits. For a payload of `n` bytes and `r` pending bits the stored
size is `n + 5 + (r > 5)`. Fast selects fixed when its bit count is strictly
below `8 * (n + 5)` and the count plus `r` is strictly below eight times
the stored size. A final fixed block pads its last byte with zeros.
A stored block aligns after the header and writes LEN, NLEN and its payload.
Empty input produces `01 00 00 ff ff` in Store and `03 00` in Fast and Standard.

Standard counts its tokens and one EOB, and uses a one-bit distance
code for symbol zero if the block contains no matches. A two-queue merge
combines sorted leaves and internal nodes. If a tree is too deep, the next
attempt halves each nonzero frequency, rounding up. The builder allows 17
attempts. The maximum depths are 15 for the payload trees and 7 for the
code-length tree. An unused second code completes a one-symbol code-length
alphabet.

The encoder trims the two payload alphabets to 257–286 and 1–30 entries.
It encodes the concatenated lengths with symbols 0–18 and checks the
expansion against both arrays. The validator checks alphabet sizes, the
Kraft sums, omitted widths, EOB and token coverage. It assigns bit-reversed
canonical codes. The dynamic price counts the three block bits, the 14
count bits, three bits per transmitted code length, all RLE and payload
fields and EOB. Dynamic must beat fixed strictly and pass both stored-size
comparisons. On a tie or rejection the common fixed/stored writer reads
the saved price and token count. It uses the original Standard tape and
performs the same capacity check as Fast, with no second scan.

A header, each complete block and the trailer have separate capacity
checks. On `-2`, read the first two control words for the committed prefix.
A rejected block preserves all six control words and the destination.
Its private scratch may have changed. On a trailer failure
the output contains the header and all blocks, without a partial trailer.

For input length `n` and framing size `F`, the Store size and the upper
bound for Fast and Standard are `n + 5 * max(1, ceil(n / 32768)) + F`. A nonzero carry implies
at least one byte of headroom under that bound, which covers a stored
header crossing a byte boundary.

## Binary verification

The [binary proof](../../zlibproof/deflate/__snapshot__/theory.md) closes all
five [independently stated release theorems](../../deflateproof/release.mbt).
`deflate_raw_total`, `zlib_deflate_total` and `gzip_deflate_total` cover all
mode values. `deflate_fast_total` and `deflate_standard_total` specialize all
three exports to the respective active branches.

The [release verifier](../../cmd/deflate/main.mbt) replays the proofs in a fresh
process and reports **`VERIFIED`** for all five roots. It checks
that each theorem has no open hypotheses and matches its independent
statement. The audit counts zero added axioms (`axioms: 0`), the three
foundational HOL axioms (`hol_axioms: 3`) and no trusted theory imports
(`trusted: 0`).

The [Standard block dispatcher](../../deflateproof/standard_encode.mbt)
scans once to obtain the token tape and fixed price. The proof of
[`try_dynamic`](../../deflateproof/standard_candidate.mbt) follows that
same tape through three stages.

1. The [proposal proof](../../deflateproof/standard_proposal.mbt) bounds
   execution and confines writes to the 8,192 scratch words. It preserves
   the saved price and makes no assumption about the quality of the trees
   or the correctness of the proposed runs.
2. The [alphabet checks](../../deflateproof/standard_alphabets.mbt) and
   [pricing proof](../../deflateproof/standard_decision.mbt) establish
   the canonical codes, exact run expansion, token coverage and exact
   block size. A rejection returns `0` and preserves the tape and its fixed price. An accepted
   block that exceeds capacity returns `-2`. Both exits preserve the
   destination and all six control words.
3. The [field stream](../../deflateproof/standard_packet.mbt) has exactly
   the winning bit count. The [writer call](../../deflateproof/standard_send.mbt)
   emits those fields from the validated tables and tape, flushes any final
   partial byte and commits the block. The [dynamic inverse](../../deflateproof/standard_inverse.mbt)
   connects the bytes and pending bits to the decoder and the output budget.

The [Standard linker](../../deflateproof/standard_link.mbt) carries these
results through the block loop, framing code and three exports. It reuses
the Fast traversal proofs for mixed sequences of stored, fixed and dynamic
blocks.

The [source theory](../../zlibproof/spec/__snapshot__/theory.md) proves
canonical symbol and extra-bit inversion, byte packing, replay of validated
overlapping copies, fixed and dynamic block inverses, the code-length permutation,
RLE expansion, mixed-block traversal and the output budget. The framing results allow arbitrary trailing bytes.

| Standard operation | Kernel-checked result |
| --- | --- |
| [Scanner](../../deflateproof/standard_scan.mbt) | The scanner returns the token count and saves the fixed price for the same tape. |
| [Link construction](../../deflateproof/standard_seed.mbt) and [probe loop](../../deflateproof/standard_probe.mbt) | The halfword accesses stay in bounds. Each probe consumes one of 64 attempts and accepts candidates only after checking distance and comparing bytes. |
| [Lazy selection](../../deflateproof/standard_lazy.mbt) and [tokenization](../../deflateproof/standard_tokenize.mbt) | A second probe can advance the replay prefix by one literal. Every iteration consumes input and keeps the tape and price consistent. |
| [Fallback](../../deflateproof/standard_retry.mbt) | The saved tape and price suffice to emit fixed or stored blocks without another match search. |
| [Symbol counting](../../deflateproof/standard_symbols.mbt) | Even for arbitrary tape words, the histogram writes stay in scratch. Both early exits preserve the tape and saved price. |
| [Run proposal](../../deflateproof/standard_runs.mbt) | Both copies stay in scratch. The scan consumes at least one width per entry, produces at most `nl + nd` entries and preserves the saved price. |
| [Tree helpers](../../deflateproof/standard_tree.mbt) | The trimming loop terminates within its input extent. The CL padding store chooses a distinct leaf. |
| [Leaf sorting](../../deflateproof/standard_leaves.mbt) and [insertion](../../deflateproof/standard_queue.mbt) | Both loops terminate. Writes stay in the frequency array and 286-word queue. The proof allows arbitrary weights and ordering. |
| [Queue merge](../../deflateproof/standard_merge.mbt) | The two-pop loop, forward merge and reverse walk terminate within their queue bounds. A parent offset need not be aligned. |
| [Tree builder](../../deflateproof/standard_build.mbt) | The retry loop runs at most 17 times. Each attempt confines writes to the frequency, length and queue arrays. |
| [Scratch layout](../../deflateproof/standard_workspace.mbt) | The proposal uses 8,192 words beginning at byte 327,744 of the workspace. The tape and all bytes outside that region are preserved. |
| [Size checks](../../deflateproof/standard_ranges.mbt) | The signed branches enforce the three alphabet ranges and the bound on the number of runs. |
| [Tree validator](../../deflateproof/standard_validate.mbt) | The histogram and initial-code loops rebuild counts and check widths, completeness and singleton cases. The distance alphabet may be empty. Header preparation checks EOB. |
| [Code assignment](../../deflateproof/standard_packing.mbt) | The symbol loop assigns each active entry its bit-reversed canonical code. Zero-width entries stay zero and consume no code. |
| [CL order](../../deflateproof/standard_order.mbt) and [header preparation](../../deflateproof/standard_prepare.mbt) | The five stores produce the RFC permutation. Success requires a nonzero EOB width, packs HLIT, HDIST and HCLEN into 14 bits, writes the advertised three-bit widths and checks that omitted widths are zero. |
| [Run validator](../../deflateproof/standard_valid_runs.mbt) and [run stream](../../deflateproof/standard_stream.mbt) | Accepted runs cover the concatenated alphabets exactly. The emitted fields satisfy the source run decoder and advance by the returned bit count. |
| [Token pricing](../../deflateproof/standard_pricing.mbt) | Each accepted token has a code for its literal or both its length and distance. The price includes the extra bits, EOB, header and incoming carry. The byte count accounts for final alignment. |
| [Selection and capacity](../../deflateproof/standard_price.mbt) | The chooser compares the exact dynamic price with the fixed price and both stored thresholds. The guard checks capacity before emission. |
| [Header](../../deflateproof/standard_preamble.mbt) and [payload](../../deflateproof/standard_payload.mbt) | The header and run fields reconstruct both alphabets. The token fields and EOB decode at the offsets used in the price. |
| [Writer loop](../../deflateproof/standard_output.mbt) | Each pass drains complete bytes and then consumes a field or exits. At most 131,457 fields remain initially. The count decreases even on the distance pass of a match. |
| [Emission and commit](../../deflateproof/standard_emission.mbt) | The writer appends exactly the priced bytes, retains carry between blocks, clears it on the final flush and updates the six control words with block type 2. |

The [block proof](../../deflateproof/fast_block.mbt) treats the matcher
as untrusted. It obtains a token list from the actual instructions,
checks that its literals and overlapping matches replay the block, and
uses that same list for pricing and emission. The proof allows hash
collisions and makes no assumption about the quality of the match.

| Fast operation | Kernel-checked result |
| --- | --- |
| [Hash lookup](../../deflateproof/fast_hash.mbt) | The address stays in the head table. The checked candidate points back by 1 to 32,768 bytes. |
| [Match extension](../../deflateproof/fast_match.mbt) | Both spans are readable at each comparison. The loop terminates within 258 iterations. |
| [Match pricing](../../deflateproof/fast_code.mbt) | The match arm computes a packed token and its RFC bit cost, including the length-258 case. |
| [Field selection](../../deflateproof/fast_fields.mbt) | Both readers recover the symbol, width and extra field from a packed token. |
| [Code reversal](../../deflateproof/fast_reverse.mbt) and [append](../../deflateproof/fast_writer.mbt) | The mask and shift sequence reverses the code. Each joined field fits the i32 reservoir. |
| [Byte drain](../../deflateproof/fast_reservoir.mbt) and [alignment](../../deflateproof/fast_edges.mbt) | The loop drains complete bytes and preserves carry. Stored headers align immediately. The final flush resets the reservoir. |
| [Block pricing](../../deflateproof/fast_price.mbt) and [commit](../../deflateproof/fast_committed.mbt) | The price comparison and capacity check implement the stated thresholds. The commit writes the six control words. |
| [Tokenization](../../deflateproof/fast_greedy.mbt) | The scanner validates each candidate and writes at most one token per source byte. |
| [Block transaction](../../deflateproof/fast_transaction.mbt) | Fixed emission, EOB, final flush and stored fallback implement the price decision. A failed preflight preserves the destination and all six control words. |
| [Block loop](../../deflateproof/fast_iteration.mbt) | The loop carries the bit reservoir, the 32 KiB history window, the output budget and the decode prefix across block boundaries. |
| [Framing](../../deflateproof/fast_tail.mbt) | The returned length, optional dictionary, checksums and trailers agree with the selected format. |

The [termination proof](../../deflateproof/closed.mbt) uses a budget of `2,000,000,000,000 × (n + 1)` Wasm reductions for raw and gzip.
Zlib adds `200,000 × (dict_len + 1)`. These conservative bounds count
administrative reductions and bulk-memory operations. The
[Standard layout](../../deflateproof/standard_layout.mbt) separates the
tape, heads, links and tree scratch from the control gap and any workspace suffix.
The same outside heap appears in the initial and final memory images.

## Release closure

The 7,716-byte binary has SHA-256
`2bb4f13f4b32a039f5845630fec7f29eee910e9bff97c626f90303b8148a0a73`.
It uses SIMD and bulk memory. The 35 direct-call functions below account
for the entire module. It has no imports, allocator, reference-counting
calls, indirect calls or `br_table`. The only active data is the four-byte
MoonBit marker at address 10008.

| Index | Theory program | Role |
| ---: | --- | --- |
| 0 | `enc_length_code` | Read borrowed length |
| 1 | `enc_gtail_code` | Commit CRC-32 and ISIZE |
| 2 | `enc_ztail_code` | Commit Adler-32 |
| 3 | `enc_header_code` | Initialize control words and commit framing |
| 4 | `enc_size_code` | Clamp remaining length to 32 KiB |
| 5 | `enc_history_size_code` | Clamp the history length |
| 6 | `enc_history_ptr_code` | Select a dictionary or source suffix |
| 7 | `enc_pointer_code` | Borrow payload address |
| 8 | `enc_standard_scan_code` | Index history and input, search chains, select and price tokens |
| 9 | `enc_basic_block_code` | Store and Fast paths and the fixed/stored writer for Standard |
| 10 | `enc_validate_runs_code` | Check RLE coverage and expansion |
| 11 | `enc_validate_and_assign_codes_code` | Check Kraft space and assign reversed canonical codes |
| 12 | `enc_price_dynamic_code` | Check token coverage and select the cheapest block |
| 13 | `enc_prepare_header_code` | Build the count and code-length fields |
| 14 | `enc_emit_dynamic_block_code` | Emit fields, payload and EOB and commit all six words |
| 15 | `enc_rle_encode_lengths_code` | Encode runs across the alphabet boundary |
| 16 | `enc_cl_order_size_code` | Trim the permuted code-length alphabet |
| 17 | `enc_trim_lengths_code` | Trim trailing zero widths |
| 18 | `enc_add_cl_leaf_code` | Complete a one-symbol code-length alphabet |
| 19 | `enc_merge_queues_code` | Merge leaves and internal nodes and recover depths |
| 20 | `enc_sort_leaves_code` | Rescale and order nonzero weights |
| 21 | `enc_count_symbols_code` | Count literals, matches and EOB |
| 22 | `enc_fold_code` | Slice-by-8 CRC-32 |
| 23 | `enc_update_code` | Seeded SIMD Adler-32 |
| 24 | `enc_gzip_code` | Export `gzip_deflate` |
| 25 | `enc_zlib_code` | Export `zlib_deflate` |
| 26 | `enc_raw_code` | Export `deflate_raw` |
| 27 | `enc_gzip_entry_code` | Gzip dispatcher |
| 28 | `enc_zlib_entry_code` | Zlib dispatcher |
| 29 | `enc_raw_entry_code` | Raw dispatcher |
| 30 | `enc_blocks_code` | Ranked block loop |
| 31 | `enc_encode_block_code` | Dispatch a two-span block and handle fallback |
| 32 | `enc_try_dynamic_code` | Validate and preflight the dynamic candidate |
| 33 | `enc_build_huffman_lengths_code` | Retry oversized trees with bounded rescaling |
| 34 | `enc_crc_code` | CRC-32 update entry |

The proof reuses the generic CRC fold from `crc32proof`. Four source links
reuse the Adler proofs against this module's extracted update function.
The verifier loads no binary decoder theory. The test-only memory evaluator
uses the standalone `inflateproof/witness` utilities.

## Replay

Run from the repository root with MoonBit, wasm-tools and Node.js v22
on PATH. The differential suite uses the three release decoders.

```sh
export PATH="/Users/whitepie/.moon/bin:/Users/whitepie/.nvm/versions/node/v22.0.0/bin:$PATH"
ulimit -s 65520
moon build zlib.wasm/exports/deflate --target wasm --release
moon build zlib.wasm/exports/flate --target wasm --release
moon build zlib.wasm/exports/zlib --target wasm --release
moon build zlib.wasm/exports/gzip --target wasm --release
moon build zlib.wasm/exports/crc32 --target wasm --release
wasm-tools validate _build/wasm/release/build/moonbit-community/zlib.wasm/exports/deflate/deflate.wasm
python3 -B tools/extract_wasm_export.py \
  --wasm _build/wasm/release/build/moonbit-community/zlib.wasm/exports/deflate/deflate.wasm \
  --export deflate_raw --export zlib_deflate --export gzip_deflate --prefix deflate \
  --check zlibproof/deflate/deflate_code.mbt --theory zlibproof/deflate/__snapshot__/theory.md \
  --theory-programs enc_length_code,enc_gtail_code,enc_ztail_code,enc_header_code,enc_size_code,enc_history_size_code,enc_history_ptr_code,enc_pointer_code,enc_standard_scan_code,enc_basic_block_code,enc_validate_runs_code,enc_validate_and_assign_codes_code,enc_price_dynamic_code,enc_prepare_header_code,enc_emit_dynamic_block_code,enc_rle_encode_lengths_code,enc_cl_order_size_code,enc_trim_lengths_code,enc_add_cl_leaf_code,enc_merge_queues_code,enc_sort_leaves_code,enc_count_symbols_code,enc_fold_code,enc_update_code,enc_gzip_code,enc_zlib_code,enc_raw_code,enc_gzip_entry_code,enc_zlib_entry_code,enc_raw_entry_code,enc_blocks_code,enc_encode_block_code,enc_try_dynamic_code,enc_build_huffman_lengths_code,enc_crc_code
moon run cmd/deflate --target wasm-gc --release -- verify
moon test -p moonbit-community/certimoon/zlibproof/deflate --target wasm-gc --release
moon test -p moonbit-community/certimoon/zlibproof/spec --target wasm-gc --release
moon test -p moonbit-community/certimoon/zlibproof/crc32 --target wasm-gc --release
for pkg in flate zlib gzip zlib.wasm/exports/deflate; do
  moon test -p "moonbit-community/certimoon/$pkg" --target wasm --release
done
python3 -B tools/deflate_differential.py
python3 -B tools/deflate_bench.py
```

The differential suite checks every successful output against the
corresponding Wasm decoder with a trailing suffix and against a byte-exact
wire image decoded by Python. It varies buffer order, capacity and initial
memory and tests all eight incoming bit offsets. The model predicts the
whole memory image, including tokens, hash heads, links and tree scratch
written before a failed capacity check. Targeted cases cover the 64th
and 65th predecessors, lazy selection, interior insertion and the short-match
distance threshold. After a dynamic rejection, the fallback tests overwrite
both lookup tables and check the entire memory image on success and on a
one-byte capacity shortfall. Single-match cases exercise both ends of every
length and distance range. Test-only exports of the unchanged helper bodies
exercise depth overflow and rescaling in each alphabet, the CL singleton,
run boundaries and invalid tree proposals.

The [benchmark report](../../tools/benchmarks/deflate-m18.md) records the
host, repetitions, throughput and sizes for all three modes, Python levels
0, 1 and 6, and the installed MoonBit core zlib compressor. It checks the 5%
size ceiling against Python zlib level 6 using aggregate byte counts and
reports the maximum-distance workload separately.

To inspect the review site locally, run the following commands after replay.

```sh
python3 -B tools/review_site.py --out /tmp/certimoon_m18_review
for root in deflate_raw_total zlib_deflate_total gzip_deflate_total deflate_fast_total deflate_standard_total; do
  test -s "/tmp/certimoon_m18_review/review/$root.html" || echo "Missing $root"
done
(cd tools && python3 -B -m unittest discover -p '*_test.py')
```

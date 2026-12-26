// The specification always replays from source. Its only inputs are the
// HOL library and the theory extension registry.

///|
using @logic { def, lemma, section, seq, ths, tm, have, arith }

///|
let theory : Ref[@logic.Extension?] = Ref::{ val: None, }

///|
pub fn load() -> Unit raise {
  if theory.val is Some(_) {
    return
  }
  @crc32.load()
  theory.val = Some(
    @logic.extend_theory("compressspec", build, title="RFC 1950, RFC 1951 and RFC 1952"),
  )
}

///|
fn build() -> Unit raise {
  section("Bit positions and little-endian fields (spec_bits.mbt)")
  define_bits()
  section("Canonical Huffman trees (spec_huffman.mbt)")
  define_huffman()
  section("RFC 1951 tables and arithmetic equivalents (spec_deflate.mbt)")
  define_tables()
  section("Reversed output and overlapping matches (spec_copy.mbt)")
  define_copy()
  section("Fixed and dynamic alphabets (spec_deflate.mbt)")
  define_dynamic()
  section("DEFLATE commands and bounded traversal (spec_deflate.mbt)")
  define_commands()
  define_walk()
  section("Adler-32 (spec_adler.mbt)")
  define_adler()
  section("RFC 1950 framing (spec_zlib.mbt)")
  define_zlib()
  define_seeded()
  section("Progress and termination (progress.mbt)")
  prove_progress()
  section("Capacity and overflow witnesses (capacity.mbt)")
  define_witness()
  prove_seed_capacity()
  prove_walk_capacity()
  prove_member_capacity()
  section("Seeded history and raw DEFLATE")
  define_flate()
  define_zlib_dict()
  prove_flate_capacity()
  section("RFC 1952 members and concatenation (spec_gzip.mbt)")
  define_gzip()
  gzip_progress()
  gzip_capacity()
  section("Byte-aligned stored encoding and atomic capacity checks")
  define_store()
  store_lengths()
  store_bit_rules()
  store_bytes_rules()
  store_step_rules()
  store_walk_rules()
  store_framing_fields()
  store_framing_inverse()
  section("Fixed Huffman coding and the bit reservoir")
  fixed_bit_rules()
  fixed_tree_rules()
  fixed_symbols()
  fixed_buckets()
  fixed_command_rules()
  section("Two-span history, overlapping copies and mixed block traversal")
  fixed_overlap()
  fixed_emit_rules()
  fixed_walk_rules()
  fixed_inflate_rules()
  fixed_framing_rules()
  section("Fixed token packets and byte-level round trips")
  fixed_packet_rules()
  fixed_block_rules()
  fixed_composition_rules()
  fixed_pack_rules()
  fixed_flush_rules()
  fixed_wire_rules()
  section("Stored fallback and the output budget")
  fixed_bound_rules()
  section("Canonical dynamic Huffman symbols and transmitted trees")
  dynamic_tree_rules()
  dynamic_header_rules()
  standard_rules()
  section("Streaming encoder schedules and finite progress")
  stream_driver_rules()
  stream_frame_rules()
  stream_finish_rules()
  section("Circular DEFLATE history")
  ring_rules()
  ring_copy_rules()
  section("Raw decoder residuals and exact demand")
  decode_prefixes()
  decode_observations()
  decode_traces()
  decode_schedules()
  section("Framed streaming shifts, Zlib/Gzip composition and concatenation")
  stream_framed_shift()
  stream_framed_specs()
  section("SyncFlush markers, flush schedules and 4 GiB+ ISIZE wraparound")
  stream_sync_rules()
}

///|
pub fn names() -> Array[String] raise {
  load()
  theory.val.unwrap().names()
}

///|
pub fn listing() -> String raise {
  load()
  theory.val.unwrap().listing()
}

///|
pub fn listing_json() -> String raise {
  load()
  theory.val.unwrap().listing_json()
}

///|
pub fn dependencies() -> String raise {
  load()
  theory.val.unwrap().dependencies()
}

///|
fn rw(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.rewrite_tac(ths(ts))
}

///|
fn arw(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.asm_rewrite_tac(ths(ts))
}

///|
fn at(name : String, args : Array[String]) -> @kernel.Thm raise {
  @bool.ispecl(@list.List(args.map(tm)), @logic.thm(name))
}

///|
let bs : String = "List[Word[8]]"

///|
let ns : String = "List[Num]"

///|
/// Define by primitive recursion only. Keep the original equations for
/// rewriting and the review listing, including constructor case splits.
#callsite(autofill(loc))
fn prim(
  name : String,
  eqs : String,
  on~ : String = "num",
  doc~ : String = "",
  loc~ : SourceLoc,
) -> Unit raise {
  let recursion = match on {
    "num" => @nums.thm("num_RECURSION")
    "list" => @ind_types.thm("list_RECURSION")
    "option" => @ind_types.thm("option_RECURSION")
    _ => @logic.thm(on + "_recursion")
  }
  let th = @recursion.new_recursive_definition(recursion)(tm(eqs)) catch {
    e => raise Failure("defining " + name + ": " + e.to_string())
  }
  @logic.record(name, th, kind="definition", doc~, loc~)
}

///|
pub fn thm(name : String) -> @kernel.Thm {
  @logic.thm(name)
}

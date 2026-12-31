// The specification always replays from source. Its only inputs are the
// HOL library and the theory extension registry.

///|
using @logic {section, seq, ths}

///|
using @quote {q, mp_at}

///|
using @proofutil {rw, arw}

///|
let theory : Ref[@logic.Extension?] = Ref::{ val: None, }

///|
pub fn load() -> Unit raise {
  if theory.val is Some(_) {
    return
  }
  @crc32.load()
  theory.val = Some(
    @logic.extend_theory(
      "compressspec",
      build,
      title="RFC 1950, RFC 1951 and RFC 1952",
    ),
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
/// Define by primitive recursion only. Keep the original equations for
/// rewriting and the review listing, including constructor case splits.
#callsite(autofill(loc))
fn prim_q(
  name : String,
  eqs : @quote.Quote,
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
  prim_term(name, recursion, @quote.elab_def_eq(name, eqs), doc~, loc~)
}

///|
pub fn thm(name : String) -> @kernel.Thm {
  @logic.thm(name)
}

///|
/// Keep the free-parameter form used by downstream rewrites. HOL's
/// new_definition universally closes the parameters of a direct equation.
#callsite(autofill(loc))
fn def_term(
  name : String,
  eq : @kernel.Term,
  doc~ : String = "",
  loc~ : SourceLoc,
) -> Unit raise {
  let (params, _) = @basics.strip_forall(eq)
  let th = @bool.genl(params, @bool.spec_all(@drule.new_definition(eq)))
  @pair.the_definitions().val = @pair.the_definitions().val.prepend(th)
  @logic.record(name, th, kind="definition", doc~, loc~)
}

///|
/// The lifter closes each constructor clause independently. Give the
/// recursion rule the same open equations as the quoted specifications.
#callsite(autofill(loc))
fn prim_term(
  name : String,
  recursion : @kernel.Thm,
  eqs : @kernel.Term,
  doc~ : String = "",
  loc~ : SourceLoc,
) -> Unit raise {
  let clauses = @basics.conjuncts(eqs).map(c => @basics.strip_forall(c).1)
  let th = @recursion.new_recursive_definition(recursion)(
    @bool.list_mk_conj(clauses),
  ) catch {
    e => raise Failure("defining " + name + ": " + e.to_string())
  }
  @logic.record(name, th, kind="definition", doc~, loc~)
}

///|
#callsite(autofill(loc))
fn lemma_q(
  name : String,
  stmt : @quote.Quote,
  tac : @tactics.Tactic,
  kind~ : String = "lemma",
  params~ : Array[@kernel.Term] = [],
  doc~ : String = "",
  loc~ : SourceLoc,
) -> @kernel.Thm raise {
  let goal = @quote.elab_term(stmt, ctx=params, expected_ty=@kernel.bool_ty)
  @logic.lemma_term(name, goal, tac, kind~, doc~, loc~)
}

///|
fn arith_q(stmt : @quote.Quote) -> @kernel.Thm raise {
  @int.arith_rule(@quote.elab_term(stmt, expected_ty=@kernel.bool_ty))
}

///|
fn have_q(stmt : @quote.Quote, tac : @tactics.Tactic) -> @tactics.Tactic {
  @quote.have_tac(stmt, tac)
}

///|
#callsite(autofill(loc))
fn def_q(
  name : String,
  eq : @quote.Quote,
  doc~ : String = "",
  loc~ : SourceLoc,
) -> Unit raise {
  def_term(name, @quote.elab_def_eq(name, eq), doc~, loc~)
}

///|
fn exists_q(witness : @quote.Quote) -> @tactics.Tactic {
  @quote.exists_tac(witness)
}

///|
fn with_prop_q(
  stmt : @quote.Quote,
  tac : (@kernel.Term) -> @tactics.Tactic raise?,
) -> @tactics.Tactic {
  g => {
    let prop = @quote.elab_term_in_goal(g, stmt, expected_ty=@kernel.bool_ty)
    tac(prop)(g)
  }
}

///|
fn cases_q(stmt : @quote.Quote) -> @tactics.Tactic {
  with_prop_q(stmt, @class.asm_cases_tac)
}

///|
fn undisch_q(stmt : @quote.Quote) -> @tactics.Tactic {
  with_prop_q(stmt, @tactics.undisch_tac)
}

///|
/// A rewrite built before there is a goal can refer to the theorem's
/// own quantified parameters, as in fixed_ranks(n, x, NIL).
fn inst_q(th : @kernel.Thm, args : Array[@quote.Quote]) -> @kernel.Thm raise {
  let (params, _) = @basics.strip_forall(@kernel.concl(th))
  @quote.inst_thm(th, args, ctx=params.to_array())
}

///|
/// The extension registry owns datatype creation, constructor provenance
/// and the two named rules. Only its type arguments need rendering.
/// Preserve the compact comma spelling inside the DecCont function type.
#callsite(autofill(loc))
fn datatype_term(
  name : String,
  ctors : @list.List[(String, @list.List[@kernel.HolType])],
  doc~ : String = "",
  loc~ : SourceLoc,
) -> Unit raise {
  let signatures = ctors
    .to_array()
    .map(c => {
      let fields = c.1
        .to_array()
        .map(ty => @term_syntax.print_type(ty).replace_all(old=", ", new=","))
      (c.0, fields)
    })
  @logic.datatype(name, signatures, doc~, loc~)
}

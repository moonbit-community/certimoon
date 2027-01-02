///|
using @logic {thm, tm, seq, ths, lemma, def, arith, section, heap, rty}

///|
using @proofutil {
  bs,
  rw,
  arw,
  at,
  zeros_tac,
  values,
}

///|
let theory : Ref[@logic.Extension?] = Ref::{ val: None, }

///|
pub fn load() -> Unit raise {
  if theory.val is Some(_) {
    return
  }
  @compressspec.load()
  theory.val = Some(
    @logic.extend_theory(
      "streamdecodeproof",
      build,
      title="Incremental raw DEFLATE, zlib, and gzip streaming decoder kernels",
    ),
  )
}

///|
fn build() -> Unit raise {
  section("Cells, word bounds, and state layout")
  sd_cell_rules()
  sd_init_rules()
  sd_layout()
  section("Control combinators and memory helpers")
  sd_rank_safety()
  sd_select_rule()
  sd_scan_nul_rules()
  section("Ring buffer emission and resumable bit-fields")
  sd_emit_rules()
  sd_ring_machine()
  sd_match_output()
  sd_literal_output()
  sd_field_rules()
  sd_field_bits()
  sd_field_cursor()
  sd_field_result()
  section("Canonical Huffman search and table construction")
  sd_half_rules()
  sd_table_access()
  sd_symbol_rules()
  sd_code_rows()
  sd_lookup_correct()
  sd_huffman_bits()
  sd_search_rows()
  sd_search_induction()
  sd_depth_rules()
  sd_search_observations()
  sd_symbol_result()
  sd_patch_rules()
  sd_frequency()
  sd_tree_prefix()
  sd_tally_rules()
  sd_range_rules()
  sd_range_words()
  sd_place_rules()
  sd_scatter_rules()
  sd_scatter_step()
  sd_scatter_words()
  sd_build_views()
  sd_build_acceptance()
  sd_build_mark_rules()
  sd_one_code()
  section("Fast root-table and multi-token loop specs")
  sd_fast_root_rules()
  sd_fast_math_rules()
  sd_fl_copy_rules()
  section("Source inline-WAT kernel totals")
  sd_prove_source_kernels()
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
let gen : @tactics.Tactic = @proofutil.gen()

///|
let strip : @tactics.Tactic = @proofutil.strip()

///|
let sd_xs : String = "(xs : \{bs})"

///|
let mod_vars : String = "∀ fs : List[Cl], ∀ tabs : List[(Tab_t,List[V_ref])], ∀ inst : Inst, "

///|
fn word(s : String) -> String {
  "(\{s} : Word[32])"
}

///|
fn sd_beta() -> @equal.Conv {
  @proofutil.beta()
}

///|
fn normal(proof : @kernel.Thm) -> @kernel.Thm raise {
  @equal.conv_rule(sd_beta(), proof)
}

///|
fn parts(t : @kernel.Term) -> Array[@kernel.Term] {
  @basics.strip_comb(t).1.to_array()
}

///|
fn sd_fields(t : @kernel.Thm) -> Array[@kernel.Thm] raise {
  @bool.conjuncts_rule(t).to_array()
}

///|
fn sd_stars() -> Array[@kernel.Thm] {
  ["star_assoc", "star_comm", "star_left_comm"].map(thm)
}

///|
fn sd_witness(names : Array[String]) -> @tactics.Tactic raise {
  seq(names.map(v => @tactics.exists_tac(tm(v))))
}

///|
fn sd_fact(
  name : String,
  args : Array[String],
  tac : @tactics.Tactic,
) -> @tactics.Tactic raise {
  seq([
    @tactics.mp_tac(at(name, args)),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([tac, @tactics.disch_then(t => @tactics.strip_assume_tac(t))]),
    ),
  ])
}

///|
fn region(parts_ : Array[String]) -> String {
  @proofutil.region_parts(parts_)
}

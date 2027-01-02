///|
using @logic {
  heap,
  hprop,
  rty,
  sassn,
  solve,
  subst_vars,
  thm,
  def,
  lemma,
  section,
  seq,
  ths,
  tm,
  have,
  arith,
}

///|
using @proofutil {
  bs,
  zero,
  frame,
  rw,
  arw,
  at,
  specialize,
  gen,
  strip,
  calc,
  asimp,
  both,
  exs,
  take_star,
  val_words_tac,
  beta,
  zeros_tac,
  star_rules,
  i32,
  hol_list,
  values,
  as_word,
  stars,
  cell,
  region,
}

///|
let theory : Ref[@logic.Extension?] = Ref::{ val: None }

///|
pub fn load() -> Unit raise {
  if theory.val is Some(_) {
    return
  }
  @compressspec.load()
  theory.val = Some(
    @logic.extend_theory(
      "deflateproof",
      build,
      title="DEFLATE encoder contracts and instruction proofs",
    ),
  )
}

///|
fn build() -> Unit raise {
  machine_rules()
  select_rule()
  loop_rules()
  output_rules()
  arithmetic_rules()
  header_rules()
  section("Fast fixed Huffman bit-packing and token pricing")
  fast_words()
  fast_groups()
  fast_pack()
  fast_code()
  fast_fields()
  fast_price()
  fast_choice_rules()
  fast_reverse()
  fast_drain()
  fast_reservoir()
  backlog_rules()
  section("Standard canonical Huffman validation and header packing")
  std_shape()
  std_count_rules()
  std_slot()
  std_kraft()
  std_reverse_laws()
  std_assign()
  std_cl_order()
  std_header_counts()
  order_access()
  order_permutation()
  prep_prefix_rules()
  prep_access()
  prep_rfc_rules()
  section("Two-span window reads, LZ77 matching, and dynamic pricing")
  fast_hash()
  fast_candidate()
  fast_reads()
  seed_rules()
  head_rules()
  fast_compare()
  fast_span()
  fast_extend()
  half_rules()
  probe_rules()
  token_rules()
  feed_rules()
  feed_tape()
  term_rules()
  histogram_rules()
  histogram_access()
  slot_rules()
  code_rules()
  code_access()
  pack_bounds()
  std_field_access()
  std_index_rules()
  tariff_rules()
  tariff_reads()
  repeat_rules()
  repeat_read()
  record_rules()
  run_access_rules()
  run_stream_rules()
  check_keep_rules()
  supply_rules()
  writer_access()
  letter_rules()
  preamble_start()
  feed_cases()
  scan_rules()
  tape_rules()
  match_rules()
  literal_arm()
  section("Bounded hash chains, RLE runs, and mixed-block plans")
  chain_access()
  chain_match_rules()
  same_span_rules()
  partition_rules()
  budget_rules()
  route_rules()
  transition_rules()
  route_bound_rules()
  prefix_rules()
  seen_rules()
  pending_rules()
  packet_rules()
  packet_fixed()
  payload_rules()
  align_rules()
  stored_fields_rules()
  stored_transition()
  plan_rules()
  handoff_rules()
  return_rules()
  standard_routes()
  std_plan_rules()
  std_scratch_head()
  rle_array_rules()
  rle_moves()
  merge_unaligned()
  merge_access()
  frequency_rules()
  prove_source()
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
let module_vars : String = "∀ fs : List[Cl], ∀ tabs : List[(Tab_t,List[V_ref])], ∀ inst : Inst, "

///|
let chunk : String = "LENGTH(\{xs})"

///|
let hp : String = "(hp : Word[32])"

///|
let mode : String = "(mode : Word[32])"

///|
let wp : String = "(work : Word[32])"

///|
let workspace_tape : String = "(tape : \{word_list})"

///|
let search_cur : String = "(LENGTH(\{fast_hist})+\{scan_i})"

///|
let search_dist : String = "(\{search_cur}-(from : Num))"

///|
let leaf_weights : String = "(weights : \{word_list})"

///|
let is_end : String = "\{plen} == \{chunk}"

///|
fn use_hypotheses() -> @tactics.Tactic {
  seq([
    @tactics.repeat_tac(@tactics.conj_tac),
    @tactics.first_assum(t => @tactics.accept_tac(t)),
  ])
}

///|
fn build_call_rules() -> Array[@kernel.Thm] raise {
  [
    @equal.gsym(thm("star_assoc")),
    thm("star_pure_r"),
    @class.thm("ETA_AX"),
    @lists.thm("APPEND"),
  ]
}

///|
fn chain_witness(name : String, arity : Int) -> @tactics.Tactic {
  g => {
    for (_, a) in g.0 {
      if @logic.head_name(@kernel.concl(a)) == "star" {
        let value = @basics.find_term(
          t => @logic.args_of(t, name, arity) is Some(_),
          @kernel.concl(a),
        )
        return @tactics.exists_tac(value)(g)
      }
    }
    raise Failure("missing " + name)
  }
}

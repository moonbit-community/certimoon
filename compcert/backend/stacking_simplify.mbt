// CompCert v3.18, backend/Stackingproof.v, simplification of memory chunks.
// See stacking_program.mbt for the license.

///|
fn prove_stacking_simplify() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let params = "∀ chunk : Memory_chunk, ∀ m : Mem, ∀ a : Val, ∀ v : Val, "
  let chunks = cases_on("chunk", "Memory_chunk", "memory_chunk")
  // A byte load omits the boolean normalization, permitting a more
  // defined value. Both versions check exactly the same byte range.
  let bool_load = @tactics.prove(tm((
    #|∀ m : Mem, ∀ a : Val, mem_loadv(Mbool, m, a) ==
    #|  option_map(val_norm_bool, mem_loadv(Mint8unsigned, m, a))
  )), seq([
    gens, cases_on("a", "Val", "val"),
    rw([thm("mem_loadv"), thm("size_chunk"), thm("mem_load_bool_int8_unsigned"), thm("option_map")]),
    @class.cond_cases_tac, kildall_asm_rw([thm("option_map")]),
  ]))
  let projected = @tactics.prove(tm((
    #|∀ result : Option[Val], ∀ v : Val, option_map(val_norm_bool, result) == SOME(v) →
    #|  (∃ v' : Val, result == SOME(v') && val_lessdef(v, v'))
  )), seq([
    gens, cases_on("result", "Option[Val]", "option"),
    rw([thm("option_map"), @ind_types.distinctness("option"), @ind_types.injectivity("option")]),
    op_meson([thm("norm_bool_is_lessdef")]),
  ]))
  lemma("stacking_simplify_load_correct", params + (
    #|mem_loadv(chunk, m, a) == SOME(v) →
    #|(∃ v' : Val, mem_loadv(stacking_simplify_load(chunk), m, a) == SOME(v') && val_lessdef(v, v'))
  ), seq([
    gens, chunks, rw([thm("stacking_simplify_load"), bool_load]),
    @tactics.first(@list.List([
      @tactics.match_accept_tac(projected),
      seq([@tactics.disch_tac, @tactics.exists_tac(tm("(v : Val)")), kildall_asm_rw([thm("val_lessdef_iff")])]),
    ])),
  ]))
  let bool_encode = @tactics.prove(tm("∀ v : Val, encode_val(Mbool, v) == encode_val(Mint8unsigned, v)"),
    seq([
      gens, cases_on("v", "Val", "val"), rw([thm("encode_val"), thm("size_chunk_nat"), thm("size_chunk")]),
    ]))
  // Signed and unsigned stores agree on the encoded bytes and access
  // requirements, including the case in which the store fails.
  let same = @tactics.prove(tm(params +
    "mem_storev(stacking_simplify_store(chunk), m, a, v) == mem_storev(chunk, m, a, v)"), seq([
    gens, chunks, rw([thm("stacking_simplify_store")]), cases_on("a", "Val", "val"),
    rw([thm("mem_storev"), thm("mem_store"), thm("mem_valid_access"), thm("size_chunk"), thm("align_chunk"),
      bool_encode, thm("encode_val_int8_signed_unsigned"), thm("encode_val_int16_signed_unsigned")]),
  ]))
  lemma("stacking_simplify_store_correct", params + (
    #|∀ m' : Mem, mem_storev(chunk, m, a, v) == SOME(m') →
    #|mem_storev(stacking_simplify_store(chunk), m, a, v) == SOME(m')
  ), rw([same]))
  for op in ["load", "store"] {
    let name = "stacking_simplify_" + op
    let destroyed = "destroyed_by_" + op
    lemma(name + "_destroyed", (
      #|∀ chunk : Memory_chunk, ∀ addr : Addressing,
      $|\{destroyed}(\{name}(chunk), addr) == \{destroyed}(chunk, addr)
    ), rw([thm(destroyed)]))
  }
}

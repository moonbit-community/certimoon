// CompCert's common/Events.v (v3.18), observable trace length and
// preservation of allocated blocks by the concrete external operations.

///|
fn prove_external_call_properties() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let abstract_rules = (field : String) => ["external_functions", "inline_assembly"].map(name =>
    @bool.gen_all(@drule.match_mp(thm(field))(@bool.spec_all(thm(name + "_properties")))))
  let ef = "∀ ef : External_function, "
  let runs = "external_call(ef, ge, vargs, m1, t, vres, m2)"
  let trace = [thm("volatile_load_cases"), thm("volatile_store_cases")]
  let _ = lemma(
    "external_call_trace_length", ef + extcall_arguments + "\{runs} → LENGTH(t) <= 1",
    seq([
      gens, split_external_call(), rw(external_sem_cases() + trace),
      strip(), subst_vars(), rw([thm("e0"), @lists.thm("LENGTH")]),
      @tactics.try_tac(arith()), meson(abstract_rules("ec_trace_length")),
    ]),
  )
  let store = lemma(
    "volatile_store_nextblock",
    "∀ ge : Senv, ∀ chunk : Memory_chunk, ∀ m : Mem, ∀ b : Positive, ∀ ofs : Word[64], ∀ v : Val, ∀ t : List[Event], ∀ m' : Mem, volatile_store(ge, chunk, m, b, ofs, v, t, m') → mem_nextblock(m') == mem_nextblock(m)",
    seq([
      rw([thm("volatile_store_cases")]), strip(), subst_vars(), rw([]),
      @tactics.first_assum(h => @tactics.mp_tac(@simp.rewrite_rule(ths([thm("mem_storev")]))(h))),
      @class.cond_cases_tac, asm_rw([@ind_types.distinctness("option")]),
      @tactics.disch_then(h => @tactics.accept_tac(@drule.match_mp(thm("mem_nextblock_store"))(h))),
    ]),
  )
  let vb = thm("mem_valid_block")
  let st = lemma(
    "volatile_store_valid_block",
    "∀ ge : Senv, ∀ chunk : Memory_chunk, ∀ m : Mem, ∀ b : Positive, ∀ ofs : Word[64], ∀ v : Val, ∀ t : List[Event], ∀ m' : Mem, volatile_store(ge, chunk, m, b, ofs, v, t, m') → (∀ b' : Positive, mem_valid_block(m, b') → mem_valid_block(m', b'))",
    seq([gens, @tactics.disch_then(h => rw([vb, @drule.match_mp(store)(h)]))]),
  )
  let _ = lemma(
    "external_call_valid_block", ef + extcall_arguments + "∀ b : Positive, \{runs} → mem_valid_block(m1, b) → mem_valid_block(m2, b)",
    seq([
      gens, split_external_call(), rw(external_sem_cases()), strip(), subst_vars(), asm_rw([]),
      meson([st, thm("mem_valid_block_alloc"), thm("mem_valid_block_free_1"), thm("mem_store_valid_block_1"), thm("mem_storebytes_valid_block_1")] + abstract_rules("ec_valid_block")),
    ]),
  )
}

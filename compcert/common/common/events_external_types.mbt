// CompCert's common/Events.v (v3.18), result typing and allocation
// frontier of external calls, using the selected implementation for
// known builtins and the source contract for opaque external functions.

///|
fn prove_external_call_types() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let run = "external_call(ef, ge, vargs, m1, t, vres, m2)"
  let all = "∀ ef : External_function, " + extcall_arguments
  let zero = "∀ ge : Senv, ∀ chunk : Memory_chunk, ∀ m : Mem, ∀ b : Positive, ∀ ofs : Word[64], ∀ t : List[Event], ∀ v : Val, "
  let read = lemma(
    "volatile_load_xtype", zero + "volatile_load(ge, chunk, m, b, ofs, t, v) → val_has_rettype(v, xtype_of_chunk(chunk))",
    seq([
      rw([thm("volatile_load_cases")]), strip(), subst_vars(), rw([thm("load_result_xtype")]),
      meson([thm("mem_loadv_load"), thm("mem_load_xtype")]),
    ]),
  )
  let abstract_rules = ["external_functions", "inline_assembly"].map(name =>
    @bool.gen_all(@drule.match_mp(thm("ec_well_typed"))(@bool.spec_all(thm(name + "_properties")))))
  let typed = lemma(
    "external_call_well_typed_gen", all + "\{run} → val_has_rettype(vres, sig_res(ef_sig(ef)))",
    seq([
      gens, split_external_call(), rw(external_sem_cases() + [thm("ef_sig"), thm("sig_res")]),
      strip(), subst_vars(),
      @tactics.try_tac(seq([@tactics.first_assum(h => @tactics.assume_tac(@drule.match_mp(thm("lookup_builtin_function_sig"))(h))), asm_rw([])])),
      @tactics.first(@list.List([
        meson([thm("builtin_function_sem_type"), read, thm("eventval_match_type"), thm("has_inj_type")] + abstract_rules),
        rw([thm("val_has_rettype"), thm("archi_ptr64")]),
      ])),
    ]),
  )
  let _ = lemma(
    "external_call_well_typed", all + "\{run} → val_has_type(vres, proj_sig_res(ef_sig(ef)))",
    seq([rw([thm("proj_sig_res")]), meson([typed, thm("has_proj_xtype")])]),
  )
  let next = lemma(
    "mem_valid_blocks_nextblock",
    "∀ m1 : Mem, ∀ m2 : Mem, (∀ b : Positive, mem_valid_block(m1, b) → mem_valid_block(m2, b)) → ple(mem_nextblock(m1), mem_nextblock(m2))",
    seq([
      gens, @tactics.disch_then(h => @tactics.mp_tac(@bool.ispec(tm("mem_nextblock((m2 : Mem))"), h))),
      rw([thm("mem_valid_block"), thm("plt"), thm("ple")]), arith(),
    ]),
  )
  let _ = lemma(
    "external_call_nextblock", all + "\{run} → ple(mem_nextblock(m1), mem_nextblock(m2))",
    meson([next, thm("external_call_valid_block")]),
  )
}

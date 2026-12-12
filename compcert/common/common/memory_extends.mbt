// CompCert's common/Memory.v (v3.18), section Memory extensions.
// The Prop record extends' and its public alias are one predicate.
// The identity injection preserves the block and translates by zero.
// The read and permission lemmas below specialize generic injections;
// the update lemmas use their respective generic update results.

///|
fn define_memory_extends() -> Unit raise {
  let _ = def(
    "mem_extends",
    "∀ m1 : Mem, ∀ m2 : Mem, mem_extends(m1, m2) == (mem_nextblock(m1) == mem_nextblock(m2) && mem_mem_inj(inject_id, m1, m2) && (∀ b : Positive, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, mem_perm(m2, b, ofs, k, p) → mem_perm(m1, b, ofs, k, p) || !mem_perm(m1, b, ofs, Max, Nonempty)))",
  )
}

///|
/// A generic injection theorem with both blocks set to b, f to inject_id
/// and delta to zero. Keep the remaining parameters universally quantified.
fn identity_injection(th : @kernel.Thm) -> @kernel.Thm raise {
  let b = tm("(b : Positive)")
  let specialized = @kernel.inst_rule(@list.List([
    (b, tm("(b1 : Positive)")), (b, tm("(b2 : Positive)")),
    (tm("inject_id"), tm("(f : \{injection_type})")),
    (tm("int_of_num(0)"), tm("(delta : Int)")),
  ]), @bool.spec_all(th))
  @bool.gen_all(@simp.rewrite_rule(ths([thm("inject_id"), @int.thm("INT_ADD_RID"), thm("val_inject_id")]))(specialized))
}

///|
fn prove_memory_extends() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ext = thm("mem_extends")
  let mm = "∀ m1 : Mem, ∀ m2 : Mem, "
  let args = "∀ b : Positive, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, "
  let h = "mem_extends(m1, m2) → "
  let project = (pick : (@kernel.Thm) -> @kernel.Thm raise) => seq([
    gens, rw([ext]), @tactics.disch_then(q => @tactics.accept_tac(pick(q))),
  ])
  let next = lemma("mem_mext_next", mm + h + "mem_nextblock(m1) == mem_nextblock(m2)", project(@bool.conjunct1))
  let inj = lemma("mem_mext_inj", mm + h + "mem_mem_inj(inject_id, m1, m2)", project(q => @bool.conjunct1(@bool.conjunct2(q))))
  let inv = lemma("mem_mext_perm_inv", mm + h + "(\{args}mem_perm(m2, b, ofs, k, p) → mem_perm(m1, b, ofs, k, p) || !mem_perm(m1, b, ofs, Max, Nonempty))", project(q => @bool.conjunct2(@bool.conjunct2(q))))
  let _ = lemma(
    "mem_extends_refl",
    "∀ m : Mem, mem_extends(m, m)",
    seq([
      rw([ext, thm("mem_mem_inj"), thm("inject_id"), @ind_types.injectivity("option"), @pair.thm("PAIR_EQ")]),
      strip(), subst_vars(),
      asm_rw([@int.thm("INT_ADD_RID"), @int.integer_rule(tm("∀ n : Int, divides(n, int_of_num(0))")), @equal.gsym(thm("memval_lessdef")), thm("memval_lessdef_refl")]),
    ]),
  )
  let load = lemma(
    "mem_load_extends",
    "∀ chunk : Memory_chunk, " + mm + "∀ b : Positive, ∀ ofs : Int, ∀ v1 : Val, " + h + "mem_load(chunk, m1, b, ofs) == SOME(v1) → (∃ v2 : Val, mem_load(chunk, m2, b, ofs) == SOME(v2) && val_lessdef(v1, v2))",
    meson([inj, identity_injection(thm("mem_load_inj"))]),
  )
  let loadv = thm("mem_loadv")
  let _ = lemma(
    "mem_loadv_extends",
    "∀ chunk : Memory_chunk, " + mm + "∀ addr1 : Val, ∀ addr2 : Val, ∀ v1 : Val, " + h + "mem_loadv(chunk, m1, addr1) == SOME(v1) → val_lessdef(addr1, addr2) → (∃ v2 : Val, mem_loadv(chunk, m2, addr2) == SOME(v2) && val_lessdef(v1, v2))",
    seq([
      gens, @tactics.disch_tac,
      @tactics.struct_cases_tac(@bool.ispec(tm("(addr1 : Val)"), @ind_types.cases("val"))),
      rw([loadv, thm("val_lessdef_iff"), @ind_types.distinctness("option"), @equal.gsym(@ind_types.distinctness("val"))]),
      @class.cond_cases_tac, rw([@ind_types.distinctness("option")]),
      @tactics.disch_tac, @tactics.disch_then(q => @tactics.subst1_tac(@equal.sym(q))),
      asm_rw([]), meson([@simp.rewrite_rule(ths([thm("val_lessdef_iff")]))(load)]),
    ]),
  )
  let bytes_id = @tactics.prove(
    tm("((x : Memval) => (y : Memval) => memval_inject(inject_id, x, y)) == memval_lessdef"),
    rw([@class.thm("FUN_EQ_THM"), thm("memval_lessdef")]),
  )
  let _ = lemma(
    "mem_loadbytes_extends",
    mm + "∀ b : Positive, ∀ ofs : Int, ∀ len : Int, ∀ bytes1 : List[Memval], " + h + "mem_loadbytes(m1, b, ofs, len) == SOME(bytes1) → (∃ bytes2 : List[Memval], mem_loadbytes(m2, b, ofs, len) == SOME(bytes2) && list_forall2(memval_lessdef, bytes1, bytes2))",
    meson([inj, @simp.rewrite_rule(ths([bytes_id]))(identity_injection(thm("mem_loadbytes_inj")))]),
  )
  let _ = lemma(
    "mem_valid_block_extends",
    mm + "∀ b : Positive, " + h + "mem_valid_block(m1, b) == mem_valid_block(m2, b)",
    seq([gens, @tactics.disch_then(q => rw([thm("mem_valid_block"), @drule.match_mp(next)(q)]))]),
  )
  let perm = lemma(
    "mem_perm_extends",
    mm + args + h + "mem_perm(m1, b, ofs, k, p) → mem_perm(m2, b, ofs, k, p)",
    meson([inj, identity_injection(thm("mem_perm_inj"))]),
  )
  let _ = lemma(
    "mem_perm_extends_inv",
    mm + args + h + "mem_perm(m2, b, ofs, k, p) → mem_perm(m1, b, ofs, k, p) || !mem_perm(m1, b, ofs, Max, Nonempty)",
    meson([inv]),
  )
  let _ = lemma(
    "mem_valid_access_extends",
    mm + "∀ chunk : Memory_chunk, ∀ b : Positive, ∀ ofs : Int, ∀ p : Permission, " + h + "mem_valid_access(m1, chunk, b, ofs, p) → mem_valid_access(m2, chunk, b, ofs, p)",
    meson([inj, identity_injection(thm("mem_valid_access_inj"))]),
  )
  let vp = lemma(
    "mem_valid_pointer_extends",
    mm + "∀ b : Positive, ∀ ofs : Int, " + h + "mem_valid_pointer(m1, b, ofs) → mem_valid_pointer(m2, b, ofs)",
    seq([rw([thm("mem_valid_pointer")]), meson([perm])]),
  )
  let _ = lemma(
    "mem_weak_valid_pointer_extends",
    mm + "∀ b : Positive, ∀ ofs : Int, " + h + "mem_weak_valid_pointer(m1, b, ofs) → mem_weak_valid_pointer(m2, b, ofs)",
    seq([rw([thm("mem_weak_valid_pointer")]), meson([vp])]),
  )
}

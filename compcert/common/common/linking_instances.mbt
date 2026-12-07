// CompCert's common/Linking.v (v3.18), the concrete Linker instances
// used by RTL programs. Coq's unit and tt are HOL's Unit and one.
// The mixed link_fundef arms test that the external function has the
// EF_external constructor. The other external kinds cannot supply an
// internal definition.

///|
fn define_linking_instances() -> Unit raise {
  let ext = "(∃ id : List[Char], ∃ sg : Signature, ef == EF_external(id, sg))"
  let _ = def(
    "link_fundef",
    "∀ fd1 : Fundef[A], ∀ fd2 : Fundef[A], link_fundef(fd1, fd2) == (match (fd1, fd2) { (Internal(f), Internal(g)) => NONE; (External(e1), External(e2)) => (if e1 == e2 { SOME(External(e1)) } else { NONE }); (Internal(f), External(ef)) => (if \{ext} { SOME(Internal(f)) } else { NONE }); (External(ef), Internal(f)) => (if \{ext} { SOME(Internal(f)) } else { NONE }) })",
  )
  let _ = def(
    "linker_fundef",
    "(linker_fundef : Linker[Fundef[A]]) == mk_linker((link_fundef, linkorder_fundef))",
  )
  let _ = def(
    "linker_unit",
    "(linker_unit : Linker[Unit]) == mk_linker((((x : Unit) => (y : Unit) => SOME(one)), ((x : Unit) => (y : Unit) => T)))",
  )
}

///|
fn prove_linking_instances() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let rules = thm("linkorder_fundef_rules")
  let inj = @ind_types.injectivity("fundef")
  let distinct = @ind_types.distinctness("fundef")
  let trans = lemma(
    "linkorder_fundef_trans",
    "∀ x : Fundef[A], ∀ y : Fundef[A], ∀ z : Fundef[A], linkorder_fundef(x, y) → linkorder_fundef(y, z) → linkorder_fundef(x, z)",
    seq([
      gens, @tactics.disch_then(h => @tactics.strip_assume_tac(@decl.once_rewrite_rule(ths([thm("linkorder_fundef_cases")]))(h))),
      subst_vars(), @tactics.disch_then(h => @tactics.strip_assume_tac(@decl.once_rewrite_rule(ths([thm("linkorder_fundef_cases")]))(h))),
      subst_vars(), asm_rw([distinct, inj]), meson([rules, distinct]),
    ]),
  )
  let upper = lemma(
    "link_fundef_linkorder",
    "∀ x : Fundef[A], ∀ y : Fundef[A], ∀ z : Fundef[A], link_fundef(x, y) == SOME(z) → linkorder_fundef(x, z) && linkorder_fundef(y, z)",
    seq([
      gens, @tactics.struct_cases_tac(@bool.ispec(tm("(x : Fundef[A])"), @ind_types.cases("fundef"))),
      @tactics.struct_cases_tac(@bool.ispec(tm("(y : Fundef[A])"), @ind_types.cases("fundef"))),
      rw([thm("link_fundef"), @ind_types.distinctness("option")]),
      @class.cond_cases_tac, asm_rw([@ind_types.distinctness("option"), @ind_types.injectivity("option")]),
      strip(), subst_vars(), @tactics.repeat_tac(@tactics.first_x_assum(h => @tactics.choose_tac(h))),
      subst_vars(), rw([rules]),
    ]),
  )
  let wf = lemma(
    "linker_fundef_wf",
    "linker_wf(((link_fundef : (Fundef[A], Fundef[A]) -> Option[Fundef[A]]), linkorder_fundef))",
    seq([rw([thm("linker_wf"), @pair.thm("FST"), @pair.thm("SND")]), meson([rules, trans, upper])]),
  )
  let uwf = lemma(
    "linker_unit_wf",
    "linker_wf((((x : Unit) => (y : Unit) => SOME(one)), ((x : Unit) => (y : Unit) => T)))",
    rw([thm("linker_wf"), @pair.thm("FST"), @pair.thm("SND")]),
  )
  let repr = @bool.conjunct2(thm("linker_tybij"))
  let get = (valid : @kernel.Thm, defn : @kernel.Thm) => rw([
    thm("link"), thm("linkorder"), defn, @kernel.eq_mp(@bool.ispec(@kernel.rand(@kernel.concl(valid)), repr), valid),
    @pair.thm("FST"), @pair.thm("SND"),
  ])
  let _ = lemma(
    "linker_fundef_fields",
    "∀ x : Fundef[A], ∀ y : Fundef[A], link(linker_fundef, x, y) == link_fundef(x, y) && (linkorder(linker_fundef, x, y) == linkorder_fundef(x, y))",
    get(wf, thm("linker_fundef")),
  )
  let _ = lemma(
    "linker_unit_fields",
    "∀ x : Unit, ∀ y : Unit, link(linker_unit, x, y) == SOME(one) && linkorder(linker_unit, x, y)",
    get(uwf, thm("linker_unit")),
  )
}

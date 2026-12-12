// CompCert's common/Events.v (v3.18), validity and determinism of
// event observations. The two partial conversions identify the witnesses
// used by Coq's inversion proofs; pointer observations use the two
// directions of Senv's symbol table.

///|
fn define_event_observation() -> Unit raise {
  let _ = def(
    "eventval_to_val",
    "∀ ge : Senv, ∀ ev : Eventval, eventval_to_val(ge, ev) == (match ev { EVint(n) => SOME(Vint(n)); EVlong(n) => SOME(Vlong(n)); EVfloat(f) => SOME(Vfloat(f)); EVsingle(f) => SOME(Vsingle(f)); EVptr_global(id, ofs) => (match senv_find_symbol(ge, id) { SOME(b) => SOME(Vptr(b, ofs)); NONE => NONE }) })",
  )
  let _ = def(
    "eventval_of_val",
    "∀ ge : Senv, ∀ v : Val, eventval_of_val(ge, v) == (match v { Vundef => NONE; Vint(n) => SOME(EVint(n)); Vlong(n) => SOME(EVlong(n)); Vfloat(f) => SOME(EVfloat(f)); Vsingle(f) => SOME(EVsingle(f)); Vptr(b, ofs) => (match senv_invert_symbol(ge, b) { SOME(id) => SOME(EVptr_global(id, ofs)); NONE => NONE }) })",
  )
}

///|
fn prove_event_observation() -> Unit raise {
  let ge = "∀ ge : Senv, "
  let obs = "∀ ev : Eventval, ∀ ty : Typ, ∀ v : Val, eventval_match(ge, ev, ty, v) → "
  let cases = thm("eventval_match_cases")
  let rules = thm("eventval_match_rules")
  let inj = @ind_types.injectivity("option")
  let eq = (op : String, extra : Array[@kernel.Thm]) => seq([
    rw([cases]), strip(), subst_vars(), asm_simp([thm(op)] + extra),
  ])
  let to_val = lemma("eventval_match_to_val", ge + obs + "eventval_to_val(ge, ev) == SOME(v)", eq("eventval_to_val", []))
  let from_val = lemma("eventval_match_of_val", ge + obs + "eventval_of_val(ge, v) == SOME(ev)",
    seq([eq("eventval_of_val", []), @tactics.first_assum(h => rw([@drule.match_mp(thm("senv_find_invert_symbol"))(h)]))]))
  let _ = lemma("eventval_match_determ_1", ge + "∀ ev : Eventval, ∀ ty : Typ, ∀ v1 : Val, ∀ v2 : Val, eventval_match(ge, ev, ty, v1) → eventval_match(ge, ev, ty, v2) → v1 == v2", meson([to_val, inj]))
  let _ = lemma("eventval_match_determ_2", ge + "∀ ev1 : Eventval, ∀ ev2 : Eventval, ∀ ty : Typ, ∀ v : Val, eventval_match(ge, ev1, ty, v) → eventval_match(ge, ev2, ty, v) → ev1 == ev2", meson([from_val, inj]))
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let complete = lemma(
    "eventval_valid_match",
    ge + "∀ ev : Eventval, eventval_valid(ge, ev) → (∃ v : Val, eventval_match(ge, ev, eventval_type(ev), v))",
    seq([gens, @tactics.struct_cases_tac(@bool.ispec(tm("(ev : Eventval)"), @ind_types.cases("eventval"))),
      rw([thm("eventval_valid"), thm("eventval_type")]), meson([rules, thm("senv_public_symbol_exists")])]),
  )
  let _ = lemma(
    "eventval_match_receptive",
    ge + "∀ ev1 : Eventval, ∀ ty : Typ, ∀ v1 : Val, ∀ ev2 : Eventval, eventval_match(ge, ev1, ty, v1) → eventval_valid(ge, ev1) → eventval_valid(ge, ev2) → eventval_type(ev1) == eventval_type(ev2) → (∃ v2 : Val, eventval_match(ge, ev2, ty, v2))",
    meson([thm("eventval_match_type_eq"), complete]),
  )
  let _ = lemma(
    "eventval_match_lessdef",
    ge + "∀ ev : Eventval, ∀ ty : Typ, ∀ v1 : Val, ∀ v2 : Val, eventval_match(ge, ev, ty, v1) → val_lessdef(v1, v2) → eventval_match(ge, ev, ty, v2)",
    seq([rw([thm("val_lessdef_iff")]), strip(), subst_vars(), asm_rw([]),
      @tactics.first_assum(h => @tactics.mp_tac(@simp.rewrite_rule(ths([cases, @ind_types.distinctness("val"), @equal.gsym(@ind_types.distinctness("val"))]))(h))), rw([])]),
  )
}

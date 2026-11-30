// CompCert's common/Smallstep.v (v3.18), finite reflexive-transitive and
// transitive closures. The environment and state are HOL type parameters.
// Each constructor uses eapp directly for the resulting trace, eliminating
// the equality witness in Coq's introduction rules. The public lemmas
// retain that explicit trace argument. The slice uses one-step inclusion,
// inversion and trace concatenation. The three/four-step convenience
// lemmas, specialized induction principles and step-counted starN have no
// callers here. Infinite executions belong to the later coinductive phase.

///|
let ss_trace : String = "List[Event]"

///|
let ss_transition : String = "(G, S, List[Event], S) -> Bool"

///|
fn define_smallstep_closures() -> Unit raise {
  let ty = "(\{ss_transition}, G, S, \{ss_trace}, S) -> Bool"
  let step = "step(ge, s1, t1, s2)"
  let rest = "smallstep_star(step, ge, s2, t2, s3)"
  let _ = def("smallstep_nostep",
    "∀ step : \{ss_transition}, ∀ ge : G, ∀ s : S, smallstep_nostep(step, ge, s) == (∀ t : \{ss_trace}, ∀ s' : S, !step(ge, s, t, s'))")
  let _ = inductive("smallstep_star", [("smallstep_star", ty)], [
    "smallstep_star(step, ge, s, e0, s)",
    "\{step} && \{rest} → smallstep_star(step, ge, s1, eapp(t1, t2), s3)",
  ])
  let _ = inductive("smallstep_plus", [("smallstep_plus", ty)], [
    "\{step} && \{rest} → smallstep_plus(step, ge, s1, eapp(t1, t2), s3)",
  ])
}

///|
fn prove_smallstep_closures() -> Unit raise {
  let env = "∀ step : \{ss_transition}, ∀ ge : G, "
  let a = env + "∀ s1 : S, ∀ t : \{ss_trace}, ∀ s2 : S, "
  let b = env + "∀ s1 : S, ∀ t1 : \{ss_trace}, ∀ s2 : S, ∀ t2 : \{ss_trace}, ∀ s3 : S, ∀ t : \{ss_trace}, "
  let star = "smallstep_star(step, ge, "
  let plus = "smallstep_plus(step, ge, "
  let step = "step(ge, "
  let rule = thm("smallstep_star_rules")
  let plus_rule = thm("smallstep_plus_rules")
  let empty = thm("E0_right")
  let refl = lemma("smallstep_star_refl", env + "∀ s : S, \{star}s, e0, s)", meson([@bool.conjunct1(rule)]))
  let left = lemma("smallstep_star_left", b + "\{step}s1, t1, s2) → \{star}s2, t2, s3) → t == eapp(t1, t2) → \{star}s1, t, s3)", meson([@bool.conjunct2(rule)]))
  let plus_left = lemma("smallstep_plus_left", b + "\{step}s1, t1, s2) → \{star}s2, t2, s3) → t == eapp(t1, t2) → \{plus}s1, t, s3)", meson([plus_rule]))
  let one = lemma("smallstep_star_one", a + "\{step}s1, t, s2) → \{star}s1, t, s2)", meson([left, refl, empty]))
  let p_one = lemma("smallstep_plus_one", a + "\{step}s1, t, s2) → \{plus}s1, t, s2)", meson([plus_left, refl, empty]))
  for entry in [("smallstep_star", star, left), ("smallstep_plus", plus, plus_left)] {
    let (name, op, first) = entry
    let _ = lemma(name + "_two", b + "\{step}s1, t1, s2) → \{step}s2, t2, s3) → t == eapp(t1, t2) → \{op}s1, t, s3)", meson([first, one]))
  }
  let as_star = lemma("smallstep_plus_star", a + "\{plus}s1, t, s2) → \{star}s1, t, s2)",
    seq([@decl.match_mp_tac(thm("smallstep_plus_induct")), meson([rule])]))
  let cat = lemma(
    "smallstep_star_append",
    env + "∀ s1 : S, ∀ t1 : \{ss_trace}, ∀ s2 : S, \{star}s1, t1, s2) → (∀ t2 : \{ss_trace}, ∀ s3 : S, \{star}s2, t2, s3) → \{star}s1, eapp(t1, t2), s3))",
    seq([@decl.match_mp_tac(thm("smallstep_star_induct")), rw([thm("E0_left"), thm("Eapp_assoc")]), meson([@bool.conjunct2(rule)])]),
  )
  let trans = lemma("smallstep_star_trans",
    env + "∀ s1 : S, ∀ t1 : \{ss_trace}, ∀ s2 : S, \{star}s1, t1, s2) → (∀ t2 : \{ss_trace}, ∀ s3 : S, ∀ t : \{ss_trace}, \{star}s2, t2, s3) → t == eapp(t1, t2) → \{star}s1, t, s3))", meson([cat]))
  let _ = lemma("smallstep_star_right", b + "\{star}s1, t1, s2) → \{step}s2, t2, s3) → t == eapp(t1, t2) → \{star}s1, t, s3)", meson([trans, one]))
  let inv = lemma("smallstep_star_inv", a + "\{star}s1, t, s2) → (s2 == s1 && t == e0) || \{plus}s1, t, s2)",
    seq([@tactics.repeat_tac(@tactics.gen_tac), @decl.once_rewrite_tac(ths([thm("smallstep_star_cases")])), strip(), subst_vars(), asm_rw([]), meson([plus_rule])]))
  let p_cat = lemma("smallstep_plus_append",
    env + "∀ s1 : S, ∀ t1 : \{ss_trace}, ∀ s2 : S, \{plus}s1, t1, s2) → (∀ t2 : \{ss_trace}, ∀ s3 : S, \{star}s2, t2, s3) → \{plus}s1, eapp(t1, t2), s3))",
    seq([@decl.match_mp_tac(thm("smallstep_plus_induct")), rw([thm("Eapp_assoc")]), meson([plus_rule, cat])]))
  let p_trans = lemma("smallstep_plus_star_trans", b + "\{plus}s1, t1, s2) → \{star}s2, t2, s3) → t == eapp(t1, t2) → \{plus}s1, t, s3)", meson([p_cat]))
  let sp_trans = lemma("smallstep_star_plus_trans", b + "\{star}s1, t1, s2) → \{plus}s2, t2, s3) → t == eapp(t1, t2) → \{plus}s1, t, s3)",
    seq([@tactics.repeat_tac(@tactics.gen_tac), @tactics.disch_then(h => @tactics.strip_assume_tac(@decl.match_mp(inv)(h))), subst_vars(), rw([thm("E0_left")]), meson([p_trans, as_star])]))
  let _ = lemma("smallstep_plus_trans", b + "\{plus}s1, t1, s2) → \{plus}s2, t2, s3) → t == eapp(t1, t2) → \{plus}s1, t, s3)", meson([p_trans, as_star]))
  let _ = lemma("smallstep_plus_right", b + "\{star}s1, t1, s2) → \{step}s2, t2, s3) → t == eapp(t1, t2) → \{plus}s1, t, s3)", meson([sp_trans, p_one]))
}

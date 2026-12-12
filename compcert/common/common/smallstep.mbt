// CompCert's common/Smallstep.v (v3.18), finite reflexive-transitive and
// transitive closures. The environment and state are HOL type parameters.
// Each constructor uses eapp directly for the resulting trace, eliminating
// the equality witness in Coq's introduction rules. The public lemmas
// retain that explicit trace argument. The slice uses one-step inclusion,
// inversion and trace concatenation. The three/four-step convenience
// lemmas, specialized induction principles and step-counted starN have no
// callers here. Infinite executions belong to the later coinductive phase.
//
// Not ported (this list covers all of Smallstep.v, whose port spans the
// smallstep*.mbt files):
// - Unused by the slice: star_three, star_four, star_E0_ind, plus_three,
//   plus_four, plus_left', plus_right', plus_inv, plus_ind2, plus_E0_ind,
//   starN_star, star_starN.
// - Infinite executions, deferred to the coinductive phase
//   (compcert/PLAN.md): star_forever, forever_N_inv, forever_N_forever,
//   forever_plus_inv, forever_plus_forever, forever_silent_N_inv,
//   forever_silent_N_forever, star_forever_reactive,
//   simulation_forever_silent, simulation_forever_reactive. The finite
//   lemmas of their section SIMULATION_SEQUENCES, simulation_star and
//   simulation_plus, are not ported either: nothing in the slice uses
//   them.
// - Forward simulations beyond the four diagrams, unused by Renumber:
//   eventually_one, eventually_trans, eventually_implies,
//   eventually_and_invariant, fsim_simulation',
//   forward_simulation_eventually, forward_simulation_eventually_plus,
//   forward_simulation_eventually_star_wf,
//   forward_simulation_eventually_star, compose_forward_simulations.
// - Further determinacy lemmas (the record and its fields are ported): sd_determ_1, sd_determ_2, sd_determ_3, star_determinacy,
//   star_match_eventually, forward_simulation_determ,
//   forward_simulation_determ_star, forward_simulation_determ_plus,
//   forward_simulation_determ_one.
// - Backward simulations and the conversions to them, which the slice
//   does not need (its result is a forward simulation): star_safe,
//   bsim_simulation', backward_simulation_plus, bsim_E0_star, bsim_safe,
//   bsim_E0_plus, star_non_E0_split, bb_match_at, bb_simulation_base,
//   bb_simulation, compose_backward_simulation, f2b_progress,
//   fsim_simulation_not_E0, silent_or_not_silent, not_silent_length,
//   f2b_determinacy_inv, f2b_determinacy_star, wf_f2b_order,
//   f2b_match_after', f2b_simulation_step, forward_to_backward_simulation,
//   star_non_E0_split', ffs_simulation, factor_forward_simulation,
//   fbs_simulation, fbs_progress, factor_backward_simulation,
//   atomic_receptive.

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
    seq([@tactics.match_mp_tac(thm("smallstep_plus_induct")), meson([rule])]))
  let cat = lemma(
    "smallstep_star_append",
    env + "∀ s1 : S, ∀ t1 : \{ss_trace}, ∀ s2 : S, \{star}s1, t1, s2) → (∀ t2 : \{ss_trace}, ∀ s3 : S, \{star}s2, t2, s3) → \{star}s1, eapp(t1, t2), s3))",
    seq([@tactics.match_mp_tac(thm("smallstep_star_induct")), rw([thm("E0_left"), thm("Eapp_assoc")]), meson([@bool.conjunct2(rule)])]),
  )
  let trans = lemma("smallstep_star_trans",
    env + "∀ s1 : S, ∀ t1 : \{ss_trace}, ∀ s2 : S, \{star}s1, t1, s2) → (∀ t2 : \{ss_trace}, ∀ s3 : S, ∀ t : \{ss_trace}, \{star}s2, t2, s3) → t == eapp(t1, t2) → \{star}s1, t, s3))", meson([cat]))
  let _ = lemma("smallstep_star_right", b + "\{star}s1, t1, s2) → \{step}s2, t2, s3) → t == eapp(t1, t2) → \{star}s1, t, s3)", meson([trans, one]))
  let inv = lemma("smallstep_star_inv", a + "\{star}s1, t, s2) → (s2 == s1 && t == e0) || \{plus}s1, t, s2)",
    seq([@tactics.repeat_tac(@tactics.gen_tac), @simp.once_rewrite_tac(ths([thm("smallstep_star_cases")])), strip(), subst_vars(), asm_rw([]), meson([plus_rule])]))
  let p_cat = lemma("smallstep_plus_append",
    env + "∀ s1 : S, ∀ t1 : \{ss_trace}, ∀ s2 : S, \{plus}s1, t1, s2) → (∀ t2 : \{ss_trace}, ∀ s3 : S, \{star}s2, t2, s3) → \{plus}s1, eapp(t1, t2), s3))",
    seq([@tactics.match_mp_tac(thm("smallstep_plus_induct")), rw([thm("Eapp_assoc")]), meson([plus_rule, cat])]))
  let p_trans = lemma("smallstep_plus_star_trans", b + "\{plus}s1, t1, s2) → \{star}s2, t2, s3) → t == eapp(t1, t2) → \{plus}s1, t, s3)", meson([p_cat]))
  let sp_trans = lemma("smallstep_star_plus_trans", b + "\{star}s1, t1, s2) → \{plus}s2, t2, s3) → t == eapp(t1, t2) → \{plus}s1, t, s3)",
    seq([@tactics.repeat_tac(@tactics.gen_tac), @tactics.disch_then(h => @tactics.strip_assume_tac(@drule.match_mp(inv)(h))), subst_vars(), rw([thm("E0_left")]), meson([p_trans, as_star])]))
  let _ = lemma("smallstep_plus_trans", b + "\{plus}s1, t1, s2) → \{plus}s2, t2, s3) → t == eapp(t1, t2) → \{plus}s1, t, s3)", meson([p_trans, as_star]))
  let _ = lemma("smallstep_plus_right", b + "\{star}s1, t1, s2) → \{step}s2, t2, s3) → t == eapp(t1, t2) → \{plus}s1, t, s3)", meson([sp_trans, p_one]))
}

///|
fn define_smallstep_determinate() -> Unit raise {
  let lang = "∀ l : Semantics[S, G], "
  let fields = [
    (
      "smallstep_sd_determ",
      (
        #|∀ s : S, ∀ t1 : List[Event], ∀ s1 : S, ∀ t2 : List[Event], ∀ s2 : S,
        #|smallstep_run(l, s, t1, s1) → smallstep_run(l, s, t2, s2) →
        #|match_traces(smallstep_symbolenv(l), t1, t2) && (t1 == t2 → s1 == s2)
      ),
    ),
    ("smallstep_sd_traces", "smallstep_single_events(l)"),
    (
      "smallstep_sd_initial_determ",
      (
        #|∀ s1 : S, ∀ s2 : S,
        #|smallstep_initial_state(l, s1) → smallstep_initial_state(l, s2) → s1 == s2
      ),
    ),
    (
      "smallstep_sd_final_nostep",
      (
        #|∀ s : S, ∀ r : Word[32], smallstep_final_state(l, s, r) →
        #|smallstep_nostep(smallstep_step(l), smallstep_globalenv(l), s)
      ),
    ),
    (
      "smallstep_sd_final_determ",
      (
        #|∀ s : S, ∀ r1 : Word[32], ∀ r2 : Word[32],
        #|smallstep_final_state(l, s, r1) → smallstep_final_state(l, s, r2) → r1 == r2
      ),
    ),
  ]
  let _ = def(
    "smallstep_determinate",
    lang + "smallstep_determinate(l) == (" + fields.map(f => "(" + f.1 + ")").join(" && ") + ")",
  )
  for (name, statement) in fields {
    let _ = lemma(
      name,
      lang + "smallstep_determinate(l) → (" + statement + ")",
      seq([rw([thm("smallstep_determinate")]), meson([])]),
    )
  }
}

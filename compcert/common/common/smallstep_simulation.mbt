// CompCert's common/Smallstep.v (v3.18), transition semantics and forward
// simulation diagrams. State and global-environment types parameterize the
// HOL record. Initial states, final results, traces and public symbols use
// exactly the fields of Semantics_gen. smallstep_run and its two closures
// implement CompCert's Step, Star and Plus notations.
//
// HOL quantifies over values of an index type in fsim_properties. The
// two-semantics predicate uses lists of visited source/trace/target triples
// for the index carrier. For the diagrams a singleton list can encode any
// source state; the stuttering order is pulled back along that projection.

///|
let ss_languages : String = "∀ l1 : Semantics[S, G], ∀ l2 : Semantics[T, H], "

///|
let ss_history : String = "List[(S, (List[Event], T))]"

///|
let ss_public : String = "(∀ id : Positive, senv_public_symbol(smallstep_symbolenv(l2), id) == senv_public_symbol(smallstep_symbolenv(l1), id))"

///|
let ss_initial : String = "(∀ s1 : S, smallstep_initial_state(l1, s1) → (∃ s2 : T, smallstep_initial_state(l2, s2) && rel(s1, s2)))"

///|
let ss_final : String = "(∀ s1 : S, ∀ s2 : T, ∀ r : Word[32], rel(s1, s2) → smallstep_final_state(l1, s1, r) → smallstep_final_state(l2, s2, r))"

///|
let ss_match_step : String = "∀ s1 : S, ∀ t : List[Event], ∀ s1' : S, smallstep_run(l1, s1, t, s1') → (∀ s2 : T, rel(s1, s2) → "

///|
fn define_smallstep_semantics() -> Unit raise {
  let _ = datatype("semantics", "enum Semantics { Mksemantics((A) -> Bool, (B, A, List[Event], A) -> Bool, (A, Word[32]) -> Bool, B, Senv) }")
  let rec = "Semantics[A, B]"
  let args = "initial, step, terminal, ge, se"
  for (name, ty, value) in [
    ("initial_state", "(A) -> Bool", "initial"), ("step", "(B, A, List[Event], A) -> Bool", "step"),
    ("final_state", "(A, Word[32]) -> Bool", "terminal"), ("globalenv", "B", "ge"), ("symbolenv", "Senv", "se"),
  ] {
    let _ = field("smallstep_" + name, rec, "Mksemantics", args, ty, value)
  }
  let _ = def("smallstep_semantics_gen", "∀ step : \{ss_transition}, ∀ initial : (S) -> Bool, ∀ terminal : (S, Word[32]) -> Bool, ∀ ge : G, ∀ se : Senv, smallstep_semantics_gen(step, initial, terminal, ge, se) == Mksemantics(initial, step, terminal, ge, se)")
  let _ = def("smallstep_semantics", "∀ step : (Genv[F, V], S, List[Event], S) -> Bool, ∀ initial : (S) -> Bool, ∀ terminal : (S, Word[32]) -> Bool, ∀ ge : Genv[F, V], smallstep_semantics(step, initial, terminal, ge) == smallstep_semantics_gen(step, initial, terminal, ge, genv_to_senv(ge))")
  let lang = "∀ l : Semantics[S, G], "
  let _ = def("smallstep_run", lang + "smallstep_run(l) == smallstep_step(l, smallstep_globalenv(l))")
  for (name, closure) in [("smallstep_star_run", "smallstep_star"), ("smallstep_plus_run", "smallstep_plus")] {
    let _ = def(name, lang + "\{name}(l) == \{closure}(smallstep_step(l), smallstep_globalenv(l))")
  }
  let _ = def("smallstep_single_events", lang + "smallstep_single_events(l) == (∀ s : S, ∀ t : List[Event], ∀ u : S, smallstep_run(l, s, t, u) → LENGTH(t) <= 1)")
  let _ = def("smallstep_receptive", lang + "smallstep_receptive(l) == ((∀ s : S, ∀ t1 : List[Event], ∀ s1 : S, ∀ t2 : List[Event], smallstep_run(l, s, t1, s1) → match_traces(smallstep_symbolenv(l), t1, t2) → (∃ s2 : S, smallstep_run(l, s, t2, s2))) && smallstep_single_events(l))")
  let indexed_init = "(∀ s1 : S, smallstep_initial_state(l1, s1) → (∃ i : I, ∃ s2 : T, smallstep_initial_state(l2, s2) && states(i, s1, s2)))"
  let indexed_final = "(∀ i : I, ∀ s1 : S, ∀ s2 : T, ∀ r : Word[32], states(i, s1, s2) → smallstep_final_state(l1, s1, r) → smallstep_final_state(l2, s2, r))"
  let indexed_step = "(∀ s1 : S, ∀ t : List[Event], ∀ s1' : S, smallstep_run(l1, s1, t, s1') → (∀ i : I, ∀ s2 : T, states(i, s1, s2) → (∃ j : I, ∃ s2' : T, (smallstep_plus_run(l2, s2, t, s2') || (smallstep_star_run(l2, s2, t, s2') && order(j, i))) && states(j, s1', s2'))))"
  let _ = def("smallstep_fsim_properties", ss_languages + "∀ order : (I, I) -> Bool, ∀ states : (I, S, T) -> Bool, smallstep_fsim_properties(l1, l2, order, states) == (WF(order) && \{indexed_init} && \{indexed_final} && \{indexed_step} && \{ss_public})")
  let _ = def("smallstep_forward_simulation", ss_languages + "smallstep_forward_simulation(l1, l2) == (∃ order : (\{ss_history}, \{ss_history}) -> Bool, ∃ states : (\{ss_history}, S, T) -> Bool, smallstep_fsim_properties(l1, l2, order, states))")
}

///|
fn prove_smallstep_simulations() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let lang = "∀ l : Semantics[S, G], smallstep_receptive(l) → "
  let _ = lemma("smallstep_sr_receptive", lang + "(∀ s : S, ∀ t1 : List[Event], ∀ s1 : S, ∀ t2 : List[Event], smallstep_run(l, s, t1, s1) → match_traces(smallstep_symbolenv(l), t1, t2) → (∃ s2 : S, smallstep_run(l, s, t2, s2)))",
    seq([rw([thm("smallstep_receptive")]), meson([])]))
  let _ = lemma("smallstep_sr_traces", lang + "smallstep_single_events(l)", seq([rw([thm("smallstep_receptive")]), meson([])]))
  let h = "∀ rel : (S, T) -> Bool, \{ss_public} → \{ss_initial} → \{ss_final} → "
  let finish = " → smallstep_forward_simulation(l1, l2)"
  let progress = "(∃ s2' : T, smallstep_plus_run(l2, s2, t, s2') && rel(s1', s2'))"
  let one = "(∃ s2' : T, smallstep_run(l2, s2, t, s2') && rel(s1', s2'))"
  let stutter = "(measure(s1') < measure(s1) && t == e0 && rel(s1', s2))"
  let next = "(∃ s2' : T, (smallstep_plus_run(l2, s2, t, s2') || (smallstep_star_run(l2, s2, t, s2') && order(s1', s1))) && rel(s1', s2'))"
  let source = "(h : \{ss_history}) => FST(HD(h))"
  let surj = @tactics.prove(tm("∀ s : S, ∃ h : \{ss_history}, FST(HD(h)) == s"),
    seq([@tactics.gen_tac, @tactics.exists_tac(tm("[((s : S), (e0, (y : T)))]")), rw([@lists.thm("HD"), @pair.thm("FST")])]))
  let wf = lemma(
    "smallstep_forward_simulation_star_wf",
    ss_languages + h + "(∀ order : (S, S) -> Bool, WF(order) → (\{ss_match_step}\{next}))" + finish + ")",
    seq([gens, @tactics.disch_then(pubh => @tactics.disch_then(init => @tactics.disch_then(terminal => seq([
      @tactics.gen_tac, @tactics.disch_then(ord => @tactics.disch_then(diag => seq([
        rw([thm("smallstep_forward_simulation")]),
        @tactics.exists_tac(tm("(h : \{ss_history}) => (j : \{ss_history}) => (order : (S, S) -> Bool)(FST(HD(h)), FST(HD(j)))")),
        @tactics.exists_tac(tm("(h : \{ss_history}) => (s : S) => (u : T) => FST(HD(h)) == s && rel(s, u)")),
        rw([thm("smallstep_fsim_properties")]),
        @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
          @tactics.accept_tac(@simp.rewrite_rule(ths([]))(@drule.match_mp(@bool.ispecl(@list.List([tm("(order : (S, S) -> Bool)"), tm(source)]), @wf.thm("WF_MEASURE_GEN")))(ord))),
          meson([init, surj]), meson([terminal]), meson([diag, surj]), @tactics.accept_tac(pubh),
        ])),
      ]))),
    ]))))]),
  )
  let zero = @tactics.prove(tm("∀ l : Semantics[S, G], ∀ s : S, smallstep_star_run(l, s, e0, s)"),
    rw([thm("smallstep_star_run"), thm("smallstep_star_refl")]))
  let single = @tactics.prove(tm("∀ l : Semantics[S, G], ∀ s : S, ∀ t : List[Event], ∀ u : S, smallstep_run(l, s, t, u) → smallstep_plus_run(l, s, t, u)"),
    seq([rw([thm("smallstep_run"), thm("smallstep_plus_run")]), meson([thm("smallstep_plus_one")])]))
  let rel = tm("(rel : (S, T) -> Bool)")
  let lang1 = tm("(l1 : Semantics[S, G])")
  let lang2 = tm("(l2 : Semantics[T, H])")
  let diagram = (target : @kernel.Thm, param : String, tac : @tactics.Tactic) => seq([
    gens, @tactics.disch_then(p => @tactics.disch_then(i => @tactics.disch_then(f => seq([
      @tactics.try_tac(@tactics.gen_tac), @tactics.disch_then(d => {
        let applied = inj_match(@bool.ispecl(@list.List([lang1, lang2, rel]), target), [p, i, f])
        let goal = if param == "" { applied } else { @bool.ispec(tm(param), applied) }
        seq([@tactics.assume_tac(d), @tactics.match_mp_tac(@simp.rewrite_rule(ths([@theorems.thm("IMP_IMP")]))(goal)), tac])
      }),
    ])))),
  ])
  let quantified = "∀ measure : (S) -> Num, "
  let star = lemma("smallstep_forward_simulation_star",
    ss_languages + h + "(" + quantified + "(\{ss_match_step}\{progress} || \{stutter}))" + finish + ")",
    diagram(wf, "MEASURE((measure : (S) -> Num))", seq([rw([@wf.thm("WF_MEASURE"), @wf.thm("MEASURE")]), meson([zero])])))
  let plus = lemma("smallstep_forward_simulation_plus", ss_languages + h + "(\{ss_match_step}\{progress}))" + finish,
    diagram(star, "(s : S) => 0", meson([])))
  let _ = lemma("smallstep_forward_simulation_step", ss_languages + h + "(\{ss_match_step}\{one}))" + finish,
    diagram(plus, "", meson([single])))
  let _ = lemma("smallstep_forward_simulation_opt", ss_languages + h + "(" + quantified + "(\{ss_match_step}\{one} || \{stutter}))" + finish + ")",
    diagram(star, "(measure : (S) -> Num)", meson([single])))
}

// CompCert v3.18, common/Smallstep.v, bounded silent execution.
// At positive depth the source cannot be final and every possible step
// must be silent. A stuck nonfinal state satisfies the universal premise.
// Recursion on the bound gives the two constructors as equivalences.

///|
let ss_eventually_ctx : String =
  "∀ step : \{ss_transition}, ∀ terminal : (S, Word[32]) -> Bool, ∀ ge : G, "

///|
fn define_smallstep_eventually() -> Unit raise {
  record("smallstep_eventually", @recursion.new_recursive_definition(@nums.thm("num_RECURSION"))(tm((
    $|(smallstep_eventually : (\{ss_transition}, (S, Word[32]) -> Bool, G, Num, S, (S) -> Bool) -> Bool)
    #|  (step, terminal, ge, 0, s, p) == p(s) &&
    #|smallstep_eventually(step, terminal, ge, SUC(n), s, p) ==
    #|  ((∀ r : Word[32], !terminal(s, r)) &&
    #|   (∀ t : List[Event], ∀ u : S, step(ge, s, t, u) → t == e0 && smallstep_eventually(step, terminal, ge, n, u, p)))
  ))), kind="definition")
}

///|
fn prove_smallstep_eventually() -> Unit raise {
  let ctx = ss_eventually_ctx
  let ev = thm("smallstep_eventually")
  let gen = @tactics.gen_tac
  let induction = seq([gen, gen, gen, @nums.induct_tac])
  let _ = lemma("smallstep_eventually_one", ctx + (
    #|∀ s : S, ∀ p : (S) -> Bool, (∀ r : Word[32], !terminal(s, r)) →
    #|(∀ t : List[Event], ∀ u : S, step(ge, s, t, u) → t == e0 && p(u)) →
    #|  smallstep_eventually(step, terminal, ge, SUC(0), s, p)
  ), seq([rw([ev]), meson([])]))
  let _ = lemma("smallstep_eventually_trans", ctx + (
    #|∀ n1 : Num, ∀ s1 : S, ∀ p1 : (S) -> Bool, ∀ n2 : Num, ∀ p2 : (S) -> Bool,
    #|smallstep_eventually(step, terminal, ge, n1, s1, p1) →
    #|(∀ s2 : S, p1(s2) → smallstep_eventually(step, terminal, ge, n2, s2, p2)) →
    #|  smallstep_eventually(step, terminal, ge, n1 + n2, s1, p2)
  ), seq([induction, rw([@arith.thm("ADD"), ev]), strip(), meson([])]))
  let _ = lemma("smallstep_eventually_implies", ctx + (
    #|∀ n : Num, ∀ s : S, ∀ p1 : (S) -> Bool, ∀ p2 : (S) -> Bool,
    #|smallstep_eventually(step, terminal, ge, n, s, p1) → (∀ u : S, p1(u) → p2(u)) →
    #|  smallstep_eventually(step, terminal, ge, n, s, p2)
  ), seq([induction, rw([ev]), strip(), meson([])]))
  let _ = lemma("smallstep_eventually_and_invariant", ctx + (
    #|∀ inv : (S) -> Bool, ∀ n : Num, ∀ s : S, ∀ p : (S) -> Bool,
    #|(∀ x : S, ∀ t : List[Event], ∀ y : S, step(ge, x, t, y) → inv(x) → inv(y)) →
    #|smallstep_eventually(step, terminal, ge, n, s, p) → inv(s) →
    #|  smallstep_eventually(step, terminal, ge, n, s, (u : S) => p(u) && inv(u))
  ), seq([gen, gen, gen, gen, @nums.induct_tac, rw([ev]), strip(), meson([])]))
}

///|
/// The Eventually notation on a bundled semantics, with the same two cases.
fn define_smallstep_eventually_run() -> Unit raise {
  let _ = def("smallstep_eventually_run", (
    #|∀ l : Semantics[S, G], smallstep_eventually_run(l) ==
    #|  smallstep_eventually(smallstep_step(l), smallstep_final_state(l), smallstep_globalenv(l))
  ))
  let _ = lemma("smallstep_eventually_run_cases", (
    #|∀ l : Semantics[S, G], ∀ n : Num, ∀ s : S, ∀ p : (S) -> Bool,
    #|(smallstep_eventually_run(l, 0, s, p) == p(s)) &&
    #|(smallstep_eventually_run(l, SUC(n), s, p) ==
    #|  ((∀ r : Word[32], !smallstep_final_state(l, s, r)) &&
    #|   (∀ t : List[Event], ∀ u : S, smallstep_run(l, s, t, u) → t == e0 && smallstep_eventually_run(l, n, u, p))))
  ), rw([thm("smallstep_eventually_run"), thm("smallstep_run"), thm("smallstep_eventually")]))
}

///|
let ev_initial : String = (
  #|(∀ s1 : S, smallstep_initial_state(l1, s1) →
  #|  (∃ i : I, ∃ s2 : T, smallstep_initial_state(l2, s2) && states(i, s1, s2)))
)

///|
let ev_final : String = (
  #|(∀ i : I, ∀ s1 : S, ∀ s2 : T, ∀ r : Word[32],
  #|  states(i, s1, s2) → smallstep_final_state(l1, s1, r) → smallstep_final_state(l2, s2, r))
)

///|
let ev_diagram : String = (
  #|(∀ s1 : S, ∀ t : List[Event], ∀ s1' : S, smallstep_run(l1, s1, t, s1') →
  #|  (∀ i : I, ∀ s2 : T, states(i, s1, s2) →
  #|    (∃ n : Num, ∃ j : I, ∃ s2' : T,
  #|      (smallstep_plus_run(l2, s2, t, s2') || (smallstep_star_run(l2, s2, t, s2') && order(j, i))) &&
  #|      smallstep_eventually_run(l1, n, s1', (u : S) => states(j, u, s2')))))
)

///|
/// Apply the general introduction rule with an explicit index order
/// and relation. Expose the components of each pair index to the proof.
fn ev_intro(order : String, states : String) -> @tactics.Tactic raise {
  let intro = @bool.ispecl(@list.List([
    tm("(l1 : Semantics[S, G])"), tm("(l2 : Semantics[T, H])"), tm(order), tm(states),
  ]), thm("smallstep_forward_simulation_intro"))
  seq([@tactics.match_mp_tac(intro), rw([thm("smallstep_fsim_properties"),
    @pair.thm("FORALL_PAIR_THM"), @pair.thm("EXISTS_PAIR_THM"), @pair.thm("FST"), @pair.thm("SND")])])
}

///|
fn ev_bound() -> @tactics.Tactic raise {
  let n = tm("(n : Num)")
  seq([@tactics.x_gen_tac(n), @tactics.struct_cases_tac(@bool.ispec(n, @nums.thm("num_CASES"))),
    rw([thm("smallstep_eventually_run_cases")])])
}

///|
/// While the source takes a silent step, the target can stay put
/// and the number of pending steps strictly decreases.
fn ev_silent_step() -> (@kernel.Thm, @kernel.Thm) raise {
  let lt = @tactics.prove(tm("∀ n : Num, n < SUC(n)"), rw([@arith.thm("LT_SUC_LE"), @arith.thm("LE_REFL")]))
  let zero = @tactics.prove(tm("∀ l : Semantics[T, H], ∀ s : T, smallstep_star_run(l, s, e0, s)"),
    rw([thm("smallstep_star_run"), thm("smallstep_star_refl")]))
  (lt, zero)
}

///|
fn prove_smallstep_forward_eventually() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let gen = @tactics.gen_tac
  let ev = thm("smallstep_eventually_run_cases")
  let (left, right) = @bool.conj_pair(thm("lex_ord_rules"))
  let (lt, zero) = ev_silent_step()
  let order = "lex_ord((order : \{fsim_order}), (op_lt : (Num, Num) -> Bool))"
  let states = (
    #|(ix : (I, Num)) => (s : S) => (y : T) =>
    #|  smallstep_eventually_run((l1 : Semantics[S, G]), SND(ix), s, (x : S) => (states : (I, S, T) -> Bool)(FST(ix), x, y))
  )
  let _ = lemma("smallstep_forward_simulation_eventually",
    "∀ l1 : Semantics[S, G], " + fsim_context +
    "WF(order) → \{ev_initial} → \{ev_final} → \{ev_diagram} → \{ss_public} → smallstep_forward_simulation(l1, l2)",
    seq([gens, @tactics.disch_then(wf => @tactics.disch_then(init => @tactics.disch_then(last =>
      @tactics.disch_then(diag => @tactics.disch_then(pubh => seq([
        ev_intro(order, states),
        @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
          @tactics.accept_tac(inj_match(thm("wf_lex_ord"), [wf, @wf.thm("WF_num")])),
          seq([gen, @tactics.disch_then(h => @tactics.choose_then(y => {
            @tactics.choose_then(k => {
              let idx = @basics.strip_comb(@kernel.concl(@bool.conjunct2(k))).1.unsafe_nth(0)
              seq([@tactics.exists_tac(idx), @tactics.exists_tac(tm("0")), rw([ev]), meson([k])])
            })(y)
          })(@drule.match_mp(init)(h)))]),
          seq([gen, ev_bound(), meson([last])]),
          seq([gens, @tactics.disch_then(run => seq([gen,
            @tactics.thenl(ev_bound(), @list.List([
              seq([gens, @tactics.disch_then(matched => meson([inj_match(diag, [run, matched]), left]))]),
              seq([strip(), meson([run, zero, right, lt])]),
            ])),
          ]))]),
          @tactics.accept_tac(pubh),
        ])),
      ]))))))]))
}

///|
let ev_progress : String = (
  #|(∃ n : Num, ∃ y : T, smallstep_plus_run(l2, s2, t, y) &&
  #|   smallstep_eventually_run(l1, n, s1', (x : S) => rel(x, y)))
)

///|
fn prove_smallstep_eventually_diagrams() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ctx = ss_languages + "∀ rel : (S, T) -> Bool, \{ss_public} → \{ss_initial} → \{ss_final} → "
  let finish = " → smallstep_forward_simulation(l1, l2)"
  let lang = [tm("(l1 : Semantics[S, G])"), tm("(l2 : Semantics[T, H])")]
  let rel = tm("(rel : (S, T) -> Bool)")
  let natural = tm("(op_lt : (Num, Num) -> Bool)")
  let plus = @bool.ispecl(@list.List(lang + [natural, tm("(i : Num) => (rel : (S, T) -> Bool)")]),
    thm("smallstep_forward_simulation_eventually"))
  let _ = lemma("smallstep_forward_simulation_eventually_plus",
    ctx + "(\{ss_match_step}\{ev_progress}))" + finish,
    seq([strip(), @tactics.match_mp_tac(@simp.rewrite_rule(ths([@theorems.thm("IMP_IMP")]))(plus)),
      rw([@wf.thm("WF_num")]), meson([])]))
  let diagram = (decrease : String) => (
    $|(\{ss_match_step}(∃ y : T, (smallstep_plus_run(l2, s2, t, y) ||
    $|  (smallstep_star_run(l2, s2, t, y) && \{decrease})) && rel(s1', y)) || \{ev_progress}))
  )
  // The state-indexed variant compares the remaining silent steps first.
  // An ordinary stuttering move at depth zero decreases the state order.
  let order = "lex_ord((op_lt : (Num, Num) -> Bool), (order : (S, S) -> Bool))"
  let states = (
    #|(ix : (Num, S)) => (s : S) => (y : T) => SND(ix) == s &&
    #|  smallstep_eventually_run((l1 : Semantics[S, G]), FST(ix), s, (x : S) => (rel : (S, T) -> Bool)(x, y))
  )
  let ev = thm("smallstep_eventually_run_cases")
  let (left, right) = @bool.conj_pair(thm("lex_ord_rules"))
  let (lt, zero) = ev_silent_step()
  let wf = lemma("smallstep_forward_simulation_eventually_star_wf",
    ctx + "(∀ order : (S, S) -> Bool, WF(order) → " + diagram("order(s1', s1)") + finish + ")",
    seq([gens, @tactics.disch_then(pubh => @tactics.disch_then(init => @tactics.disch_then(last =>
      seq([@tactics.gen_tac, @tactics.disch_then(ord => @tactics.disch_then(diag => seq([
        ev_intro(order, states),
        @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
          @tactics.accept_tac(inj_match(thm("wf_lex_ord"), [@wf.thm("WF_num"), ord])),
          seq([gens, @tactics.disch_tac, @tactics.exists_tac(tm("0")), rw([ev]), meson([init])]),
          seq([ev_bound(), meson([last])]),
          seq([gens, @tactics.disch_then(run => @tactics.thenl(ev_bound(), @list.List([
            seq([strip(), subst_vars(),
              @tactics.first_assum(h => @tactics.disj_cases_then2(
                now => seq([@tactics.exists_tac(tm("0")), rw([ev]), meson([now, right])]),
                later => meson([later]),
              )(inj_match(diag, [run, h])))]),
            seq([strip(), subst_vars(), meson([run, zero, left, lt])]),
          ])))]),
          @tactics.accept_tac(pubh),
        ])),
      ])))]))))]))
  let _ = lemma("smallstep_forward_simulation_eventually_star",
    ctx + "(∀ measure : (S) -> Num, " + diagram("measure(s1') < measure(s1)") + finish + ")",
    seq([gens, @tactics.disch_then(pubh => @tactics.disch_then(init => @tactics.disch_then(last =>
      seq([@tactics.gen_tac, @tactics.disch_then(diag => {
        let specialized = @bool.ispec(tm("MEASURE((measure : (S) -> Num))"),
          inj_match(@bool.ispecl(@list.List(lang + [rel]), wf), [pubh, init, last]))
        let ready = @simp.rewrite_rule(ths([@wf.thm("WF_MEASURE"), @wf.thm("MEASURE")]))(specialized)
        @tactics.accept_tac(@bool.mp(ready, diag))
      })]))))]))
}

// CompCert's lib/Iteration.v (v3.18): iteration of a step function
// `step : A -> B + A` until it returns a B. WfIter iterates along a
// well-founded order; PrimIter iterates a bounded number of times.
//
// Differences from Coq:
// - The section variables (step, ord, P, Q) are arguments, and the
//   section hypotheses (ord_wf, step_decr, step_prop) premises of the
//   lemmas. Coq's `B + A` is HOL's Sum[B, A] (INL, INR), and
//   well_founded is HOL's WF.
// - WfIter.iterate is defined by Hilbert's choice, as the function that
//   satisfies the loop's equation; it does not take ord, since the
//   function does not depend on it. wfiter_unroll_iterate (not in Coq)
//   proves that equation when ord is well founded and step decreases;
//   Coq gets it from the fixpoint iterate_rec, which recurses on an
//   accessibility proof (step_info and iterate_rec are not ported).
// - PrimIter.iter x counts down from the positive x with Pos.pred; here it
//   is primiter_iter_n, which counts down from pos_to_num(x) - 1 in num,
//   with the same number of steps. From num_iterations = 10^12 it takes
//   at most 999999999999 calls to step. primiter_iter_unfold gives Coq's
//   stop-at-one and predecessor equation.
// - Not ported: GenIter (it assumes excluded middle and constructive
//   definite description, which hold in HOL, but nothing in the slice
//   uses it) and CountedLoop.

///|
fn define_iteration() -> Unit raise {
  let loop_body = (f : String) => "(match step(x) { INL(b) => b; INR(a1) => \{f}(a1) })"
  let _ = def(
    "wfiter_iterate",
    "∀ step : (A) -> Sum[B, A], ∀ a : A, wfiter_iterate(step, a) == select((f : (A) -> B) => ∀ x : A, f(x) == \{loop_body("f")})(a)",
  )
  let _ = def(
    "primiter_iter_n",
    "(primiter_iter_n : ((A) -> Sum[B, A], Num, A) -> Option[B])(step, 0, s) == NONE && primiter_iter_n(step, SUC(n), s) == (match step(s) { INL(r) => SOME(r); INR(s1) => primiter_iter_n(step, n, s1) })",
  )
  let _ = def(
    "primiter_iter",
    "∀ step : (A) -> Sum[B, A], ∀ x : Positive, ∀ s : A, primiter_iter(step, x, s) == primiter_iter_n(step, pos_to_num(x) - 1, s)",
  )
  let _ = def("primiter_num_iterations", "primiter_num_iterations == pos_of_succ_nat(999999999999)")
  let _ = def(
    "primiter_iterate",
    "∀ step : (A) -> Sum[B, A], ∀ s : A, primiter_iterate(step, s) == primiter_iter(step, primiter_num_iterations, s)",
  )
}

///|
fn prove_iteration() -> Unit raise {
  let sum_cases = @ind_types.cases("sum")
  let sum_distinct = @ind_types.distinctness("sum")
  let sum_inj = @ind_types.injectivity("sum")
  let option_distinct = @ind_types.distinctness("option")
  let option_inj = @ind_types.injectivity("option")
  let iterate = thm("wfiter_iterate")
  let step_t = "(step : (A) -> Sum[B, A])"
  let ord_t = "(ord : (A, A) -> Bool)"
  let decr = "(∀ a : A, ∀ a1 : A, \{step_t}(a) == INR(a1) → \{ord_t}(a1, a))"
  let body = (call : (String) -> String) => "(match step(x) { INL(b) => b; INR(a1) => \{call("a1")} })"
  // case analysis on the sum step(t)
  let on_step = (t : String) => seq([
    @tactics.spec_tac(tm("\{step_t}(\{t})"), tm("(s : Sum[B, A])")),
    @tactics.gen_tac,
    @tactics.struct_cases_tac(@bool.ispec(tm("(s : Sum[B, A])"), sum_cases)),
    rw([sum_distinct, sum_inj]),
  ])
  let hfun = "(f : (A) -> B) => (x : A) => \{body(v => "f(\{v})")}"
  let unroll = lemma(
    "wfiter_unroll_iterate",
    "∀ step : (A) -> Sum[B, A], ∀ ord : (A, A) -> Bool, WF(ord) && \{decr} → (∀ x : A, wfiter_iterate(step, x) == \{body(v => "wfiter_iterate(step, \{v})")})",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(hyps => {
        let wf = @bool.conjunct1(hyps)
        let dec = @bool.conjunct2(hyps)
        @tactics.thenl(
          @tactics.subgoal_then(
            tm("∃ f : (A) -> B, ∀ x : A, f(x) == \{body(v => "f(\{v})")}"),
            th => seq([rw([iterate]), @tactics.match_accept_tac(@class.select_rule(th))]),
          ),
          @list.List([
            seq([
              @tactics.mp_tac(@bool.ispec(tm(hfun), @drule.match_mp(@wf.thm("WF_REC"))(wf))),
              rw([]),
              @tactics.thenl(@tactics.ants_tac, @list.List([
                seq([
                  strip(),
                  @tactics.mp_tac(@bool.ispec(tm("(x : A)"), dec)),
                  @tactics.first_x_assum(th => @tactics.mp_tac(th)),
                  on_step("x"),
                  meson([]),
                ]),
                @tactics.disch_then(th => @tactics.accept_tac(th)),
              ])),
            ]),
          ]),
        )
      }),
    ]),
  )
  let step_prop = "(∀ a : A, P(a) → (match \{step_t}(a) { INL(b) => Q(b); INR(a1) => P(a1) }))"
  let _ = lemma(
    "wfiter_iterate_prop",
    "∀ step : (A) -> Sum[B, A], ∀ ord : (A, A) -> Bool, ∀ P : (A) -> Bool, ∀ Q : (B) -> Bool, WF(ord) && \{decr} && \{step_prop} → (∀ a : A, P(a) → Q(wfiter_iterate(step, a)))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(hyps => {
        let wf = @bool.conjunct1(hyps)
        let dec = @bool.conjunct1(@bool.conjunct2(hyps))
        let sp = @bool.conjunct2(@bool.conjunct2(hyps))
        let u = @drule.match_mp(unroll)(@bool.conj(wf, dec))
        seq([
          @tactics.match_mp_tac(@simp.rewrite_rule(ths([@wf.thm("WF_IND")]))(wf)),
          strip(),
          @simp.once_rewrite_tac(ths([u])),
          @tactics.mp_tac(@bool.ispec(tm("(a : A)"), sp)),
          @tactics.mp_tac(@bool.ispec(tm("(a : A)"), dec)),
          on_step("a"),
          meson([]),
        ])
      }),
    ]),
  )
  let iter_n = thm("primiter_iter_n")
  let _ = lemma(
    "primiter_iter_unfold",
    "∀ step : (A) -> Sum[B, A], ∀ x : Positive, ∀ s : A, primiter_iter(step, x, s) == (if x == XH { NONE } else { match step(s) { INL(r) => SOME(r); INR(s1) => primiter_iter(step, pos_pred(x), s1) } })",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.thenl(@class.cond_cases_tac, @list.List([
        asm_rw([thm("primiter_iter"), thm("pos_to_num"), arith_rule("(1 : Num) - 1 == 0"), iter_n]),
        @tactics.pop_assum(h => {
          let pred = @drule.match_mp(thm("pos_to_num_pred"))(h)
          let positive = @bool.spec(tm("pos_pred((x : Positive))"), thm("pos_to_num_pos"))
          let count = arith_rule("∀ k : Num, 0 < k → (k + 1) - 1 == SUC(k - 1)")
          let remaining = @drule.match_mp(count)(positive)
          rw([thm("primiter_iter"), @equal.sym(pred), remaining, iter_n])
        }),
      ])),
    ]),
  )
  let iter_n_prop = lemma(
    "primiter_iter_n_prop",
    "∀ step : (A) -> Sum[B, A], ∀ P : (A) -> Bool, ∀ Q : (B) -> Bool, \{step_prop} → (∀ n : Num, ∀ a : A, ∀ b : B, primiter_iter_n(step, n, a) == SOME(b) → P(a) → Q(b))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(sp => seq([
        @nums.induct_tac,
        rw([iter_n, option_distinct]),
        @tactics.repeat_tac(@tactics.gen_tac),
        @tactics.mp_tac(@bool.ispec(tm("(a : A)"), sp)),
        on_step("a"),
        rw([option_inj]),
        meson([]),
      ])),
    ]),
  )
  let _ = lemma(
    "primiter_iterate_prop",
    "∀ step : (A) -> Sum[B, A], ∀ P : (A) -> Bool, ∀ Q : (B) -> Bool, \{step_prop} → (∀ a : A, ∀ b : B, primiter_iterate(step, a) == SOME(b) → P(a) → Q(b))",
    seq([rw([thm("primiter_iterate"), thm("primiter_iter")]), meson([iter_n_prop])]),
  )
}

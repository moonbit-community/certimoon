// CompCert v3.18, common/Unityping.v. See unityping.mbt for the license.
// Derive the well-founded recursion equation from the bounded definition
// and prove that solve returns a satisfying assignment iff one exists.

///|
fn uni_round_cases() -> @tactics.Tactic raise {
  let cases = @bool.ispec(tm("unityping_round((e : \{uni_env}))"), @ind_types.cases("res"))
  @tactics.strip_assume_tac(@simp.rewrite_rule(ths([
    @pair.thm("EXISTS_PAIR_THM"), @class.thm("EXISTS_BOOL_THM"),
  ]))(cases))
}

///|
fn uni_round_smaller() -> @tactics.Tactic {
  @tactics.first_assum(h => @tactics.mp_tac(@drule.match_mp(thm("unityping_round_decreases"))(h)))
}

///|
fn prove_unityping_recursion() -> Unit raise {
  let env = uni_env
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let size = thm("unityping_weight_typenv")
  let n = "unityping_weight_typenv(e)"
  let solve = thm("unityping_solve_constraints")
  let equations = [thm("unityping_solve_n"), thm("bind2"), @pair.thm("FST"), @pair.thm("SND")]
  let stable = lemma("unityping_solve_n_stable", (
    $|∀ k : Num, ∀ e : \{env}, ∀ m : Num, \{n} <= k →
    #|  unityping_solve_n(k + m, e) == unityping_solve_n(k, e)
  ), @tactics.thenl(@nums.induct_tac, @list.List([
    seq([
      gens, rw([size, @arith.thm("LE"), @lists.thm("LENGTH_EQ_NIL"), @arith.thm("ADD")]),
      @tactics.disch_tac, @tactics.struct_cases_tac(@bool.spec(tm("(m : Num)"), @nums.thm("num_CASES"))),
      asm_rw([thm("unityping_round"), thm("unityping_solve_rec")] + equations),
    ]),
    seq([
      gens, @tactics.disch_tac, uni_round_cases(), asm_rw([@arith.thm("ADD")] + equations),
      @tactics.first_assum(h => @tactics.match_mp_tac(h)), uni_round_smaller(), @int.asm_arith_tac,
    ]),
  ])))
  let enough = lemma("unityping_solve_n_enough", (
    $|∀ k : Num, ∀ e : \{env}, \{n} <= k → unityping_solve_n(k, e) == unityping_solve_constraints(e)
  ), seq([
    rw([@arith.thm("LE_EXISTS"), solve]), strip(), subst_vars(),
    @tactics.match_mp_tac(stable), rw([@arith.thm("LE_REFL")]),
  ]))
  let _ = lemma("unityping_solve_constraints_equation", (
    $|∀ e : \{env}, unityping_solve_constraints(e) ==
    $|  bind2(unityping_round(e), (e1 : \{env}) => (ch : Bool) =>
    #|    if ch { unityping_solve_constraints(e1) } else { OK(e) })
  ), seq([
    gens,
    @tactics.subst1_tac(@equal.sym(@drule.match_mp(enough)(
      arith_rule("unityping_weight_typenv((e : \{env})) <= SUC(unityping_weight_typenv(e))")))),
    uni_round_cases(), asm_rw(equations), @tactics.match_mp_tac(enough), uni_round_smaller(), arith(),
  ]))
}

///|
fn prove_unityping_solve() -> Unit raise {
  let env = uni_env
  let ctx = uni_te + "∀ e : \{env}, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let bind = [thm("bind2")] + uni_result_rules()
  let pass = thm("unityping_pass_accept")
  let unknown = @tactics.prove(tm((
    $|\{uni_te}∀ m : List[Errcode], !unityping_pass_accept(te, Error(m))
  )), rw([pass, @ind_types.distinctness("res")]))
  let n_spec = lemma("unityping_solve_n_spec",
    uni_te + "∀ k : Num, ∀ e : \{env}, unityping_accept(te, unityping_solve_n(k, e)) == unityping_satisf(te, e)",
    seq([
      @tactics.gen_tac, @nums.induct_tac, gens,
      asm_rw([thm("unityping_solve_n"), thm("unityping_accept_ok")]),
      uni_round_cases(),
      @tactics.mp_tac(@bool.specl(@list.List([
        tm("(te : (Positive) -> A)"), tm("(e : \{env})"),
      ]), thm("unityping_round_spec"))),
      asm_rw([thm("unityping_pass_ok"), unknown, thm("unityping_accept_ok"),
        thm("unityping_accept_error")] + bind),
    ]))
  let spec = lemma("unityping_solve_constraints_spec", ctx +
    "unityping_accept(te, unityping_solve_constraints(e)) == unityping_satisf(te, e)",
    rw([thm("unityping_solve_constraints"), n_spec]))
  let expanded = @simp.rewrite_rule(ths([thm("unityping_accept")]))(spec)
  let incr = lemma("unityping_solve_constraints_incr", ctx + (
    $|∀ e' : \{env}, unityping_solve_constraints(e) == OK(e') →
    #|  unityping_satisf(te, e') → unityping_satisf(te, e)
  ), meson([expanded]))
  let complete = lemma("unityping_solve_constraints_complete", ctx + (
    $|unityping_satisf(te, e) → (∃ e' : \{env}, unityping_solve_constraints(e) == OK(e') && unityping_satisf(te, e'))
  ), meson([expanded]))
  let wf = @bool.ispec(tm("(unityping_weight_typenv : (\{env}) -> Num)"), @wf.thm("WF_MEASURE"))
  let induction = @simp.rewrite_rule(ths([@wf.thm("WF_IND")]))(wf)
  let solved = lemma("unityping_solve_constraints_sound", (
    $|∀ d : A, ∀ e : \{env}, ∀ e' : \{env}, unityping_solve_constraints(e) == OK(e') →
    #|  unityping_satisf(unityping_makeassign(d, e'), e')
  ), seq([
    @tactics.gen_tac, @tactics.match_mp_tac(induction), @tactics.x_gen_tac(tm("(e : \{env})")),
    rw([@wf.thm("MEASURE")]), @tactics.disch_then(ih => seq([
      gens, @simp.once_rewrite_tac(ths([thm("unityping_solve_constraints_equation")])),
      uni_round_cases(), asm_rw(bind),
      @tactics.pop_assum(h => {
        let smaller = @drule.match_mp(thm("unityping_round_decreases"))(h) catch {
          _ => return seq([
            @tactics.disch_then(eq => @tactics.subst1_tac(@equal.sym(eq))),
            @tactics.accept_tac(@drule.match_mp(@bool.spec(tm("(d : A)"), thm("unityping_round_false")))(h)),
          ])
        }
        @tactics.match_accept_tac(@drule.match_mp(ih)(smaller))
      }),
    ])),
  ]))
  let _ = lemma("unityping_solve_sound",
    "∀ d : A, \{ctx}unityping_solve(d, e) == OK(te) → unityping_satisf(te, e)",
    seq([
      gens, rw([thm("unityping_solve")]),
      @tactics.disch_then(h => @tactics.mp_tac(@drule.match_mp(thm("bind_inversion"))(h))),
      rw([@ind_types.injectivity("res")]), strip(), subst_vars(),
      meson([solved, incr]),
    ]))
  let _ = lemma("unityping_solve_complete",
    "∀ d : A, \{ctx}unityping_satisf(te, e) → (∃ sol : (Positive) -> A, unityping_solve(d, e) == OK(sol))",
    seq([
      gens, @tactics.disch_then(h => @tactics.strip_assume_tac(@drule.match_mp(complete)(h))),
      asm_rw([thm("unityping_solve"), thm("bind"), @ind_types.injectivity("res")]), meson([]),
    ]))
}

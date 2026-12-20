// CompCert v3.18, backend/CminorSel.v. See cminorsel.mbt for the license.
// Evaluate argument expressions once, from left to right, then pass their
// de Bruijn variables to the supplied expression builder.

///|
fn cminorsel_invert_list() -> @tactics.Tactic raise {
  let cases = @bool.conjuncts_rule(thm("cminorsel_eval_expr_cases")).to_array()[1]
  @tactics.disch_then(h => seq([
    @tactics.mp_tac(@simp.once_rewrite_rule(@list.List([cases]))(h)),
    rw([@ind_types.distinctness("cminorsel_exprlist"), @ind_types.injectivity("cminorsel_exprlist")]),
    @tactics.strip_tac, subst_vars(),
  ]))
}

///|
fn prove_cminorsel_exprlist() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  lemma(
    "cminorsel_exprlist_induct",
    (
      #|∀ P : (Cminorsel_exprlist) -> Bool,
      #|P(CminorSel_Enil) && (∀ a : Cminorsel_expr, ∀ al : Cminorsel_exprlist,
      #|  P(al) → P(CminorSel_Econs(a, al))) → (∀ al : Cminorsel_exprlist, P(al))
    ),
    seq([
      @tactics.gen_tac,
      g => {
        let instance = @bool.ispecl(@list.List([
          tm("(a : Cminorsel_expr) => T"), tm("(P : (Cminorsel_exprlist) -> Bool)"),
          tm("(a : Cminorsel_condexpr) => T"),
        ]), thm("cminorsel_expr_induct"))
        @tactics.match_accept_tac(@simp.rewrite_rule(@list.List([]))(instance))(g)
      },
    ]),
  )
  let induct = @tactics.match_mp_tac(thm("cminorsel_exprlist_induct"))
  lemma(
    "cminorsel_length_lift_list",
    "∀ al : Cminorsel_exprlist, cminorsel_length_exprlist(cminorsel_lift_list(al)) == cminorsel_length_exprlist(al)",
    seq([
      rw([thm("cminorsel_lift_list")]), induct,
      rw([thm("cminorsel_lift_exprlist"), thm("cminorsel_length_exprlist"), @nums.thm("SUC_INJ")]),
    ]),
  )
  let eval = "cminorsel_eval_exprlist(ge, sp, e, m, le, "
  let append = [thm("cminorsel_app_exprlist"), @lists.thm("APPEND")]
  let cons = @bool.conjunct2(thm("cminorsel_eval_exprlist_rules"))
  lemma(
    "cminorsel_eval_app_exprlist",
    (
      $|∀ al1 : Cminorsel_exprlist, \{cminorsel_eval_context}
      $|∀ al2 : Cminorsel_exprlist, ∀ vl1 : List[Val], ∀ vl2 : List[Val],
      $|\{eval}al1, vl1) → \{eval}al2, vl2) →
      $|\{eval}cminorsel_app_exprlist(al1, al2), APPEND(vl1, vl2))
    ),
    seq([
      induct, @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([gens, cminorsel_invert_list(), rw(append)]),
        seq([gens, @tactics.disch_tac, gens, cminorsel_invert_list(), rw(append), op_meson([cons])]),
      ])),
    ]),
  )
}

///|
// Coq recurses by the measure length_exprlist. Use the same length as
// the recursion argument in HOL. Lifting the remaining expressions does
// not change their length, so the public equations need no extra bound.
fn define_cminorsel_binding() -> Unit raise {
  let next = "cminorsel_app_exprlist(cminorsel_lift_list(args), CminorSel_Econs(CminorSel_Eletvar(0), CminorSel_Enil))"
  let builder = "(Cminorsel_exprlist) -> Cminorsel_expr"
  rec_def(
    "cminorsel_bind_exprs_n",
    @nums.thm("num_RECURSION"),
    (
      $|(cminorsel_bind_exprs_n : (Num, Cminorsel_exprlist, Cminorsel_exprlist, \{builder}) -> Cminorsel_expr)(0, al, args, f) == f(args) &&
      $|cminorsel_bind_exprs_n(SUC(n), al, args, f) == (match al {
      $|  CminorSel_Enil => f(args);
      $|  CminorSel_Econs(a, tail) => CminorSel_Elet(a, cminorsel_bind_exprs_n(n, cminorsel_lift_list(tail), \{next}, f))
      $|})
    ),
  )
  let binders = "∀ args : Cminorsel_exprlist, ∀ f : \{builder}, "
  def(
    "cminorsel_bind_exprs_rec",
    "∀ al : Cminorsel_exprlist, \{binders}cminorsel_bind_exprs_rec(al, args, f) == " +
    "cminorsel_bind_exprs_n(cminorsel_length_exprlist(al), al, args, f)",
  )
  lemma(
    "cminorsel_bind_exprs_rec_equation",
    (
      $|(\{binders}cminorsel_bind_exprs_rec(CminorSel_Enil, args, f) == f(args)) &&
      $|(∀ a : Cminorsel_expr, ∀ al : Cminorsel_exprlist, \{binders}
      $| cminorsel_bind_exprs_rec(CminorSel_Econs(a, al), args, f) ==
      $|   CminorSel_Elet(a, cminorsel_bind_exprs_rec(cminorsel_lift_list(al), \{next}, f)))
    ),
    rw([thm("cminorsel_bind_exprs_rec"), thm("cminorsel_length_exprlist"),
      thm("cminorsel_length_lift_list"), thm("cminorsel_bind_exprs_n")]),
  )
  def(
    "cminorsel_bind_exprs",
    "∀ al : Cminorsel_exprlist, ∀ f : \{builder}, cminorsel_bind_exprs(al, f) == cminorsel_bind_exprs_rec(al, CminorSel_Enil, f)",
  )
}

///|
fn prove_cminorsel_binding_induct() -> Unit raise {
  let tm = @common.tm
  let wf = @bool.ispec(tm("cminorsel_length_exprlist"), @wf.thm("WF_MEASURE"))
  let induct = @simp.rewrite_rule(@list.List([@wf.thm("WF_IND")]))(wf)
  lemma(
    "cminorsel_bind_exprs_rec_induct",
    (
      #|∀ P : (Cminorsel_exprlist) -> Bool,
      #|P(CminorSel_Enil) && (∀ a : Cminorsel_expr, ∀ al : Cminorsel_exprlist,
      #|  P(cminorsel_lift_list(al)) → P(CminorSel_Econs(a, al))) → (∀ al : Cminorsel_exprlist, P(al))
    ),
    seq([
      @tactics.gen_tac, @tactics.strip_tac, @tactics.match_mp_tac(induct),
      @tactics.x_gen_tac(tm("(al : Cminorsel_exprlist)")),
      @tactics.struct_cases_tac(@bool.spec(tm("(al : Cminorsel_exprlist)"),
        @bool.conjuncts_rule(@ind_types.cases("cminorsel_exprlist")).to_array()[1])),
      @simp.asm_rewrite_tac(@list.List([@wf.thm("MEASURE"), thm("cminorsel_length_exprlist")])),
      @tactics.disch_then(ih => seq([
        stage("bind step", @tactics.first_assum(h => @tactics.match_mp_tac(h))),
        stage("decrease", @tactics.match_mp_tac(ih)),
      ])),
      rw([thm("cminorsel_length_lift_list"), @arith.thm("LT_SUC_LE"), @arith.thm("LE_REFL")]),
    ]),
  )
  let args = @bool.conjuncts_rule(thm("cminorsel_eval_exprlist_rules")).to_array()
  let var_rule = @bool.conjuncts_rule(thm("cminorsel_eval_expr_rules")).to_array()[5]
  lemma(
    "cminorsel_eval_extend_args",
    (
      $|\{cminorsel_eval_context}∀ args : Cminorsel_exprlist, ∀ vl : List[Val], ∀ w : Val,
      #|cminorsel_eval_exprlist(ge, sp, e, m, le, args, vl) →
      #|cminorsel_eval_exprlist(ge, sp, e, m, CONS(w, le),
      #|  cminorsel_app_exprlist(cminorsel_lift_list(args), CminorSel_Econs(CminorSel_Eletvar(0), CminorSel_Enil)),
      #|  APPEND(vl, CONS(w, NIL)))
    ),
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.match_mp_tac(@simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))(thm("cminorsel_eval_app_exprlist"))),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        op_meson([thm("cminorsel_eval_lift_list")]),
        seq([@tactics.match_mp_tac(args[1]), @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([@tactics.match_mp_tac(var_rule), rw([thm("list_nth_z")])]),
          @tactics.match_accept_tac(args[0]),
        ]))]),
      ])),
    ]),
  )
}

///|
// The accumulator denotes the prefix vl1 in source order. The remaining
// values vl2 are pushed in reverse order, extending the environment while
// the argument builder receives the concatenation of the two lists.
fn prove_cminorsel_eval_binding() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ctx = cminorsel_eval_context
  let build = "∀ f : (Cminorsel_exprlist) -> Cminorsel_expr, "
  let eval = "cminorsel_eval_expr(ge, sp, e, m, "
  let args = "cminorsel_eval_exprlist(ge, sp, e, m, "
  let pushed = "APPEND(REVERSE(vl2), le)"
  let normalize = rw([
    thm("cminorsel_bind_exprs_rec_equation"), @lists.thm("REVERSE"),
    @equal.gsym(@lists.thm("APPEND_ASSOC")), @lists.thm("APPEND"), @lists.thm("APPEND_NIL"),
  ])
  let base = seq([
    gens, @tactics.disch_then(acc => seq([
      cminorsel_invert_list(), normalize,
      @tactics.disch_then(h => @tactics.accept_tac(@drule.match_mp(h)(acc))),
    ])),
  ])
  let let_rule = @bool.conjuncts_rule(thm("cminorsel_eval_expr_rules")).to_array()[4]
  let step = seq([
    gens, @tactics.disch_tac, gens, @tactics.disch_then(acc => seq([
      cminorsel_invert_list(),
      // Inversion substitutes the actual tail into the induction hypothesis.
      @tactics.pop_assum(tail => @tactics.pop_assum(head => @tactics.pop_assum(ih => {
        let value = @kernel.rand(@kernel.concl(head))
        let under_let = (name : String, h : @kernel.Thm) =>
          @bool.spec(value, @drule.match_mp(thm(name))(h))
        let next = @drule.match_mp(ih)(under_let("cminorsel_eval_extend_args", acc))
        let body = @drule.match_mp(next)(under_let("cminorsel_eval_lift_list", tail))
        let f = tm("(f : (Cminorsel_exprlist) -> Cminorsel_expr)")
        seq([@tactics.assume_tac(head), @tactics.mp_tac(@bool.spec(f, body))])
      }))),
      normalize, @tactics.disch_then(rec => @tactics.disch_then(pre =>
        @tactics.strip_assume_tac(@bool.mp(rec, pre)))),
      op_meson([let_rule]),
    ])),
  ])
  lemma(
    "cminorsel_eval_bind_exprs_rec",
    (
      $|∀ P : (Val) -> Bool, ∀ al : Cminorsel_exprlist, \{ctx}∀ args : Cminorsel_exprlist,
      $|∀ vl1 : List[Val], ∀ vl2 : List[Val], \{build}
      $|\{args}le, args, vl1) → \{args}le, al, vl2) →
      $|(∀ args' : Cminorsel_exprlist, \{args}\{pushed}, args', APPEND(vl1, vl2)) →
      $|  (∃ v : Val, \{eval}\{pushed}, f(args'), v) && P(v))) →
      $|(∃ v : Val, \{eval}le, cminorsel_bind_exprs_rec(al, args, f), v) && P(v))
    ),
    seq([
      @tactics.gen_tac, @tactics.match_mp_tac(thm("cminorsel_bind_exprs_rec_induct")),
      @tactics.thenl(@tactics.conj_tac, @list.List([stage("empty", base), stage("cons", step)])),
    ]),
  )
  let vs = "APPEND(REVERSE(vl), le)"
  let params = "\{ctx}∀ al : Cminorsel_exprlist, ∀ vl : List[Val], \{build}"
  let values = "\{args}le, al, vl)"
  let pre = "∀ args : Cminorsel_exprlist, \{args}\{vs}, args, vl) → "
  let env = [
    tm("(ge : Cminorsel_genv)"), tm("(sp : Val)"), tm("(e : Cminor_env)"), tm("(m : Mem)"), tm("(le : List[Val])"),
  ]
  let nil = @bool.conjunct1(thm("cminorsel_eval_exprlist_rules"))
  lemma(
    "cminorsel_eval_bind_exprs_gen",
    (
      $|∀ P : (Val) -> Bool, \{params}
      $|\{values} → (\{pre}(∃ v : Val, \{eval}\{vs}, f(args), v) && P(v))) →
      $|(∃ v : Val, \{eval}le, cminorsel_bind_exprs(al, f), v) && P(v))
    ),
    seq([
      gens,
      g => {
        let instance = @bool.specl(@list.List([
          tm("(P : (Val) -> Bool)"), tm("(al : Cminorsel_exprlist)"),
        ] + env + [
          tm("CminorSel_Enil"), tm("(NIL : List[Val])"), tm("(vl : List[Val])"),
          tm("(f : (Cminorsel_exprlist) -> Cminorsel_expr)"),
        ]), thm("cminorsel_eval_bind_exprs_rec"))
        @tactics.mp_tac(instance)(g)
      },
      rw([thm("cminorsel_bind_exprs"), @lists.thm("APPEND"), nil]),
    ]),
  )
  lemma(
    "cminorsel_eval_bind_exprs",
    (
      $|\{params}∀ v : Val, \{values} → (\{pre}\{eval}\{vs}, f(args), v)) →
      $|\{eval}le, cminorsel_bind_exprs(al, f), v)
    ),
    seq([
      gens,
      g => @tactics.mp_tac(@bool.specl(@list.List([tm("(v' : Val) => v' == (v : Val)")] + env + [
        tm("(al : Cminorsel_exprlist)"), tm("(vl : List[Val])"), tm("(f : (Cminorsel_exprlist) -> Cminorsel_expr)"),
      ]), thm("cminorsel_eval_bind_exprs_gen")))(g),
      rw([]), op_meson([]),
    ]),
  )
}

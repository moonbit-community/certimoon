// CompCert v3.18, backend/Selectionproof.v, correctness of if-conversion.
// See selection.mbt for the license.

///|
let selection_if_context : String =
  "∀ ge : Cminor_genv, ∀ tge : Cminorsel_genv, " + selection_if_params +
  "∀ f : Cminor_function, ∀ env : \{cmty_te}, "

///|
let selection_if_symbols : String =
  "(∀ x : Positive, genv_find_symbol(tge, x) == genv_find_symbol(ge, x)) → "

///|
/// The select evaluates both operands. Safety gives those evaluations, and
/// typing lets us discard the normalization of the selected value.
fn prove_selection_if_base_correct() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let tm = @common.tm
  let apply = cminorgen_apply
  let step = @bool.conjuncts_rule(thm("cminorsel_step_rules")).to_array()[3]
  let normalized = @tactics.prove(tm((
    #|∀ b : Bool, ∀ x : Val, ∀ y : Val, ∀ ty : Typ,
    #|val_has_type(x, ty) → val_has_type(y, ty) →
    #|val_select(SOME(b), x, y, ty) == (if b { x } else { y })
  )), seq([
    gens, @tactics.disch_tac, @tactics.disch_tac, rw([thm("val_select")]),
    @class.cond_cases_tac, op_meson([thm("normalize_idem")]),
  ]))
  let params = @list.List([
    "(reloc : (Positive) -> Bool)", "(size : Bool)", "(NIL : Cminorsel_letenv)",
  ].map(tm))
  let choose = (v : String) => @tactics.x_choose_then(tm("(\{v} : Val)"))
  lemma("selection_if_conversion_base_correct", selection_if_context + (
    #|∀ cond : Cminor_expr, ∀ id : Positive, ∀ ifso : Cminor_expr, ∀ ifnot : Cminor_expr,
    #|∀ kont : Cminorsel_stmt, ∀ s : Cminorsel_stmt, ∀ e : Cminor_env, ∀ ty : Typ,
    #|∀ vb : Val, ∀ b : Bool, ∀ sp : Val, ∀ m : Mem, ∀ tf : Cminorsel_function,
    #|∀ tk : Cminorsel_cont, ∀ e' : Cminor_env, ∀ m' : Mem,
    $|\{selection_if_symbols}
    #|selection_if_conversion_base(reloc, size, heuristic, cminortyping_known_id(f), env, cond,
    #|  id, ifso, ifnot, kont) == SOME(s) →
    #|cminortyping_def_env(f, e) → cminortyping_wt_env(env, e) → env(id) == ty →
    #|cminortyping_wt_expr(env, ifso, ty) → cminortyping_wt_expr(env, ifnot, ty) →
    #|cminor_eval_expr(ge, sp, e, m, cond, vb) → val_bool_of_val(vb, b) →
    #|selection_env_lessdef(e, e') → mem_extends(m, m') →
    #|  (∃ v1 : Val, ∃ v2 : Val, ∃ v' : Val,
    #|    cminor_eval_expr(ge, sp, e, m, ifso, v1) && cminor_eval_expr(ge, sp, e, m, ifnot, v2) &&
    #|    val_lessdef(if b { v1 } else { v2 }, v') &&
    #|    cminorsel_step(tge, CminorSel_State(tf, s, tk, sp, e', m'), NIL,
    #|      CminorSel_State(tf, CminorSel_Sskip, tk, sp, ptree_set(id, v', e'), m')))
  ), seq([
    gens, cminorgen_intros(11, hs => {
      guard hs is [symbols, conv, de, wt, ty, w1, w2, cond, truth, env, mem] else {
        raise Failure("if-conversion premises")
      }
      let decision = @simp.rewrite_rule(@list.List([thm("selection_if_conversion_base"), ty]))(conv)
      let eval = (safe : @kernel.Thm) => @bool.specl(
        @list.List(["(ge : Cminor_genv)", "(sp : Val)", "(m : Mem)"].map(tm)),
        apply("cminortyping_eval_safe_expr", [de, safe]))
      seq([
        @tactics.mp_tac(decision), @class.cond_cases_tac,
        rw([@ind_types.injectivity("option"), @ind_types.distinctness("option")]),
        @tactics.pop_assum(tests => @tactics.disch_then(eq => {
          guard @bool.conjuncts_rule(tests).to_array() is [supported, _, safe1, safe2, _] else {
            raise Failure("if-conversion tests")
          }
          choose("x")(ex => choose("y")(ey => {
            let tx = apply("cminortyping_wt_eval_expr", [ex, w1, wt])
            let ty = apply("cminortyping_wt_eval_expr", [ey, w2, wt])
            let norm = @bool.spec(tm("(b : Bool)"), @drule.match_mp(@drule.match_mp(normalized)(tx))(ty))
            let selected = @bool.specl(params, apply("selection_sel_select_expr_correct",
              [symbols, supported, cond, ex, ey, truth, env, mem]))
            choose("z")(h => {
              let (ev, ld) = @bool.conj_pair(h)
              let related = @simp.rewrite_rule(@list.List([norm]))(ld)
              seq([
                @tactics.subst1_tac(@equal.sym(eq)),
                @tactics.exists_tac(tm("(x : Val)")), @tactics.exists_tac(tm("(y : Val)")),
                @tactics.exists_tac(tm("(z : Val)")), rw([ex, ey, related]),
                @tactics.match_accept_tac(@drule.match_mp(step)(ev)),
              ])
            })(selected)
          })(eval(safe2)))(eval(safe1))
        })),
      ])
    }),
  ]))
}

///|
/// Apply the classifier's soundness theorem to the branch that actually
/// executes. For SCskip, storing the value read from id preserves e.
fn prove_selection_if_branch() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let branch = thm("selection_if_branch")
  lemma("selection_if_branch_wt", (
    $|∀ env : \{cmty_te}, ∀ ret : Xtype, ∀ s : Cminor_stmt, ∀ id : Positive, ∀ a : Cminor_expr,
    #|selection_if_branch(s, id, a) → cminortyping_wt_stmt(env, ret, s) →
    #|  cminortyping_wt_expr(env, a, env(id))
  ), seq([
    gens, rw([branch]), @tactics.strip_tac, subst_vars(),
    rw([thm("cminortyping_wt_expr")]), op_meson([thm("selection_classify_stmt_wt")]),
  ]))
  let same = @tactics.prove(@common.tm((
    #|∀ ge : Cminor_genv, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, ∀ id : Positive, ∀ v : Val,
    #|cminor_eval_expr(ge, sp, e, m, Cminor_Evar(id), v) → ptree_set(id, v, e) == e
  )), seq([
    gens, @tactics.disch_then(ev => {
      let cases = @simp.once_rewrite_rule(@list.List([thm("cminor_eval_expr_cases")]))(ev)
      @tactics.strip_assume_tac(@simp.rewrite_rule(@list.List([
        @ind_types.injectivity("cminor_expr"), @ind_types.distinctness("cminor_expr"),
      ]))(cases))
    }),
    subst_vars(), @tactics.match_mp_tac(thm("ptree_extensionality")), @tactics.gen_tac,
    rw([thm("ptree_gsspec")]), @class.cond_cases_tac, op_meson([]),
  ]))
  let classified = @bool.specl(
    @list.List(["(ge : Cminor_genv)", "(s : Cminor_stmt)"].map(@common.tm)),
    thm("selection_classify_stmt_sound"))
  let effect = (cl : @kernel.Thm) =>
    @simp.rewrite_rule(@list.List([cl, thm("selection_class_effect")]))(classified)
  lemma("selection_if_branch_exec", (
    #|∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ s : Cminor_stmt, ∀ id : Positive,
    #|∀ a : Cminor_expr, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, ∀ v : Val,
    #|selection_if_branch(s, id, a) → cminor_eval_expr(ge, sp, e, m, a, v) →
    #|  (∃ n : Num, selection_exec(ge, n, f, s, sp, e, m, ptree_set(id, v, e)))
  ), seq([
    gens, rw([branch]), @tactics.disch_then(@tactics.disj_cases_then2(
      cl => op_meson([effect(cl)]),
      h => {
        let (cl, read) = @bool.conj_pair(h)
        seq([
          rw([read]), @tactics.disch_then(ev => seq([
            rw([@drule.match_mp(same)(ev)]), op_meson([effect(cl)]),
          ])),
        ])
      },
    )),
  ]))
}

///|
/// Only the chosen source branch executes. Its step bound witnesses
/// eventual arrival at Sskip after one target assignment.
fn prove_selection_if_correct() -> Unit raise {
  let tm = @common.tm
  let apply = cminorgen_apply
  let choose = (v : String) => @tactics.x_choose_then(tm(v))
  let run = (branch : @kernel.Thm, ev : @kernel.Thm) =>
    @bool.spec(tm("(f : Cminor_function)"), apply("selection_if_branch_exec", [branch, ev]))
  let execute = (exec : @kernel.Thm) => @bool.spec(tm("(k : Cminor_cont)"),
    @simp.rewrite_rule(@list.List([thm("selection_exec")]))(exec))
  lemma("selection_if_conversion_correct", selection_if_context + (
    #|∀ ret : Xtype, ∀ cond : Cminor_expr, ∀ ifso : Cminor_stmt, ∀ ifnot : Cminor_stmt,
    #|∀ kont : Cminorsel_stmt, ∀ s : Cminorsel_stmt, ∀ vb : Val, ∀ b : Bool,
    #|∀ k : Cminor_cont, ∀ tf : Cminorsel_function, ∀ tk : Cminorsel_cont,
    #|∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, ∀ e' : Cminor_env, ∀ m' : Mem,
    $|\{selection_if_symbols}
    #|selection_if_conversion(reloc, size, heuristic, cminortyping_known_id(f), env, cond,
    #|  ifso, ifnot, kont) == SOME(s) →
    #|cminortyping_def_env(f, e) → cminortyping_wt_env(env, e) →
    #|cminortyping_wt_stmt(env, ret, ifso) → cminortyping_wt_stmt(env, ret, ifnot) →
    #|cminor_eval_expr(ge, sp, e, m, cond, vb) → val_bool_of_val(vb, b) →
    #|selection_env_lessdef(e, e') → mem_extends(m, m') →
    #|  (∃ n : Num, ∃ e1 : Cminor_env, ∃ e1' : Cminor_env,
    #|    cminorsel_step(tge, CminorSel_State(tf, s, tk, sp, e', m'), NIL,
    #|      CminorSel_State(tf, CminorSel_Sskip, tk, sp, e1', m')) &&
    #|    selection_eventually(ge, n, Cminor_State(f, if b { ifso } else { ifnot }, k, sp, e, m),
    #|      (u : Cminor_state) => u == Cminor_State(f, Cminor_Sskip, k, sp, e1, m)) &&
    #|    selection_env_lessdef(e1, e1'))
  ), seq([
    @tactics.repeat_tac(@tactics.gen_tac), cminorgen_intros(10, hs => {
      guard hs is [symbols, conv, de, wt, wt1, wt2, cond, truth, env, mem] else {
        raise Failure("if-conversion premises")
      }
      let branches = apply("selection_if_conversion_inv", [conv])
      choose("(id : Positive)")(choose("(a1 : Cminor_expr)")(choose("(a2 : Cminor_expr)")(h => {
        guard @bool.conjuncts_rule(h).to_array() is [left, right, base] else {
          raise Failure("if-conversion branches")
        }
        let w1 = apply("selection_if_branch_wt", [left, wt1])
        let w2 = apply("selection_if_branch_wt", [right, wt2])
        let ty = @kernel.refl(tm("(env : (Positive) -> Typ)(id)"))
        let result = @bool.specl(
          @list.List(["(tf : Cminorsel_function)", "(tk : Cminorsel_cont)"].map(tm)),
          apply("selection_if_conversion_base_correct",
            [symbols, base, de, wt, ty, w1, w2, cond, truth, env, mem]))
        choose("(x : Val)")(choose("(y : Val)")(choose("(z : Val)")(h => {
          guard @bool.conjuncts_rule(h).to_array() is [ex, ey, less, step] else {
            raise Failure("if-conversion result")
          }
          let written = @bool.spec(tm("(id : Positive)"),
            apply("selection_set_var_lessdef", [env, less]))
          choose("(n1 : Num)")(exec1 => choose("(n2 : Num)")(exec2 => seq([
            @tactics.exists_tac(tm("if (b : Bool) { (n1 : Num) } else { n2 }")),
            @tactics.exists_tac(tm("ptree_set(id, if (b : Bool) { (x : Val) } else { y }, (e : Cminor_env))")),
            @tactics.exists_tac(tm("ptree_set(id, (z : Val), (e' : Cminor_env))")),
            rw([step, written]), @class.cond_cases_tac, rw([execute(exec1), execute(exec2)]),
          ]))(run(right, ey)))(run(left, ex))
        })))(result)
      })))(branches)
    }),
  ]))
}

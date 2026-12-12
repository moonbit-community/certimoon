// CompCert v3.18, Selection.v and Selectionproof.v. See selection.mbt
// for the license. The builtin form has a branch fallback. If-conversion
// uses sel_select_expr only after testing select_supported.

///|
fn define_selection_select() -> Unit raise {
  let select = (c : String, x : String, y : String) => {
    let cond = "selection_condition_of_expr(\{c})"
    "selectop_select(ty, FST(\{cond}), SND(\{cond}), \{x}, \{y})"
  }
  def("selection_sel_select", (
    #|∀ ty : Typ, ∀ cnd : Cminorsel_expr, ∀ ifso : Cminorsel_expr, ∀ ifnot : Cminorsel_expr,
    #|selection_sel_select(ty, cnd, ifso, ifnot) ==
    $|  (if selectop_select_supported(ty) { \{select("cnd", "ifso", "ifnot")} }
    #|   else { CminorSel_Econdition(selection_condexpr_of_expr(cnd), ifso, ifnot) })
  ))
  let expr = (a : String) => "selection_sel_expr(reloc, size, \{a})"
  def("selection_sel_select_expr", (
    #|∀ reloc : (Positive) -> Bool, ∀ size : Bool, ∀ ty : Typ,
    #|∀ cond : Cminor_expr, ∀ a1 : Cminor_expr, ∀ a2 : Cminor_expr,
    #|selection_sel_select_expr(reloc, size, ty, cond, a1, a2) ==
    $|  \{select(expr("cond"), expr("a1"), expr("a2"))}
  ))
}

///|
fn prove_selection_select() -> Unit raise {
  let intro = seq([@tactics.repeat_tac(@tactics.gen_tac), @tactics.repeat_tac(@tactics.disch_tac)])
  let apply = cminorgen_apply
  let eval = selectop_eval
  let fallback = @bool.conjuncts_rule(thm("cminorsel_eval_expr_rules")).to_array()[3]
  lemma("selection_eval_sel_select", cminorsel_eval_context + (
    #|∀ a1 : Cminorsel_expr, ∀ a2 : Cminorsel_expr, ∀ a3 : Cminorsel_expr,
    #|∀ v1 : Val, ∀ v2 : Val, ∀ v3 : Val, ∀ b : Bool, ∀ ty : Typ,
    $|\{eval}a1, v1) → \{eval}a2, v2) → \{eval}a3, v3) → val_bool_of_val(v1, b) →
    $|  (∃ v : Val, \{eval}selection_sel_select(ty, a1, a2, a3), v) &&
    #|    val_lessdef(val_select(SOME(b), v2, v3, ty), v))
  ), seq([
    intro, rw([thm("selection_sel_select")]),
    @tactics.pop_assum_list(hs => {
      guard hs.to_array() is [truth, no, yes, cond] else { raise Failure("select operands") }
      let evaluated = apply("selection_eval_condition_of_expr", [cond, truth])
      let branch = apply("selection_eval_condexpr_of_expr", [cond, truth])
      let supported = @tactics.pop_assum(sup => @tactics.choose_then(h => {
        let (args, result) = @bool.conj_pair(h)
        let select = apply("selectop_eval_select", [sup, args, yes, no])
        let c = @common.tm("FST(selection_condition_of_expr((a1 : Cminorsel_expr)))")
        @tactics.accept_tac(@simp.rewrite_rule(@list.List([result]))(@bool.spec(c, select)))
      })(evaluated))
      let unsupported = seq([
        @tactics.exists_tac(@common.tm("if (b : Bool) { (v2 : Val) } else { v3 }")),
        rw([thm("val_select"), thm("lessdef_normalize")]), @tactics.match_mp_tac(fallback),
        @tactics.exists_tac(@common.tm("(b : Bool)")),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          @tactics.accept_tac(branch),
          seq([@class.cond_cases_tac, @simp.asm_rewrite_tac(@list.List([yes, no]))]),
        ])),
      ])
      @tactics.thenl(@class.cond_cases_tac, @list.List([supported, unsupported]))
    }),
  ]))
  lemma("selection_bool_of_val_lessdef", (
    #|∀ v : Val, ∀ v' : Val, ∀ b : Bool,
    #|val_bool_of_val(v, b) → val_lessdef(v, v') → val_bool_of_val(v', b)
  ), seq([
    rw([thm("val_lessdef_iff"), thm("val_bool_of_val_cases")]), op_meson([@ind_types.distinctness("val")]),
  ]))
  let params = @list.List([
    "(tge : Cminorsel_genv)", "(reloc : (Positive) -> Bool)", "(size : Bool)",
    "(e' : Cminor_env)", "(le : Cminorsel_letenv)", "(m' : Mem)",
  ].map(@common.tm))
  let b = @common.tm("SOME((b : Bool))")
  let less = @simp.rewrite_rule(@list.List([]))(@bool.specl(@list.List([b, b]), thm("select_lessdef")))
  let ty = @common.tm("(ty : Typ)")
  lemma("selection_sel_select_expr_correct", (
    #|∀ ge : Cminor_genv, ∀ tge : Cminorsel_genv, ∀ reloc : (Positive) -> Bool, ∀ size : Bool,
    #|∀ ty : Typ, ∀ cond : Cminor_expr, ∀ a1 : Cminor_expr, ∀ a2 : Cminor_expr,
    #|∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, ∀ vcond : Val, ∀ v1 : Val, ∀ v2 : Val, ∀ b : Bool,
    #|∀ e' : Cminor_env, ∀ m' : Mem, ∀ le : Cminorsel_letenv,
    #|(∀ id : Positive, genv_find_symbol(tge, id) == genv_find_symbol(ge, id)) →
    #|selectop_select_supported(ty) → cminor_eval_expr(ge, sp, e, m, cond, vcond) →
    #|cminor_eval_expr(ge, sp, e, m, a1, v1) → cminor_eval_expr(ge, sp, e, m, a2, v2) →
    #|val_bool_of_val(vcond, b) → selection_env_lessdef(e, e') → mem_extends(m, m') →
    #|  (∃ v' : Val, cminorsel_eval_expr(tge, sp, e', m', le,
    #|    selection_sel_select_expr(reloc, size, ty, cond, a1, a2), v') &&
    #|    val_lessdef(val_select(SOME(b), v1, v2, ty), v'))
  ), seq([
    intro, rw([thm("selection_sel_select_expr")]),
    @tactics.pop_assum_list(hs => {
      guard hs.to_array() is [mem, env, truth, no, yes, cond, sup, symbols] else {
        raise Failure("select expression operands")
      }
      let translate = (ev : @kernel.Thm) => {
        let translated = @bool.specl(params, apply("selection_sel_expr_correct", [ev]))
        @bool.mp(@bool.mp(@bool.mp(translated, symbols), env), mem)
      }
      let choose = (v : String) => @tactics.x_choose_then(@common.tm("(\{v} : Val)"))
      choose("vcond'")(hc => choose("v1'")(h1 => choose("v2'")(h2 => {
        let (ec, lc) = @bool.conj_pair(hc)
        let (e1, l1) = @bool.conj_pair(h1)
        let (e2, l2) = @bool.conj_pair(h2)
        let truth2 = apply("selection_bool_of_val_lessdef", [truth, lc])
        let step = @bool.spec(ty, apply("selection_eval_sel_select", [ec, e1, e2, truth2]))
        let selected = @simp.rewrite_rule(@list.List([thm("selection_sel_select"), sup]))(step)
        let related = @bool.spec(ty, @drule.match_mp(@drule.match_mp(less)(l1))(l2))
        choose("result")(h => {
          let (ev, ld) = @bool.conj_pair(h)
          op_meson([ev, apply("lessdef_trans", [related, ld])])
        })(selected)
      })(translate(no)))(translate(yes)))(translate(cond))
    }),
  ]))
}

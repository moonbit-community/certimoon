// CompCert v3.18, Selection.v and Selectionproof.v, sel_expr and
// sel_exprlist. See selection.mbt for the license. The relocation
// predicate and size flag are parameters throughout the translation.

///|
fn define_selection_expr() -> Unit raise {
  rec_def("selection_sel_expr", thm("cminor_expr_recursion"), (
    #|(selection_sel_expr : ((Positive) -> Bool, Bool, Cminor_expr) -> Cminorsel_expr)
    #|  (reloc, size, Cminor_Evar(id)) == CminorSel_Evar(id) &&
    #|selection_sel_expr(reloc, size, Cminor_Econst(c)) == selection_sel_constant(c) &&
    #|selection_sel_expr(reloc, size, Cminor_Eunop(uop, a)) ==
    #|  selection_sel_unop(uop, selection_sel_expr(reloc, size, a)) &&
    #|selection_sel_expr(reloc, size, Cminor_Ebinop(bop, a, b)) ==
    #|  selection_sel_binop(size, bop, selection_sel_expr(reloc, size, a), selection_sel_expr(reloc, size, b)) &&
    #|selection_sel_expr(reloc, size, Cminor_Eload(chunk, a)) ==
    #|  selection_load(reloc, chunk, selection_sel_expr(reloc, size, a))
  ))
  rec_def("selection_sel_exprlist", @ind_types.thm("list_RECURSION"), (
    #|(selection_sel_exprlist : ((Positive) -> Bool, Bool, List[Cminor_expr]) -> Cminorsel_exprlist)
    #|  (reloc, size, NIL) == CminorSel_Enil &&
    #|selection_sel_exprlist(reloc, size, CONS(a, al)) ==
    #|  CminorSel_Econs(selection_sel_expr(reloc, size, a), selection_sel_exprlist(reloc, size, al))
  ))
}

///|
/// Specialize each induction hypothesis at the same target environment,
/// memory and let stack. A list step also uses sel_expr_correct on its head.
fn selection_expr_inputs(list : Bool) -> @tactics.Tactic raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let args = @list.List([
    "(tge : Cminorsel_genv)", "(reloc : (Positive) -> Bool)", "(size : Bool)",
    "(target_env : Cminor_env)", "(le : Cminorsel_letenv)", "(m' : Mem)",
  ].map(@common.tm))
  let head = if list {
    @tactics.first_x_assum(h =>
      @tactics.assume_tac(@drule.match_mp(thm("selection_sel_expr_correct"))(h)))
  } else { @tactics.all_tac }
  seq([
    gens, @tactics.strip_tac, head, seq(args.to_array().map(@tactics.x_gen_tac)),
    @tactics.disch_then(symbols => @tactics.disch_then(env => @tactics.disch_then(ext => seq([
      @tactics.repeat_tac(@tactics.first_x_assum(ih => {
        let run = @bool.specl(args, ih)
        let translated = @bool.mp(@bool.mp(@bool.mp(run, symbols), env), ext)
        @tactics.choose_then(@tactics.strip_assume_tac)(translated)
      })),
      @tactics.assume_tac(ext),
    ])))),
  ])
}

///|
fn prove_selection_expr() -> Unit raise {
  let source = "∀ ge : Cminor_genv, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, "
  let target = (
    #|(∀ tge : Cminorsel_genv, ∀ reloc : (Positive) -> Bool, ∀ size : Bool,
    #| ∀ e' : Cminor_env, ∀ le : Cminorsel_letenv, ∀ m' : Mem,
    #| (∀ id : Positive, genv_find_symbol(tge, id) == genv_find_symbol(ge, id)) →
    #| selection_env_lessdef(e, e') → mem_extends(m, m') →
  )
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let split = @tactics.repeat_tac(@tactics.conj_tac)
  let variable = @bool.conjunct1(thm("cminorsel_eval_expr_rules"))
  let inputs = selection_expr_inputs(false)
  let apply_op = (name : String) => seq([
    inputs, op_meson([thm("selection_eval_" + name + "_lessdef"),
      thm("selection_eval_sel_" + name), thm("lessdef_trans")]),
  ])
  lemma("selection_sel_expr_correct", source + (
    #|∀ a : Cminor_expr, ∀ v : Val, cminor_eval_expr(ge, sp, e, m, a, v) →
  ) + target + (
    #|  (∃ v' : Val, cminorsel_eval_expr(tge, sp, e', m', le, selection_sel_expr(reloc, size, a), v') &&
    #|    val_lessdef(v, v')))
  ), seq([
    @tactics.match_mp_tac(thm("cminor_eval_expr_induct")),
    rw([thm("selection_sel_expr")]),
    @tactics.thenl(split, @list.List([
      seq([rw([thm("selection_env_lessdef")]), strip, op_meson([variable])]),
      seq([strip, selectop_exact(), op_meson([thm("selection_sel_constant_correct")])]),
      apply_op("unop"), apply_op("binop"),
      seq([inputs, op_meson([thm("mem_loadv_extends"), thm("selection_eval_load")])]),
    ])),
  ]))
  let exprlist = thm("cminorsel_eval_exprlist_rules")
  let values = thm("val_lessdef_list_rules")
  lemma("selection_sel_exprlist_correct", source + (
    #|∀ al : List[Cminor_expr], ∀ vl : List[Val], cminor_eval_exprlist(ge, sp, e, m, al, vl) →
  ) + target + (
    #|  (∃ vl' : List[Val], cminorsel_eval_exprlist(tge, sp, e', m', le, selection_sel_exprlist(reloc, size, al), vl') &&
    #|    val_lessdef_list(vl, vl')))
  ), seq([
    @tactics.match_mp_tac(thm("cminor_eval_exprlist_induct")),
    rw([thm("selection_sel_exprlist")]),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([strip, @tactics.exists_tac(@common.tm("(NIL : List[Val])")), rw([exprlist, values])]),
      seq([selection_expr_inputs(true), op_meson([@bool.conjunct2(exprlist), @bool.conjunct2(values)])]),
    ])),
  ]))
}

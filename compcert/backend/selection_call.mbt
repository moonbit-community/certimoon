// Selectionproof.v, immediate calls and inline builtins. See selection.mbt.
// Link order permits resolving a plain external declaration to an internal
// definition. Such a declaration is never eligible for inlining.

///|
fn prove_selection_inline() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let none = @ind_types.distinctness("option")
  let some = @ind_types.injectivity("option")
  lemma("selection_expr_is_addrof_ident_correct", (
    #|∀ e : Cminor_expr, ∀ id : Positive, selection_expr_is_addrof_ident(e) == SOME(id) →
    #|  e == Cminor_Econst(Cminor_Oaddrsymbol(id, integers_zero))
  ), seq([
    gens, cases_on("e", "Cminor_expr", "cminor_expr"),
    rw([thm("selection_expr_is_addrof_ident"), none]),
    cases_on("a", "Cminor_constant", "cminor_constant"),
    rw([none]), @class.cond_cases_tac, rw([none, some]), @tactics.strip_tac, subst_vars(), rw([]),
  ]))
  let order = "linkorder_program(linker_fundef, linker_unit, src, p)"
  let exact = @tactics.prove(@common.tm((
    #|∀ ef : External_function, ∀ gd : Globdef[Cminor_fundef, Unit],
    #|ef_inline(ef) → linkorder_def(linker_fundef, linker_unit, Gfun(External(ef)), gd) → gd == Gfun(External(ef))
  )), seq([
    gens, @tactics.disch_tac, @simp.once_rewrite_tac(@list.List([thm("linkorder_def_cases")])),
    rw([@ind_types.injectivity("globdef"), @ind_types.distinctness("globdef"), thm("linker_fundef_fields"),
      thm("linkorder_fundef_cases"), @ind_types.injectivity("fundef"), @ind_types.distinctness("fundef")]),
    @tactics.repeat_tac(@tactics.strip_tac), subst_vars(), rw([]),
    @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([@ind_types.injectivity("fundef")]))),
    subst_vars(), @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([thm("ef_inline")]))), op_meson([]),
  ]))
  lemma("selection_inline_preserved", (
    #|∀ p : Cminor_program, ∀ src : Cminor_program, ∀ id : Positive, ∀ ef : External_function,
    $|\{order} → ptree_get(id, prog_defmap(src)) == SOME(Gfun(External(ef))) → ef_inline(ef) →
    #|  ptree_get(id, prog_defmap(p)) == SOME(Gfun(External(ef)))
  ), seq([gens, @tactics.disch_then(link => @tactics.disch_then(get =>
    @tactics.choose_then(h => op_meson([h, exact]))(cminorgen_apply("prog_defmap_linkorder", [link, get]))))]))
}

///|
fn prove_selection_symbol_call() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let some = @ind_types.injectivity("option")
  let none = @ind_types.distinctness("option")
  lemma("selection_symbol_call", (
    #|∀ ge : Cminor_genv, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, ∀ a : Cminor_expr,
    #|∀ v : Val, ∀ fd : Cminor_fundef, ∀ id : Positive,
    #|cminor_eval_expr(ge, sp, e, m, a, v) → genv_find_funct(ge, v) == SOME(fd) →
    #|selection_expr_is_addrof_ident(a) == SOME(id) →
    #|  (∃ b : Positive, genv_find_symbol(ge, id) == SOME(b) && v == Vptr(b, integers_zero) &&
    #|    genv_find_funct_ptr(ge, b) == SOME(fd))
  ), seq([
    gens, @tactics.disch_then(eval => @tactics.disch_then(call => @tactics.disch_then(addr => {
      let eq = @drule.match_mp(thm("selection_expr_is_addrof_ident_correct"))(addr)
      let cases = @simp.once_rewrite_rule(@list.List([thm("cminor_eval_expr_cases")]))(
        @simp.rewrite_rule(@list.List([eq]))(eval))
      seq([
        @tactics.mp_tac(call), @tactics.mp_tac(cases),
        rw([@ind_types.injectivity("cminor_expr"), @ind_types.distinctness("cminor_expr"),
          thm("cminor_eval_constant"), thm("genv_symbol_address")]),
        @tactics.repeat_tac(@tactics.strip_tac), subst_vars(),
        @tactics.strip_assume_tac(@bool.ispec(@common.tm("genv_find_symbol((ge : Cminor_genv), id)"),
          @ind_types.cases("option"))),
        @tactics.first_assum(h => {
          let (head, _) = @basics.strip_comb(@equal.lhs(@kernel.concl(h)))
          guard head is Const("genv_find_symbol", _) else { raise Failure("expected symbol") }
          seq([@tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([h, some, none]))),
            @tactics.assume_tac(h)])
        }),
        subst_vars(), @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([thm("genv_find_funct"), none]))),
        op_meson([]),
      ])
    }))),
  ]))
  let ge = "genv_globalenv(p)"
  lemma("selection_inline_target", (
    #|∀ p : Cminor_program, ∀ src : Cminor_program, ∀ id : Positive, ∀ ef : External_function,
    #|∀ b : Positive, ∀ fd : Cminor_fundef,
    #|linkorder_program(linker_fundef, linker_unit, src, p) →
    #|ptree_get(id, prog_defmap(src)) == SOME(Gfun(External(ef))) → ef_inline(ef) →
    $|genv_find_symbol(\{ge}, id) == SOME(b) → genv_find_funct_ptr(\{ge}, b) == SOME(fd) → fd == External(ef)
  ), seq([gens, @tactics.disch_then(link => @tactics.disch_then(get => @tactics.disch_then(inline => {
    let found = cminorgen_apply("selection_inline_preserved", [link, get, inline])
    let witness = @simp.rewrite_rule(@list.List([thm("genv_find_def_symbol"),
      @equal.gsym(thm("genv_find_funct_ptr_iff"))]))(found)
    @tactics.choose_then(h => seq([@tactics.mp_tac(h), op_meson([some])]))(witness)
  })))]))
}

///|
fn prove_selection_call_correct() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ge = "genv_globalenv(p)"
  let classify = thm("selection_classify_call")
  let lookup = @common.tm("ptree_get((id : Positive), prog_defmap((src : Cminor_program)))")
  let addr = @common.tm("selection_expr_is_addrof_ident((a : Cminor_expr))")
  let option = @ind_types.cases("option")
  let id = @common.tm("(id : Positive)")
  let gd = @common.tm("(gd : Globdef[Cminor_fundef, Unit])")
  let fn1 = @common.tm("(fn1 : Cminor_fundef)")
  let definition = @tactics.disj_cases_then2(
    @tactics.x_choose_then(fn1)(eq => seq([@tactics.subst1_tac(eq),
      @tactics.struct_cases_tac(@bool.ispec(fn1, @ind_types.cases("fundef")))])),
    @tactics.choose_then(eq => @tactics.subst1_tac(eq)),
  )(@bool.ispec(gd, @ind_types.cases("globdef")))
  lemma("selection_classify_call_correct", (
    #|∀ p : Cminor_program, ∀ src : Cminor_program, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem,
    #|∀ a : Cminor_expr, ∀ v : Val, ∀ fd : Cminor_fundef,
    #|linkorder_program(linker_fundef, linker_unit, src, p) →
    $|cminor_eval_expr(\{ge}, sp, e, m, a, v) → genv_find_funct(\{ge}, v) == SOME(fd) →
    #|  (match selection_classify_call(prog_defmap(src), a) {
    #|    Selection_Call_default => T;
    $|    Selection_Call_imm(sym) => (∃ b : Positive, genv_find_symbol(\{ge}, sym) == SOME(b) && v == Vptr(b, integers_zero));
    #|    Selection_Call_builtin(ef) => fd == External(ef)
    #|  })
  ), seq([
    gens, @tactics.disch_then(link => @tactics.disch_then(eval => @tactics.disch_then(call => {
      let direct = cminorgen_apply("selection_symbol_call", [eval, call])
      let inline = @drule.match_mp(thm("selection_inline_target"))(link)
      @tactics.disj_cases_then2(
        absent => rw([classify, absent]),
        @tactics.x_choose_then(id)(address => @tactics.choose_then(resolved => seq([
          rw([classify, address]),
          @tactics.disj_cases_then2(
            missing => seq([rw([missing]), op_meson([resolved])]),
            @tactics.x_choose_then(gd)(found => seq([
              @tactics.mp_tac(found), definition, @tactics.disch_tac, @simp.asm_rewrite_tac(@list.List([])),
              @tactics.try_tac(@class.cond_cases_tac), rw([]), op_meson([resolved, inline]),
            ])),
          )(@bool.ispec(lookup, option)),
        ]))(@drule.match_mp(direct)(address))),
      )(@bool.ispec(addr, option))
    }))),
  ]))
}

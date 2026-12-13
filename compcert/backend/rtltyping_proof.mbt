// CompCert v3.18, backend/RTLtyping.v. See rtltyping.mbt.
// A successful unit check has only one possible answer. Keeping this
// information in the rewrite rules also removes the unused binders.

///|
fn prove_rtltyping_successors() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let res = [@ind_types.distinctness("res"), @ind_types.injectivity("res")]
  let pc = "∀ f : Rtl_function, ∀ s : Positive, "
  let sl = "∀ f : Rtl_function, ∀ tbl : List[Positive], "
  let valid = "rtltyping_valid_successor(f, s)"
  let all = "(∀ s : Positive, MEM(s, tbl) → \{valid})"
  let ok = "rtltyping_check_successor(f, s)"
  let oks = "rtltyping_check_successors(f, tbl)"
  lemma("rtltyping_check_successor_ok", pc + "∀ x : Unit, (\{ok} == OK(x)) == (x == one && \{valid})",
    seq([
      gens, rw([thm("rtltyping_check_successor"), thm("rtltyping_valid_successor")]),
      @tactics.struct_cases_tac(@bool.ispec(@common.tm("ptree_get((s : Positive), rtl_fn_code((f : Rtl_function)))"),
        @ind_types.cases("option"))),
      rw(res + [@ind_types.distinctness("option"), @ind_types.injectivity("option")]), op_meson([]),
    ]))
  let single = thm("rtltyping_check_successor_ok")
  lemma("rtltyping_check_successor_spec", pc + "(\{ok} == OK(one)) == \{valid}", rw([single]))
  lemma("rtltyping_check_successor_sound", pc + "∀ x : Unit, \{ok} == OK(x) → \{valid}", seq([rw([single]), op_meson([])]))
  lemma("rtltyping_check_successor_complete", pc + "\{valid} → \{ok} == OK(one)", rw([single]))
  let both = @tactics.prove(@common.tm((
    #|∀ r : Res[Unit], ∀ r' : Res[Unit], ∀ x : Unit, (bind(r, (u : Unit) => r') == OK(x)) ==
    #|  ((∃ u : Unit, r == OK(u)) && r' == OK(x))
  )), seq([gens, cases_on("r", "Res[Unit]", "res"), rw(res + [thm("bind")]), op_meson([])]))
  lemma("rtltyping_check_successors_ok", sl + "∀ x : Unit, (\{oks} == OK(x)) == (x == one && \{all})",
    seq([
      @tactics.gen_tac, @lists.list_induct_tac,
      @simp.asm_rewrite_tac(@list.List([thm("rtltyping_check_successors"), both, single,
        @lists.thm("MEM"), @ind_types.injectivity("res")])), op_meson([]),
    ]))
  lemma("rtltyping_check_successors_sound", sl + "∀ x : Unit, \{oks} == OK(x) → \{all}",
    seq([rw([thm("rtltyping_check_successors_ok")]), op_meson([])]))
  lemma("tailcall_is_possible_correct", "∀ sg : Signature, tailcall_is_possible(sg) == tailcall_possible(sg)",
    rw([thm("tailcall_is_possible"), thm("tailcall_possible"), @equal.gsym(@lists.thm("ALL_MEM"))]))
}

///|
fn prove_rtltyping_instr() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let env = "∀ e : \{cmty_env}, "
  let te = "∀ te : \{cmty_te}, "
  let ros = "∀ ros : Sum[Positive, Positive], "
  let fnc = "∀ f : Rtl_function, "
  let i = "∀ i : Rtl_instruction, "
  let holds = "unityping_satisf(te, e)"
  lemma("rtltyping_type_ros_spec", te + ros + env + (
    #|unityping_accept(te, rtltyping_type_ros(e, ros)) == (unityping_satisf(te, e) && rtltyping_wt_ros(te, ros))
  ), seq([
    gens, cases_on("ros", "Sum[Positive, Positive]", "sum"),
    cmty_constraints([thm("rtltyping_type_ros"), thm("rtltyping_wt_ros")]),
  ]))
  let nil = @lists.thm("NOT_CONS_NIL")
  lemma("rtltyping_type_move_spec", te + env + (
    #|∀ args : List[Positive], ∀ res : Positive, unityping_accept(te, rtltyping_type_move(e, args, res)) ==
    #|  (unityping_satisf(te, e) && (∃ r : Positive, args == CONS(r, NIL) && te(res) == te(r)))
  ), seq([
    gens, @tactics.thenl(cases_on("args", "List[Positive]", "list"),
      @list.List([@tactics.all_tac, cases_on("a1", "List[Positive]", "list")])),
    cmty_constraints([thm("rtltyping_type_move"), cmty_discard_move(), thm("unityping_move_spec"),
      @lists.thm("CONS_11"), nil, @equal.gsym(nil)]), op_meson([]),
  ]))
  let accept_if = @tactics.prove(@common.tm(te + (
    $|∀ b : Bool, ∀ r : Res[\{cmty_env}], ∀ m : List[Errcode],
    #|unityping_accept(te, if b { r } else { Error(m) }) == (unityping_accept(te, r) && b)
  )), seq([gens, @class.cond_cases_tac, cmty_constraints([])]))
  let nop = @tactics.all_tac
  lemma("rtltyping_type_instr_spec", fnc + te + i + env + (
    #|unityping_accept(te, rtltyping_type_instr(f, e, i)) ==
    #|  (unityping_satisf(te, e) && rtltyping_wt_instr(f, te, i))
  ), seq([
    gens, @tactics.thenl(cases_on("i", "Rtl_instruction", "rtl_instruction"),
      @list.List([nop, nop, nop, nop, nop, nop, nop, nop, nop, cases_on("a", "Option[Positive]", "option")])),
    rw([thm("rtltyping_type_instr"), thm("rtltyping_wt_instr"), thm("rtltyping_is_move")]),
    @tactics.try_tac(@class.cond_cases_tac),
    cmty_constraints([accept_if, thm("rtltyping_check_successor_ok"), thm("rtltyping_check_successors_ok"),
      thm("rtltyping_type_ros_spec"), thm("rtltyping_type_move_spec"), thm("unityping_set_list_spec"),
      thm("rtltyping_type_builtin_params_spec"), thm("rtltyping_type_builtin_res_spec"),
      @equal.gsym(thm("tailcall_is_possible_correct")), @equal.gsym(thm("unityping_accept"))]),
    op_meson([]),
  ]))
  for kind in ["ros", "instr"] {
    let name = "rtltyping_type_" + kind
    let spec = thm(name + "_spec")
    let solved = @simp.rewrite_rule(@list.List([thm("unityping_accept")]))(spec)
    let (args, ctx, call, wt) = if kind == "ros" {
      (env + ros, te + ros + env, "rtltyping_type_ros(e, ros)", "rtltyping_wt_ros(te, ros)")
    } else {
      (fnc + env + i, fnc + te + env + i, "rtltyping_type_instr(f, e, i)", "rtltyping_wt_instr(f, te, i)")
    }
    let premise = args + "∀ e' : \{cmty_env}, " + te + "\{call} == OK(e') → unityping_satisf(te, e') → "
    lemma(name + "_incr", premise + holds, op_meson([solved]))
    lemma(name + "_sound", premise + wt, op_meson([solved]))
    lemma(name + "_complete", ctx + "\{holds} → \{wt} → (∃ e' : \{cmty_env}, \{call} == OK(e') && unityping_satisf(te, e'))",
      op_meson([solved]))
  }
}

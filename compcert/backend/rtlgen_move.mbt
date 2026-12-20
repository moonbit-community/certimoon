// CompCert v3.18, RTLgen.v, RTLgenspec.v and RTLgenproof.v.
// Register moves. See rtlgen.mbt for the license.

///|
fn define_rtlgen_move() -> Unit raise {
  let instr = "Iop(Omove, CONS(rs, NIL), rd, nd)"
  def("rtlgen_add_move", (
    #|∀ rs : Positive, ∀ rd : Positive, ∀ nd : Positive, ∀ s : Rtlgen_state,
    $|rtlgen_add_move(rs, rd, nd, s) == (if rs == rd { rtlgen_ret(nd, s) } else { rtlgen_add_instr(\{instr}, s) })
  ))
  relation("rtlgen_tr_move", "(Ptree_tree[Rtl_instruction], Positive, Positive, Positive, Positive) -> Bool", [
    "rtlgen_tr_move(c, n, r, n, r)",
    "ptree_get(ns, c) == SOME(\{instr}) → rtlgen_tr_move(c, ns, rs, nd, rd)",
  ])
}

///|
fn prove_rtlgen_move() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let op = thm("rtlgen_add_move")
  let pass = thm("rtlgen_preserves")
  let ctx = "∀ rs : Positive, ∀ rd : Positive, ∀ nd : Positive, "
  let split = seq([gens, @class.cond_cases_tac, subst_vars()])
  lemma("rtlgen_add_move_preserves", ctx + "rtlgen_preserves(rtlgen_add_move(rs, rd, nd))", seq([
    rw([pass, op]), split, @tactics.first(@list.List(["ret", "add_instr"].map(name =>
      @tactics.match_accept_tac(@simp.rewrite_rule(@list.List([pass]))(thm("rtlgen_" + name + "_preserves")))))),
  ]))
  let run = "rtlgen_add_move(rs, rd, nd, s) == OK((ns, t)) → "
  let args = "∀ s : Rtlgen_state, ∀ ns : Positive, " + ctx + "∀ t : Rtlgen_state, "
  lemma("rtlgen_add_move_incr", args + "rtlgen_st_wf(s) → " + run + "rtlgen_state_incr(s, t)",
    op_meson([@simp.rewrite_rule(@list.List([pass]))(thm("rtlgen_add_move_preserves"))]))
  let cases = thm("rtlgen_tr_move_cases")
  lemma("rtlgen_tr_move_incr", (
    #|∀ s1 : Rtlgen_state, ∀ s2 : Rtlgen_state, rtlgen_state_incr(s1, s2) →
    #|  (∀ ns : Positive, ∀ rs : Positive, ∀ nd : Positive, ∀ rd : Positive,
    #|    rtlgen_tr_move(rtlgen_st_code(s1), ns, rs, nd, rd) → rtlgen_tr_move(rtlgen_st_code(s2), ns, rs, nd, rd))
  ), seq([rw([cases]), op_meson([thm("rtlgen_instr_at_incr")])]))
  lemma("rtlgen_add_move_charact", args + run + "rtlgen_tr_move(rtlgen_st_code(t), ns, rs, nd, rd)", seq([
    rw([cases, op, thm("rtlgen_ret")]), split,
    rw([@ind_types.injectivity("res"), @pair.thm("PAIR_EQ")]), op_meson([thm("rtlgen_add_instr_at")]),
  ]))
  let exec = @bool.conjuncts_rule(thm("rtl_step_rules")).to_array()[1]
  let regs = "(rs : (Val, Ptree_tree[Val]))"
  let set = @common.tm("pmap_set((r2 : Positive), pmap_get((r1 : Positive), \{regs}), \{regs})")
  let same = seq([
    @tactics.exists_tac(@common.tm(regs)), rw([thm("smallstep_star_refl")]),
  ])
  let emit = seq([
    @tactics.exists_tac(set), rw([thm("pmap_gss"), thm("pmap_gso")]),
    @tactics.match_mp_tac(thm("smallstep_star_one")), rw([thm("e0")]),
    @tactics.match_mp_tac(exec), @tactics.exists_tac(@common.tm("Omove")),
    @tactics.exists_tac(@common.tm("CONS((r1 : Positive), NIL)")),
    @simp.asm_rewrite_tac(@list.List([@lists.thm("MAP"), thm("eval_operation"), thm("eval_operation_with_symbols")])),
  ])
  lemma("rtlgen_tr_move_correct", (
    #|∀ tge : Genv[Fundef[Rtl_function], Unit], ∀ r1 : Positive, ∀ ns : Positive,
    #|∀ r2 : Positive, ∀ nd : Positive, ∀ cs : List[Rtl_stackframe], ∀ f : Rtl_function,
    #|∀ sp : Val, ∀ rs : (Val, Ptree_tree[Val]), ∀ m : Mem,
    #|rtlgen_tr_move(rtl_fn_code(f), ns, r1, nd, r2) →
    #|  (∃ rs' : (Val, Ptree_tree[Val]),
    #|    smallstep_star(rtl_step, tge, State(cs, f, sp, ns, rs, m), e0, State(cs, f, sp, nd, rs', m)) &&
    #|    pmap_get(r2, rs') == pmap_get(r1, rs) &&
    #|    (∀ r : Positive, !(r == r2) → pmap_get(r, rs') == pmap_get(r, rs)))
  ), seq([gens, @tactics.disch_tac, @tactics.thenl(cminorgen_invert("rtlgen_tr_move", []), @list.List([same, emit]))]))
}

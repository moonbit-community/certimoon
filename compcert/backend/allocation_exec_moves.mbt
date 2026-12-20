// CompCert v3.18, backend/Allocproof.v, exec_moves.
// See allocation.mbt for the license.
//
// The validator tracks equations backwards. The execution uses the
// substitution lemma at the head of the list, then runs the tail from
// the updated location set. The three extended moves fail their RV64
// guard and wf_move excludes a direct stack-to-stack transfer.

///|
fn prove_allocation_exec_moves() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ge = "∀ tge : Ltl_genv, "
  let block = "∀ s : List[Ltl_stackframe], ∀ f : Ltl_function, ∀ sp : Val, ∀ bb : Ltl_bblock, ∀ m : Mem, "
  let steps = @bool.conjuncts_rule(thm("ltl_step_rules")).to_array()
  let single = @tactics.prove(tm(ge + block + (
    #|∀ ls : Ltl_locset, ∀ src : Loc, ∀ dst : Loc, allocation_wf_move(Alloc_MV(src, dst)) →
    #|  ltl_step(tge, Ltl_Block(s, f, sp, CONS(allocation_expand_move(Alloc_MV(src, dst)), bb), ls, m), NIL,
    #|    Ltl_Block(s, f, sp, bb, locmap_set(dst, ls(src), ltl_undef_regs(allocation_destroyed_by_move(src, dst), ls)), m))
  )), seq([
    gens, cases_on("src", "Loc", "loc"), cases_on("dst", "Loc", "loc"),
    rw([thm("allocation_wf_move"), thm("allocation_expand_move"), thm("allocation_destroyed_by_move")]),
    @tactics.first(@list.List([1, 4, 3].map(i => @tactics.match_mp_tac(steps[i])))),
    rw([thm("ltl_reglist"), @lists.thm("MAP"), thm("eval_operation"), thm("eval_operation_with_symbols"),
      @ind_types.injectivity("option")]), op_meson([]),
  ]))
  let track = thm("allocation_track_moves")
  let wf = thm("allocation_wf_moves")
  let expand = [thm("allocation_expand_moves"), @lists.thm("MAP"), @lists.thm("APPEND")]
  let none = @ind_types.distinctness("option")
  let guard_ok = @tactics.prove(tm((
    #|∀ ok : Bool, ∀ x : Option[Allocation_eqs], ∀ e : Allocation_eqs,
    #|  ((if ok { x } else { NONE }) == SOME(e)) == (ok && x == SOME(e))
  )), seq([gens, @class.cond_cases_tac, rw([none])]))
  let cons = @tactics.prove(tm((
    #|∀ h : Allocation_move, ∀ t : Allocation_moves, ∀ bb : Ltl_bblock,
    #|  allocation_expand_moves(CONS(h, t), bb) ==
    #|    CONS(allocation_expand_move(h), allocation_expand_moves(t, bb))
  )), rw(expand))
  let wf_cons = @tactics.prove(tm((
    #|∀ h : Allocation_move, ∀ t : Allocation_moves,
    #|  allocation_wf_moves(CONS(h, t)) == (allocation_wf_move(h) && allocation_wf_moves(t))
  )), rw([wf, @lists.thm("ALL")]))
  let ls = tm("(ls : Ltl_locset)")
  let last = tm("(last : Ltl_locset)")
  let s = tm("(s : List[Ltl_stackframe])")
  let f = tm("(f : Ltl_function)")
  let sp = tm("(sp : Val)")
  let bb = tm("(bb : Ltl_bblock)")
  let m = tm("(m : Mem)")
  let head = @bool.specl(@list.List([
    tm("(tge : Ltl_genv)"), s, f, sp, tm("allocation_expand_moves((t : Allocation_moves), (bb : Ltl_bblock))"), m, ls,
  ]), single)
  let nil = seq([
    gens, rw([track, @ind_types.injectivity("option"), wf, @lists.thm("ALL")] + expand),
    @tactics.repeat_tac(@tactics.strip_tac), subst_vars(), @tactics.exists_tac(ls),
    @simp.asm_rewrite_tac(@list.List([@equal.gsym(thm("e0")), thm("smallstep_star_refl")])),
  ])
  let step = @tactics.pop_assum(ih => seq([
    gens, cases_on("h", "Allocation_move", "allocation_move"),
    rw([track, thm("archi_ptr64"), none, thm("allocation_bind_equations_ok"), guard_ok, wf_cons, cons]),
    @tactics.disch_then(@tactics.choose_then(run => @tactics.disch_then(valid =>
      @tactics.disch_then(sat => @tactics.disch_then(wt => {
        let (tail, checks) = @bool.conj_pair(run)
        let (both, subst) = @bool.conj_pair(checks)
        let (clobber, typed) = @bool.conj_pair(both)
        let (first, rest) = @bool.conj_pair(valid)
        let start = @drule.match_mp(head)(first)
        let held = cminorgen_apply("allocation_subst_loc_undef_satisf", [subst, typed, clobber, wt, sat])
        let mut induction = ih
        for premise in [tail, rest, held, wt] {
          induction = @drule.match_mp(induction)(premise)
        }
        let finish = @bool.specl(@list.List([s, f, sp, bb, m]), induction)
        @tactics.x_choose_then(last)(result => {
          let (path, final_eqs) = @bool.conj_pair(result)
          let join = cminorgen_apply("smallstep_star_left", [start, path])
          seq([
            @tactics.exists_tac(last), rw([final_eqs]),
            @tactics.match_mp_tac(join), rw([thm("eapp"), @lists.thm("APPEND")]),
          ])
        })(finish)
      }))))),
  ]))
  lemma("allocation_exec_moves", ge + "∀ mv : Allocation_moves, ∀ env : \{cmty_te}, ∀ rs : \{rtlgen_rs}, " + block + (
    #|∀ e : Allocation_eqs, ∀ e' : Allocation_eqs, ∀ ls : Ltl_locset,
    #|allocation_track_moves(env, mv, e) == SOME(e') → allocation_wf_moves(mv) →
    #|  allocation_satisf(rs, ls, e') → rtltyping_wt_regset(env, rs) →
    #|  (∃ ls' : Ltl_locset,
    #|    smallstep_star(ltl_step, tge, Ltl_Block(s, f, sp, allocation_expand_moves(mv, bb), ls, m),
    #|      NIL, Ltl_Block(s, f, sp, bb, ls', m)) && allocation_satisf(rs, ls', e))
  ), seq([@tactics.gen_tac, @tactics.thenl(@lists.list_induct_tac, @list.List([nil, step]))]))
}

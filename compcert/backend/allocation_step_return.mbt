// CompCert v3.18, backend/Allocproof.v, step_simulation for Ireturn.
// See allocation.mbt for the license. Separate the optional result from
// the common execution of moves, frame deallocation and Lreturn.

///|
fn prove_allocation_return() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let regs = "ltl_return_regs(caller, ls)"
  let result = "map_rpair(R, loc_result(sg))"
  lemma("allocation_return_regs_result", (
    #|∀ sg : Signature, ∀ caller : Ltl_locset, ∀ ls : Ltl_locset,
    $|locmap_getpair(\{result}, \{regs}) == locmap_getpair(\{result}, ls)
  ), seq([
    gens, @tactics.mp_tac(@bool.spec(@common.tm("(sg : Signature)"), thm("loc_result_caller_save"))),
    kildall_split("loc_result((sg : Signature))", "rpair"),
    kildall_asm_rw([thm("forall_rpair"), thm("map_rpair"), thm("locmap_getpair"), thm("ltl_return_regs")]),
    @tactics.strip_tac, kildall_asm_rw([]),
  ]))
  let value = "regmap_optget(arg, Vundef, rs)"
  let pair = "map_rpair(R, loc_result(rtl_fn_sig(f)))"
  let undef = @tactics.prove(@common.tm("∀ t : Typ, val_has_type(Vundef, t)"), rw([thm("val_has_type")]))
  lemma("allocation_return_moves", (
    $|∀ f : Rtl_function, ∀ env : \{cmty_te}, ∀ arg : Option[Positive], ∀ mv : Allocation_moves,
    $|∀ e : Allocation_eqs, ∀ e1 : Allocation_eqs, ∀ rs : \{rtlgen_rs},
    #|allocation_transfer_aux(f, env, Alloc_BSreturn(arg, mv), e) == SOME(e1) →
    #|rtltyping_wt_instr(f, env, Ireturn(arg)) → rtltyping_wt_regset(env, rs) →
    #|  (∃ e2 : Allocation_eqs, allocation_track_moves(env, mv, e2) == SOME(e1) &&
    #|    (∀ ls : Ltl_locset, allocation_satisf(rs, ls, e2) →
    $|      val_lessdef(\{value}, locmap_getpair(\{pair}, ls)) &&
    $|      val_has_type(\{value}, proj_sig_res(rtl_fn_sig(f)))))
  ), seq([
    gens, cases_on("arg", "Option[Positive]", "option"),
    rw([thm("allocation_transfer_aux"), thm("allocation_bind_equations_ok"), thm("regmap_optget"),
      thm("rtltyping_wt_instr"), undef, @bool.conjunct2(thm("val_lessdef_rules"))]),
    @tactics.repeat_tac(@tactics.strip_tac),
    g => {
      let track = cminorgen_fact(g, "allocation_track_moves")
      let e = @kernel.rand(@equal.lhs(@kernel.concl(track)))
      seq([
        @tactics.exists_tac(e), rw([track]),
        op_meson([thm("allocation_add_equations_res_lessdef"), thm("rtltyping_wt_regset")]),
      ])(g)
    },
  ]))
}

///|
fn allocation_step_return(g : @tactics.Goal) -> @tactics.Goalstate raise {
  let fact = (name : String) => cminorgen_fact(g, name)
  let matched = fact("allocation_transf_function")
  let size = cminorgen_apply("allocation_stacksize_transf_function", [matched])
  let sg = cminorgen_apply("allocation_sig_transf_function", [matched])
  let stack = @simp.rewrite_rule(@list.List([sg]))(fact("allocation_match_stackframes"))
  let freed = cminorgen_apply("mem_free_parallel_extends", [fact("mem_extends"), fact("mem_free")])
  let moves = cminorgen_apply("allocation_return_moves", [
    fact("allocation_transfer_aux"), fact("rtltyping_wt_instr"), fact("rtltyping_wt_regset"),
  ])
  @tactics.choose_then(h => {
    let free = @simp.rewrite_rule(@list.List([@equal.sym(size)]))(@bool.conjunct1(h))
    let m = @kernel.rand(@equal.rhs(@kernel.concl(free)))
    @tactics.choose_then(data => seq([
      @tactics.assume_tac(@bool.conjunct1(data)),
      start => allocation_begin_block(start, (run, sat) => {
        let (ge, b, _, tail) = allocation_current(run)
        let stk = allocation_args(b[2])[0]
        let step = @bool.mp(allocation_ltl_rule(12, [ge, b[0], b[1], stk, tail, b[4], b[5], m]), free)
        let locs = allocation_args(@kernel.rand(@kernel.concl(step)))[1]
        let agree = @bool.specl(@list.List(allocation_args(locs)), thm("allocation_return_regs_agree_callee_save"))
        let (value, typed) = @bool.conj_pair(@drule.match_mp(@bool.conjunct2(data))(sat))
        let restore = @bool.specl(@list.List([
          @equal.rhs(@kernel.concl(sg)), allocation_args(locs)[0], b[4],
        ]), thm("allocation_return_regs_result"))
        let less = @equal.subs(@list.List([@equal.sym(restore)]), value)
        let next = cminorgen_apply("allocation_match_states_return", [
          stack, less, agree, @bool.conjunct2(h), typed,
        ])
        rtlgen_step_result(@tactics.accept_tac(allocation_advance(run, step)), next)
      })(start),
    ]))(moves)
  })(freed)(g)
}

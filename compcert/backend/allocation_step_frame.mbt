// CompCert v3.18, backend/Allocproof.v, function entry and return.
// See allocation.mbt for the license. On RV64 loc_result always names
// a single register, so get after set needs no long-value premise.

///|
fn prove_allocation_frame() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let result = "∀ sg : Signature, ∀ v : Val, ∀ ls : Ltl_locset, "
  let write = "locmap_setpair(loc_result(sg), v, ls)"
  let split = seq([
    gens, kildall_split("proj_sig_res((sg : Signature))", "typ"),
    kildall_asm_rw([thm("loc_result"), thm("archi_ptr64"), thm("locmap_setpair")]),
  ])
  lemma("locmap_get_set_loc_result", result + (
    $|locmap_getpair(map_rpair(R, loc_result(sg)), \{write}) == v
  ), seq([split, rw([thm("map_rpair"), thm("locmap_getpair"), thm("locmap_gss_reg")])]))
  let apart = @tactics.prove(tm((
    #|∀ r : Mreg, ∀ l : Loc, !is_callee_save(r) → callee_save_loc(l) → loc_diff(R(r), l)
  )), seq([gens, cases_on("l", "Loc", "loc"), rw([thm("loc_diff"), thm("callee_save_loc")]), op_meson([])]))
  lemma("locmap_get_set_loc_result_callee_save", result + (
    $|∀ l : Loc, callee_save_loc(l) → \{write}(l) == ls(l)
  ), seq([
    split, @tactics.disch_tac, @tactics.match_mp_tac(thm("locmap_gso")),
    @tactics.match_mp_tac(@simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))(apart)),
    kildall_asm_rw([thm("is_callee_save")]),
  ]))
  lemma("allocation_external_call_agree", result + (
    #|∀ caller : Ltl_locset, agree_callee_save(caller, ls) →
    #|  agree_callee_save(caller, locmap_setpair(loc_result(sg), v, ltl_undef_caller_save_regs(ls)))
  ), seq([
    rw([thm("agree_callee_save")]), gens, @tactics.disch_then(h => seq([
      @tactics.gen_tac, @tactics.disch_then(save => seq([
        rw([@drule.match_mp(h)(save), @drule.match_mp(thm("locmap_get_set_loc_result_callee_save"))(save)]),
        @tactics.mp_tac(save),
      ])),
    ])),
    @tactics.thenl(cases_on("l", "Loc", "loc"), @list.List([
      @tactics.all_tac, cases_on("a0", "Slot", "slot"),
    ])),
    rw([thm("callee_save_loc"), thm("ltl_undef_caller_save_regs"), @ind_types.distinctness("slot")]),
    @tactics.disch_tac, kildall_asm_rw([]),
  ]))
}

///|
fn allocation_frame_fundef(g : @tactics.Goal) -> @kernel.Thm raise {
  @simp.rewrite_rule(@list.List([
    thm("allocation_transf_fundef"), thm("transf_partial_fundef"), @ind_types.injectivity("res"),
  ]))(cminorgen_fact(g, "allocation_transf_fundef"))
}

///|
fn allocation_frame_external(g : @tactics.Goal) -> @tactics.Goalstate raise {
  let fact = (name : String) => cminorgen_fact(g, name)
  let fundef = @equal.sym(allocation_frame_fundef(g))
  let clean = @simp.rewrite_rule(@list.List([fundef, thm("ltl_funsig")]))
  let stacks = clean(fact("allocation_match_stackframes"))
  let ctx = allocation_args(@kernel.concl(stacks))
  let ls = @kernel.rand(@kernel.concl(fact("agree_callee_save")))
  let env = cminorgen_apply("allocation_senv_preserved", [fact("allocation_match_prog")])
  let call = cminorgen_apply("external_call_mem_extends", [
    fact("external_call"), fact("mem_extends"), clean(fact("val_lessdef_list")),
  ])
  seq([
    @tactics.subst1_tac(fundef),
    @tactics.choose_then(value => @tactics.choose_then(result => {
      let post = @bool.conjuncts_rule(result).to_array()
      let external = cminorgen_apply("external_call_symbols_preserved", [env, post[0]])
      let args = allocation_args(@kernel.concl(external))
      let undef = @kernel.mk_comb(@common.tm("ltl_undef_caller_save_regs"), ls)
      let read = @bool.specl(@list.List([ctx[4], args[5], undef]), thm("locmap_get_set_loc_result"))
      let output = @kernel.rand(@equal.lhs(@kernel.concl(read)))
      let step = @bool.mp(allocation_ltl_rule(14, [
        ctx[1], ctx[3], args[0], args[4], args[2], args[5], ls, args[3], output, args[6],
      ]), cminorgen_join([@kernel.refl(args[2]), external, @kernel.refl(output)]))
      let agree = @bool.specl(@list.List([ctx[4], args[5]]),
        cminorgen_apply("allocation_external_call_agree", [fact("agree_callee_save")]))
      let less = @equal.subs(@list.List([@equal.sym(read)]), post[1])
      let typed = cminorgen_apply("external_call_well_typed", [fact("external_call")])
      let next = cminorgen_apply("allocation_match_states_return", [stacks, less, agree, post[2], typed])
      rtlgen_step_result(@tactics.accept_tac(cminorgen_apply("smallstep_plus_one", [step])), next)
    })(value))(call),
  ])(g)
}

///|
// Invert the saved frame, then specialize its continuation to the
// returned value, actual register file and current target memory.
fn allocation_frame_resume() -> @tactics.Tactic raise {
  seq([
    cminorgen_invert("allocation_match_stackframes", [
      @lists.thm("NOT_CONS_NIL"), @ind_types.injectivity("list"), @ind_types.injectivity("rtl_stackframe"),
    ]),
    g => {
      let fact = (name : String) => cminorgen_fact(g, name)
      let run = allocation_args(@basics.dest_conj(@basics.dest_exists(g.1).1).0)
      let start = allocation_args(run[2])
      let stack = allocation_args(start[0])
      let frame = allocation_args(stack[0])
      let step = allocation_ltl_rule(15, [
        run[1], frame[0], frame[1], frame[2], frame[3], stack[1], start[1], start[2],
      ])
      let typed = fact("val_has_type")
      let value = allocation_args(@kernel.concl(typed))[0]
      let saved_steps = @bool.specl(@list.List([value, start[1], start[2]]), fact("forall"))
      let result = @bool.mp(saved_steps, fact("val_lessdef"))
      let ty = @kernel.rand(@basics.dest_imp(@kernel.concl(result)).0)
      let eq = tunneling_fact(g, @basics.mk_eq(ty, @kernel.rand(@kernel.concl(typed))))
      let wt = @equal.subs(@list.List([@equal.sym(eq)]), typed)
      let agree = @simp.rewrite_rule(@list.List([thm("ltl_parent_locset")]))(fact("agree_callee_save"))
      let resumed = @bool.mp(@bool.mp(result, wt), agree)
      let regs = cminorgen_apply("rtltyping_wt_regset_assign", [fact("rtltyping_wt_regset"), wt])
      @tactics.choose_then(pair => {
        let (steps, sat) = @bool.conj_pair(pair)
        let next = cminorgen_apply("allocation_match_states_intro", [
          fact("allocation_match_stackframes"), fact("allocation_transf_function"),
          fact("allocation_analyze"), fact("allocation_transfer"), sat,
          fact("mem_extends"), fact("rtltyping_wt_function"), regs,
        ])
        rtlgen_step_result(@tactics.accept_tac(allocation_plus(step, steps)), next)
      })(resumed)(g)
    },
  ])
}

///|
// Initialize the register file using the signature established at the
// entry check. The target allocates a frame of exactly the same size.
fn allocation_frame_entry(
  g : @tactics.Goal, tr : @kernel.Thm, internal : @kernel.Thm,
) -> @tactics.Goalstate raise {
  let fact = (name : String) => cminorgen_fact(g, name)
  let clean = @simp.rewrite_rule(@list.List([internal, thm("ltl_funsig")]))
  let stacks = clean(fact("allocation_match_stackframes"))
  let ctx = allocation_args(@kernel.concl(stacks))
  let ls = @kernel.rand(@kernel.concl(fact("agree_callee_save")))
  let wf = fact("rtltyping_wt_function")
  let params = @bool.conjunct1(@simp.rewrite_rule(@list.List([thm("rtltyping_wt_function")]))(wf))
  let typed = @simp.rewrite_rule(@list.List([@equal.sym(fact("rtl_fn_sig")), @equal.sym(params)]))(
    clean(fact("val_has_type_list")))
  let regs = cminorgen_apply("rtltyping_wt_init_regs", [typed])
  let param_values = @bool.specl(@list.List([ctx[4], ls]), thm("allocation_call_regs_param_values"))
  let args = @equal.subs(@list.List([@equal.sym(param_values)]), clean(fact("val_lessdef_list")))
  let entry = cminorgen_apply("allocation_compat_entry_satisf", [fact("allocation_compat_entry"), args])
  let sat = cminorgen_apply("allocation_can_undef_satisf", [fact("allocation_can_undef"), entry])
  let alloc = fact("mem_alloc")
  let bounds = allocation_args(@equal.lhs(@kernel.concl(alloc)))
  let ext = cminorgen_apply("mem_alloc_extends", [fact("mem_extends"), alloc])
  let allocated = @simp.rewrite_rule(@list.List([@int.int_arith(@common.tm("∀ x : Int, x <= x"))]))(
    @bool.specl(@list.List([bounds[1], bounds[2]]), ext))
  @tactics.choose_then(pair => {
    let (block, mem) = @bool.conj_pair(pair)
    let frame = @equal.subs(@list.List([fact("rtl_fn_stacksize")]), block)
    let caller = allocation_args(@equal.lhs(@kernel.concl(frame)))[0]
    let after = allocation_args(@equal.rhs(@kernel.concl(frame)))
    let saved = allocation_args(@kernel.concl(sat))[1]
    let call = @bool.mp(allocation_ltl_rule(13, [
      ctx[1], ctx[3], @kernel.rand(ctx[4]), ls, caller, after[0], after[1], saved,
    ]), @bool.conj(frame, @kernel.refl(saved)))
    let state = allocation_args(@kernel.rand(@kernel.concl(call)))
    let at = fact("ptree_get")
    let bb = @kernel.rand(@equal.rhs(@kernel.concl(at)))
    let start = @bool.mp(allocation_ltl_rule(0, [ctx[1]] + state + [bb]), at)
    allocation_moves(ctx[1], @kernel.rand(@kernel.concl(start)), fact("allocation_track_moves"),
      fact("allocation_wf_moves"), sat, regs, (run, out) => {
        let next = cminorgen_apply("allocation_match_states_intro", [
          stacks, tr, fact("allocation_analyze"), fact("allocation_transfer"), out, mem, wf, regs,
        ])
        let moves = allocation_append(cminorgen_apply("smallstep_star_one", [start]), run)
        rtlgen_step_result(@tactics.accept_tac(allocation_plus(call, allocation_branch(moves))), next)
      })
  })(allocated)(g)
}

///|
fn allocation_frame_internal(g : @tactics.Goal) -> @tactics.Goalstate raise {
  cminorgen_binds(1, allocation_frame_fundef(g), (xs, ret) => {
    let internal = @equal.sym(@simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))(ret))
    let inv = cminorgen_apply("allocation_transf_function_inv", [xs[0]])
    let info = @simp.rewrite_rule(@list.List([thm("allocation_transf_function_spec"), thm("allocation_entry_spec")]))(inv)
    seq([
      @tactics.subst1_tac(internal), @tactics.strip_assume_tac(info),
      goal => allocation_frame_entry(goal, xs[0], internal),
    ])
  })(g)
}

///|
fn allocation_step_frame(i : Int) -> @tactics.Tactic raise {
  match i {
    13 => allocation_frame_internal
    14 => allocation_frame_external
    15 => allocation_frame_resume()
    _ => raise Failure("unexpected allocation frame case")
  }
}

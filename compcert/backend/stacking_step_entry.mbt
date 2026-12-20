// CompCert v3.18, backend/Stackingproof.v. See stacking_states.mbt.
// Internal calls allocate a Mach frame and then execute its save code.
// Returning to a suspended caller changes the location set described
// by its frame, without changing memory.

///|
fn stacking_resume_caller(g : @tactics.Goal) -> @tactics.Goalstate raise {
  let facts = g.0.to_array().map(a => a.1)
  let get = (name : String) => stacking_hyp(facts, name)
  let wt = cminorgen_apply("lineartyping_wt_returnstate_agree", [get("lineartyping_wt_state")])
  let (saved, outgoing) = @bool.conj_pair(@simp.rewrite_rule(@list.List([thm("linear_parent_locset")]))(wt))
  let regs = get("stacking_agree_regs")
  let locs = get("stacking_agree_locs")
  let agree = cminorgen_apply("stacking_agree_locs_return", [locs, saved])
  let frame = @simp.rewrite_rule(@list.List([thm("stacking_stack_contents_cons"), stacking_assoc()]))(get("m_pred"))
  // Local slots agree with the saved caller. Outgoing slots are now
  // undefined, so any value still in the argument area is admissible.
  let same = @simp.rewrite_rule(@list.List([thm("agree_callee_save")]))(saved)
  let read = @bool.spec(@common.tm("S(Local, (ofs : Int), (ty : Typ))"), same)
  let locals = @simp.rewrite_rule(@list.List([thm("callee_save_loc"), @ind_types.distinctness("slot")]))(read)
  let args = @simp.rewrite_rule(@list.List([thm("lineartyping_outgoing_undef")]))(outgoing)
  let before = linearize_args(@kernel.concl(locs))
  let after = linearize_args(@kernel.concl(regs))[1]
  let update = @bool.specl(@list.List(before + [after, before[2]]), thm("stacking_frame_contents_exten"))
  let ready = @simp.rewrite_rule(@list.List([locals, args, thm("val_lessdef_iff")]))(update)
  let next = stacking_related(0, [
    get("stacking_match_stacks"), get("stacking_transf_function"), get("genv_find_funct_ptr"), regs, agree,
    get("inj_sp"), get("is_tail"), @drule.match_mp(ready)(frame),
  ])
  stacking_single(next, 17, [])(g)
}

///|
/// Before allocation the caller's stack is the frame for the parallel
/// allocation rule. The prologue returns the same stack framed by the
/// new function. Move it back to update its memory injection.
fn stacking_entry_memory(sep : @kernel.Thm, grow : @kernel.Thm) -> @kernel.Thm raise {
  let exchange = (name : String) => @simp.rewr_conv(
    @simp.rewrite_rule(@list.List([thm("massert_eqv_eq")]))(thm(name)))
  let swap_last = @equal.rand_conv(@equal.rand_conv(exchange("sep_comm")))
  let order = @equal.land_conv(@equal.thenc(swap_last, exchange("sep_swap23")))
  let top = stacking_swap(2, @equal.conv_rule(order, sep))
  stacking_swap(2, cminorgen_apply("stacking_stack_contents_change_meminj", [grow, top]))
}

///|
fn stacking_enter_function(g : @tactics.Goal) -> @tactics.Goalstate raise {
  let tm = @common.tm
  let mk = linearize_mk
  let args = linearize_args
  let facts = g.0.to_array().map(a => a.1)
  let get = (name : String) => stacking_hyp(facts, name)
  let (plus, matched) = @basics.dest_conj(@basics.dest_exists(g.1).1)
  let rao = @kernel.rand(args(plus)[0])
  let call = args(args(plus)[2])
  let src = args(args(matched)[2])
  let frame = mk("stacklayout_make_env", [mk("bounds_function_bounds", [src[1]])])
  let code = mk("stacking_transl_code", [frame, src[3]])
  let regs = mk("mach_undef_regs", [tm("destroyed_at_function_entry"), call[2]])
  let wt = get("lineartyping_wt_state")
  let stacks = get("stacking_match_stacks")
  let signature = @simp.rewrite_rule(@list.List([thm("linear_funsig")]))
  let (saved, outgoing) = @bool.conj_pair(signature(cminorgen_apply("lineartyping_wt_callstate_agree", [wt])))
  let typed = cminorgen_apply("lineartyping_wt_callstate_wt_regs", [wt])
  let sp = cminorgen_apply("stacking_match_stacks_type_sp", [stacks])
  let ra = cminorgen_apply("stacking_match_stacks_type_retaddr", [stacks])
  let commute = @simp.rewrite_rule(@list.List([thm("massert_eqv_eq")]))(thm("sep_comm"))
  let order = @equal.land_conv(@equal.thenc(@simp.rewr_conv(commute), @simp.rewr_conv(stacking_assoc())))
  let memory = @equal.conv_rule(order, get("m_pred"))
  let translated = @simp.rewrite_rule(@list.List([thm("stacking_transf_fundef"), thm("transf_partial_fundef")]))(
    get("stacking_transf_fundef"))
  cminorgen_binds(1, translated, (functions, eq) => {
    let ok = functions[0]
    let internal = @simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))(eq)
    let pointer = @simp.rewrite_rule(@list.List([@equal.sym(internal)]))(get("genv_find_funct_ptr"))
    let enter = cminorgen_apply("stacking_function_prologue_correct", [
      ok, get("stacking_agree_regs"), saved, outgoing, typed, @kernel.refl(src[4]), @kernel.refl(regs),
      get("mem_alloc"), sp, ra, memory,
    ])
    let result = @bool.specl(@list.List([rao, args(plus)[1], call[0], call[1], code]), enter)
    stacking_choose([
      "(j1 : \{op_injection_type})", "(tr1 : Mach_regset)", "(m2 : Mem)", "(sp1 : Positive)",
      "(m3 : Mem)", "(m4 : Mem)", "(m5 : Mem)",
    ], result, post => {
      let out = @bool.conjuncts_rule(post).to_array()
      let first = cminorgen_constructor("mach_step", 15, [pointer, out[0], out[1], out[2], @kernel.refl(regs)])
      let unfolded = cminorgen_apply("stacking_unfold_transf_function", [ok])
      let start = @simp.rewrite_rule(@list.List([unfolded, thm("mach_fn_code"), thm("stacking_transl_body")]))(
        @bool.spec(rao, first))
      let full = cminorgen_apply("smallstep_plus_left", [start, out[3]])
      let suspended = cminorgen_apply("stacking_match_stacks_change_meminj", [out[8], signature(stacks)])
      let tail = @bool.ispec(src[3], @bool.conjunct1(thm("is_tail_rules")))
      let next = stacking_related(0, [
        suspended, ok, pointer, out[4], out[5], out[7], tail, stacking_entry_memory(out[6], out[8]),
      ])
      stacking_success(next, seq([@tactics.match_mp_tac(full), rw([thm("eapp"), @lists.thm("APPEND")])]))
    })
  })(g)
}

///|
fn stacking_step_entry(enter : Bool) -> @tactics.Tactic raise {
  if enter {
    stacking_enter_function
  } else {
    seq([
      cminorgen_invert("stacking_match_stacks", [
        @ind_types.distinctness("list"), @ind_types.injectivity("list"), @ind_types.injectivity("linear_stackframe"),
      ]),
      stacking_resume_caller,
    ])
  }
}

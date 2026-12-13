// CompCert v3.18, backend/RTLgenproof.v. See rtlgen.mbt for the license.
// Call instructions, stack frames, entry to a callee and return to its caller.

///|
fn rtlgen_call_ge(g : @tactics.Goal) -> @kernel.Term raise {
  @kernel.rand(@kernel.concl(cminorgen_fact(g, "rtlgen_expr_genvs")))
}

///|
fn rtlgen_call_fundef(g : @tactics.Goal) -> @kernel.Thm raise {
  @simp.rewrite_rule(@list.List([
    thm("rtlgen_transl_fundef"), thm("transf_partial_fundef"), @ind_types.injectivity("res"),
  ]))(cminorgen_fact(g, "rtlgen_transl_fundef"))
}

///|
fn rtlgen_call_external(g : @tactics.Goal) -> @tactics.Goalstate raise {
  let fact = (s : String) => cminorgen_fact(g, s)
  let env = cminorgen_apply("rtlgen_senv_preserved", [fact("rtlgen_match_prog")])
  let call = cminorgen_apply("external_call_mem_extends", [
    fact("external_call"), fact("mem_extends"), fact("val_lessdef_list"),
  ])
  let cs = rtlgen_step_start(g)[0]
  seq([
    @tactics.subst1_tac(@equal.sym(rtlgen_call_fundef(g))),
    @tactics.choose_then(value => @tactics.choose_then(result => {
      let post = @bool.conjuncts_rule(result).to_array()
      let external = cminorgen_apply("external_call_symbols_preserved", [env, post[0]])
      let step = @bool.spec(cs, cminorgen_constructor("rtl_step", 11, [external]))
      let matched = cminorgen_constructor("rtlgen_match_states", 2, [
        fact("rtlgen_match_stacks"), post[1], post[2],
      ])
      rtlgen_plus(cminorgen_apply("smallstep_plus_one", [step]), matched)
    })(value))(call),
  ])(g)
}

///|
fn rtlgen_call_return() -> @tactics.Tactic raise {
  seq([
    cminorgen_invert("rtlgen_match_stacks", [
      @ind_types.distinctness("cminorsel_cont"), @ind_types.injectivity("cminorsel_cont"),
    ]),
    g => {
      let fact = (s : String) => cminorgen_fact(g, s)
      let start = rtlgen_step_start(g)
      let frame = @basics.strip_comb(start[0]).1.to_array()
      let saved = @basics.strip_comb(frame[0]).1.to_array()
      let step = @bool.specl(@list.List([
        rtlgen_call_ge(g), frame[1], saved[1], saved[2], saved[3], saved[0], start[1], saved[4], start[2],
      ]), cminorgen_constructor("rtl_step", 12, []))
      let wf = fact("rtlgen_map_wf")
      let update = cminorgen_apply("rtlgen_match_env_update_dest", [
        fact("val_lessdef"), wf, fact("rtlgen_reg_map_ok"), fact("rtlgen_match_env"),
      ])
      let cont = fact("rtlgen_tr_cont")
      let k = @basics.strip_comb(@kernel.concl(cont)).1.to_array()
      let skip = @bool.specl(@list.List([k[0], k[1], k[3], k[4], k[5], k[6], k[7]]),
        cminorgen_constructor("rtlgen_tr_stmt", 0, []))
      let matched = cminorgen_constructor("rtlgen_match_states", 0, [
        wf, skip, fact("rtlgen_tr_fun"), cont, update, fact("mem_extends"),
      ])
      rtlgen_plus(cminorgen_apply("smallstep_plus_one", [step]), matched)(g)
    },
  ])
}

///|
/// Parameter registers and locals are precisely those supplied by the
/// function translation. Relate the initial register file to the source
/// environment before entering the body.
fn rtlgen_call_entry(g : @tactics.Goal) -> @tactics.Goalstate raise {
  let fact = (s : String) => cminorgen_fact(g, s)
  let start = rtlgen_step_start(g)
  let tf = @kernel.rand(start[1])
  let project = (name : String) => @simp.rewrite_conv(@list.List([thm(name)]))(
    @kernel.mk_comb(@common.tm(name), tf))
  let lift = (proof : @kernel.Thm) => @equal.subs(@list.List([@equal.sym(project("rtl_fn_code"))]), proof)
  let args = fact("val_lessdef_list")
  let params = cminorgen_fact(g, "rtlgen_add_vars", index=1)
  let vars = fact("rtlgen_add_vars")
  let env = cminorgen_apply("rtlgen_match_init_env_init_reg", [params, vars, args])
  let s0 = @kernel.rand(@equal.lhs(@kernel.concl(params)))
  let init = @bool.spec(s0, thm("rtlgen_init_mapping_valid"))
  let valid = @bool.conjunct2(cminorgen_apply("rtlgen_add_vars_valid", [params, init]))
  let wf1 = cminorgen_apply("rtlgen_add_vars_wf", [params, thm("rtlgen_init_mapping_wf"), init])
  let wf = cminorgen_apply("rtlgen_add_vars_wf", [vars, wf1, valid])
  let body = lift(fact("rtlgen_tr_stmt"))
  let tr = @basics.strip_comb(@kernel.concl(body)).1.to_array()
  let frame = cminorgen_constructor("rtlgen_tr_fun", 0, [
    @kernel.refl(tr[8]), body, project("rtl_fn_stacksize"),
  ])
  let stack = cminorgen_apply("rtlgen_tr_cont_of_stacks", [fact("rtlgen_match_stacks"), lift(fact("ptree_get"))])
  let cont = @bool.specl(@list.List([tr[1], tr[6]]), stack)
  let typed = cminorgen_apply("has_argtype_list_lessdef", [fact("val_has_argtype_list"), args])
  let alloc = fact("mem_alloc")
  let bounds = @basics.strip_comb(@equal.lhs(@kernel.concl(alloc))).1.to_array()
  let ext = cminorgen_apply("mem_alloc_extends", [fact("mem_extends"), alloc])
  let allocated = @simp.rewrite_rule(@list.List([@int.int_arith(@common.tm("∀ x : Int, x <= x"))]))(
    @bool.specl(@list.List([bounds[1], bounds[2]]), ext))
  @tactics.choose_then(pair => {
    let (block, mem) = @bool.conj_pair(pair)
    let step = cminorgen_constructor("rtl_step", 10, [
      @equal.subs(@list.List([@equal.sym(project("rtl_fn_sig"))]), typed),
      @equal.subs(@list.List([@equal.sym(project("rtl_fn_stacksize"))]), block),
    ])
    let entry = @bool.specl(@list.List([rtlgen_call_ge(g), start[0]]), step)
    let exec = @simp.rewrite_rule(@list.List([thm("rtl_fn_entrypoint"), thm("rtl_fn_params")]))(entry)
    let matched = cminorgen_constructor("rtlgen_match_states", 0, [wf, body, frame, cont, env, mem])
    rtlgen_plus(cminorgen_apply("smallstep_plus_one", [exec]), matched)
  })(allocated)(g)
}

///|
fn rtlgen_call_internal(g : @tactics.Goal) -> @tactics.Goalstate raise {
  cminorgen_binds(1, rtlgen_call_fundef(g), (xs, result) => {
    let eq = @simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))(result)
    let spec = cminorgen_apply("rtlgen_transl_function_charact", [xs[0]])
    seq([@tactics.subst1_tac(@equal.sym(eq)), @tactics.assume_tac(spec),
      cminorgen_invert("rtlgen_tr_function", []), rtlgen_call_entry])
  })(g)
}

///|
/// A tail call reuses its caller's continuation after freeing the current
/// frame. A normal call saves the register file after evaluating arguments.
fn rtlgen_call_enter(
  g : @tactics.Goal, tail : Bool, prefix : @kernel.Thm, args : Array[@kernel.Thm],
  lookup : @kernel.Thm, translated : @kernel.Thm,
) -> @tactics.Tactic raise {
  let fact = (s : String) => cminorgen_fact(g, s)
  let reached = @basics.strip_comb(@kernel.rand(@kernel.concl(prefix))).1.to_array()
  let sig = cminorgen_apply("rtlgen_sig_transl_function", [translated])
  let operands = [fact("ptree_get"), lookup, sig]
  let finish = (step : @kernel.Thm, stack : @kernel.Thm, mem : @kernel.Thm) => {
    let right = cminorgen_apply("smallstep_plus_right", [prefix, step])
    let exec = @simp.rewrite_rule(@list.List([thm("E0_left")]))(
      @bool.spec(@common.tm("(NIL : List[Event])"), right))
    let matched = cminorgen_constructor("rtlgen_match_states", 1, [translated, stack, args[2], mem])
    rtlgen_plus(exec, matched)
  }
  if tail {
    let stack = @bool.conjunct1(cminorgen_apply("rtlgen_match_stacks_call_cont", [fact("rtlgen_tr_cont")]))
    let size = fact("rtl_fn_stacksize")
    let release = cminorgen_apply("mem_free_parallel_extends", [args[4], fact("mem_free")])
    @tactics.choose_then(h => {
      let (free, mem) = @bool.conj_pair(h)
      let freed = @equal.subs(@list.List([@equal.sym(size)]), free)
      let step = @bool.spec(reached[0], cminorgen_constructor("rtl_step", 5, operands + [freed]))
      finish(step, stack, mem)
    })(release)
  } else {
    let stack = @bool.spec(reached[2], cminorgen_constructor("rtlgen_match_stacks", 1, [
      fact("rtlgen_map_wf"), fact("rtlgen_tr_fun"), args[1], fact("rtlgen_reg_map_ok"), fact("rtlgen_tr_cont"),
    ]))
    let step = @bool.specl(@list.List([reached[2], reached[0], reached[5]]),
      cminorgen_constructor("rtl_step", 4, operands))
    finish(step, stack, args[4])
  }
}

///|
fn rtlgen_call_dispatch(tail : Bool, direct : Bool) -> @tactics.Tactic {
  g => {
    let fact = (s : String) => cminorgen_fact(g, s)
    let prog = fact("rtlgen_match_prog")
    let found = fact("genv_find_funct")
    let callee = cminorgen_apply("rtlgen_functions_translated", [prog, found])
    let instr = @basics.strip_comb(@kernel.rand(@kernel.rand(@kernel.concl(fact("ptree_get"))))).1.to_array()
    let env = fact("rtlgen_match_env")
    let ext = fact("mem_extends")
    @tactics.choose_then(h => {
      let (target, translated) = @bool.conj_pair(h)
      let dispatch = (prefix : @kernel.Thm, args : Array[@kernel.Thm], laws : Array[@kernel.Thm]) => {
        let rs = @kernel.rand(@kernel.concl(args[1]))
        let find = @basics.list_mk_comb(@common.tm("rtl_find_function"),
          @list.List([rtlgen_call_ge(g), instr[1], rs]))
        let lookup = @simp.rewrite_conv(@list.List([thm("rtl_find_function")] + laws))(find)
        rtlgen_call_enter(g, tail, prefix, args, lookup, translated)
      }
      if direct {
        let symbols = cminorgen_apply("rtlgen_symbols_preserved", [prog])
        let ptr = @simp.rewrite_rule(@list.List([thm("genv_find_funct_find_funct_ptr")]))(target)
        rtlgen_step_eval(g, "exprlist", env, ext, args =>
          dispatch(args[0], args, [symbols, fact("genv_find_symbol"), ptr]))
      } else {
        // Successful lookup means the source value cannot be Vundef.
        // The list translation protects its register while evaluating the arguments.
        let pointer = cminorgen_apply("genv_find_funct_inv", [found])
        rtlgen_step_eval(g, "expr", env, ext, fnptr =>
          rtlgen_step_eval(g, "exprlist", fnptr[1], fnptr[4], args =>
            @tactics.choose_then(ptr => {
              let prefix = @simp.rewrite_rule(@list.List([thm("E0_left")]))(
                cminorgen_apply("smallstep_star_append", [fnptr[0], args[0]]))
              let equal = @simp.rewrite_rule(@list.List([
                ptr, thm("val_lessdef_cases"), @ind_types.distinctness("val"),
              ]))(fnptr[2])
              let same = @kernel.trans(equal, @equal.sym(ptr))
              let keep = @simp.rewrite_rule(@list.List([@lists.thm("MEM")]))(
                @bool.spec(@kernel.rand(instr[1]), args[3]))
              dispatch(prefix, args, [keep, same, target])
            })(pointer)))
      }
    })(callee)(g)
  }
}

///|
fn rtlgen_step_call(i : Int, direct : Bool) -> @tactics.Tactic raise {
  match i {
    5 | 6 => seq([
      cminorgen_invert("cminorsel_eval_expr_or_symbol", [
        @ind_types.distinctness("sum"), @ind_types.injectivity("sum"),
      ]),
      if i == 6 { cminorgen_invert("rtlgen_tr_fun", []) } else { @tactics.all_tac },
      rtlgen_call_dispatch(i == 6, direct),
    ])
    20 => rtlgen_call_internal
    21 => rtlgen_call_external
    22 => rtlgen_call_return()
    _ => raise Failure("unexpected RTLgen call step")
  }
}

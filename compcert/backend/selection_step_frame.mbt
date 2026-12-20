// CompCert v3.18, Selectionproof.v, function entry and returns.
// See selection.mbt for the license.

///|
/// The implicit return and the two explicit forms all free one stack
/// block. Only an explicit return discards intervening continuations.
fn selection_step_leave(i : Int) -> @tactics.Tactic {
  g => {
    let fact = (name : String) => cminorgen_fact(g, name)
    let cont = fact("selection_match_cont")
    let mem = fact("mem_extends")
    let size = cminorgen_apply("selection_stackspace_function_translated", [fact("selection_sel_function")])
    let st = @simp.rewrite_rule(@list.List([
      thm("selection_sel_stmt"), thm("option_map"), @ind_types.injectivity("res"),
    ]))(fact("selection_sel_stmt"))
    let (call, is_call) = if i == 2 {
      let p = cminorgen_apply("selection_match_is_call_cont", [cont, fact("cminor_is_call_cont")])
      (@bool.conjunct1(p), [@bool.conjunct2(p)])
    } else {
      (cminorgen_apply("selection_call_cont_commut", [cont]), [])
    }
    let release = cminorgen_apply("mem_free_parallel_extends", [mem, fact("mem_free")])
    seq([
      rw([@equal.sym(st)]),
      @tactics.choose_then(h => {
        let (free, ext) = @bool.conj_pair(h)
        let dealloc = @simp.rewrite_rule(@list.List([@equal.sym(size)]))(free)
        let finish = (premises : Array[@kernel.Thm], value : @kernel.Thm) => {
          let matched = cminorgen_constructor("selection_match_states", 2, [call, value, ext])
          selection_one_step(matched, i, premises + [dealloc])
        }
        if i == 17 {
          let ready = selection_step_eval(g, "expr")
          @tactics.choose_then(pair => finish([@bool.conjunct1(pair)], @bool.conjunct2(pair)))(ready)
        } else {
          finish(is_call, @bool.spec(@common.tm("Vundef"), @bool.conjunct1(thm("val_lessdef_rules"))))
        }
      })(release),
    ])(g)
  }
}

///|
/// A normal return pops the saved caller. In the inlined case the
/// builtin has already updated the caller's environment.
fn selection_step_resume(inlined : Bool) -> @tactics.Tactic raise {
  let saved = if inlined {
    @tactics.all_tac
  } else {
    cminorgen_invert("selection_match_call_cont",
      [@ind_types.distinctness("cminor_cont"), @ind_types.injectivity("cminor_cont")])
  }
  seq([saved, g => {
    let fact = (id : String) => cminorgen_fact(g, id)
    let env = fact("selection_env_lessdef")
    let (_, state) = cminorgen_target(g)
    if inlined {
      let skip = @bool.spec(state[3], selection_match_skip(g, env, fact("mem_extends")))
      seq([@tactics.disj2_tac, @tactics.disj1_tac,
        rw([thm("selection_measure"), thm("e0"), skip]), @tactics.conv_tac(@calc_num.num_reduce_conv)])(g)
    } else {
      let frame = @basics.strip_comb(state[1]).1.to_array()
      let updated = @bool.spec(frame[0], cminorgen_apply("selection_set_optvar_lessdef", [env, fact("val_lessdef")]))
      let skip = @bool.spec(frame[2], selection_match_skip(g, updated, fact("mem_extends")))
      selection_one_step(skip, 22, [])(g)
    }
  }])
}

///|
/// Enter the translated function with exactly the source stack bounds.
/// Arguments may be more defined in the target, so reconstruct the
/// environment through parameter and local initialization.
fn selection_step_entry() -> @tactics.Tactic {
  g => {
    let tm = @common.tm
    let fact = (name : String) => cminorgen_fact(g, name)
    let caller = cminorgen_apply("selection_match_cont_other", [fact("selection_match_call_cont")])
    let args = fact("val_lessdef_list")
    let typed = cminorgen_apply("has_argtype_list_lessdef", [fact("val_has_argtype_list"), args])
    let alloc = fact("mem_alloc")
    let bounds = @basics.strip_comb(@equal.lhs(@kernel.concl(alloc))).1.to_array()
    let ext = cminorgen_apply("mem_alloc_extends", [fact("mem_extends"), alloc])
    let allocated = @simp.rewrite_rule(@list.List([@int.int_arith(tm("∀ x : Int, x <= x"))]))(
      @bool.specl(@list.List([bounds[1], bounds[2]]), ext))
    let (_, body) = @basics.dest_exists(@basics.dest_disj(g.1).0)
    let s2 = @equal.lhand(@basics.dest_conj(body).1)
    let source = @basics.strip_comb(s2).1.to_array()
    let locals = @basics.strip_comb(source[4]).1.to_array()
    let ids = @kernel.rand(locals[1])
    let params = @bool.spec(ids, cminorgen_apply("selection_set_params_lessdef", [args]))
    let env = @bool.spec(locals[0], cminorgen_apply("selection_set_locals_lessdef", [params]))
    let tr = @simp.rewrite_rule(@list.List([
      thm("selection_match_fundef"), thm("selection_sel_fundef"), thm("transf_partial_fundef"),
    ]))(fact("selection_match_fundef"))
    @tactics.choose_then(h => cminorgen_binds(1, @bool.conjunct2(h), (xs, result) => {
      let eq = @equal.sym(@simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))(result))
      let fields = @bool.conjuncts_rule(cminorgen_apply("selection_sel_function_inv", xs)).to_array()
      @tactics.choose_then(body => {
        let (checked, stmt) = @bool.conj_pair(body)
        let opts = @basics.strip_comb(@equal.lhs(@kernel.concl(stmt))).1.to_array()
        let cont = @bool.specl(@list.List([opts[4], opts[5], opts[6]]), caller)
        @tactics.choose_then(pair => {
          let (block, mem) = @bool.conj_pair(pair)
          let matched = @bool.spec(source[3], cminorgen_constructor("selection_match_states", 0,
            [fact("linkorder_program"), xs[0], checked, cont, stmt, env, mem]))
          seq([
            rw([eq]), @tactics.disj1_tac, @tactics.exists_tac(@kernel.rand(@kernel.concl(matched))),
            @tactics.thenl(@tactics.conj_tac, @list.List([
              seq([
                @tactics.match_mp_tac(thm("smallstep_plus_one")),
                @tactics.match_mp_tac(cminorgen_constructor("cminorsel_step", 20, [])),
                rw([fields[1], fields[2], fields[3], fields[4], typed, block]),
              ]),
              @tactics.accept_tac(matched),
            ])),
          ])
        })(allocated)
      })(fields[0])
    }))(tr)(g)
  }
}

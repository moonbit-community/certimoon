// CompCert v3.18, backend/RTLgenproof.v. See rtlgen.mbt for the license.
// Single expression evaluations ending with a move, operation, load,
// builtin or external call.

///|
fn rtlgen_expr_variable(i : Int) -> @tactics.Tactic {
  g => {
    let fact = (key : String) => cminorgen_fact(g, key)
    let (name, lookup) = if i == 0 { ("var", "ptree_get") } else { ("letvar", "list_nth_z") }
    let env = fact("rtlgen_match_env")
    let less = cminorgen_apply("rtlgen_match_env_find_" + name, [
      env, cminorgen_fact(g, lookup, index=1), fact(lookup),
    ])
    let movement = cminorgen_apply("rtlgen_tr_move_correct", [fact("rtlgen_tr_move")])
    let start = rtlgen_expr_start(g)
    let tge = @kernel.rand(@kernel.concl(fact("rtlgen_expr_genvs")))
    let run = @bool.specl(@list.List([tge, start[0], start[2], start[4], start[5]]), movement)
    @tactics.choose_then(h => {
      let fields = @bool.conjuncts_rule(h).to_array()
      let state = @basics.strip_comb(@kernel.rand(@kernel.concl(fields[0]))).1.to_array()
      let result = @simp.rewrite_rule(@list.List([@equal.sym(fields[1])]))(less)
      let invariant = (matched : @kernel.Thm) => @tactics.match_mp_tac(
        @drule.match_mp(thm("rtlgen_match_env_invariant"))(matched))
      let same = (d : @kernel.Thm) => seq([
        rw([@bool.conjunct2(d), thm("cminor_set_optvar")]),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([invariant(env), op_meson([@simp.rewrite_rule(@list.List([@equal.sym(@bool.conjunct1(d))]))(fields[1]), fields[2]])]),
          op_meson([@simp.rewrite_rule(@list.List([@equal.sym(@bool.conjunct1(d))]))(fields[1]), fields[2]]),
        ])),
      ])
      let copy = (d : @kernel.Thm) => {
        let updated = cminorgen_apply("rtlgen_match_env_update_dest", [
          less, fact("rtlgen_map_wf"), @bool.conjunct1(d), env,
        ])
        @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([invariant(updated), rw([thm("pmap_gsspec")]), @tactics.gen_tac, @tactics.disch_tac,
            @class.cond_cases_tac, op_meson([fields[1], fields[2]])]),
          op_meson([@bool.conjunct2(d), fields[2]]),
        ]))
      }
      seq([
        @tactics.exists_tac(state[4]), @tactics.exists_tac(state[5]),
        rw([fields[0], result, fact("mem_extends")]),
        @tactics.first_x_assum(d => {
          guard @basics.is_disj(@kernel.concl(d)) else { raise Failure("expected move destination") }
          @tactics.pop_assum_list(_ => @tactics.disj_cases_then2(same, copy)(d))
        }),
      ])
    })(run)(g)
  }
}

///|
/// Append one silent RTL instruction. The RTL rules use NIL, while
/// simulation lemmas name the empty event list e0.
fn rtlgen_expr_append(run : @kernel.Thm, step : @kernel.Thm) -> @kernel.Thm raise {
  let one = cminorgen_apply("smallstep_star_one", [step])
  let star = cminorgen_apply("smallstep_star_append", [run, one])
  @simp.rewrite_rule(@list.List([thm("E0_left"), @equal.sym(thm("e0"))]))(star)
}

///|
fn rtlgen_expr_instruction(i : Int) -> @tactics.Tactic {
  g => {
    let fact = (key : String) => cminorgen_fact(g, key)
    let wf = fact("rtlgen_map_wf")
    let start = rtlgen_expr_start(g)
    let genvs = @bool.conjuncts_rule(@simp.rewrite_rule(@list.List([
      thm("rtlgen_expr_genvs"),
    ]))(fact("rtlgen_expr_genvs"))).to_array()
    let code = fact("ptree_get")
    let keep = (same : @kernel.Thm) => @tactics.first_assum(h => {
      guard @basics.is_neg(@kernel.concl(h)) else { raise Failure("expected protected registers") }
      @tactics.pop_assum_list(_ => op_meson([same, h, thm("pmap_gso")]))
    })
    rtlgen_expr_run(g, "exprlist", fact("rtlgen_transl_exprlist_prop"), wf,
      fact("rtlgen_tr_exprlist"), fact("rtlgen_match_env"), fact("mem_extends"), prefix => {
        let step = (index : Int, premises : Array[@kernel.Thm]) => @bool.spec(
          start[0], cminorgen_constructor("rtl_step", index, [code] + premises))
        let finish = (run : @kernel.Thm, less : @kernel.Thm, ext : @kernel.Thm) => {
          let env = cminorgen_apply("rtlgen_match_env_update_dest", [
            less, wf, fact("rtlgen_reg_map_ok"), prefix[1],
          ])
          let rs = @kernel.rand(@kernel.concl(env))
          let mem = @kernel.rand(@kernel.concl(ext))
          seq([
            @tactics.exists_tac(rs), @tactics.exists_tac(mem),
            rw([run, env, ext, thm("pmap_gss"), less]), keep(prefix[3]),
          ])
        }
        let op = (name : String, args : Array[@kernel.Thm],
          next : (@kernel.Thm, @kernel.Thm) -> @tactics.Tactic raise) => {
          let ev = cminorgen_apply(name + "_lessdef", args + [fact(name)])
          let preserved = cminorgen_apply(name + "_preserved", [genvs[0]])
          @tactics.choose_then(h => {
            let (result, less) = @bool.conj_pair(h)
            next(@simp.rewrite_rule(@list.List([@equal.gsym(preserved)]))(result), less)
          })(ev)
        }
        match i {
          1 => op("eval_operation", [prefix[2], prefix[4]], (eval, less) =>
            finish(rtlgen_expr_append(prefix[0], step(1, [eval])), less, prefix[4]))
          2 => op("eval_addressing", [prefix[2]], (eval, less) => {
            let load = cminorgen_apply("mem_loadv_extends", [prefix[4], fact("mem_loadv"), less])
            @tactics.choose_then(h =>
              finish(rtlgen_expr_append(prefix[0], step(2, [eval, @bool.conjunct1(h)])), @bool.conjunct2(h), prefix[4]))(load)
          })
          _ => {
            let extended = cminorgen_apply("external_call_mem_extends", [
              fact("external_call"), prefix[4], prefix[2],
            ])
            @tactics.choose_then(h => @tactics.choose_then(result => {
              let post = @bool.conjuncts_rule(result).to_array()
              let call = cminorgen_apply("external_call_symbols_preserved", [genvs[2], post[0]])
              let reached = @basics.strip_comb(@kernel.rand(@kernel.concl(prefix[0]))).1.to_array()
              let tge = @kernel.rand(@kernel.concl(fact("rtlgen_expr_genvs")))
              let run = if i == 6 {
                let rl = @kernel.rand(@kernel.concl(fact("rtlgen_tr_exprlist")))
                let args = @bool.specl(@list.List([tge, reached[4], reached[2], reached[5], rl]),
                  thm("rtlgen_eval_builtin_args_trivial"))
                let last = @simp.rewrite_rule(@list.List([thm("regmap_setres")]))(step(6, [args, call]))
                rtlgen_expr_append(prefix[0], last)
              } else {
                let found = @drule.match_mp(genvs[1])(fact("genv_find_funct_ptr"))
                rtlgen_expr_external(prefix[0], reached, tge, code, genvs[0], fact("genv_find_symbol"), found, call)
              }
              finish(run, post[1], post[2])
            })(h))(extended)
          }
        }
      })(g)
  }
}

///|
fn prove_rtlgen_builtin_args_trivial() -> Unit raise {
  let ba = @bool.conjunct1(thm("eval_builtin_arg_rules"))
  let lists = thm("list_forall2_rules")
  lemma("rtlgen_eval_builtin_args_trivial", (
    $|∀ ge : \{rtlgen_tge}, ∀ rs : \{rtlgen_rs}, ∀ sp : Val, ∀ m : Mem, ∀ rl : List[Positive],
    #|eval_builtin_args(genv_to_senv(ge), (r : Positive) => pmap_get(r, rs), sp, m,
    #|  MAP(BA, rl), MAP((r : Positive) => pmap_get(r, rs), rl))
  ), seq([
    rw([thm("eval_builtin_args")]),
    @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac,
    @lists.list_induct_tac, rw([@lists.thm("MAP"), @bool.conjunct1(lists)]),
    @tactics.match_mp_tac(@bool.conjunct2(lists)), @tactics.conj_tac,
    @tactics.first(@list.List([
      @tactics.first_assum(h => @tactics.accept_tac(h)),
      g => {
        let args = @basics.strip_comb(g.1).1.to_array()
        let step = @bool.ispecl(@list.List([args[0], args[2], args[3], args[1], @kernel.rand(args[4])]), ba)
        @tactics.accept_tac(@equal.conv_rule(@equal.depth_conv(@equal.beta_conv), step))(g)
      },
    ])),
  ]))
}

///|
/// An external expression follows three RTL transitions. The first
/// pushes the return frame, the second calls the external function and
/// the third restores the caller's state and result register.
fn rtlgen_expr_external(
  prefix : @kernel.Thm, reached : Array[@kernel.Term], tge : @kernel.Term,
  code : @kernel.Thm, symbols : @kernel.Thm, symbol : @kernel.Thm,
  found : @kernel.Thm, call : @kernel.Thm,
) -> @kernel.Thm raise {
  let instr = @basics.strip_comb(@kernel.rand(@kernel.rand(@kernel.concl(code)))).1.to_array()
  let find = @basics.list_mk_comb(@common.tm("rtl_find_function"), @list.List([tge, instr[1], reached[4]]))
  let lookup = @simp.rewrite_conv(@list.List([thm("rtl_find_function"), symbols, symbol, found]))(find)
  let fd = @kernel.rand(@kernel.rand(@kernel.concl(found)))
  let sg = @simp.rewrite_conv(@list.List([thm("rtl_funsig")]))(@kernel.mk_comb(@common.tm("rtl_funsig"), fd))
  let enter = @bool.specl(@list.List([reached[2], reached[0], reached[5]]),
    cminorgen_constructor("rtl_step", 4, [code, lookup, sg]))
  let stack = @basics.strip_comb(@kernel.rand(@kernel.concl(enter))).1.unsafe_nth(0)
  let invoke = @bool.spec(stack, cminorgen_constructor("rtl_step", 11, [call]))
  let result = @basics.strip_comb(@kernel.rand(@kernel.concl(invoke))).1.to_array()
  let return_step = @bool.specl(@list.List([
    tge, reached[0], reached[1], reached[2], instr[4], instr[3], result[1], reached[4], result[2],
  ]), cminorgen_constructor("rtl_step", 12, []))
  rtlgen_expr_append(rtlgen_expr_append(rtlgen_expr_append(prefix, enter), invoke), return_step)
}

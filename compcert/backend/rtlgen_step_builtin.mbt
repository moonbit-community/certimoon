// CompCert v3.18, backend/RTLgenproof.v, builtin step.
// See rtlgen.mbt for the license.

///|
/// The register values are fixed. Lift any loads in a compound builtin
/// argument from the source memory to the memory after argument evaluation.
fn rtlgen_builtin_loads(eval : @kernel.Thm, ext : @kernel.Thm) -> @kernel.Thm raise {
  let args = @basics.strip_comb(@kernel.concl(eval)).1.to_array()
  let mem = @kernel.rand(@kernel.concl(ext))
  let law = @bool.ispecl(@list.List([args[0], args[1], args[1], args[2], args[3], mem]),
    thm("eval_builtin_args_lessdef"))
  let refl = @bool.conjunct1(thm("val_lessdef_rules"))
  let lifted = @simp.rewrite_rule(@list.List([refl]))(law)
  rtlgen_apply(lifted, [ext, eval])
}

///|
fn rtlgen_builtin_execute(
  g : @tactics.Goal, prefix : Array[@kernel.Thm], args : @kernel.Thm, less : @kernel.Thm,
) -> @tactics.Tactic raise {
  let fact = (name : String) => cminorgen_fact(g, name)
  let prog = fact("rtlgen_match_prog")
  let symbols = cminorgen_apply("rtlgen_symbols_preserved", [prog])
  let senv = cminorgen_apply("rtlgen_senv_preserved", [prog])
  let operands = cminorgen_apply("eval_builtin_args_preserved", [symbols, args])
  let extended = cminorgen_apply("external_call_mem_extends", [fact("external_call"), prefix[4], less])
  @tactics.choose_then(value => @tactics.choose_then(result => {
    let post = @bool.conjuncts_rule(result).to_array()
    let call = cminorgen_apply("external_call_symbols_preserved", [senv, post[0]])
    let trace = @basics.strip_comb(@kernel.concl(call)).1.unsafe_nth(4)
    let step = @bool.spec(rtlgen_step_start(g)[0], cminorgen_constructor("rtl_step", 6,
      [fact("ptree_get"), operands, call]))
    let right = cminorgen_apply("smallstep_plus_right", [prefix[0], step])
    let exec = @simp.rewrite_rule(@list.List([thm("E0_left")]))(@bool.spec(trace, right))
    let env = cminorgen_apply("rtlgen_match_env_update_res", [
      post[1], fact("rtlgen_map_wf"), fact("rtlgen_tr_builtin_res"), prefix[1],
    ])
    rtlgen_plus(exec, rtlgen_match_skip(g, env, post[2]))
  })(value))(extended)
}

///|
fn rtlgen_step_builtin() -> @tactics.Tactic {
  let trans = thm("lessdef_list_trans")
  g => {
    let source = cminorgen_apply("rtlgen_invert_eval_builtin_args", [cminorgen_fact(g, "list_forall2")])
    let env = cminorgen_fact(g, "rtlgen_match_env")
    let ext = cminorgen_fact(g, "mem_extends")
    @tactics.choose_then(parts => {
      let (expressions, args) = @bool.conj_pair(parts)
      seq([@tactics.assume_tac(expressions), goal =>
        rtlgen_step_eval(goal, "exprlist", env, ext, prefix => {
          let converted = cminorgen_apply("rtlgen_transl_eval_builtin_args", [prefix[2], args])
          @tactics.choose_then(values => {
            let (eval, first) = @bool.conj_pair(values)
            @tactics.choose_then(lifted => {
              let (target, second) = @bool.conj_pair(lifted)
              rtlgen_builtin_execute(g, prefix, target, rtlgen_apply(trans, [first, second]))
            })(rtlgen_builtin_loads(eval, prefix[4]))
          })(converted)
        })(goal)])
    })(source)(g)
  }
}

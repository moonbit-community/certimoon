// CompCert v3.18, backend/RTLgenspec.v. See rtlgen.mbt for the license.
// A successful translation exposes the parameter and local allocations,
// the body entry point and the return node in the final graph.

///|
fn rtlgen_function_invert() -> @tactics.Tactic raise {
  let ok = @ind_types.injectivity("res")
  let unpack = (name : String) => @tactics.first_x_assum(run => {
    let inv = cminorgen_apply("rtlgen_" + name + "_inversion", [run])
    @tactics.strip_assume_tac(@simp.rewrite_rule(@list.List([
      thm("rtlgen_ret"), ok, @pair.thm("PAIR_EQ"),
    ]))(inv))
  })
  let bind = unpack("bind")
  let bind2 = unpack("bind2")
  seq([@tactics.repeat_tac(@tactics.gen_tac), rw([thm("rtlgen_transl_function")]),
    @tactics.disch_then(h => @tactics.strip_assume_tac(@simp.rewrite_rule(@list.List([
      @pair.thm("EXISTS_PAIR_THM"), @pair.thm("FST"), @pair.thm("SND"), ok,
      thm("rtlgen_transl_fun"),
    ]))(cminorgen_apply("bind_inversion", [h])))),
    bind, bind2, bind2, bind, bind, bind, subst_vars(),
  ])
}

///|
let rtlgen_function_goal : String = rtlgen_function_params + (
  #|∀ tf : Rtl_function, rtlgen_transl_function(likely, f) == OK(tf) → rtlgen_tr_function(f, tf)
)

///|
fn rtlgen_function_charact(stmt : @kernel.Thm) -> @tactics.Tactic raise {
  seq([rtlgen_function_invert(), g => {
    let labels = cminorgen_fact(g, "rtlgen_reserve_labels")
    let params = cminorgen_fact(g, "rtlgen_add_vars", index=1)
    let vars = cminorgen_fact(g, "rtlgen_add_vars")
    let result = cminorgen_fact(g, "rtlgen_new_reg")
    let instr = cminorgen_fact(g, "rtlgen_add_instr")
    let body = cminorgen_fact(g, "rtlgen_transl_stmt")
    let wf = [thm("rtlgen_init_state_wf")]
    let growth = []
    let expand = @simp.rewrite_rule(@list.List([thm("rtlgen_preserves")]))
    let steps = [
      ("reserve_labels", labels), ("add_vars", params), ("add_vars", vars),
      ("new_reg", result), ("add_instr", instr), ("transl_stmt", body),
    ]
    for j, item in steps {
      let (name, run) = item
      let law = expand(thm("rtlgen_" + name + "_preserves"))
      let (valid, incr) = @bool.conj_pair(rtlgen_apply(law, [wf[j], run]))
      wf.push(valid)
      growth.push(incr)
    }
    let start = @kernel.rand(@kernel.dest_eq(@kernel.concl(params)).0)
    let init = @bool.spec(start, thm("rtlgen_init_mapping_valid"))
    let allocated = (run : @kernel.Thm, before : @kernel.Thm) =>
      @bool.conjunct2(cminorgen_apply("rtlgen_add_vars_valid", [run, before]))
    let mapped = allocated(vars, allocated(params, init))
    let before = cminorgen_apply("rtlgen_state_incr_trans", [growth[3], growth[4]])
    let ready = cminorgen_apply("rtlgen_map_valid_incr", [before, mapped])
    let call = @kernel.dest_eq(@kernel.concl(body)).0
    let orret = @basics.strip_comb(call).1.unsafe_nth(7)
    let sg = @basics.strip_comb(orret).1.unsafe_nth(0)
    let ret = @bool.spec(sg, cminorgen_apply("rtlgen_new_reg_return_ok", [result, mapped]))
    let usable = cminorgen_apply("rtlgen_return_reg_ok_incr", [ret, growth[4]])
    let translated = rtlgen_apply(stmt, [body, wf[5], ready, usable])
    let at = cminorgen_apply("rtlgen_add_instr_at", [instr])
    let emitted = cminorgen_apply("rtlgen_instr_at_incr", [growth[5], at])
    @tactics.accept_tac(cminorgen_constructor("rtlgen_tr_function", 0,
      [params, vars, @kernel.refl(orret), translated, emitted]))(g)
  }])
}

///|
fn prove_rtlgen_function() -> Unit raise {
  lemma("rtlgen_transl_function_charact", rtlgen_function_goal,
    rtlgen_function_charact(thm("rtlgen_transl_stmt_charact")))
  lemma("rtlgen_transl_fun_preserves", rtlgen_function_params +
    "rtlgen_preserves(rtlgen_transl_fun(likely, f))", seq([
      rw([thm("rtlgen_preserves"), thm("rtlgen_transl_fun")]),
      rtlgen_composition(["reserve_labels", "add_vars", "new_reg", "add_instr", "transl_stmt", "ret"]),
    ]))
}

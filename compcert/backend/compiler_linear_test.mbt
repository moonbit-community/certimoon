// CompCert v3.18, driver/Compiler.v. See compiler_linear.mbt.
// Check the same two functions and fifteen external declarations at
// every program boundary, including both settings of the debug flag.

///|
fn compiler_linear_check(
  goal : String, rules : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let proof = @tactics.prove(@common.tm(goal), @simp.rewrite_tac(@list.List(rules)))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  proof
}

///|
// A candidate with no blocks cannot match main's entry at PC 8.
// Compute the diagnostic using the actual empty backward analysis.
fn compiler_rejected_allocation() -> (String, String, @kernel.Thm) raise {
  let th = @compcert_backend.thm
  let tm = @common.tm
  let rtl = compiler_rtl_graphs()[0]
  let ltl = "Ltl_Mkfunction(signature_main, int_of_num(4), ptree_empty, XH)"
  let ra = "(f : Rtl_function) => OK(\{ltl})"
  let mut tree = "ptree_empty"
  for r in 1..=4 {
    tree = "ptree_set(\{compiler_rtl_id(r)}, Tint, \{tree})"
  }
  let env = "unityping_makeassign(Tint, Unityping_Mk(\{tree}, NIL))"
  let inferred = rtltyping_check(rtl, "OK(\{env})")
  let pairs = allocation_pair_rules()
  let graph = @simp.rewrite_conv(@list.List([th("allocation_analyze")] + pairs))(
    tm("allocation_analyze(\{rtl}, \{env}, allocation_pair_codes(\{rtl}, \{ltl}))"))
  let solve = kildall_test_eval(1)
  let analysis = @kernel.trans(graph, solve(@kernel.rand(@kernel.concl(graph))))
  let err = "MSG(\{@lib.coq_string("At PC ")}), POS(\{compiler_rtl_id(8)}), MSG(\{@lib.coq_string(": unmatched block")})"
  let goal = tm("allocation_transf_function(\{ra}, \{rtl}) == Error([\{err}])")
  let proof = @tactics.prove(goal, @tactics.every(@list.List([
    @simp.rewrite_tac(@list.List([th("allocation_transf_function"), inferred, th("bind")])),
    @simp.rewrite_tac(@list.List([th("allocation_check_function"), analysis])),
    @simp.rewrite_tac(@list.List(pairs + allocation_validation_rules())),
  ])))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  (ra, err, proof)
}

///|
test "Clight through Linear preserves both functions and reports rejected allocation at main PC 8" {
  let (src, helpers, rtl, translated) = compiler_rtl_fixture()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let (ra, ltl_funcs, allocated) = compiler_alloc_fixture()
  let (tunnel_funcs, tunneled) = compiler_tunnel_fixture()
  let (order, linear_funcs, linearized, clean_funcs, cleaned) = compiler_linear_fixture(tunnel_funcs)
  let (debug_funcs, annotated) = compiler_debug_fixture(clean_funcs)
  let program = (fs : Array[String], ty : String) => compiler_rtl_program(helpers, fs, ty)
  let ltl = program(ltl_funcs, "Ltl_function")
  let tunnel = program(tunnel_funcs, "Ltl_function")
  let linear = program(linear_funcs, "Linear_function")
  let clean = program(clean_funcs, "Linear_function")
  let debug = program(debug_funcs, "Linear_function")
  let fields = ["prog_defs", "prog_public", "prog_main"].map(th)
  let partial = fields + [
    "transform_partial_program", "transform_partial_program2", "transf_globdefs",
    "transf_partial_fundef", "bind",
  ].map(th)
  let total = fields + ["transform_program", "transform_program_globdef", "transf_fundef"].map(th) +
    [@lists.thm("MAP")]
  let alloc = partial + ["allocation_transf_program", "allocation_transf_fundef"].map(th)
  let stages = [
    compiler_linear_check("allocation_transf_program(\{ra}, \{rtl}) == OK(\{ltl})", alloc + allocated),
    compiler_linear_check("tunneling_tunnel_program(\{ltl}) == \{tunnel}",
      total + ["tunneling_tunnel_program", "tunneling_tunnel_fundef"].map(th) + tunneled),
    compiler_linear_check("linearize_transf_program(\{order}, \{tunnel}) == OK(\{linear})",
      partial + ["linearize_transf_program", "linearize_transf_fundef"].map(th) + linearized),
    compiler_linear_check("cleanuplabels_transf_program(\{linear}) == \{clean}",
      total + ["cleanuplabels_transf_program", "cleanuplabels_transf_fundef"].map(th) + cleaned),
    compiler_linear_check("debugvar_transf_program(\{clean}) == OK(\{debug})",
      partial + ["debugvar_transf_program", "debugvar_transf_fundef"].map(th) + annotated),
  ]
  // Debugvar leaves this fixture unchanged. Carry both driver results
  // through the whole-program Stacking traversal, including externals.
  let (mach_funcs, stacked) = compiler_stacking_fixture(clean_funcs)
  let mach = program(mach_funcs, "Mach_function")
  let to_mach = compiler_linear_check("stacking_transf_program(\{clean}) == OK(\{mach})",
    partial + ["stacking_transf_program", "stacking_transf_fundef"].map(th) + stacked)
  let opts = selection_test_options()
  let call = (allocator : String, flag : String) =>
    "compiler_clight_to_linear(\{opts}, \{rtlgen_function_order}, \{allocator}, \{order}, \{flag}, \{src})"
  let rules = [translated, th("compiler_clight_to_linear"), th("compiler_rtl_to_linear"), th("bind")]
  for (flag, expected) in [("F", clean), ("T", debug)] {
    let ok = compiler_linear_check("\{call(ra, flag)} == OK(\{expected})", rules + stages)
    ignore(compiler_linear_check("bind(\{call(ra, flag)}, stacking_transf_program) == OK(\{mach})",
      [ok, th("bind"), to_mach]))
    let sim = @drule.match_mp(th("compiler_clight_to_linear_correct"))(ok)
    let goal = tm("smallstep_forward_simulation(clight_semantics2(\{src}), linear_semantics(\{expected}))")
    assert_true(@basics.aconv(@kernel.concl(sim), goal))
    assert_true(@kernel.hyp(sim).is_empty())
    assert_true(@kernel.frees(@kernel.concl(sim)).is_empty())
  }
  let (bad, err, rejected) = compiler_rejected_allocation()
  let prefix = "MSG(\{@lib.coq_string("In function ")}), CTX(XH), MSG(\{@lib.coq_string(": ")})"
  let failure = "Error([\{prefix}, \{err}])"
  let stopped = compiler_linear_check("allocation_transf_program(\{bad}, \{rtl}) == \{failure}", alloc + [rejected])
  ignore(compiler_linear_check("\{call(bad, "T")} == \{failure}", rules + [stopped]))
}

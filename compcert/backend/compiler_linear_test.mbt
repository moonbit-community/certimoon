// CompCert v3.18, driver/Compiler.v. See compiler_linear.mbt.
// Check the same two functions and fifteen external declarations at
// every program boundary, including both settings of the debug flag.
// Apply the Mach to Asm simulation and check the full composition
// from Clight semantics2 to the two RV64 functions.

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
test "Clight through RV64 Asm preserves both functions and reports rejected allocation at main PC 8" {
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
  // Translate both internal functions and carry all external declarations
  // unchanged through the partial program traversal.
  let reloc = "((id : Positive) => F)"
  let (asm_funcs, generated) = compiler_asm_fixture()
  let target = program(asm_funcs, "Asm_function")
  let assembled = compiler_linear_check("asmgen_transf_program(\{reloc}, \{mach}) == OK(\{target})",
    partial + ["asmgen_transf_program", "asmgen_transf_fundef"].map(th) + generated)
  let matched = @drule.match_mp(th("asmgen_transf_program_match"))(assembled)
  assert_true(@basics.aconv(@kernel.concl(matched), tm("asmgen_match_prog(\{reloc}, \{mach}, \{target})")))
  assert_true(@kernel.hyp(matched).is_empty())
  let asm_sim = @drule.match_mp(th("asmgen_transf_program_correct"))(assembled)
  let expected_asm = tm((
    $|smallstep_forward_simulation(mach_semantics(asmgen_return_address_offset(\{reloc}), \{mach}),
    $|  asm_semantics(\{target}))
  ))
  assert_true(@basics.aconv(@kernel.concl(asm_sim), expected_asm))
  assert_true(@kernel.hyp(asm_sim).is_empty())
  assert_true(@kernel.frees(@kernel.concl(asm_sim)).is_empty())
  let opts = selection_test_options()
  let call = (stage : String, allocator : String, flag : String) =>
    "compiler_clight_to_\{stage}(\{opts}, \{rtlgen_function_order}, \{allocator}, \{order}, \{flag}, \{src})"
  // Keep the actual promise required of Asmgen visible in each theorem.
  let conditional = (from : String, sim : @kernel.Thm) => {
    let goal = tm((
      #|∀ rao : (Mach_function, Mach_code, Word[64]) -> Bool,
      #|(∀ f : Mach_function, ∀ sg : Signature, ∀ ros : Sum[Mreg, Positive], ∀ c : Mach_code,
      #|  is_tail(CONS(Mach_Mcall(sg, ros), c), mach_fn_code(f)) → (∃ ofs : Word[64], rao(f, c, ofs))) →
      $|smallstep_forward_simulation(\{from}, mach_semantics(rao, \{mach}))
    ))
    assert_true(@basics.aconv(@kernel.concl(sim), goal))
    assert_true(@kernel.hyp(sim).is_empty())
    assert_true(@kernel.frees(@kernel.concl(sim)).is_empty())
  }
  conditional("linear_semantics(\{clean})", @drule.match_mp(th("stacking_transf_program_correct"))(to_mach))
  let rv64 = (from : String, sim : @kernel.Thm) => {
    let goal = tm((
      $|smallstep_forward_simulation(\{from}, mach_semantics(asmgen_return_address_offset(\{reloc}), \{mach}))
    ))
    assert_true(@basics.aconv(@kernel.concl(sim), goal))
    assert_true(@kernel.hyp(sim).is_empty())
    assert_true(@kernel.frees(@kernel.concl(sim)).is_empty())
  }
  rv64("linear_semantics(\{clean})",
    @drule.match_mp(@bool.spec(tm(reloc), th("stacking_transf_program_rv64_correct")))(to_mach))
  let rules = [translated, th("compiler_clight_to_linear"), th("compiler_rtl_to_linear"), th("bind")]
  for (flag, expected) in [("F", clean), ("T", debug)] {
    let ok = compiler_linear_check("\{call("linear", ra, flag)} == OK(\{expected})", rules + stages)
    let result = compiler_linear_check("\{call("mach", ra, flag)} == OK(\{mach})",
      [th("compiler_clight_to_mach"), ok, th("bind"), to_mach])
    conditional("clight_semantics2(\{src})", @drule.match_mp(th("compiler_clight_to_mach_correct"))(result))
    rv64("clight_semantics2(\{src})", @drule.match_mp(th("compiler_clight_to_mach_rv64_correct"))(result))
    let code = compiler_linear_check("\{call("asm", ra, flag)} == OK(\{target})",
      [th("compiler_clight_to_asm"), result, th("bind"), assembled])
    let full = @drule.match_mp(th("compiler_clight_to_asm_correct"))(code)
    let expected_full = tm("smallstep_forward_simulation(clight_semantics2(\{src}), asm_semantics(\{target}))")
    assert_true(@basics.aconv(@kernel.concl(full), expected_full))
    assert_true(@kernel.hyp(full).is_empty())
    assert_true(@kernel.frees(@kernel.concl(full)).is_empty())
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
  for flag in ["F", "T"] {
    let error = compiler_linear_check("\{call("linear", bad, flag)} == \{failure}", rules + [stopped])
    let rejected_mach = compiler_linear_check("\{call("mach", bad, flag)} == \{failure}",
      [th("compiler_clight_to_mach"), error, th("bind")])
    let failed = "\{call("asm", bad, flag)} == \{failure}"
    ignore(compiler_linear_check(failed, [th("compiler_clight_to_asm"), rejected_mach, th("bind")]))
    ignore(compiler_linear_check(failed, [th("compiler_clight_to_asm_error"), rejected_mach]))
  }
}

// CompCert v3.18, backend/Allocation.v, function validation and program simulation.
// See allocation.mbt for the license.

///|
fn allocation_validation_rules() -> Array[@kernel.Thm] raise {
  allocation_transfer_rules([
    "allocation_check_entrypoints", "allocation_check_entrypoints_aux", "allocation_leq_bot",
    "allocation_transfer", "allocation_add_equations_res", "allocation_compat_entry", "pmap_get", "bind",
    "rtl_fn_sig", "ltl_fn_sig", "rtl_fn_params", "rtl_fn_stacksize", "ltl_fn_stacksize",
    "loc_result", "loc_parameters", "loc_arguments", "loc_arguments_rec", "destroyed_at_function_entry",
    "destroyed_by_op", "signature_main", "proj_sig_res", "proj_sig_args", "proj_xtype", "sig_args", "sig_res",
  ]) + [@lists.thm("NOT_CONS_NIL")]
}

///|
test "Allocation checks the stack size and signature even when entry moves are empty" {
  @compcert_backend.load()
  let rtl = compiler_rtl_graphs()[1]
  let code = "Nodes(Node010([Lbranch(XO(XH))]))"
  let rules = @list.List(allocation_pair_rules() + allocation_validation_rules())
  for (sg, size, expected) in [
    ("signature_main", 0, "SOME(one)"),
    ("signature_main", 8, "NONE"),
    ("Mksignature(NIL, Xlong, cc_default)", 0, "NONE"),
  ] {
    let tf = "Ltl_Mkfunction(\{sg}, int_of_num(\{size}), \{code}, XH)"
    let check = "allocation_check_entrypoints_aux(\{rtl}, \{tf}, (r : Positive) => Tint, NIL)"
    let proof = @tactics.prove(@common.tm("\{check} == \{expected}"), @tactics.every(@list.List([
      @simp.rewrite_tac(rules), @tactics.conv_tac(@int.int_reduce_conv), @simp.rewrite_tac(rules),
    ])))
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
}

///|
test "Allocation validates the compiled helper and rejects wrong registers and control flow" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let rtl = compiler_rtl_graphs()[1]
  let env = "unityping_makeassign(Tint, Unityping_Mk(ptree_set(XH, Tint, ptree_empty), NIL))"
  let inferred = rtltyping_check(rtl, "OK(\{env})")
  let pairs = allocation_pair_rules()
  let checks = allocation_validation_rules()
  // PC 3 is the LTL entry. The RTL solver visits the return at PC 1,
  // propagates its R10 constraint to the constant at PC 2, then stops.
  let solve = kildall_test_eval(3, extra=[th("allocation_successors_block_shape")])
  let check = (reg : String, ret : String, entry : String, failure : String?) => {
    let op = "Lop(Ointconst(word(0)), NIL, \{reg})"
    let code = "Nodes(Node111(Node010([\{op}, Lbranch(XH)]), [\{ret}], Node010([Lbranch(\{entry})])))"
    let ltl = "Ltl_Mkfunction(signature_main, int_of_num(0), \{code}, XI(XH))"
    let shapes = "allocation_pair_codes(\{rtl}, \{ltl})"
    let graph = @simp.rewrite_conv(@list.List([th("allocation_analyze")] + pairs))(
      tm("allocation_analyze(\{rtl}, \{env}, \{shapes})"))
    let analysis = @kernel.trans(graph, solve(@kernel.rand(@kernel.concl(graph))))
    let ra = "(f : Rtl_function) => OK(\{ltl})"
    let expected = match failure {
      None => "OK(\{ltl})"
      Some(err) => err
    }
    let goal = tm("allocation_transf_function(\{ra}, \{rtl}) == \{expected}")
    let proof = @tactics.prove(goal, @tactics.every(@list.List([
      @simp.rewrite_tac(@list.List([th("allocation_transf_function"), inferred, th("bind")])),
      @simp.rewrite_tac(@list.List([th("allocation_check_function"), analysis])),
      @simp.rewrite_tac(@list.List(pairs + checks)),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.rewrite_tac(@list.List(checks)),
    ])))
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
    if failure is None {
      let spec = @drule.match_mp(th("allocation_transf_function_inv"))(proof)
      assert_true(@kernel.hyp(spec).is_empty())
      assert_true(@basics.aconv(@kernel.concl(spec), tm("allocation_transf_function_spec(\{rtl}, \{ltl})")))
      // Use the accepted helper as main to exercise whole-program correctness.
      let program = (f : String, ty : String) =>
        "(Mkprogram([(XH, Gfun(Internal(\{f})))], [XH], XH) : Program[Fundef[\{ty}], Unit])"
      let p = program(rtl, "Rtl_function")
      let tp = program(ltl, "Ltl_function")
      let translated = @tactics.prove(tm("allocation_transf_program(\{ra}, \{p}) == OK(\{tp})"),
        @simp.rewrite_tac(@list.List([proof] + [
          "allocation_transf_program", "allocation_transf_fundef", "transform_partial_program",
          "transform_partial_program2", "transf_globdefs", "transf_partial_fundef",
          "prog_defs", "prog_main", "prog_public", "bind",
        ].map(th))))
      let correct = @drule.match_mp(th("allocation_transf_program_correct"))(translated)
      let expected_sim = tm("smallstep_forward_simulation(rtl_semantics(\{p}), ltl_semantics(\{tp}))")
      assert_true(@basics.aconv(@kernel.concl(correct), expected_sim))
      assert_true(@kernel.hyp(correct).is_empty())
      assert_true(@kernel.frees(@kernel.concl(correct)).is_empty())
    }
  }
  let at = (pc : String, text : String) =>
    Some("Error([MSG(\{@lib.coq_string("At PC ")}), POS(\{pc}), MSG(\{@lib.coq_string(text)})])")
  check("R10", "Lreturn", "XO(XH)", None)
  check("R11", "Lreturn", "XO(XH)", at("XO(XH)", ": invalid register allocation"))
  check("R10", "Lbranch(XH)", "XO(XH)", at("XH", ": unmatched block"))
  let bad_entry = @lib.coq_string("invalid register allocation at entry point")
  check("R10", "Lreturn", "XH", Some("Error(msg(\{bad_entry}))"))
}

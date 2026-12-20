// Closed computations of the validated allocation pass for the two
// functions in compiler_rtl_graphs. See allocation.mbt for the license.

///|
// The four live ranges in main never overlap. Give each one R10, the
// RV64 return register, so the RTL move at PC 2 becomes a branch.
// The last block in each function is the additional LTL entry point.
fn compiler_ltl_graphs(tunneled? : Bool = false) -> Array[String] {
  let id = compiler_rtl_id
  let stack = "Ainstack(integers_repr(int_of_num(0)))"
  let jump = (pc : Int) => "Lbranch(\{id(pc)})"
  let blocks = [
    "[Lreturn]",
    "[\{jump(1)}]",
    "[Lcall(signature_main, INR(\{id(2)})), \{jump(if tunneled { 1 } else { 2 })}]",
    "[Lop(Ointconst(word(1)), NIL, R10), \{jump(1)}]",
    "[Lcond(Ccompimm(Ceq, word(42)), [R10], \{id(3)}, \{id(4)})]",
    "[Lload(Mint32, \{stack}, NIL, R10), \{jump(5)}]",
    "[Lstore(Mint32, \{stack}, NIL, R10), \{jump(6)}]",
    "[Lop(Ointconst(word(42)), NIL, R10), \{jump(7)}]",
    "[\{jump(8)}]",
  ]
  let even = "Node111(Node110(Node010(\{blocks[7]}), \{blocks[3]}), \{blocks[1]}, Node010(\{blocks[5]}))"
  let odd = "Node111(Node110(Node010(\{blocks[8]}), \{blocks[4]}), \{blocks[2]}, Node010(\{blocks[6]}))"
  let main = "Nodes(Node111(\{even}, \{blocks[0]}, \{odd}))"
  let op = "Lop(Ointconst(word(0)), NIL, R10)"
  let helper = "Nodes(Node111(Node010([\{op}, \{jump(1)}]), [Lreturn], Node010([\{jump(2)}])))"
  [
    "Ltl_Mkfunction(signature_main, int_of_num(4), \{main}, \{id(if tunneled { 8 } else { 9 })})",
    "Ltl_Mkfunction(signature_main, int_of_num(0), \{helper}, \{id(if tunneled { 2 } else { 3 })})",
  ]
}

///|
fn compiler_alloc_fixture() -> (String, Array[String], Array[@kernel.Thm]) raise {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let inputs = compiler_rtl_graphs()
  let outputs = compiler_ltl_graphs()
  let ra = "(f : Rtl_function) => if rtl_fn_entrypoint(f) == XO(XH) { OK(\{outputs[1]}) } else { OK(\{outputs[0]}) }"
  let pairs = allocation_pair_rules()
  let checks = allocation_validation_rules() + [
    "allocation_leq_beq", "allocation_leq_lub", "allocation_subst_reg",
    "destroyed_by_load", "destroyed_by_store", "destroyed_by_cond",
    "allocation_remove_equations_res", "allocation_no_caller_saves",
    "allocation_add_equation_ros", "allocation_add_equations_args", "regs_of_rpair",
  ].map(th)
  // Ascending PCs give the backwards solver both successors of PC 5
  // before it visits that branch. Eight steps and the empty queue suffice.
  let solve = kildall_test_eval(9, extra=[th("allocation_successors_block_shape")] + checks)
  let proofs = []
  for i, rtl in inputs {
    let ltl = outputs[i]
    let mut tree = "ptree_empty"
    let regs = if i == 0 { 4 } else { 1 }
    for r in 1..=regs {
      tree = "ptree_set(\{compiler_rtl_id(r)}, Tint, \{tree})"
    }
    let env = "unityping_makeassign(Tint, Unityping_Mk(\{tree}, NIL))"
    let inferred = rtltyping_check(rtl, "OK(\{env})")
    let shapes = "allocation_pair_codes(\{rtl}, \{ltl})"
    let graph = @simp.rewrite_conv(@list.List([th("allocation_analyze")] + pairs))(
      tm("allocation_analyze(\{rtl}, \{env}, \{shapes})"))
    let analysis = @kernel.trans(graph, solve(@kernel.rand(@kernel.concl(graph))))
    let goal = tm("allocation_transf_function(\{ra}, \{rtl}) == OK(\{ltl})")
    let proof = @tactics.prove(goal, @tactics.every(@list.List([
      @simp.rewrite_tac(@list.List([th("allocation_transf_function"), inferred, th("bind"),
        th("rtl_fn_entrypoint"), @ind_types.injectivity("positive"), @ind_types.distinctness("positive")])),
      @simp.rewrite_tac(@list.List([th("allocation_check_function"), analysis])),
      @simp.rewrite_tac(@list.List(pairs + checks)),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.rewrite_tac(@list.List(checks)),
    ])))
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
    proofs.push(proof)
  }
  (ra, outputs, proofs)
}

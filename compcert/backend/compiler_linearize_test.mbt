// Closed computations of Linearize, CleanupLabels and Debugvar
// on the two functions in compiler_ltl_graphs. See linearize.mbt.

///|
// The equality branch falls through to the call, so Linearize negates
// the test. Only the branch to PC 4 and the goto to PC 1 need labels.
fn compiler_linear_functions(clean? : Bool = false) -> Array[String] {
  let id = compiler_rtl_id
  let label = (pc : Int) => "Linear_Llabel(\{id(pc)})"
  let unused = (pc : Int) => if clean { [] } else { [label(pc)] }
  let stack = "Ainstack(integers_repr(int_of_num(0)))"
  let constant = (n : Int) => "Linear_Lop(Ointconst(word(\{n})), NIL, R10)"
  let main = unused(8) + [constant(42)] +
    unused(7) + ["Linear_Lstore(Mint32, \{stack}, NIL, R10)"] +
    unused(6) + ["Linear_Lload(Mint32, \{stack}, NIL, R10)"] +
    unused(5) + ["Linear_Lcond(Ccompimm(Cne, word(42)), [R10], \{id(4)})"] +
    unused(3) + [
      "Linear_Lcall(signature_main, INR(\{id(2)}))", "Linear_Lgoto(XH)",
      label(4), constant(1), label(1), "Linear_Lreturn",
    ]
  let helper = unused(2) + [constant(0)] + unused(1) + ["Linear_Lreturn"]
  [
    "Linear_Mkfunction(signature_main, int_of_num(4), [\{main.join(", ")}])",
    "Linear_Mkfunction(signature_main, int_of_num(0), [\{helper.join(", ")}])",
  ]
}

///|
fn compiler_linear_fixture(
  tunneled : Array[String],
) -> (String, Array[String], Array[@kernel.Thm], Array[String], Array[@kernel.Thm]) raise {
  @compcert_backend.load()
  let main = [8, 7, 6, 5, 3, 4, 1].map(compiler_rtl_id)
  let oracle = linearize_test_oracle(
    "if ltl_fn_entrypoint(f) == XO(XH) { [XO(XH), XH] } else { [\{main.join(", ")}] }",
  )
  let linear = compiler_linear_functions()
  let clean = compiler_linear_functions(clean=true)
  // Seven reachable nodes plus the empty worklist.
  let eval = linearize_test_eval(steps=main.length() + 1)
  let th = @compcert_backend.thm
  let proofs = []
  let cleanup = []
  for i, f in tunneled {
    // Compute one reachability map per function before the validator
    // unfolds the map lookup for each node of the graph.
    let reach = eval(@common.tm("linearize_reachable(\{f})"))
    let specialize = @simp.rewrite_conv(@list.List([
      th("linearize_transf_function"), th("linearize_enumerate"),
      reach, th("ltl_fn_entrypoint"), th("positive_distinct"), @equal.gsym(th("positive_distinct")),
    ]))
    proofs.push(linearize_test_computation(@equal.thenc(specialize, eval),
      "linearize_transf_function(\{oracle}, \{f})", "OK(\{linear[i]})"))
    let proof = cleanuplabels_compute_function(linear[i], clean[i])
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
    cleanup.push(proof)
  }
  (oracle, linear, proofs, clean, cleanup)
}

///|
// Neither function carries variable annotations. Check the analysis
// reaches a fixpoint and emits exactly the cleaned instructions.
fn compiler_debug_fixture(clean : Array[String]) -> (Array[String], Array[@kernel.Thm]) raise {
  @compcert_backend.load()
  let proofs = []
  for f in clean {
    let proof = debugvar_compute_function(f, f)
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
    proofs.push(proof)
  }
  (clean, proofs)
}

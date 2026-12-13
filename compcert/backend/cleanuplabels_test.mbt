// Kernel computation and a closed instance of CleanupLabels correctness.

///|
fn cleanuplabels_test_functions() -> (String, String) {
  let goto_label = "XO(XH)"
  let cond_label = "XI(XH)"
  let table_label = "XO(XO(XH))"
  let kept = [
    "Linear_Lop(Ointconst(integers_zero), NIL, R10)",
    "Linear_Lgoto(\{goto_label})",
    "Linear_Llabel(\{goto_label})",
    "Linear_Lcond(Ccompimm(Ceq, integers_zero), [R10], \{cond_label})",
    "Linear_Llabel(\{cond_label})",
    "Linear_Ljumptable(R10, [\{table_label}])",
    "Linear_Llabel(\{table_label})",
    "Linear_Lreturn",
  ]
  let full = ["Linear_Llabel(XH)"] + kept[:6].to_owned() +
    ["Linear_Llabel(XI(XO(XH)))"] + kept[6:].to_owned()
  let make = (code : Array[String]) =>
    "Linear_Mkfunction(signature_main, int_of_num(0), [\{code.join(", ")}])"
  (make(full), make(kept))
}

///|
fn cleanuplabels_compute_function(source : String, expected : String) -> @kernel.Thm raise {
  let rules = [
    "cleanuplabels_transf_function", "linear_fn_sig", "linear_fn_stacksize",
    "linear_fn_code", "cleanuplabels_cleanup_labels",
    "cleanuplabels_labels_branched_to", "cleanuplabels_add_label_branched_to",
    "cleanuplabels_remove_unused_labels", "cleanuplabels_remove_unused",
    "list_fold_right_eq", "fold_left", "pset_empty", "pset_add", "pset_mem",
    "ptree_empty", "ptree_set", "ptree_set'", "ptree_set0", "ptree_get", "ptree_get'",
  ].map(@compcert_backend.thm)
  @tactics.prove(
    @common.tm("cleanuplabels_transf_function(\{source}) == \{expected}"),
    @simp.rewrite_tac(@list.List(rules + [@lists.thm("ITLIST"), @ind_types.distinctness("option")])),
  )
}

///|
test "CleanupLabels keeps exactly the goto, conditional and jump-table labels" {
  @compcert_backend.load()
  let (source, expected) = cleanuplabels_test_functions()
  ignore(cleanuplabels_compute_function(source, expected))
}

///|
test "a closed Linear program has a CleanupLabels forward simulation" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let (main, _) = cleanuplabels_test_functions()
  let program = "(Mkprogram([(XH, Gfun(Internal(\{main})))], [XH], XH) : Linear_program)"
  let source = @common.tm(program)
  let matched = @bool.ispec(source, th("cleanuplabels_transf_program_match"))
  let correct = @drule.match_mp(th("cleanuplabels_transf_program_correct"))(matched)
  let expected = @common.tm(
    "smallstep_forward_simulation(linear_semantics(\{program}), linear_semantics(cleanuplabels_transf_program(\{program})))",
  )
  if !@kernel.frees(source).is_empty() ||
    !@kernel.hyp(correct).is_empty() ||
    !@basics.aconv(@kernel.concl(correct), expected) {
    raise Failure("expected a closed forward simulation for the CleanupLabels program")
  }
}

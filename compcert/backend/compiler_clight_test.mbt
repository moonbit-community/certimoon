// Kernel computations for the two-pass fragment of driver/Compiler.v.
// See compiler_clight.mbt for its input semantics and license.

///|
test "Clight to Cminor composes both simulations on a two-function program" {
  let (source, middle) = cshmgen_test_fixture()
  let (_, target) = cminorgen_test_fixture()
  let first = cshmgen_test_translation(source, "OK(\{middle})")
  let second = cminorgen_test_eq("cminorgen_transl_program(\{middle})", "OK(\{target})")
  let th = @compcert_backend.thm
  let tm = @common.tm
  let translation = @tactics.prove(
    tm("compiler_clight_to_cminor(\{source}) == OK(\{target})"),
    @simp.rewrite_tac(@list.List([th("compiler_clight_to_cminor"), th("bind"), first, second])),
  )
  let theorem = @bool.specl(@list.List([tm(source), tm(target)]), th("compiler_clight_to_cminor_correct"))
  let simulation = @bool.mp(theorem, translation)
  let expected = tm("smallstep_forward_simulation(clight_semantics2(\{source}), cminor_semantics(\{target}))")
  assert_true(@basics.aconv(@kernel.concl(simulation), expected))
  assert_true(@kernel.hyp(simulation).is_empty())
  assert_true(@kernel.frees(@kernel.concl(simulation)).is_empty())
}

///|
test "Clight to Cminor propagates the Cshmgen error with its function context" {
  let (source, _) = cshmgen_test_fixture(incomplete=true)
  let prefix = @lib.coq_string("In function ")
  let separator = @lib.coq_string(": ")
  let reason = @lib.coq_string("incomplete type")
  let error = "Error([MSG(\{prefix}), CTX(XH), MSG(\{separator}), MSG(\{reason})])"
  let first = cshmgen_test_translation(source, "(\{error} : Res[Csharpminor_program])")
  let th = @compcert_backend.thm
  let result = @tactics.prove(
    @common.tm("compiler_clight_to_cminor(\{source}) == \{error}"),
    @simp.rewrite_tac(@list.List([th("compiler_clight_to_cminor"), th("bind"), first])),
  )
  assert_true(@kernel.hyp(result).is_empty())
  assert_true(@kernel.frees(@kernel.concl(result)).is_empty())
}

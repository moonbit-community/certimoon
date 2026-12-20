// CompCert v3.18, backend/Stacking.v, by Xavier Leroy (INRIA).
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. See LICENSE.
//
// The right fold prepends each instruction's expansion to its translated
// suffix. The prologue saves registers once, at function entry. The two
// checks precede the conversion of frame offsets to RV64 pointer words.

///|
fn define_stacking_program() -> Unit raise {
  def("stacking_transl_code", (
    #|∀ fe : Frame_env, ∀ il : Linear_code,
    #|stacking_transl_code(fe, il) == list_fold_right(stacking_transl_instr(fe), il, NIL)
  ))
  let code = [thm("stacking_transl_code"), thm("list_fold_right_eq")]
  lemma("stacking_transl_code_nil", "∀ fe : Frame_env, stacking_transl_code(fe, NIL) == NIL", rw(code))
  lemma("stacking_transl_code_eq", (
    #|∀ fe : Frame_env, ∀ i : Linear_instruction, ∀ c : Linear_code,
    #|stacking_transl_code(fe, CONS(i, c)) == stacking_transl_instr(fe, i, stacking_transl_code(fe, c))
  ), rw(code))
  def("stacking_transl_body", (
    #|∀ f : Linear_function, ∀ fe : Frame_env, stacking_transl_body(f, fe) ==
    #|  stacking_save_callee_save(fe, stacking_transl_code(fe, linear_fn_code(f)))
  ))
  let ill_formed = @lib.coq_string("Ill-formed Linear code")
  let overflow = @lib.coq_string("Too many spilled variables, stack size exceeded")
  let fe = "stacklayout_make_env(bounds_function_bounds(f))"
  def("stacking_transf_function", (
    #|∀ f : Linear_function, stacking_transf_function(f) ==
    $|  (if !lineartyping_wt_function(f) { Error(msg(\{ill_formed})) }
    $|   else if two_power_nat(64) - int_of_num(1) < fe_size(\{fe}) { Error(msg(\{overflow})) }
    #|   else {
    $|     OK(Mach_Mkfunction(linear_fn_sig(f), stacking_transl_body(f, \{fe}), fe_size(\{fe}),
    $|       integers_repr(fe_ofs_link(\{fe})), integers_repr(fe_ofs_retaddr(\{fe}))))
    #|   })
  ))
  def("stacking_transf_fundef", (
    #|∀ f : Linear_fundef, stacking_transf_fundef(f) == transf_partial_fundef(stacking_transf_function, f)
  ))
  def("stacking_transf_program", (
    #|∀ p : Linear_program, stacking_transf_program(p) == transform_partial_program(stacking_transf_fundef, p)
  ))
}

// Cminorgen.v, stack layout and program translation.
// See cminorgen.mbt for the license. VarSort specializes the same Coq
// mergesort as Postorder to (ident, size) pairs, comparing only sizes.

///|
fn define_cminorgen_varsort() -> Unit raise {
  let vars = "List[(Positive, Int)]"
  let stack = "List[Option[\{vars}]]"
  def("cminorgen_varorder_leb",
    "∀ x : (Positive, Int), ∀ y : (Positive, Int), cminorgen_varorder_leb(x, y) == (SND(x) <= SND(y))")
  def("cminorgen_varsort_merge",
    (
      $|(cminorgen_varsort_merge : (\{vars}, \{vars}) -> \{vars})(NIL, l2) == l2 &&
      $|cminorgen_varsort_merge(CONS(a1, l1), NIL) == CONS(a1, l1) &&
      $|cminorgen_varsort_merge(CONS(a1, l1), CONS(a2, l2)) ==
      $|  (if cminorgen_varorder_leb(a1, a2) {
      $|    CONS(a1, cminorgen_varsort_merge(l1, CONS(a2, l2)))
      $|  } else { CONS(a2, cminorgen_varsort_merge(CONS(a1, l1), l2)) })
    ))
  def("cminorgen_varsort_merge_list_to_stack",
    (
      $|(cminorgen_varsort_merge_list_to_stack : (\{stack}, \{vars}) -> \{stack})
      $|  (NIL, l) == [SOME(l)] &&
      $|cminorgen_varsort_merge_list_to_stack(CONS(NONE, stack), l) == CONS(SOME(l), stack) &&
      $|cminorgen_varsort_merge_list_to_stack(CONS(SOME(l1), stack), l) ==
      $|  CONS(NONE, cminorgen_varsort_merge_list_to_stack(stack, cminorgen_varsort_merge(l1, l)))
    ))
  def("cminorgen_varsort_merge_stack",
    (
      $|(cminorgen_varsort_merge_stack : (\{stack}) -> \{vars})(NIL) == NIL &&
      $|cminorgen_varsort_merge_stack(CONS(NONE, stack)) == cminorgen_varsort_merge_stack(stack) &&
      $|cminorgen_varsort_merge_stack(CONS(SOME(l), stack)) ==
      $|  cminorgen_varsort_merge(l, cminorgen_varsort_merge_stack(stack))
    ))
  def("cminorgen_varsort_iter_merge",
    (
      $|(cminorgen_varsort_iter_merge : (\{stack}, \{vars}) -> \{vars})(stack, NIL) ==
      $|  cminorgen_varsort_merge_stack(stack) &&
      $|cminorgen_varsort_iter_merge(stack, CONS(a, l)) ==
      $|  cminorgen_varsort_iter_merge(cminorgen_varsort_merge_list_to_stack(stack, [a]), l)
    ))
  def("cminorgen_varsort_sort",
    "∀ l : \{vars}, cminorgen_varsort_sort(l) == cminorgen_varsort_iter_merge(NIL, l)")
}

///|
fn define_cminorgen_layout() -> Unit raise {
  def("cminorgen_assign_variable",
    (
      #|∀ st : (Cminorgen_compilenv, Int), ∀ v : (Positive, Int),
      #|cminorgen_assign_variable(st, v) ==
      #|  (ptree_set(FST(v), align(SND(st), min_safe_alignment(SND(v))), FST(st)),
      #|   align(SND(st), min_safe_alignment(SND(v))) + max(int_of_num(0), SND(v)))
    ))
  def("cminorgen_assign_variables",
    (
      #|∀ st : (Cminorgen_compilenv, Int), ∀ vars : List[(Positive, Int)],
      #|cminorgen_assign_variables(st, vars) == fold_left(cminorgen_assign_variable, vars, st)
    ))
  def("cminorgen_build_compilenv",
    (
      #|∀ f : Csharpminor_function, cminorgen_build_compilenv(f) ==
      #|  cminorgen_assign_variables((ptree_empty, int_of_num(0)), cminorgen_varsort_sort(csharpminor_fn_vars(f)))
    ))
}

///|
fn define_cminorgen_program() -> Unit raise {
  def("cminorgen_transl_funbody",
    (
      #|∀ ce : Cminorgen_compilenv, ∀ sz : Int, ∀ f : Csharpminor_function,
      #|cminorgen_transl_funbody(ce, sz, f) ==
      #|  bind(cminorgen_transl_stmt(ce, NIL, csharpminor_fn_body(f)), (body : Cminor_stmt) =>
      #|    OK(Cminor_Mkfunction(csharpminor_fn_sig(f), csharpminor_fn_params(f),
      #|      csharpminor_fn_temps(f), sz, body)))
    ))
  let overflow = @lib.coq_string("Cminorgen: too many local variables, stack size exceeded")
  def("cminorgen_transl_function",
    (
      $|∀ f : Csharpminor_function, cminorgen_transl_function(f) ==
      $|  (if SND(cminorgen_build_compilenv(f)) <= two_power_nat(64) - int_of_num(1) {
      $|    cminorgen_transl_funbody(FST(cminorgen_build_compilenv(f)), SND(cminorgen_build_compilenv(f)), f)
      $|  } else { Error(msg(\{overflow})) })
    ))
  def("cminorgen_transl_fundef",
    "∀ f : Csharpminor_fundef, cminorgen_transl_fundef(f) == transf_partial_fundef(cminorgen_transl_function, f)")
  def("cminorgen_transl_program",
    "∀ p : Csharpminor_program, cminorgen_transl_program(p) == transform_partial_program(cminorgen_transl_fundef, p)")
}

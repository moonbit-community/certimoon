///|
test "backend theory listing" (t : @test.Test) {
  t.write(@compcert_backend.listing())
  t.snapshot(filename="theory.txt")
}

///|
test "backend theorems are closed and use the approved axioms" {
  let _ = @compcert_backend.verify()
}

///|
test "RISC-V operations check arity and pass only the condition operands to select" {
  @compcert_backend.load()
  let goal = @common.tm(
    (
      #|∀ ge : Genv[F, V], ∀ sp : Val, ∀ m : Mem, ∀ x : Val, ∀ y : Val, ∀ a : Val, ∀ b : Val,
      #|eval_operation(ge, sp, Omove, [x], m) == SOME(x) &&
      #|eval_operation(ge, sp, Omove, [x, y], m) == NONE &&
      #|eval_operation(ge, sp, Oadd, [x, y], m) == SOME(val_add(x, y)) &&
      #|eval_operation(ge, sp, Osel(Ccomp(Ceq), Tint), [x, y, a, b], m) == SOME(val_select(val_cmp_bool(Ceq, a, b), x, y, Tint))
    ),
  )
  let _ = @decl.prove(
    goal,
    @decl.rewrite_tac(
      @list.List([
        @compcert_backend.thm("eval_operation"),
        @compcert_backend.thm("eval_operation_with_symbols"),
        @compcert_backend.thm("eval_condition"),
      ]),
    ),
  )
}

// CompCert v3.18, riscV/Asmgenproof.v, operation labels.
// See asmgen.mbt for the license.

///|
fn prove_asmgen_op() -> Unit raise {
  let tm = @common.tm
  let args = asmgen_arg_shapes()
  let fail = @ind_types.distinctness("res")
  let reduce = rw([thm("asmgen_op_error"), fail])
  let preg = (r : String) => @tactics.struct_cases_tac(
    @bool.spec(tm("asm_preg_of((\{r} : Mreg))"), @ind_types.cases("asm_preg")))
  let registers = seq([preg("res"), preg("x")])
  let tail = asmgen_tail_tac()
  let success = @tactics.disch_then(eq => {
    // A compare delegates the whole translation. Select may pass one
    // extra conditional move as the continuation of the compare.
    if tailcall_head("asmgen_transl_cond_op", @equal.lhand(@kernel.concl(eq))) {
      let prefix = cminorgen_apply("asmgen_transl_cond_op_label", [eq])
      seq([@tactics.match_mp_tac(cminorgen_apply("asmgen_tail_nolabel_trans", [prefix])), tail])
    } else {
      seq([@tactics.subst1_tac(@equal.sym(eq)), tail])
    }
  })
  let result = rw([thm("assertion_failed"), fail, @ind_types.injectivity("res")])
  // Reduce the opcode first, before splitting the argument list. The
  // same register-class rows supply the number of successful binds.
  lemma("asmgen_transl_op_label", (
    #|∀ reloc : (Positive) -> Bool, ∀ op : Operation, ∀ args : List[Mreg],
    #|∀ res : Mreg, ∀ k : Asm_code, ∀ c : Asm_code,
    #|asmgen_transl_op(reloc, op, args, res, k) == OK(c) → asmgen_tail_nolabel(k, c)
  ), seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.thenl(seq([
      cases_on("op", "Operation", "operation"), rw([thm("asmgen_transl_op")]),
    ]), @list.List(asmgen_op_cases().map(row => {
      let (op, classes, _) = row
      stage("asmgen_transl_op " + op, seq([
        if op == "Ocmp(cmp)" { @tactics.all_tac } else { args },
        reduce,
        if op == "Omove" { registers } else { @tactics.all_tac },
        @tactics.disch_then(h => cminorgen_binds(classes.length(), h, (_, eq) => @tactics.mp_tac(eq))),
        @tactics.try_tac(@class.cond_cases_tac), result, success,
      ]))
    }))),
  ]))
}

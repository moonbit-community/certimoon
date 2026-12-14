// Closed executions for riscV/Asmgenproof1.v. See asmgen.mbt.

///|
test "Asmgen executes boundary loads up to a label and preserves the other registers" {
  @compcert_backend.load()
  let eval = asmgen_eval([])
  let label = "Asm_Plabel(XH)"
  let d = "Asm_X10"
  let low = "word_neg(word(2048))"
  for (bits, n, prefix) in [
    ("32", low, "Asm_Paddiw(\{d}, Asm_X0, \{low})"),
    ("32", "word(2047)", "Asm_Paddiw(\{d}, Asm_X0, word(2047))"),
    ("32", "word(2048)", "Asm_Pluiw(\{d}, word(1)), Asm_Paddiw(\{d}, Asm_X(\{d}), \{low})"),
    ("32", "word_neg(word(2049))", "Asm_Pluiw(\{d}, word(1048575)), Asm_Paddiw(\{d}, Asm_X(\{d}), word(2047))"),
    ("64", "word(4096)", "Asm_Pluil(\{d}, word(1))"),
    ("64", "word(2147481599)", "Asm_Pluil(\{d}, word(524287)), Asm_Paddil(\{d}, Asm_X(\{d}), word(2047))"),
    ("64", "word(2147481600)", "Asm_Ploadli(\{d}, word(2147481600))"),
  ] {
    let ctor = if bits == "32" { "Vint" } else { "Vlong" }
    let scratch = if bits == "32" { "" } else { "!(r == Asm_IR(Asm_X31)) → " }
    let load = "asmgen_loadimm" + bits
    let code = "[\{prefix}, \{label}]"
    let expansion = @tactics.prove(@common.tm("\{load}(\{d}, \{n}, [\{label}]) == \{code}"),
      @tactics.conv_tac(eval))
    let theorem = @compcert_backend.thm(load + "_correct")
    let goal = @common.tm((
      #|∀ ge : Asm_genv, ∀ tf : Asm_function, ∀ rs : Asm_regset, ∀ m : Mem,
      $|∃ out : Asm_regset, asmgen_exec_straight(ge, tf, \{code}, rs, m, [\{label}], out, m) &&
      $|  out(Asm_IR(\{d})) == \{ctor}(\{n}) &&
      $|  (∀ r : Asm_preg, !(r == Asm_PC) → !(r == Asm_IR(\{d})) → \{scratch}out(r) == rs(r))
    ))
    let proof = @tactics.prove(goal, @tactics.every(@list.List([
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(@list.List([@equal.sym(expansion)])),
      @tactics.match_accept_tac(theorem),
    ])))
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
}

///|
test "Asmgen signed casts preserve the sign bit and unsigned widening clears the upper bits" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let eval = asmgen_eval([th("val_sign_ext"), th("val_longofintu")])
  let op = "asmgen_transl_op"
  let plain = "(id : Positive) => F"
  let label = "Asm_Plabel(XH)"
  for (width, amount, sign) in [(8, 24, 128), (16, 16, 32768)] {
    let n = "integers_repr(int_of_num(\{amount}))"
    asmgen_check_ops([(op, "\{plain}, Ocast\{width}signed, [R10], R11", (
      $|OK([Asm_Pslliw(Asm_X11, Asm_X(Asm_X10), \{n}),
      $|    Asm_Psraiw(Asm_X11, Asm_X(Asm_X11), \{n}), \{label}])
    ))])
    let goal = @common.tm((
      $|val_shr(val_shl(Vint(word(\{sign})), Vint(\{n})), Vint(\{n})) == Vint(word_neg(word(\{sign})))
    ))
    let proof = @tactics.prove(goal, @tactics.every(@list.List([
      @simp.rewrite_tac(@list.List([th("asmgen_cast\{width}signed")])), @tactics.conv_tac(eval),
    ])))
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
  let n = "Vint(integers_repr(int_of_num(32)))"
  let goal = @common.tm((
    $|val_shrlu(val_shll(val_longofint(Vint(word(4294967295))), \{n}), \{n}) == Vlong(word(4294967295))
  ))
  let proof = @tactics.prove(goal, @tactics.every(@list.List([
    @simp.rewrite_tac(@list.List([th("asmgen_cast32unsigned")])), @tactics.conv_tac(eval),
  ])))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}

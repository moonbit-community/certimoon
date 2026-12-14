// Closed RISC-V immediate and comparison translations. See asmgen.mbt.

///|
/// Shared evaluator for the Asmgen tests. Compute signed low fields using
/// Zsign_ext and the arithmetic of their fixed-width word representation.
fn asmgen_immediate_rules() -> Array[@kernel.Thm] raise {
  let names = [
    "bind", "asm_preg_of", "asmgen_ireg_of", "asmgen_freg_of", "asmgen_addptrofs",
    "asmgen_transl_cbranch", "asmgen_transl_cond_op", "asmgen_transl_cond_float", "asmgen_transl_cond_single",
    "integers_zero_word", "integers_one_word", "integers_mone_word", "integers_unsigned",
    "integers_add_word", "integers_sub_word", "integers_neg_word", "integers_eq", "integers_ltu",
    "integers_repr", "integers_shl_word", "integers_shru_word", "integers_sign_ext", "integers_zero_ext",
    "zsign_ext", "zzero_ext", "zmod", "zdiv", "two_p_num", "two_power_nat",
  ]
  for bits in ["32", "64"] {
    for op in ["make_immed", "load_hilo", "loadimm", "opimm",
      "addimm", "andimm", "orimm", "xorimm", "sltimm", "sltuimm"] {
      names.push("asmgen_" + op + bits)
    }
    for op in ["cbranch", "cond", "condimm"] {
      for sign in ["s", "u"] {
        names.push("asmgen_transl_\{op}_int\{bits}\{sign}")
      }
    }
  }
  names.map(@compcert_backend.thm) + [
    @ind_types.distinctness("asm_ireg"), @pair.thm("FST"), @pair.thm("SND"),
    @words.thm("DIMINDEX_32"), @words.thm("DIMINDEX_64"),
    @equal.gsym(@words.thm("WORD_IWORD")), @words.thm("IWORD_INT_NEG"),
    @int.thm("INT_OF_NUM_LT"), @int.thm("INT_OF_NUM_EQ"),
  ]
}

///|
fn asmgen_eval(extra : Array[@kernel.Thm]) -> @equal.Conv raise {
  let rules = asmgen_immediate_rules() + extra
  @equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(@simp.rewrite_conv(@list.List(rules))),
    @equal.changed_conv(@words.word_reduce_conv), @equal.changed_conv(@calc_num.num_reduce_conv),
    @equal.changed_conv(@int.int_reduce_conv),
  ])))
}

///|
fn asmgen_immediate_check(reduce : @tactics.Tactic, goal : String) -> Unit raise {
  let proof = @tactics.prove(@common.tm(goal), reduce) catch {
    e => raise Failure(goal + ": " + e.to_string())
  }
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}

///|
test "Asmgen handles both edges of signed immediates and RV64 LUI pairs" {
  @compcert_backend.load()
  let reduce = @tactics.conv_tac(asmgen_eval([]))
  let check = (goal : String) => asmgen_immediate_check(reduce, goal)
  for (bits, suffix) in [("32", "w"), ("64", "l")] {
    let load = (n : String) => "asmgen_loadimm\{bits}(Asm_X10, \{n}, [Asm_Plabel(XH)])"
    let lui = "Asm_Plui\{suffix}(Asm_X10, word(1))"
    let add = "Asm_Paddi\{suffix}(Asm_X10, Asm_X(Asm_X10), word_neg(word(2048)))"
    for n in ["word_neg(word(2048))", "word(2047)"] {
      check("\{load(n)} == [Asm_Paddi\{suffix}(Asm_X10, Asm_X0, \{n}), Asm_Plabel(XH)]")
    }
    check("\{load("word(2048)")} == [\{lui}, \{add}, Asm_Plabel(XH)]")
    check("\{load("word(4096)")} == [\{lui}, Asm_Plabel(XH)]")
    check((
      $|asmgen_make_immed\{bits}(word_neg(word(2049))) ==
      $|  Asmgen_Imm\{bits}_pair(word(1048575), word(2047))
    ))
  }
  // Sign extension of the LUI result limits the largest positive pair to
  // 0x7ffff7ff. One more requires a literal even though it fits in int32.
  check((
    #|asmgen_make_immed64(word(2147481599)) == Asmgen_Imm64_pair(word(524287), word(2047))
  ))
  check((
    #|asmgen_loadimm64(Asm_X10, word(2147481600), NIL) == [Asm_Ploadli(Asm_X10, word(2147481600))]
  ))
  check((
    #|asmgen_make_immed64(word_neg(word(2147485696))) ==
    #|  Asmgen_Imm64_pair(word(524288), word_neg(word(2048)))
  ))
  check((
    #|asmgen_make_immed64(word_neg(word(2147485697))) == Asmgen_Imm64_large(word_neg(word(2147485697)))
  ))
  check((
    #|asmgen_addptrofs(Asm_X10, Asm_X11, word(0), NIL) == [Asm_Pmv(Asm_X10, Asm_X11)]
  ))
  check((
    #|asmgen_addptrofs(Asm_X10, Asm_X11, word(4294967296), NIL) ==
    #|  [Asm_Ploadli(Asm_X31, word(4294967296)), Asm_Paddl(Asm_X10, Asm_X(Asm_X11), Asm_X(Asm_X31))]
  ))
}

///|
test "Asmgen translates integer and floating comparisons and rejects invalid operands" {
  @compcert_backend.load()
  let reduce = @tactics.conv_tac(asmgen_eval([]))
  let check = (goal : String) => asmgen_immediate_check(reduce, goal)
  // A signed comparison <= max_signed is true for every input. The
  // 64-bit case also returns a 32-bit boolean.
  for (ctor, max) in [("Ccompimm", "2147483647"), ("Ccomplimm", "9223372036854775807")] {
    check((
      $|asmgen_transl_cond_op(\{ctor}(Cle, word(\{max})), Asm_X10, [R11], NIL) ==
      #|  OK([Asm_Paddiw(Asm_X10, Asm_X0, word(1))])
    ))
  }
  check((
    #|asmgen_transl_cond_op(Ccomplimm(Cle, word(40)), Asm_X10, [R11], NIL) ==
    #|  OK([Asm_Psltil(Asm_X10, Asm_X(Asm_X11), word(41))])
  ))
  check((
    #|asmgen_transl_cbranch(Ccompluimm(Cle, word(0)), [R10], XH, NIL) ==
    #|  OK([Asm_Pbgeul(Asm_X0, Asm_X(Asm_X10), XH)])
  ))
  check((
    #|asmgen_transl_cbranch(Ccompimm(Ceq, word(2048)), [R10], XH, NIL) ==
    #|  OK([Asm_Pluiw(Asm_X31, word(1)), Asm_Paddiw(Asm_X31, Asm_X(Asm_X31), word_neg(word(2048))),
    #|      Asm_Pbeqw(Asm_X(Asm_X10), Asm_X(Asm_X31), XH)])
  ))
  check((
    #|asmgen_transl_cond_op(Ccompuimm(Clt, word(7)), Asm_X10, [R11], NIL) ==
    #|  OK([Asm_Psltiuw(Asm_X10, Asm_X(Asm_X11), word(7))])
  ))
  check((
    #|asmgen_transl_cond_op(Ccomplimm(Cne, word(7)), Asm_X10, [R11], NIL) ==
    #|  OK([Asm_Pxoril(Asm_X10, Asm_X(Asm_X11), word(7)), Asm_Psnel(Asm_X10, Asm_X(Asm_X10), Asm_X0)])
  ))
  check((
    #|asmgen_transl_cond_op(Ccompf(Cne), Asm_X10, [F1, F2], NIL) ==
    #|  OK([Asm_Pfeqd(Asm_X10, Asm_F1, Asm_F2), Asm_Pxoriw(Asm_X10, Asm_X(Asm_X10), word(1))])
  ))
  check((
    #|asmgen_transl_cbranch(Cnotcompfs(Cgt), [F1, F2], XH, NIL) ==
    #|  OK([Asm_Pflts(Asm_X31, Asm_F2, Asm_F1), Asm_Pbeqw(Asm_X(Asm_X31), Asm_X0, XH)])
  ))
  let arity = @lib.coq_string("Asmgen.transl_cond_branch")
  let class_error = @lib.coq_string("Asmgen.freg_of")
  check("asmgen_transl_cbranch(Ccomp(Ceq), [R10], XH, NIL) == Error(msg(\{arity}))")
  check("asmgen_transl_cond_op(Ccompf(Ceq), Asm_X10, [F1, R11], NIL) == Error(msg(\{class_error}))")
}

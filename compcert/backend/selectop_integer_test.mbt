// Closed examples for RV64 instruction selection. See selectop.mbt
// and selectlong.mbt for the licenses.

///|
fn selectop_check_integer(goal : String, names : Array[String]) -> Unit raise {
  let rules = (names + [
    "integers_zero_word", "integers_one_word", "integers_mone_word", "integers_and", "integers_or",
    "integers_xor", "integers_add_word", "integers_neg_word", "integers_ltu", "integers_unsigned",
    "integers_iwordsize", "int64_iwordsize'", "integers_repr", "integers_shl_word", "integers_shr_word",
    "integers_shru_word",
  ]).map(@compcert_backend.thm) + [
    @words.thm("DIMINDEX_32"), @equal.gsym(@words.thm("WORD_IWORD")), @int.thm("INT_OF_NUM_LT"),
  ]
  let reduce = @tactics.conv_tac(@equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(@simp.rewrite_conv(@list.List(rules))),
    @equal.changed_conv(@words.word_reduce_conv), @equal.changed_conv(@calc_num.num_reduce_conv),
  ]))))
  let proof = @tactics.prove(@common.tm(goal), reduce)
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}

///|
fn selectop_literal(op : String, n : Int64) -> String {
  "CminorSel_Eop(O\{op}const(word(\{n})), CminorSel_Enil)"
}

///|
fn selectop_immediate(op : String, n : Int64, a : String) -> String {
  "CminorSel_Eop(O\{op}imm(word(\{n})), CminorSel_Econs(\{a}, CminorSel_Enil))"
}

///|
test "Selection folds masks, removes cancelling xors and narrows integer constants" {
  @compcert_backend.load()
  let x = "CminorSel_Evar(XH)"
  let c = (n : Int64) => selectop_literal("int", n)
  let l = (n : Int64) => selectop_literal("long", n)
  let imm = selectop_immediate
  let check = (goal : String) => selectop_check_integer(goal, [
    "selectop_and", "selectop_andimm", "selectlong_orl", "selectlong_orlimm",
    "selectop_xorimm", "selectlong_xorlimm", "selection_sel_unop", "selectop_cast8unsigned",
    "selectop_cast16unsigned", "selectlong_intoflong", "int64_loword", "selectlong_longofintu",
    "selectop_floatofint", "selectop_floatofintu",
  ])
  check("selectop_and(\{c(33)}, \{imm("and", 3, x)}) == \{imm("and", 1, x)}")
  check("selectlong_orl(\{imm("orl", 9, x)}, \{l(6)}) == \{imm("orl", 15, x)}")
  check("selectop_xorimm(word(31), \{imm("xor", 31, x)}) == \{x}")
  check("selectlong_xorlimm(word(1), \{imm("xorl", 2, x)}) == \{imm("xorl", 3, x)}")
  check("selection_sel_unop(Cminor_Ocast8unsigned, \{c(300)}) == \{c(44)}")
  check("selection_sel_unop(Cminor_Ocast16unsigned, \{x}) == \{imm("and", 65535, x)}")
  check("selection_sel_unop(Cminor_Ointoflong, \{l(4294967299)}) == \{c(3)}")
  check("selection_sel_unop(Cminor_Olongofintu, \{c(4294967295)}) == \{l(4294967295)}")
  for s in ["int", "intu"] {
    check("selection_sel_unop(Cminor_Ofloatof\{s}, \{c(1)}) == CminorSel_Eop(Ofloatconst(float_of_\{s}(word(1))), CminorSel_Enil)")
  }
}

///|
test "Selection shifts preserve operand order, count boundaries and wrapping sums" {
  @compcert_backend.load()
  let x = "CminorSel_Evar(XH)"
  let y = "CminorSel_Evar(XO(XH))"
  let c = (n : Int64) => selectop_literal("int", n)
  let imm = selectop_immediate
  let direct = (op : String, a : String) => "CminorSel_Eop(O\{op}, CminorSel_Econs(\{x}, CminorSel_Econs(\{a}, CminorSel_Enil)))"
  let shifts : Array[(String, String, Int64)] = [
    ("selectop_", "shl", 32), ("selectop_", "shr", 32), ("selectop_", "shru", 32),
    ("selectlong_", "shll", 64), ("selectlong_", "shrl", 64), ("selectlong_", "shrlu", 64),
  ]
  for (prefix, op, bits) in shifts {
    let fn_name = prefix + op
    let select = (a : String, b : String) => "\{fn_name}(\{a}, \{b})"
    let check = (goal : String) => selectop_check_integer(goal, [fn_name, fn_name + "imm"])
    check("\{select(x, c(0))} == \{x}")
    check("\{select(x, c(bits))} == \{direct(op, c(bits))}")
    check("\{select(x, y)} == \{direct(op, y)}")
    let inner = imm(op, bits - 2, x)
    check("\{select(inner, c(1))} == \{imm(op, bits - 1, x)}")
    check("\{select(inner, c(2))} == \{imm(op, 2, inner)}")
    check("\{select(imm(op, 4294967295, x), c(2))} == \{imm(op, 1, x)}")
  }
  selectop_check_integer("selectop_shl(\{c(7)}, \{c(2)}) == \{c(28)}", ["selectop_shl", "selectop_shlimm"])
}

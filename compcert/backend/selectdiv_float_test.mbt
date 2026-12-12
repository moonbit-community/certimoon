// CompCert v3.18, SelectDiv.vp. See selectdiv.mbt for the license.

///|
test "SelectDiv requires an inverse for multiplication and defaults to floating division" {
  @compcert_backend.load()
  let x = "CminorSel_Evar(XH)"
  let y = "CminorSel_Evar(XO(XH))"
  // IEEE bit patterns for 2 and 1/2. The provider exercises the syntax
  // of the SOME branch without assuming any floating-point identity.
  for (suffix, word, constant, two, half) in [
    ("f", "Word[64]", "Ofloatconst", "4611686018427387904", "4602678819172646912"),
    ("fs", "Word[32]", "Osingleconst", "1073741824", "1056964608"),
  ] {
    let name = "selectdiv_div" + suffix
    let with_inv = name + "_with_inverse"
    let provider = "((n : \{word}) => SOME(word(\{half})))"
    let literal = (bits : String) => "CminorSel_Eop(\{constant}(word(\{bits})), CminorSel_Enil)"
    let op = (kind : String, arg : String) =>
      "CminorSel_Eop(O\{kind}\{suffix}, CminorSel_Econs(\{x}, CminorSel_Econs(\{arg}, CminorSel_Enil)))"
    let reduce = @simp.rewrite_tac(@list.List([name, with_inv, name + "imm"].map(@compcert_backend.thm)))
    let check = (goal : String) => {
      let proof = @tactics.prove(@common.tm(goal), reduce)
      assert_true(@kernel.hyp(proof).is_empty())
      assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
    }
    let divisor = literal(two)
    check("\{with_inv}(\{provider}, \{x}, \{divisor}) == \{op("mul", literal(half))}")
    check("\{with_inv}(\{provider}, \{x}, \{y}) == \{op("div", y)}")
    check("\{with_inv}((n : \{word}) => NONE, \{x}, \{divisor}) == \{op("div", divisor)}")
    check("\{name}(\{x}, \{divisor}) == \{op("div", divisor)}")
    check("\{name}(\{x}, \{y}) == \{op("div", y)}")
  }
}

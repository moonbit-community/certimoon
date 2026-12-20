// SelectDiv.vp, literal recognition and integer dispatch on RV64.
// See selectdiv.mbt and selectlong.mbt for the licenses.

///|
test "SelectDiv recognizes integer and long constants with different arities" {
  @compcert_backend.load()
  let args = "CminorSel_Econs(CminorSel_Evar(XH), CminorSel_Enil)"
  let int_const = "CminorSel_Eop(Ointconst(word(3)), \{args})"
  let long_const = "CminorSel_Eop(Olongconst(word(3)), \{args})"
  selectdiv_check("selectdiv_is_intconst(\{int_const}) == SOME(word(3))", ["selectdiv_is_intconst"])
  selectdiv_check("selectlong_is_longconst(\{long_const}) == NONE", ["selectlong_is_longconst"])
}

///|
test "SelectDiv folds two literals, delegates a constant divisor and keeps a variable divisor" {
  @compcert_backend.load()
  let x = "CminorSel_Evar(XH)"
  for long in [false, true] {
    let (prefix, suffix, kind, detect) = if long {
      ("selectlong_", "l", "long", "selectlong_is_longconst")
    } else { ("selectop_", "", "int", "selectdiv_is_intconst") }
    let c = (n : Int64) => selectop_literal(kind, n)
    for (action, expected) in [("div", 3L), ("mod", 2L)] {
      for sign in ["s", "u"] {
        let op = action + suffix + sign
        let name = "selectdiv_" + op
        let base = prefix + op + "_base"
        let result = "integers_" + action + sign
        let defs = [name, detect, "selectlong_longconst"]
        let fold = (divisor : String, answer : String) =>
          selectop_check_integer("\{name}(false, \{c(17)}, \{divisor}) == \{answer}",
            defs + [result, "zquot", "zrem", "zdiv", "zmod", "integers_signed", "two_power_nat"],
            facts=[@words.thm("DIMINDEX_64")])
        fold(c(5), c(expected))
        // The same bits mean -5 or a large unsigned divisor.
        let bits = if long { "18446744073709551611" } else { "4294967291" }
        let minus_five = "CminorSel_Eop(O\{kind}const(word(\{bits})), CminorSel_Enil)"
        let answer = if sign == "u" {
          if action == "div" { c(0) } else { c(17) }
        } else if action == "div" {
          "CminorSel_Eop(O\{kind}const(integers_repr(-int_of_num(3))), CminorSel_Enil)"
        } else { c(2) }
        fold(minus_five, answer)
        let args = if long { "true, \{x}, \{c(5)}, word(5)" } else { "true, \{x}, word(5)" }
        selectop_check_integer("\{name}(true, \{x}, \{c(5)}) == \{name}imm(\{args})", defs)
        selectop_check_integer("\{name}(false, \{c(17)}, \{x}) == \{base}(\{c(17)}, \{x})", defs)
        let zero = if long {
          "selectlong_longconst(\{result}(word(17), word(0)))"
        } else { "\{base}(\{c(17)}, \{c(0)})" }
        selectop_check_integer("\{name}(false, \{c(17)}, \{c(0)}) == \{zero}", defs)
      }
    }
  }
}

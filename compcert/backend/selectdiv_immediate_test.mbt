// CompCert v3.18, SelectDiv.vp. See selectdiv.mbt for the license.

///|
test "SelectDiv uses shifts and masks for powers of two, excluding the signed top bit" {
  @compcert_backend.load()
  let x = "CminorSel_Evar(XH)"
  let local_arg = "CminorSel_Eletvar(0)"
  for (width, suffix, prefix, literal, detect, top) in [
    (32, "", "selectop_", "int", "selectdiv_is_intconst", "2147483648"),
    (64, "l", "selectlong_", "long", "selectlong_is_longconst", "9223372036854775808"),
  ] {
    let pow = if width == 32 { "integers_is_power2" } else { "int64_is_power2'" }
    let facts = selectop_compute_bits(pow, width, ["8", top])
    if width == 64 {
      facts.push(selectop_compute_bits("integers_is_power2", width, ["8"])[0])
    }
    let c = selectop_literal(literal, 8)
    let high = "CminorSel_Eop(O\{literal}const(word(\{top})), CminorSel_Enil)"
    let shrx = (a : String) => selectop_immediate("shrx" + suffix, 3, a)
    let rem = "selectdiv_mod\{suffix}_from_div\{suffix}"
    let check = (op : String, divisor : String, result : String) => {
      let name = "selectdiv_" + op
      selectop_check_integer("\{name}(true, \{x}, \{divisor}) == \{result}", [
        name, name + "imm", detect, prefix + "shr" + suffix + "uimm", prefix + "shrx" + suffix + "imm",
        prefix + "and" + suffix + "imm", "selectlong_andl", "selectlong_longconst", "integers_sub_word",
      ], facts~)
    }
    check("div\{suffix}u", c, selectop_immediate("shr\{suffix}u", 3, x))
    check("mod\{suffix}u", c, selectop_immediate("and\{suffix}", 7, x))
    check("div\{suffix}s", c, shrx(x))
    check("mod\{suffix}s", c, "CminorSel_Elet(\{x}, \{rem}(\{shrx(local_arg)}, word(8)))")
    check("div\{suffix}u", high, selectop_immediate("shr\{suffix}u", width.to_int64() - 1, x))
    for op in ["div\{suffix}s", "mod\{suffix}s"] {
      check(op, high, "\{prefix}\{op}_base(\{x}, \{high})")
    }
  }
}

///|
test "SelectDiv uses the selected multiplier and respects size and failed search" {
  @compcert_backend.load()
  let x = "CminorSel_Evar(XH)"
  for (width, suffix, prefix, literal, detect) in [
    (32, "", "selectop_", "int", "selectdiv_is_intconst"),
    (64, "l", "selectlong_", "long", "selectlong_is_longconst"),
  ] {
    let pow = if width == 32 { "integers_is_power2" } else { "int64_is_power2'" }
    let facts = selectop_compute_bits(pow, width, ["3", "7"])
    if width == 64 {
      for th in selectop_compute_bits("integers_is_power2", width, ["3", "7"]) {
        facts.push(th)
      }
    }
    let c = selectop_literal(literal, 3)
    let seven = selectop_literal(literal, 7)
    for sign in ["s", "u"] {
      let div = "div" + suffix + sign
      // selectop_check_integer normalizes unsigned words to numerals.
      let read = (n : Int) => if sign == "s" {
        "integers_signed((word(\{n}) : Word[\{width}]))"
      } else { "int_of_num(\{n})" }
      let (p, k) = if sign == "s" {
        (0, if width == 32 { "1431655766" } else { "6148914691236517206" })
      } else { (1, if width == 32 { "2863311531" } else { "12297829382473034411" }) }
      let params = "selectdiv_" + div + "_mul_params"
      let search = (n : Int, result : String) => @tactics.prove(
        @common.tm("\{params}(\{read(n)}) == \{result}"), selectdiv_reduce([params]),
      )
      let args = "int_of_num(\{p}), int_of_num(\{k})"
      facts.push(search(3, "SOME((\{args}))"))
      if sign == "u" { facts.push(search(7, "NONE")) }
      let q = "selectdiv_\{div}_mul\{suffix}(\{args})"
      for op in [div, "mod" + suffix + sign] {
        let name = "selectdiv_" + op
        let base = prefix + op + "_base"
        let body = if op == div { q } else { "selectdiv_mod\{suffix}_from_div\{suffix}(\{q}, word(3))" }
        let check = (goal : String) => selectop_check_integer(goal, [name, name + "imm", detect], facts~)
        check("\{name}(false, \{x}, \{c}) == CminorSel_Elet(\{x}, \{body})")
        check("\{name}(true, \{x}, \{c}) == \{base}(\{x}, \{c})")
        if sign == "u" {
          check("\{name}(false, \{x}, \{seven}) == \{base}(\{x}, \{seven})")
        }
      }
    }
  }
}

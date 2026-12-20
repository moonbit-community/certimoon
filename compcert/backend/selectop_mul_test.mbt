// RV64 multiplication examples. See selectop.mbt and selectlong.mbt
// for the licenses.

///|
/// Compute the actual set bits once per literal. Expose the successor
/// in the width and decide parity before descending into the next bit.
fn selectop_compute_bits(name : String, width : Int, literals : Array[String]) -> Array[@kernel.Thm] raise {
  let th = @compcert_backend.thm
  let bits = th("z_one_bits")
  let simplify = @simp.rewrite_conv(@list.List([
    th(name), th("integers_unsigned"), th("integers_repr"), @words.thm("DIMINDEX_32"),
    @words.thm("DIMINDEX_64"), @lists.thm("MAP"), @equal.gsym(@words.thm("WORD_IWORD")),
    @bool.conjunct1(bits),
  ]))
  let step = @equal.thenc(
    @equal.rator_conv(@equal.land_conv(@calc_num.num_conv)),
    @simp.rewr_conv(@bool.conjunct2(bits)),
  )
  let eval = @equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(simplify), @equal.changed_conv(@words.word_reduce_conv),
    @equal.thenc(step, @equal.thenc(@int.int_reduce_conv, simplify)),
  ])))
  literals.map(n => eval(@common.tm("\{name}((word(\{n}) : Word[\{width}]))")))
}

///|
test "Selection multiplies by zero, one, constants and variables at both widths" {
  @compcert_backend.load()
  let x = "CminorSel_Evar(XH)"
  let y = "CminorSel_Evar(XO(XH))"
  for (kind, name, op) in [("int", "selectop_mul", "Omul"), ("long", "selectlong_mull", "Omull")] {
    let c = (n : Int64) => selectop_literal(kind, n)
    let check = (goal : String) => selectop_check_integer(goal, [name, name + "imm", "integers_mul_word"])
    check("\{name}(\{c(0)}, \{x}) == \{c(0)}")
    check("\{name}(\{x}, \{c(1)}) == \{x}")
    check("\{name}(\{x}, \{y}) == CminorSel_Eop(\{op}, CminorSel_Econs(\{x}, CminorSel_Econs(\{y}, CminorSel_Enil)))")
    let n : Int64 = if kind == "int" { 65536 } else { 4294967296 }
    check("\{name}(\{c(n)}, \{c(n)}) == \{c(0)}")
  }
}

///|
test "Selection uses one shift, two shared shifts or a multiply in RV64 operand order" {
  @compcert_backend.load()
  let x = "CminorSel_Eletvar(1)"
  let local_arg = "CminorSel_Eletvar(0)"
  let binary = (op : String, a : String, b : String) =>
    "CminorSel_Eop(O\{op}, CminorSel_Econs(\{a}, CminorSel_Econs(\{b}, CminorSel_Enil)))"
  for (width, kind, prefix, suffix, top, pair) in [
    (32, "int", "selectop_", "", "2147483648", "2147483649"),
    (64, "long", "selectlong_", "l", "9223372036854775808", "9223372036854775809"),
  ] {
    let bits = if width == 32 { "integers_one_bits" } else { "int64_one_bits'" }
    let facts = selectop_compute_bits(bits, width, ["4", "7", top, pair])
    let c = (n : String) => "CminorSel_Eop(O\{kind}const(word(\{n})), CminorSel_Enil)"
    let name = prefix + "mul" + suffix
    let add = "add" + suffix
    let shl = "shl" + suffix
    let check = (goal : String) => selectop_check_integer(goal, [
      name, name + "imm", name + "imm_base", prefix + add, prefix + add + "imm",
      prefix + shl + "imm", "selectlong_longconst", "integers_mul_word",
    ], facts~)
    let count = width.to_int64() - 1
    check("\{name}(\{x}, \{c(top)}) == \{selectop_immediate(shl, count, x)}")
    let sum = binary(add, local_arg, selectop_immediate(shl, count, local_arg))
    check("\{name}(\{c(pair)}, \{x}) == CminorSel_Elet(\{x}, \{sum})")
    let plus = (n : Int64, a : String) => selectop_immediate(add, n, a)
    check("\{name}(\{c("4")}, \{plus(3, x)}) == \{plus(12, selectop_immediate(shl, 2, x))}")
    let plain = if width == 32 { binary("mul", c("7"), x) } else { binary("mull", x, c("7")) }
    check("\{name}(\{x}, \{c("7")}) == \{plain}")
  }
}

///|
test "Selection widens, multiplies and extracts signed and unsigned high words" {
  @compcert_backend.load()
  let x = "CminorSel_Evar(XH)"
  let y = "CminorSel_Evar(XO(XH))"
  let unary = (op : String, a : String) => "CminorSel_Eop(O\{op}, CminorSel_Econs(\{a}, CminorSel_Enil))"
  for (op, cast, shr) in [("mulhs", "cast32signed", "shrl"), ("mulhu", "cast32unsigned", "shrlu")] {
    let product = "CminorSel_Eop(Omull, CminorSel_Econs(\{unary(cast, x)}, CminorSel_Econs(\{unary(cast, y)}, CminorSel_Enil)))"
    let high = unary("lowlong", selectop_immediate(shr, 32, product))
    selectop_check_integer("selectop_\{op}(\{x}, \{y}) == \{high}", ["selectop_" + op])
  }
}

// CompCert v3.18, SelectDiv.vp. See selectdiv.mbt for the license.

///|
/// Unfold only one unit of search fuel at a time. The next call can
/// be discarded as soon as the current candidate passes the test.
fn selectdiv_check(goal : String, defs : Array[String]) -> Unit raise {
  let th = @compcert_backend.thm
  let find = th("selectdiv_find_div_mul_params")
  let step = @equal.thenc(
    @equal.rator_conv(@equal.rator_conv(@equal.land_conv(@calc_num.num_conv))),
    @simp.rewr_conv(@bool.conjunct2(find)),
  )
  let simplify = @simp.rewrite_conv(@list.List(
    defs.map(th) + [@bool.conjunct1(find), th("two_p_num"), th("zdiv"), th("zmod")],
  ))
  let reduce = @equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(simplify), step, @equal.changed_conv(@calc_num.num_reduce_conv),
    @equal.changed_conv(@int.int_reduce_conv),
  ])))
  let proof = @tactics.prove(@common.tm(goal), @tactics.conv_tac(reduce))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}

///|
test "SelectDiv finds signed and unsigned multipliers at both widths" {
  @compcert_backend.load()
  for (op, d, shift, multiplier) in [
    ("divu", 3, 1, "2863311531"), ("divs", 3, 0, "1431655766"),
    ("divlu", 3, 1, "12297829382473034411"), ("divls", 3, 0, "6148914691236517206"),
    ("divs", 7, 2, "2454267027"), ("divls", 7, 1, "5270498306774157605"),
    ("divu", 10, 3, "3435973837"), ("divlu", 10, 3, "14757395258967641293"),
  ] {
    let name = "selectdiv_" + op + "_mul_params"
    selectdiv_check(
      "\{name}(int_of_num(\{d})) == SOME((int_of_num(\{shift}), int_of_num(\{multiplier})))", [name],
    )
  }
}

///|
test "SelectDiv rejects zero, negative divisors, oversized multipliers and exhausted searches" {
  @compcert_backend.load()
  for op in ["divs", "divu", "divls", "divlu"] {
    let name = "selectdiv_" + op + "_mul_params"
    selectdiv_check("\{name}(int_of_num(0)) == NONE", [name])
    if op == "divs" || op == "divls" {
      selectdiv_check("\{name}(-int_of_num(3)) == NONE", [name])
    } else {
      // For unsigned division by seven the candidate needs an extra bit.
      selectdiv_check("\{name}(int_of_num(7)) == NONE", [name])
    }
  }
  selectdiv_check((
    #|selectdiv_find_div_mul_params(1, int_of_num(4294967294), int_of_num(3), int_of_num(32)) == NONE
  ), [])
}

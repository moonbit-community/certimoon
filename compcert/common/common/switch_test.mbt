// Closed validator computations and an instance of validate_switch_correct.

///|
fn switch_eval() -> @equal.Conv raise {
  @common.load()
  let th = @common.thm
  let rules = [
    "switch_comptree_match", "switch_validate_switch", "switch_validate", "switch_validate_action",
    "switch_validate_jumptable", "switch_refine_low_bound", "switch_refine_high_bound",
    "switch_split_eq", "switch_split_lt", "switch_split_between", "switch_target",
    "zmap_gi", "zmap_gsspec", "zdiv", "zmod", "two_power_nat", "list_length_z", "list_length_z_aux", "list_nth_z",
  ].map(th)
  let equations = rules + [
    @pair.thm("FST"), @pair.thm("SND"), @ind_types.injectivity("option"), @ind_types.distinctness("option"),
  ]
  @equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(@simp.rewrite_conv(@list.List(equations))),
    @int.int_red_conv, @calc_num.num_red_conv,
  ])))
}

///|
test "Switch validates a 64-bit tree with a duplicate key and a hole" {
  let eval = switch_eval()
  let tm = @common.tm
  let md = "two_power_nat(64)"
  let cases = "[(int_of_num(1), 10), (int_of_num(1), 99), (int_of_num(8), 20), (int_of_num(10), 30)]"
  let low = "Switch_CTifeq(int_of_num(1), 10, Switch_CTaction(7))"
  let high = "Switch_CTjumptable(int_of_num(8), int_of_num(3), [20, 7, 30], Switch_CTaction(7))"
  let tree = "Switch_CTiflt(int_of_num(5), \{low}, \{high})"
  let checked = @tactics.prove(tm("switch_validate_switch(\{md}, 7, \{cases}, \{tree})"), @tactics.conv_tac(eval))
  let correct = @drule.match_mp(@common.thm("switch_validate_switch_correct"))(checked)
  let expected = tm("switch_wf_comptree(\{md}, \{tree}) && switch_table_tree_agree(\{md}, 7, \{cases}, \{tree})")
  assert_true(@basics.aconv(@kernel.concl(correct), expected))
  assert_true(@kernel.hyp(correct).is_empty())
  assert_true(@kernel.frees(@kernel.concl(correct)).is_empty())
  // 6 takes the high branch but is below the jump-table base.
  for (key, action) in [(1, 10), (6, 7), (8, 20), (9, 7), (10, 30), (11, 7)] {
    let result = eval(tm("switch_comptree_match(\{md}, int_of_num(\{key}), \{tree})"))
    let actual = @equal.rhs(@kernel.concl(result))
    guard @basics.aconv(actual, tm("SOME(\{action})")) else {
      raise Failure("switch key \{key} returned " + @common.show(actual))
    }
    assert_true(@kernel.hyp(result).is_empty())
  }
}

///|
test "Switch accepts a singleton interval and rejects invalid comparison trees" {
  let eval = switch_eval()
  let cases = "[(int_of_num(0), 4), (int_of_num(1), 8)]"
  let valid = "Switch_CTifeq(int_of_num(0), 4, Switch_CTaction(8))"
  let check = (md : String, table : String, tree : String) =>
    "switch_validate_switch(\{md}, 7, \{table}, \{tree})"
  let small = "int_of_num(2)"
  let result = @tactics.prove(@common.tm(check(small, cases, valid)), @tactics.conv_tac(eval))
  assert_true(@kernel.hyp(result).is_empty())
  let jt = (ofs : String, entries : String) =>
    "Switch_CTjumptable(\{ofs}, int_of_num(2), \{entries}, Switch_CTaction(7))"
  for bad in [
    check(small, cases, "Switch_CTifeq(int_of_num(0), 5, Switch_CTaction(8))"),
    check(small, cases, "Switch_CTaction(4)"),
    check("two_power_nat(32)", cases, jt("int_of_num(0)", "[4]")),
    check("two_power_nat(32)", cases, jt("int_of_num(0)", "[4, 7]")),
    check("two_power_nat(32)", "NIL", jt("int_of_num(4294967295)", "[7, 7]")),
    check(small, "NIL", "Switch_CTiflt(int_of_num(2), Switch_CTaction(7), Switch_CTaction(7))"),
  ] {
    let reject = @tactics.prove(@common.tm("!(\{bad})"), @tactics.conv_tac(eval))
    assert_true(@kernel.hyp(reject).is_empty())
  }
}

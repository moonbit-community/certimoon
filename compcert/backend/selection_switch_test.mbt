// Closed instances of Selectionproof.v, sel_switch_int_correct and
// sel_switch_long_correct. See selection_switch.mbt for the license.

///|
test "Selection executes validated switches with a hole and a shifted fallback" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let rules = [
    "switch_validate_switch", "switch_validate", "switch_validate_action", "switch_validate_jumptable",
    "switch_refine_low_bound", "switch_refine_high_bound", "switch_split_eq", "switch_split_lt",
    "switch_split_between", "switch_target", "zmap_gi", "zmap_gsspec", "zdiv", "zmod", "two_power_nat",
    "list_length_z", "list_length_z_aux", "list_nth_z", "selectop_eval_nullary", "eval_operation",
    "eval_operation_with_symbols", "integers_unsigned",
  ].map(th)
  let eval = @equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(@simp.rewrite_conv(@list.List(rules + [
      @pair.thm("FST"), @pair.thm("SND"), @ind_types.injectivity("option"), @ind_types.distinctness("option"),
    ]))),
    @equal.changed_conv(@words.word_reduce_conv), @int.int_red_conv, @calc_num.num_red_conv,
  ])))
  let dfl = "7"
  let cases = "[(int_of_num(1), 10), (int_of_num(8), 20), (int_of_num(10), 30), (int_of_num(12), 40)]"
  let low = "Switch_CTifeq(int_of_num(1), 10, Switch_CTaction(7))"
  let more = "Switch_CTifeq(int_of_num(12), 40, Switch_CTaction(7))"
  let high = "Switch_CTjumptable(int_of_num(8), int_of_num(3), [20, 7, 30], \{more})"
  let tree = "Switch_CTiflt(int_of_num(5), \{low}, \{high})"
  let ctx = ["(ge : Cminorsel_genv)", "(sp : Val)", "(e : Cminor_env)", "(m : Mem)", "(le : Cminorsel_letenv)"]
  for (width, name) in [(32, "int"), (64, "long")] {
    let sel = "selection_sel_switch_" + name
    let checked = @tactics.prove(
      tm("switch_validate_switch(two_power_nat(\{width}), \{dfl}, \{cases}, \{tree})"), @tactics.conv_tac(eval),
    )
    // 2^32 + 1 must miss the low key 1 in a 64-bit switch.
    let large = if width == 32 { "4294967295" } else { "4294967297" }
    for (key, action) in [("1", 10), ("6", 7), ("8", 20), ("9", 7), ("10", 30), ("12", 40), (large, 7)] {
      let arg = "CminorSel_Eop(O\{name}const(word(\{key})), CminorSel_Enil)"
      let args = ctx + [dfl, cases, arg, "(word(\{key}) : Word[\{width}])", tree]
      let step = @bool.specl(@list.List(args.map(tm)), th(sel + "_correct"))
      let goal = tm((
        #|∀ ge : Cminorsel_genv, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, ∀ le : Cminorsel_letenv,
        $|  cminorsel_eval_exitexpr(ge, sp, e, m, le, CminorSel_XElet(\{arg}, \{sel}(0, \{tree})), \{action})
      ))
      let proof = @tactics.prove(goal, @tactics.every(@list.List([
        @tactics.repeat_tac(@tactics.gen_tac), @tactics.mp_tac(@bool.mp(step, checked)), @tactics.conv_tac(eval),
      ])))
      assert_true(@kernel.hyp(proof).is_empty())
      assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
    }
  }
}

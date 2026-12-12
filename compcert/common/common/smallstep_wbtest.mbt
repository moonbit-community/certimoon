///|
/// A visible annotation is the trace of the final transition. The longer
/// system first takes a silent step from 2 to 1. Each proof below supplies
/// the initial, final, public-symbol and step obligations to its own diagram.
test "the four forward-simulation diagrams on finite transition systems" {
  load()
  let visible = "[Event_annot(NIL, NIL)]"
  let direct = "(ge : Senv) => (s : Num) => (t : List[Event]) => (n : Num) => s == 1 && t == \{visible} && n == 0"
  let with_silent = "(ge : Senv) => (s : Num) => (t : List[Event]) => (n : Num) => (s == 2 && t == e0 && n == 1) || (s == 1 && t == \{visible} && n == 0)"
  let semantics = (r : String, entry : String) =>
    "smallstep_semantics_gen((\{r}), (s : Num) => s == \{entry}, (s : Num) => (w : Word[32]) => s == 0 && w == integers_zero, (se : Senv), se)"
  let plain = semantics(direct, "1")
  let two = semantics(with_silent, "2")
  let same = "(s : Num) => (u : Num) => s == u"
  let stretch = "(s : Num) => (u : Num) => (s == 1 && u == 2) || (s == 0 && u == 0)"
  let shrink = "(s : Num) => (u : Num) => ((s == 2 || s == 1) && u == 1) || (s == 0 && u == 0)"
  let view = [thm("smallstep_run"), thm("smallstep_semantics_gen"), thm("smallstep_step"),
    thm("smallstep_globalenv"), thm("smallstep_symbolenv"), thm("smallstep_initial_state"), thm("smallstep_final_state")]
  let path = @tactics.prove(tm("smallstep_plus_run(\{two}, 2, \{visible}, 0)"), seq([
    rw([thm("smallstep_plus_run")] + view),
    @tactics.mp_tac(@bool.ispecl(@list.List([tm(with_silent), tm("(se : Senv)"), tm("2"), tm("e0"),
      tm("1"), tm(visible), tm("0"), tm(visible)]), thm("smallstep_plus_two"))),
    rw([thm("E0_left")]), @tactics.conv_tac(@calc_num.num_reduce_conv), rw([]),
  ]))
  let direct_path = @tactics.prove(tm("smallstep_plus_run(\{plain}, 1, \{visible}, 0)"), seq([
    rw([thm("smallstep_plus_run")] + view), @tactics.match_mp_tac(thm("smallstep_plus_one")),
    rw([]),
  ]))
  let expanded = @simp.rewrite_rule(ths([thm("smallstep_semantics_gen")]))
  let distinct = @tactics.prove(tm("!(0 == 1) && !(0 == 2) && !(1 == 2)"), @tactics.conv_tac(@calc_num.num_reduce_conv))
  for (form, l1, l2, rel) in [
    ("step", plain, plain, same), ("plus", plain, two, stretch),
    ("star", two, plain, shrink), ("opt", two, plain, shrink),
  ] {
    let rule = @bool.ispecl(@list.List([tm(l1), tm(l2), tm(rel)]), thm("smallstep_forward_simulation_" + form))
    let discharge = (th : @kernel.Thm) => {
      let (premise, _) = @basics.dest_imp(@kernel.concl(th))
      let result = @tactics.prove(premise, seq([
        rw(view), strip(), subst_vars(), asm_rw([]),
        @tactics.conv_tac(@calc_num.num_reduce_conv), asm_rw([]), meson([expanded(path), expanded(direct_path), distinct]),
      ]))
      @bool.mp(th, result)
    }
    let public_ok = discharge(rule)
    let initial_ok = discharge(public_ok)
    let ready = discharge(initial_ok)
    let instance = if form == "star" || form == "opt" { @bool.ispec(tm("(s : Num) => s"), ready) } else { ready }
    let result = discharge(instance)
    assert_true(@basics.aconv(@kernel.concl(result), tm("smallstep_forward_simulation(\{l1}, \{l2})")))
    assert_true(@kernel.hyp(result).is_empty())
  }
}

// Closed examples of Smallstep.eventually (CompCert v3.18).

///|
test "eventually requires silence on every branch and rules out early termination" {
  load()
  let silent = "(ge : Unit) => (s : Num) => (t : List[Event]) => (u : Num) => s == 1 && t == e0 && u == 0"
  let visible = "[Event_annot(NIL, NIL)]"
  let choice = "(ge : Unit) => (s : Num) => (t : List[Event]) => (u : Num) => s == 1 && (t == e0 || t == \{visible}) && u == 0"
  let terminal = "(s : Num) => (r : Word[32]) => s == 0"
  let ev = (step : String, n : String, s : String, target : String) =>
    "smallstep_eventually((\{step}), (\{terminal}), one, \{n}, \{s}, (u : Num) => u == \{target})"
  let check = (s : String) => {
    let result = @tactics.prove(tm(s), seq([
      rw([thm("smallstep_eventually"), thm("e0"), @lists.thm("NOT_CONS_NIL")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv), rw([]), meson([@lists.thm("NOT_CONS_NIL")]),
    ]))
    assert_true(@kernel.hyp(result).is_empty())
    assert_true(@kernel.frees(@kernel.concl(result)).is_empty())
  }
  check(ev(silent, "SUC(0)", "1", "0"))
  check("!" + ev(choice, "SUC(0)", "1", "0"))
  check("!" + ev(silent, "SUC(SUC(0))", "1", "0"))
  // Nonfinal state 2 has no outgoing transitions.
  check(ev(silent, "SUC(0)", "2", "1"))
}

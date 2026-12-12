///|
test "lemma_by runs the proof and refuses hypotheses" {
  let ran = Ref::{ val: 0 }
  let previous = lemma_by("lemma_by_previous", tm("T"), fn() raise {
    ran.val = ran.val + 1
    @tactics.prove(tm("T"), @tactics.accept_tac(@bool.thm("TRUTH")))
  })
  let target = lemma_by("lemma_by_target", tm("T"), fn() raise {
    ran.val = ran.val + 1
    @tactics.prove(tm("T"), @tactics.accept_tac(previous))
  })
  assert_eq(ran.val, 2)
  assert_true(@kernel.hyp(target).is_empty())
  let message = try {
    ignore(
      lemma_by("lemma_by_bad", tm("F"), fn() raise {
        @kernel.assume_rule(tm("F"))
      }),
    )
    ""
  } catch {
    e => e.to_string()
  }
  assert_true(message.contains("does not prove its statement"))
  @testkit.check_axioms()
}

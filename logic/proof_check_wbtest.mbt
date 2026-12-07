// The check session itself is tested in package decl; these check the
// logic's entry points into it.

///|
test "the logic's polymorphic premises work in rewrite and matching tactics" {
  let stmt = "∀ y : Bool, (P : (Bool) -> Bool)(y)"
  let implication = "∀ y : Bool, (P : (Bool) -> Bool)(y) → (Q : (Bool) -> Bool)(y)"
  let plan = @decl.prepare([
    fn() raise {
      let rule = declare_proof(
        "poly_rule",
        tm("∀ x : A, (P : (A) -> Bool)(x)"),
        () => abort("unused"),
      )
      ignore(
        declare_proof("poly_rewrite", tm(stmt), fn() raise {
          prove(tm(stmt), seq([@tactics.gen_tac, @decl.rewrite_tac(ths([rule]))]))
        }),
      )
      let mp = declare_proof(
        "poly_mp",
        tm("∀ x : A, (P : (A) -> Bool)(x) → (Q : (A) -> Bool)(x)"),
        () => abort("unused"),
      )
      ignore(
        declare_proof("poly_match", tm(implication), fn() raise {
          prove(
            tm(implication),
            seq([
              @tactics.gen_tac,
              @tactics.disch_tac,
              match_mp_tac(mp),
              @decl.asm_rewrite_tac(ths([])),
            ]),
          )
        }),
      )
    },
  ])
  assert_eq(plan.check("poly_rewrite").premises(), ["poly_rule"])
  assert_eq(plan.check("poly_match").premises(), ["poly_mp"])
  assert_true(!checking_proof())
  @testkit.check_axioms()
}

///|
test "lazy proofs preserve inferred type variables by retaining their goal term" {
  @words.load()
  let text = "∀ x : Num, word(x) == word(x)"
  let goal = tm(text)
  let plan = @decl.prepare([
    fn() raise {
      ignore(
        declare_proof("inferred_goal", goal, fn() raise {
          // Parsing the same text afresh allocates a different inferred word width.
          ignore(tm(text))
          prove(goal, seq([@tactics.gen_tac, @tactics.refl_tac]))
        }),
      )
    },
  ])
  let result = plan.check("inferred_goal")
  assert_true(
    @basics.aconv(result.statement(), @kernel.concl(result.theorem())),
  )
  assert_eq(result.premises(), [])
}

///|
test "outside a session declare_proof runs the proof and refuses hypotheses" {
  let ran = Ref::{ val: 0 }
  let previous = declare_proof("full_fixture_previous", tm("T"), fn() raise {
    ran.val = ran.val + 1
    prove(tm("T"), @tactics.accept_tac(@bool.thm("TRUTH")))
  })
  let target = declare_proof("full_fixture_target", tm("T"), fn() raise {
    ran.val = ran.val + 1
    prove(tm("T"), @tactics.accept_tac(previous))
  })
  assert_eq(ran.val, 2)
  assert_true(@kernel.hyp(target).is_empty())
  let message = try {
    ignore(
      declare_proof("full_fixture_bad", tm("F"), fn() raise {
        prove(tm("F"), @tactics.accept_tac(@kernel.assume_rule(tm("F"))))
      }),
    )
    ""
  } catch {
    e => e.to_string()
  }
  assert_true(message.contains("additional assumptions"))
  @testkit.check_axioms()
}

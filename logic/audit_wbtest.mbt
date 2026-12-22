///|
test "audit checks exact release conclusions and every hypothesis" {
  load()
  let _ = extend_theory("audit_fixture", fn() raise {
    record("audit_identity", @tactics.prove(tm("∀ x : Num, x == x"),
      @simp.rewrite_tac(ths([]))), kind="theorem")
  })
  audit_roots({ "audit_identity": tm("∀ n : Num, n == n") })
  for name in ["audit_identity", "audit_missing"] {
    let error = try {
      audit_roots(Map([(name, tm("true"))]))
      ""
    } catch {
      e => e.to_string()
    }
    assert_true(error.contains(name))
  }
  let error = try {
    audit_closed("open_dependency", @kernel.assume_rule(tm("true")))
    ""
  } catch {
    e => e.to_string()
  }
  assert_true(error.contains("open hypotheses in open_dependency"))
}

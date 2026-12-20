///|
test "extension audits follow earlier definitions without changing the core" {
  let parent = extend_theory("audit_parent", fn() raise {
    def("audit_base", "audit_base == (0 : Num)")
  })
  let _ = extend_theory("audit_unrelated", fn() raise {
    def("audit_unused", "audit_unused == (1 : Num)")
  })
  let child = extend_theory("audit_child", fn() raise {
    def("audit_alias", "audit_alias == audit_base")
    record("audit_fact", @kernel.refl(tm("audit_alias")), kind="theorem")
  })
  let (deps, outside) = @render.depends_on(["audit_alias"], child.definitions())
  assert_eq(deps, [
    ("audit_parent", "audit_base"),
    ("audit_child", "audit_alias"),
  ])
  assert_false(outside.contains("audit_base"))
  let report = child.dependencies()
  assert_true(report.contains("### From audit_parent (1)\n\n```\naudit_base\n"))
  assert_false(report.contains("audit_unrelated"))
  assert_false(parent.definitions().any(d => d.0 == "audit_child"))
  assert_false(all_definitions().any(d => d.0 == "audit_parent"))
}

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

///|
test "datatype declarations survive the extension metadata round trip" {
  let ext = extend_theory("audit_types", fn() raise {
    datatype("auditPhase", [("AuditStart", []), ("AuditEnd", ["Num"])])
    record("audit_ctor", @kernel.refl(tm("AuditEnd(7)")), kind="theorem")
  })
  let meta = ext.export_meta()
  let restored = []
  // Simulate fast loading from the populated store with a fresh registry
  // for this extension. Neither the core nor other extensions are touched.
  for name in ext.names() {
    thms.remove(name)
  }
  let specs = []
  restore_meta_into(ext.store, meta, restored, [], specs)
  assert_eq(export_meta_for(restored, specs), meta)
  assert_eq(restored[0].defines, ["AuditStart", "AuditEnd"])
  assert_eq(restored[0].text, "AuditStart | AuditEnd(Num)")
  assert_true(ext.listing().contains(restored[0].text))
  assert_true(ext.listing_json().contains("AuditPhase"))
  assert_true(
    ext
    .dependencies()
    .contains("### From audit_types (1)\n\n```\nAuditPhase (AuditStart, AuditEnd)"),
  )
  assert_true(@kernel.hyp(thm("auditPhase_recursion")).is_empty())
  @testkit.check_axioms()
}

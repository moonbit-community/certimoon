///|
/// This test runs in a separate process from the package's proof suite.
test "fast-loaded theory" {
  load()
  assert_true(@kernel.trusted_theories().any(name => name == "CompCert/common"))
  assert_false(@theory.is_loading("CompCert/common"))
  assert_true(@kernel.hyp(thm("mem_load_store_same")).is_empty())
  assert_eq(
    @term_syntax.parse_type("Switch_table"),
    @term_syntax.parse_type("List[(Int, Num)]"),
  )
  assert_eq(port.aliases(), interface_aliases)
}

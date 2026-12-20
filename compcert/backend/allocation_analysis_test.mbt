// Closed computations of the dataflow lattice. See allocation_analysis.mbt
// for the license.

///|
test "Allocation joins equation sets and retains the first error" {
  @compcert_backend.load()
  let tm = @common.tm
  let rules = [
    "allocation_leq_beq", "allocation_leq_bot", "allocation_leq_lub",
    "allocation_empty_eqs", "allocation_add_equation", "positive_distinct",
  ].map(@compcert_backend.thm) + [
    @lists.thm("ITLIST"), @lists.thm("ALL"), @lists.thm("MEM"),
    @ind_types.injectivity("allocation_equation"), @ind_types.distinctness("allocation_equation_kind"),
  ]
  let compute = @simp.rewrite_conv(@list.List(rules))
  let x = "Alloc_Eq(Alloc_Full, XH, R(R10))"
  let y = "Alloc_Eq(Alloc_Low, XH, R(R10))"
  let z = "Alloc_Eq(Alloc_Full, XO(XH), R(R10))"
  let left = "OK([\{x}, \{y}, \{x}])"
  let right = "OK([\{x}, \{z}])"
  let first = "(Error([POS(XH)]) : Res[Allocation_eqs])"
  let second = "(Error([POS(XO(XH))]) : Res[Allocation_eqs])"
  for (expression, expected) in [
    ("allocation_leq_beq(\{left}, OK([\{y}, \{x}]))", "T"),
    ("allocation_leq_beq(\{left}, OK([\{x}]))", "F"),
    ("allocation_leq_beq(OK([\{x}]), \{left})", "F"),
    ("allocation_leq_beq(allocation_leq_lub(\{left}, \{right}), OK([\{z}, \{x}, \{y}]))", "T"),
    ("allocation_leq_beq(allocation_leq_lub(\{left}, allocation_leq_bot), \{left})", "T"),
    ("allocation_leq_beq(\{first}, \{second})", "T"),
    ("allocation_leq_beq(\{first}, allocation_leq_bot)", "F"),
    ("allocation_leq_lub(\{left}, \{second})", second),
    ("allocation_leq_lub(\{first}, \{second})", first),
  ] {
    let result = compute(tm(expression))
    let value = @kernel.rand(@kernel.concl(result))
    assert_true(@kernel.hyp(result).is_empty())
    assert_true(@kernel.frees(@kernel.concl(result)).is_empty())
    guard @basics.aconv(value, tm(expected)) else {
      raise Failure("Unexpected result for " + expression + " = " + @common.show(value))
    }
  }
}

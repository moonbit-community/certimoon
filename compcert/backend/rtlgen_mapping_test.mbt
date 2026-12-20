// CompCert v3.18, closed computations of variable and temporary
// allocation. See rtlgen.mbt for the license.

///|
fn rtlgen_check_mapping(goal : String) -> Unit raise {
  rtlgen_test_check(goal, [
    "rtlgen_init_mapping", "rtlgen_map_vars", "rtlgen_map_letvars",
    "rtlgen_add_var", "rtlgen_add_vars", "rtlgen_find_var", "rtlgen_find_letvar", "rtlgen_add_letvar",
    "rtlgen_alloc_reg", "rtlgen_alloc_regs", "rtlgen_alloc_optreg", "list_nth_z",
  ])
}

///|
test "RTLgen allocates variables from the tail and shadows names without reusing a register" {
  @compcert_backend.load()
  let vars = "ptree_set(XH, XO(XH), ptree_set(XO(XH), XH, ptree_empty))"
  let m = "Rtlgen_Mkmapping(\{vars}, NIL)"
  let s = "Rtlgen_Mkstate(XI(XH), XH, ptree_empty)"
  rtlgen_check_mapping((
    $|rtlgen_add_vars(rtlgen_init_mapping, [XH, XO(XH)], rtlgen_init_state) ==
    $|  OK((([XO(XH), XH], \{m}), \{s}))
  ))
  let newer = "Rtlgen_Mkmapping(ptree_set(XH, XI(XH), \{vars}), NIL)"
  let next = "Rtlgen_Mkstate(XO(XO(XH)), XH, ptree_empty)"
  rtlgen_check_mapping("rtlgen_add_var(\{m}, XH, \{s}) == OK(((XI(XH), \{newer}), \{next}))")
  rtlgen_check_mapping("rtlgen_find_var(\{newer}, XH, \{next}) == OK((XI(XH), \{next}))")
  rtlgen_check_mapping("rtlgen_find_var(\{m}, XH, \{s}) == OK((XO(XH), \{s}))")
  let missing = @lib.coq_string("RTLgen: unbound variable ")
  rtlgen_check_mapping("rtlgen_alloc_optreg(\{m}, SOME(XI(XH)), \{s}) == Error([MSG(\{missing}), CTX(XI(XH))])")
  rtlgen_check_mapping("rtlgen_alloc_optreg(\{m}, NONE, \{s}) == OK((XI(XH), \{next}))")
}

///|
test "RTLgen reuses local and let registers and allocates fresh temporaries left to right" {
  @compcert_backend.load()
  let m = "Rtlgen_Mkmapping(ptree_set(XH, XH, ptree_empty), NIL)"
  let scoped = "rtlgen_add_letvar(rtlgen_add_letvar(\{m}, XO(XH)), XI(XH))"
  let s = "Rtlgen_Mkstate(XO(XO(XH)), XH, ptree_empty)"
  let first = "CminorSel_Eop(Ointconst(word(12)), CminorSel_Enil)"
  let last = "CminorSel_Eop(Ointconst(word(34)), CminorSel_Enil)"
  let args = ["CminorSel_Evar(XH)", first, "CminorSel_Eletvar(0)", "CminorSel_Eletvar(1)", last]
  let mut al = "CminorSel_Enil"
  for i = args.length() - 1; i >= 0; i = i - 1 {
    al = "CminorSel_Econs(\{args[i]}, \{al})"
  }
  let regs = "[XH, XO(XO(XH)), XI(XH), XO(XH), XI(XO(XH))]"
  let next = "Rtlgen_Mkstate(XO(XI(XH)), XH, ptree_empty)"
  rtlgen_check_mapping("rtlgen_alloc_regs(\{scoped}, \{al}, \{s}) == OK((\{regs}, \{next}))")
  let missing = @lib.coq_string("RTLgen: unbound let variable")
  rtlgen_check_mapping("rtlgen_find_letvar(\{scoped}, 2, \{s}) == Error(msg(\{missing}))")
}

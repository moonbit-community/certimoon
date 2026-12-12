// Closed runtime-helper lookups for Selection.v. See selection.mbt.

///|
test "Selection filters runtime declarations and checks helper names and signatures" {
  @compcert_backend.load()
  let rules = [
    "selection_globdef_of_interest", "selection_record_globdefs", "selection_lookup_helper",
    "selection_lookup_helper_aux", "ptree_empty", "ptree_set", "ptree_set0", "ptree_set'",
    "ptree_fold", "ptree_fold'", "prev", "prev_append",
  ].map(@compcert_backend.thm) + [
    @ind_types.injectivity("signature"), @ind_types.distinctness("xtype"),
    @ind_types.injectivity("list"), @ind_types.distinctness("list"), @ind_types.injectivity("char"),
  ]
  let check = (goal : String) => {
    let proof = @tactics.prove(@common.tm(goal), @simp.rewrite_tac(@list.List(rules)))
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
    proof
  }
  let name = @lib.coq_string("__compcert_i64_dtos")
  let other = @lib.coq_string("__compcert_i64_dtou")
  let sg = "Mksignature([Xfloat], Xlong, cc_default)"
  let runtime = (s : String, sig : String) => "Gfun(External(EF_runtime(\{s}, \{sig})))"
  let decl = runtime(name, sg)
  let builtin = "Gfun(External(EF_builtin(\{name}, \{sg})))"
  let external = "Gfun(External(EF_external(\{name}, \{sg})))"
  let one = (gd : String) => "ptree_set(XH, \{gd}, ptree_empty)"
  let lookup = (dm : String) =>
    "selection_lookup_helper(selection_record_globdefs(\{dm}), \{name}, \{sg})"
  let mixed = "ptree_set(XO(XH), \{decl}, ptree_set(XI(XH), \{external}, \{one(builtin)}))"
  ignore(check("selection_record_globdefs(\{mixed}) == ptree_set(XO(XH), \{decl}, ptree_empty)"))
  let ok = check("\{lookup(mixed)} == OK(XO(XH))")
  let found = @drule.match_mp(@compcert_backend.thm("selection_lookup_helper_correct"))(ok)
  let map = "(\{mixed} : Ptree_tree[Globdef[Cminor_fundef, Unit]])"
  assert_true(@basics.aconv(@kernel.concl(found), @common.tm("ptree_get(XO(XH), \{map}) == SOME(\{decl})")))
  // Fold order visits the left subtree, the root, then the right subtree.
  // A later match replaces the previous result. A mismatch leaves it alone.
  let later = (gd : String) => "ptree_set(XI(XH), \{gd}, \{one(decl)})"
  ignore(check("\{lookup(later(decl))} == OK(XI(XH))"))
  ignore(check("\{lookup(later(runtime(other, sg)))} == OK(XH)"))
  let missing = @lib.coq_string(": missing or incorrect declaration")
  for dm in [
    "ptree_empty", one(builtin), one(external), one(runtime(other, sg)),
    one(runtime(name, "Mksignature([Xfloat], Xint, cc_default)")),
    one(runtime(name, "Mksignature(NIL, Xlong, cc_default)")),
  ] {
    ignore(check("\{lookup(dm)} == Error([MSG(\{name}), MSG(\{missing})])"))
  }
}

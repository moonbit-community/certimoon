// Closed programs for Selection.v, get_helpers. See selection.mbt for the license.

///|
fn selection_helper_specs() -> Array[(String, String)] {
  let dtol = "Mksignature([Xfloat], Xlong, cc_default)"
  let ltod = "Mksignature([Xlong], Xfloat, cc_default)"
  let ltos = "Mksignature([Xlong], Xsingle, cc_default)"
  let binary = "Mksignature([Xlong, Xlong], Xlong, cc_default)"
  let shift = "Mksignature([Xlong, Xint], Xlong, cc_default)"
  [
    ("dtos", dtol), ("dtou", dtol), ("stod", ltod), ("utod", ltod), ("stof", ltos), ("utof", ltos),
    ("sdiv", binary), ("udiv", binary), ("smod", binary), ("umod", binary),
    ("shl", shift), ("shr", shift), ("sar", shift), ("umulh", binary), ("smulh", binary),
  ]
}

///|
fn selection_helper_fixture() -> (Array[String], String) {
  let helpers = selection_helper_specs()
  let name = (op : String) => "selection_name_i64_" + op
  fn id(n : Int) -> String {
    if n == 1 { "XH" } else {
      let bit = if n % 2 == 0 { "XO" } else { "XI" }
      "\{bit}(\{id(n / 2)})"
    }
  }
  let ids = []
  let defs = []
  for i, item in helpers {
    let (op, sg) = item
    ids.push(id(i + 1))
    defs.push("(\{id(i + 1)}, Gfun(External(EF_runtime(\{name(op)}, \{sg}))))")
  }
  (defs, "Selection_Mkhelpers(\{ids.join(", ")})")
}

///|
fn selection_helper_reduce() -> @tactics.Tactic raise {
  let th = @compcert_backend.thm
  let tm = @common.tm
  let helpers = selection_helper_specs()
  let name = (op : String) => "selection_name_i64_" + op
  let names = helpers.map(item => th(name(item.0)))
  let expand = @simp.rewrite_conv(@list.List(names))
  // Prove the 15 names are the expected ASCII strings, then compare
  // their short constants throughout the folds.
  let comparisons = []
  for x in helpers {
    let n = name(x.0)
    let literal = @lib.coq_string("__compcert_i64_" + x.0)
    assert_true(@basics.aconv(@equal.rhs(@kernel.concl(th(n))), tm(literal)))
    for y in helpers {
      if x.0 != y.0 {
        let eq = expand(tm("\{n} == \{name(y.0)}"))
        comparisons.push(@kernel.trans(eq, @lists.string_eq_conv(@equal.rhs(@kernel.concl(eq)))))
      }
    }
  }
  let rules = [
    "selection_get_helpers", "selection_record_globdefs", "selection_globdef_of_interest",
    "selection_lookup_helper", "selection_lookup_helper_aux", "bind", "prog_defmap", "prog_defs",
    "selection_sig_f_l", "selection_sig_l_f", "selection_sig_l_s", "selection_sig_ll_l", "selection_sig_li_l",
    "ptree_of_list", "fold_left", "ptree_empty", "ptree_set", "ptree_set0", "ptree_set'",
    "ptree_fold", "ptree_fold'", "prev", "prev_append",
  ].map(th) + comparisons + [
    @ind_types.injectivity("signature"), @ind_types.distinctness("xtype"),
    @ind_types.injectivity("list"), @ind_types.distinctness("list"), @ind_types.injectivity("char"),
  ]
  // Evaluate each fold accumulator before passing it to the next node.
  @tactics.conv_tac(@simp.general_rewrite_conv(true, @equal.redepth_conv,
    @simp.basic_net(), @list.List(rules)))
}

///|
test "Selection collects fifteen runtime helpers and reports the first missing declaration" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let name = (op : String) => "selection_name_i64_" + op
  let dtol = selection_helper_specs()[0].1
  let reduce = selection_helper_reduce()
  let check = (dm : String, result : String) => {
    let proof = @tactics.prove(tm("selection_get_helpers(\{dm}) == \{result}"), reduce)
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
    proof
  }
  let missing = @lib.coq_string(": missing or incorrect declaration")
  let err = (op : String) => "Error([MSG(\{name(op)}), MSG(\{missing})])"
  ignore(check("ptree_empty", err("dtos")))
  let first = "Gfun(External(EF_runtime(\{name("dtos")}, \{dtol})))"
  ignore(check("ptree_set(XH, \{first}, ptree_empty)", err("dtou")))
  let (defs, hf) = selection_helper_fixture()
  // Entry 11 has the wrong signature, and entries 12–15 are absent.
  let prefix = defs[:10].to_owned()
  prefix.push("(XI(XI(XO(XH))), Gfun(External(EF_runtime(\{name("shl")}, \{dtol}))))")
  ignore(check("ptree_of_list([\{prefix.join(", ")}])", err("shl")))
  let prog = "(Mkprogram([\{defs.join(", ")}], NIL, XH) : Cminor_program)"
  let ok = check("prog_defmap(\{prog})", "OK(\{hf})")
  let declared = @drule.match_mp(th("selection_get_helpers_correct"))(ok)
  let expected = tm("selection_helper_functions_declared(\{prog}, \{hf})")
  assert_true(@basics.aconv(@kernel.concl(declared), expected))
  assert_true(@kernel.hyp(declared).is_empty())
  assert_true(@kernel.frees(@kernel.concl(declared)).is_empty())
}

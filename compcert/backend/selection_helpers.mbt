// CompCert v3.18, backend/SplitLong.vp, SplitLongproof.v, Selection.v
// and Selectionproof.v. See selection.mbt for the license.

///|
/// Keep the fields, declarations and lookups in get_helpers order.
/// The first failed lookup determines the error returned to the caller.
let selection_helpers : Array[(String, String)] = [
  ("dtos", "f_l"), ("dtou", "f_l"), ("stod", "l_f"), ("utod", "l_f"),
  ("stof", "l_s"), ("utof", "l_s"), ("sdiv", "ll_l"), ("udiv", "ll_l"),
  ("smod", "ll_l"), ("umod", "ll_l"), ("shl", "li_l"), ("shr", "li_l"),
  ("sar", "li_l"), ("umulh", "ll_l"), ("smulh", "ll_l"),
]

///|
fn define_selection_helpers() -> Unit raise {
  let fields = selection_helpers.map(item => "i64_" + item.0)
  let ctor = "Selection_Mkhelpers(" + fields.join(", ") + ")"
  let types = Array::make(fields.length(), "Positive").join(", ")
  datatype("selection_helpers", "enum Selection_helpers { Selection_Mkhelpers(\{types}) }")
  for field in fields {
    def("selection_" + field, "selection_\{field}(\{ctor}) == \{field}")
    def("selection_name_" + field, "selection_name_\{field} == " + @lib.coq_string("__compcert_" + field))
  }
  for (suffix, args, result) in [
    ("l_l", "[Xlong]", "Xlong"), ("l_f", "[Xlong]", "Xfloat"), ("l_s", "[Xlong]", "Xsingle"),
    ("f_l", "[Xfloat]", "Xlong"), ("ll_l", "[Xlong, Xlong]", "Xlong"),
    ("li_l", "[Xlong, Xint]", "Xlong"), ("ii_l", "[Xint, Xint]", "Xlong"),
  ] {
    def("selection_sig_" + suffix,
      "selection_sig_\{suffix} == Mksignature(\{args}, \{result}, cc_default)")
  }
  def("selection_helper_declared", (
    #|∀ p : Program[Fundef[F], V], ∀ id : Positive, ∀ name : List[Char], ∀ sg : Signature,
    #|selection_helper_declared(p, id, name, sg) ==
    #|  (ptree_get(id, prog_defmap(p)) == SOME(Gfun(External(EF_runtime(name, sg)))))
  ))
  let declarations = selection_helpers.map(item => {
    let (op, sg) = item
    "selection_helper_declared(p, selection_i64_\{op}(hf), selection_name_i64_\{op}, selection_sig_\{sg})"
  })
  def("selection_helper_functions_declared",
    "∀ p : Program[Fundef[F], V], ∀ hf : Selection_helpers, " +
    "selection_helper_functions_declared(p, hf) == (" + declarations.join(" && ") + ")")
  let mut body = "OK(\{ctor})"
  for i = fields.length() - 1; i >= 0; i = i - 1 {
    let (op, sg) = selection_helpers[i]
    let lookup = "selection_lookup_helper(globs, selection_name_i64_\{op}, selection_sig_\{sg})"
    body = "bind(\{lookup}, (i64_\{op} : Positive) => \{body})"
  }
  def("selection_get_helpers", (
    $|∀ dm : \{selection_defmap}, selection_get_helpers(dm) ==
    $|  ((globs : \{selection_defmap}) => \{body})(selection_record_globdefs(dm))
  ))
}

///|
fn prove_selection_helpers() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let declared = thm("selection_helper_declared")
  let declarations = thm("selection_helper_functions_declared")
  let fields = selection_helpers.map(item => thm("selection_i64_" + item.0))
  let bind = thm("bind_inversion")
  let lookup = thm("selection_lookup_helper_correct")
  // Invert one bind at a time, retaining the original definition-map
  // entry for the field whose lookup just succeeded.
  fn invert(i : Int, result : @kernel.Thm) -> @tactics.Tactic raise {
    if i == fields.length() {
      let eq = @simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))(result)
      return seq([
        @tactics.subst1_tac(@equal.sym(eq)),
        @simp.asm_rewrite_tac(@list.List([declarations, declared] + fields)),
      ])
    }
    let id = @common.tm("(i64_\{selection_helpers[i].0} : Positive)")
    @tactics.x_choose_then(id)(h => {
      let (found, rest) = @bool.conj_pair(h)
      seq([
        @tactics.assume_tac(@drule.match_mp(lookup)(found)),
        invert(i + 1, @simp.rewrite_rule(@list.List([]))(rest)),
      ])
    })(@drule.match_mp(bind)(result))
  }
  lemma("selection_get_helpers_correct", (
    #|∀ p : Cminor_program, ∀ hf : Selection_helpers,
    #|selection_get_helpers(prog_defmap(p)) == OK(hf) → selection_helper_functions_declared(p, hf)
  ), seq([
    gens, rw([thm("selection_get_helpers")]), @tactics.disch_then(result => invert(0, result)),
  ]))

  // A runtime declaration cannot be resolved to an internal function.
  // Only EF_external has that extra link-order case.
  let exact = @tactics.prove(@common.tm((
    #|∀ name : List[Char], ∀ sg : Signature, ∀ gd : Globdef[Cminor_fundef, Unit],
    #|linkorder_def(linker_fundef, linker_unit, Gfun(External(EF_runtime(name, sg))), gd) →
    #|  gd == Gfun(External(EF_runtime(name, sg)))
  )), seq([
    gens, @simp.once_rewrite_tac(@list.List([thm("linkorder_def_cases")])),
    rw([@ind_types.injectivity("globdef"), @ind_types.distinctness("globdef"), thm("linker_fundef_fields"),
      thm("linkorder_fundef_cases"), @ind_types.injectivity("fundef"), @ind_types.distinctness("fundef")]),
    @tactics.repeat_tac(@tactics.strip_tac), subst_vars(), rw([]),
    @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([
      @ind_types.injectivity("fundef"), @ind_types.distinctness("external_function"),
    ]))), op_meson([]),
  ]))
  let order = "linkorder_program(linker_fundef, linker_unit, p, p')"
  lemma("selection_helper_declared_linkorder", (
    #|∀ p : Cminor_program, ∀ p' : Cminor_program, ∀ id : Positive, ∀ name : List[Char], ∀ sg : Signature,
    $|selection_helper_declared(p, id, name, sg) → \{order} → selection_helper_declared(p', id, name, sg)
  ), seq([
    gens, rw([declared]), @tactics.disch_then(get => @tactics.disch_then(link =>
      @tactics.choose_then(h => op_meson([h, exact]))(cminorgen_apply("prog_defmap_linkorder", [link, get])))),
  ]))
  lemma("selection_helper_functions_declared_mono", (
    #|∀ p : Program[Fundef[F], V], ∀ p' : Program[Fundef[G], W], ∀ hf : Selection_helpers,
    #|selection_helper_functions_declared(p, hf) →
    #|(∀ id : Positive, ∀ name : List[Char], ∀ sg : Signature,
    #|  selection_helper_declared(p, id, name, sg) → selection_helper_declared(p', id, name, sg)) →
    #|selection_helper_functions_declared(p', hf)
  ), seq([
    gens, rw([declarations]), @tactics.disch_then(h => @tactics.disch_then(transfer => {
      let facts = @bool.conjuncts_rule(h).to_array()
      rw(facts.map(@drule.match_mp(transfer)))
    })),
  ]))
  lemma("selection_helper_functions_declared_linkorder", (
    #|∀ p : Cminor_program, ∀ p' : Cminor_program, ∀ hf : Selection_helpers,
    $|selection_helper_functions_declared(p, hf) → \{order} → selection_helper_functions_declared(p', hf)
  ), seq([
    gens, @tactics.disch_then(h => seq([
      @tactics.disch_tac,
      @tactics.match_mp_tac(@drule.match_mp(thm("selection_helper_functions_declared_mono"))(h)),
    ])),
    op_meson([thm("selection_helper_declared_linkorder")]),
  ]))
}

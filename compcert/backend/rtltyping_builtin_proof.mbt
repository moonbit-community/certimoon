// CompCert v3.18, backend/RTLtyping.v. See rtltyping.mbt for the license.
// The *_spec lemmas characterize acceptance by a fixed assignment. Both
// directions are used, including the case of mismatched argument lengths.

///|
fn prove_rtltyping_builtin() -> Unit raise {
  let e = "∀ e : \{cmty_env}, "
  let te = "∀ te : \{cmty_te}, "
  let after = "∀ e' : \{cmty_env}, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ctx = e + "∀ t1 : Typ, ∀ t2 : Typ, "
  let expect = thm("rtltyping_type_expect")
  let call = "rtltyping_type_expect(e, t1, t2)"
  let accept = "unityping_accept(te, \{call}) == (unityping_satisf(te, e) && t1 == t2)"
  lemma("rtltyping_type_expect_spec", te + ctx + accept,
    seq([gens, rw([expect]), @class.cond_cases_tac, cmty_constraints([])]))
  let success = "\{call} == OK(e') → "
  let satisfy = "unityping_satisf(te, e') → "
  let holds = "unityping_satisf(te, e)"
  let ok = [@ind_types.distinctness("res"), @ind_types.injectivity("res")]
  lemma("rtltyping_type_expect_incr", ctx + after + te + success + satisfy + holds,
    seq([gens, rw([expect]), @class.cond_cases_tac, rw(ok), op_meson([])]))
  lemma("rtltyping_type_expect_sound", ctx + after + success + "t1 == t2",
    seq([gens, rw([expect]), @class.cond_cases_tac, rw(ok)]))
  lemma("rtltyping_type_expect_complete", e + "∀ t : Typ, rtltyping_type_expect(e, t, t) == OK(e)", rw([expect]))
  for kind in ["arg", "res", "args"] {
    let many = kind == "args"
    let ty = if many { "List[Builtin_arg[Positive]]" } else { "Builtin_\{kind}[Positive]" }
    let arg = "∀ a : \{ty}, "
    let ts = if many { "∀ ts : List[Typ], " } else { "∀ ts : Typ, " }
    let name = "rtltyping_type_builtin_" + kind
    let check = (t : String) => "\{name}(e, a, \{t})"
    let expected = if many {
      "MAP(rtltyping_type_of_builtin_arg(te), a)"
    } else {
      "rtltyping_type_of_builtin_\{kind}(te, a)"
    }
    let spec = "unityping_accept(te, \{check("ts")}) == (\{holds} && \{expected} == ts)"
    let prove = if many {
      let nil = @lists.thm("NOT_CONS_NIL")
      seq([
        @tactics.gen_tac, @lists.list_induct_tac, gens, cases_on("ts", "List[Typ]", "list"),
        cmty_constraints([thm(name), thm("rtltyping_type_builtin_arg_spec"),
          @lists.thm("MAP"), @lists.thm("CONS_11"), nil, @equal.gsym(nil)]),
      ])
    } else {
      seq([
        gens, cases_on("a", ty, "builtin_" + kind),
        cmty_constraints([thm(name), thm("rtltyping_type_of_builtin_" + kind), thm("rtltyping_type_expect_spec")]),
        op_meson([]),
      ])
    }
    lemma(name + "_spec", te + arg + ts + e + spec, prove)
    let solved = @simp.rewrite_rule(@list.List([thm("unityping_accept")]))(thm(name + "_spec"))
    let args = if many { arg + ts + e } else { e + arg + ts }
    let premise = args + after + te + "\{check("ts")} == OK(e') → " + satisfy
    lemma(name + "_incr", premise + holds, op_meson([solved]))
    lemma(name + "_sound", premise + "\{expected} == ts", op_meson([solved]))
    lemma(name + "_complete", te + arg + e +
      "\{holds} → (∃ e' : \{cmty_env}, \{check(expected)} == OK(e') && unityping_satisf(te, e'))",
      rw([@equal.gsym(thm("unityping_accept")), thm(name + "_spec")]))
  }
  lemma("rtltyping_type_builtin_params_spec", te + (
    #|∀ ef : External_function, ∀ al : List[Builtin_arg[Positive]],
  ) + e + (
    #|unityping_accept(te, rtltyping_type_builtin_params(e, ef, al)) ==
    #|  (unityping_satisf(te, e) && rtltyping_wt_builtin_params(te, ef, al))
  ), seq([
    gens, rw([thm("rtltyping_wt_builtin_params"), thm("rtltyping_type_builtin_params")]),
    @class.cond_cases_tac, cmty_constraints([thm("rtltyping_type_builtin_args_spec")]),
  ]))
}

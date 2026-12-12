// Cshmgenproof.v, label resolution.
// See cshmgenproof.mbt for the license.

///|
fn prove_cshmgen_label_targets() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (ts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(ts))
  let store = "cshmgen_make_store(ce, tb, ty, bf, rhs)"
  let prefix = (
    #|∀ ce : Ctypes_composite_env, ∀ tb : Csharpminor_expr, ∀ ty : Ctypes_type,
    #|∀ bf : Ctypes_bitfield, ∀ rhs : Csharpminor_expr, ∀ code : Csharpminor_stmt,
    #|∀ lbl : Positive, ∀ tk : Csharpminor_cont,
  )
  let defs = ["cshmgen_make_store", "cshmgen_make_memcpy", "cshmgen_make_store_bitfield"].map(thm)
  let mode = @bool.ispec(tm("ctypes_access_mode((ty : Ctypes_type))"), @ind_types.cases("ctypes_mode"))
  let inject = [@ind_types.injectivity("res"), @ind_types.distinctness("res")]
  lemma("cshmgen_store_find_label", "\{prefix} \{store} == OK(code) → csharpminor_find_label(lbl, code, tk) == NONE",
    seq([
      gens, @tactics.thenl(cases_on("bf", "Ctypes_bitfield", "ctypes_bitfield"), @list.List([
        seq([
          @tactics.disj_cases_then(h => @tactics.strip_assume_tac(h))(mode),
          asm_rw(defs), cshmgen_match_conv(), rw(defs + inject), strip, subst_vars(),
          @tactics.try_tac(cshmgen_invert_bind("bind")),
          @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List(inject))), subst_vars(),
          rw([thm("csharpminor_find_label")]),
        ]),
        seq([
          rw(defs), cshmgen_match_conv(),
          @class.cond_cases_tac, asm_rw(inject), strip, subst_vars(),
          rw([thm("csharpminor_find_label")]),
        ]),
      ])),
    ]))
  lemma("cshmgen_make_funcall_call",
    (
      #|∀ x : Option[Positive], ∀ rt : Ctypes_type, ∀ sg : Signature,
      #|∀ fnexp : Csharpminor_expr, ∀ args : List[Csharpminor_expr],
      #|cshmgen_make_funcall(x, rt, sg, fnexp, args) == Csharpminor_Scall(x, sg, fnexp, args)
    ),
    seq([
      gens, cases_on("x", "Option[Positive]", "option"),
      rw([thm("cshmgen_make_funcall"), thm("return_value_needs_normalization")]),
      cshmgen_match_conv(), rw([]),
    ]))
}

///|
fn prove_cshmgen_find_label() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (rules : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(rules))
  let src = ["Clight_statement", "Clight_labeled_statements"]
  let dst = ["Csharpminor_stmt", "Csharpminor_lbl_stmt"]
  let suffix = ["", "_ls"]
  let translation = ["cshmgen_transl_statement", "cshmgen_transl_lbl_stmt"]
  let prefix = "∀ prog : Clight_program, ∀ tp : Csharpminor_program, ∀ ce : Ctypes_composite_env, ∀ rt : Ctypes_type, ∀ lbl : Positive, "
  let args = "∀ br : Num, ∀ cn : Num, ∀ k : Clight_cont, ∀ tk : Csharpminor_cont, "
  let cont = (br : String, cn : String, k : String, tk : String) => "cshmgen_match_cont(prog, tp, ce, rt, \{br}, \{cn}, \{k}, \{tk})"
  let positions = (
    #|(sk : (Clight_statement, Clight_cont)) => (tk : (Csharpminor_stmt, Csharpminor_cont)) =>
    #|∃ br' : Num, ∃ cn' : Num,
    #|cshmgen_transl_statement(ce, rt, br', cn', FST(sk)) == OK(FST(tk)) &&
    #|cshmgen_match_cont(prog, tp, ce, rt, br', cn', SND(sk), SND(tk))
  )
  let property = (side : Int) => (
    $|∀ s : \{src[side]}, \{args} ∀ ts : \{dst[side]},
    $|\{translation[side]}(ce, rt, br, cn, s) == OK(ts) → \{cont("br", "cn", "k", "tk")} →
    $|option_rel((\{positions}), clight_find_label\{suffix[side]}(lbl, s, k), csharpminor_find_label\{suffix[side]}(lbl, ts, tk))
  )
  let lemma_context = "\{prefix} ((\{property(0)}) && (\{property(1)}))"
  let eqns = translation.map(thm)
  let source = [thm("clight_find_label"), thm("clight_find_label_ls")]
  let target = [thm("csharpminor_find_label"), thm("csharpminor_find_label_ls")]
  let inject = @ind_types.injectivity("res")
  let reduce = @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List(eqns + [inject])))
  let instantiate = @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([inject])))
  let bind = cshmgen_invert_bind("bind")
  let bind2 = cshmgen_invert_bind("bind2")
  let prepare = seq([reduce, subst_vars(), rw(source)])
  let have_match = @bool.conjuncts_rule(thm("cshmgen_match_cont_rules")).to_array()
  let related = @bool.conjuncts_rule(thm("option_rel_rules")).to_array()
  let none = @tactics.match_accept_tac(related[0])
  let choose_first = @tactics.prove(tm(
    (
      #|∀ R : (A, B) -> Bool, ∀ lhs : Option[A], ∀ next_lhs : Option[A],
      #|∀ rhs : Option[B], ∀ next_rhs : Option[B],
      #|option_rel(R, lhs, rhs) && option_rel(R, next_lhs, next_rhs) →
      #|option_rel(R, (match lhs { SOME(a) => SOME(a); NONE => next_lhs }),
      #|              (match rhs { SOME(b) => SOME(b); NONE => next_rhs }))
    ),
  ), seq([
    gens, cases_on("lhs", "Option[A]", "option"), cases_on("rhs", "Option[B]", "option"),
    cshmgen_match_conv(), rw([thm("option_rel_cases"), @ind_types.injectivity("option"), @ind_types.distinctness("option")]),
    @tactics.try_tac(@meson.asm_meson_tac(@list.List([]))),
  ]))
  let continue_in_child = @tactics.first_assum(ih =>
    cshmgen_apply_facts(ih, 2, h => @tactics.accept_tac(h)),
  )
  let resolve_pair = seq([
    @tactics.match_mp_tac(choose_first), @tactics.conj_tac, continue_in_child,
  ])
  let extend_seq = (nth : String) => @tactics.first_assum(tr => {
    let (l, _) = @kernel.dest_eq(@kernel.concl(tr))
    let (head, operands) = @basics.strip_comb(l)
    guard head is Const("cshmgen_transl_statement", _) &&
      @basics.aconv(operands.unsafe_nth(4), tm(nth)) else { raise Failure("expected the trailing statement") }
    @tactics.first_assum(mc =>
      @tactics.assume_tac(@drule.match_mp(have_match[1])(@bool.conj(tr, mc))),
    )
  })
  let extend_loop = (ix : Int) => @tactics.first_assum(t1 =>
    @tactics.first_assum(t2 =>
      @tactics.first_assum(mc =>
        @tactics.assume_tac(@drule.match_mp(have_match[ix])(@bool.conj(t1, @bool.conj(t2, mc)))),
      ),
    ),
  )
  let resolve_label = seq([
    @tactics.thenl(@class.asm_cases_tac(tm("(lbl : Positive) == (a0 : Positive)")), @list.List([
      seq([
        asm_rw([]), cshmgen_match_conv(),
        @tactics.match_mp_tac(related[1]), @tactics.beta_tac,
        @tactics.exists_tac(tm("(br : Num)")), @tactics.exists_tac(tm("(cn : Num)")),
        asm_rw([@pair.thm("FST"), @pair.thm("SND")]),
      ]),
      seq([asm_rw([]), continue_in_child]),
    ])),
  ])
  let leaf = (binds : Array[@tactics.Tactic]) => seq([
    prepare, seq(binds), instantiate, subst_vars(), rw(target), cshmgen_match_conv(), rw([]), none,
  ])
  let assign = seq([
    prepare, bind2, bind, bind,
    cshmgen_apply_facts(thm("cshmgen_store_find_label"), 1, h => rw([h])), none,
  ])
  let introduce_translation = @tactics.first_x_assum(h => {
    let (_, r) = @kernel.dest_eq(@kernel.concl(h))
    guard r is Comb(Const("OK", _), _) else { raise Failure("expected a successful statement translation") }
    @tactics.mp_tac(h)
  })
  let reduce_monad = seq([
    asm_rw([]), cshmgen_match_conv(), rw([@ind_types.distinctness("res")]), strip,
  ])
  let classify = (expr : String, datatype_name : String) =>
    @tactics.disj_cases_then(h => @tactics.strip_assume_tac(h))(@bool.ispec(tm(expr), @ind_types.cases(datatype_name)))
  let call = seq([
    prepare, introduce_translation,
    classify("cop_classify_fun(clight_typeof((a1 : Clight_expr)))", "cop_classify_fun_cases"),
    reduce_monad, bind, bind,
    @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([inject, thm("cshmgen_make_funcall_call")]))),
    subst_vars(), rw(target), none,
  ])
  let ret = seq([
    prepare, introduce_translation, cases_on("a", "Option[Clight_expr]", "option"),
    cshmgen_match_conv(), rw([inject]), strip, subst_vars(),
    @tactics.try_tac(seq([bind, bind, instantiate, subst_vars()])), rw(target), none,
  ])
  let select = seq([
    prepare, bind, bind, introduce_translation,
    classify("cop_classify_switch(clight_typeof((a0 : Clight_expr)))", "cop_classify_switch_cases"),
    reduce_monad, instantiate, subst_vars(), rw(target),
    cshmgen_apply_facts(have_match[4], 1, h => @tactics.assume_tac(h)),
    continue_in_child,
  ])
  lemma("cshmgen_transl_find_label_mutual", lemma_context,
    seq([
      gens,
      @tactics.thenl(seq([
        @tactics.match_mp_tac(thm("clight_statement_induct")), @tactics.repeat_tac(@tactics.conj_tac), strip,
      ]), @list.List([
        leaf([]), assign, leaf([bind]), call, leaf([bind]),
        seq([prepare, bind, bind, instantiate, subst_vars(), extend_seq("(a1 : Clight_statement)"),
          rw(target), stage("sequence label choice", resolve_pair)]),
        seq([prepare, bind, bind, bind, instantiate, subst_vars(), rw(target), stage("conditional label choice", resolve_pair)]),
        seq([prepare, bind, bind, instantiate, subst_vars(), extend_loop(2), extend_loop(3),
          rw(target), stage("loop label choice", resolve_pair)]),
        leaf([]), leaf([]),
        stage("return label lookup", ret),
        stage("switch label lookup", select),
        seq([prepare, bind, instantiate, subst_vars(), rw(target), stage("source label", resolve_label)]),
        leaf([]), leaf([]),
        seq([prepare, bind, bind, instantiate, subst_vars(),
          cshmgen_apply_facts(thm("cshmgen_transl_lbl_stmt_2"), 1, h => @tactics.assume_tac(h)),
          extend_seq("clight_seq_of_labeled_statement((a2 : Clight_labeled_statements))"),
          rw(target), stage("labeled sequence choice", resolve_pair)]),
      ])),
    ]))
  let apparent_match = (
    #|∀ P : (A, B) -> Bool, ∀ opt : Option[A], ∀ out : Option[B],
    #|option_rel(P, opt, out) →
    #|  (match opt { NONE => out == NONE; SOME(v) => (∃ w : B, out == SOME(w) && P(v, w)) })
  )
  let as_match = @tactics.prove(tm(apparent_match), seq([
    gens, cases_on("opt", "Option[A]", "option"), cshmgen_match_conv(),
    rw([thm("option_rel_cases"), @ind_types.distinctness("option"), @ind_types.injectivity("option")]),
    @tactics.try_tac(@meson.asm_meson_tac(@list.List([]))),
  ]))
  let result_pos = (
    #|∃ qt : Csharpminor_stmt, ∃ kt : Csharpminor_cont, ∃ br' : Num, ∃ cn' : Num,
    #|solution == SOME((qt, kt)) &&
    #|cshmgen_transl_statement(ce, rt, br', cn', FST(sk)) == OK(qt) &&
    #|cshmgen_match_cont(prog, tp, ce, rt, br', cn', SND(sk), kt)
  )
  for i in 0..<2 {
    let equivalence = if i == 0 { @bool.conjunct1 } else { @bool.conjunct2 }
    let src_lookup = "clight_find_label\{suffix[i]}(lbl, s, k)"
    let dst_lookup = "csharpminor_find_label\{suffix[i]}(lbl, ts, tk)"
    let available = "\{translation[i]}(ce, rt, br, cn, s) == OK(ts) → \{cont("br", "cn", "k", "tk")} → "
    let report = "((solution : Option[(Csharpminor_stmt, Csharpminor_cont)]) => match \{src_lookup} { NONE => solution == NONE; SOME(sk) => (\{result_pos}) })(\{dst_lookup})"
    let params = ["(prog : Clight_program)", "(tp : Csharpminor_program)", "(ce : Ctypes_composite_env)", "(rt : Ctypes_type)", "(lbl : Positive)"]
    let lift = @bool.specl(@list.List(params.map(tm)), thm("cshmgen_transl_find_label_mutual"))
    let observe = cshmgen_apply_facts(equivalence(lift), 2, h =>
      @tactics.mp_tac(@drule.match_mp(as_match)(h)),
    )
    let decompose = @tactics.first_assum(h => {
      let (left, right) = @kernel.dest_eq(@kernel.concl(h))
      let (head, _) = @basics.strip_comb(left)
      guard head is Const(name, _) && name == "csharpminor_find_label" + suffix[i] &&
        right is Comb(Const("SOME", _), pair) else { raise Failure("expected the target label and continuation") }
      let (x, y) = @pair.dest_pair(tm("(FST((p : (Csharpminor_stmt, Csharpminor_cont))), SND(p))"))
      let vars = @kernel.frees(x)
      let replacement = @list.List([(pair, vars.head().unwrap())])
      seq([
        @tactics.exists_tac(@kernel.vsubst(replacement, x)),
        @tactics.exists_tac(@kernel.vsubst(replacement, y)),
        @tactics.exists_tac(tm("(br' : Num)")), @tactics.exists_tac(tm("(cn' : Num)")),
        asm_rw([@pair.thm("PAIR")]),
      ])
    })
    lemma("cshmgen_transl_find_label" + suffix[i],
      "\{prefix} ∀ s : \{src[i]}, \{args} ∀ ts : \{dst[i]}, \{available} \{report}",
      seq([
        gens, strip, observe,
        @tactics.disj_cases_then(h => @tactics.strip_assume_tac(h))(@bool.ispec(
          tm("clight_find_label\{suffix[i]}((lbl : Positive), (s : \{src[i]}), (k : Clight_cont))"),
          @ind_types.cases("option"),
        )),
        asm_rw([]), cshmgen_match_conv(), strip, decompose,
      ]))
  }

}

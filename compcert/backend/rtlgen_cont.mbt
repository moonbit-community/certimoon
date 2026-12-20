// CompCert v3.18, backend/RTLgenproof.v. Continuations and label
// lookup. See rtlgen.mbt for the license.

///|
fn prove_rtlgen_call_cont() -> Unit raise {
  let c = "∀ c : Ptree_tree[Rtl_instruction], ∀ map : Rtlgen_mapping, "
  let k = "∀ k : Cminorsel_cont, "
  let after = "∀ ngoto : Ptree_tree[Positive], ∀ nret : Positive, ∀ rret : Option[Positive], ∀ cs : List[Rtl_stackframe], "
  let rest = "∀ ncont : Positive, ∀ nexits : List[Positive], " + after + (
    #|rtlgen_tr_cont(c, map, k, ncont, nexits, ngoto, nret, rret, cs) →
  )
  let keep = "ptree_get(nret, c) == SOME(Ireturn(rret))"
  let matched = "rtlgen_match_stacks(cminorsel_call_cont(k), cs) && " + keep
  let rules = @bool.conjuncts_rule(thm("rtlgen_tr_cont_rules")).to_array()
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let call = @tactics.prove(@common.tm(k + c + rest + matched), seq([
    @tactics.match_mp_tac(thm("cminorsel_cont_induct")),
    @tactics.repeat_tac(@tactics.conj_tac), strip,
    cminorgen_invert("rtlgen_tr_cont", [
      @ind_types.distinctness("cminorsel_cont"), @ind_types.injectivity("cminorsel_cont"),
    ]),
    rw([thm("cminorsel_call_cont")]), op_meson([]),
  ]))
  lemma("rtlgen_match_stacks_call_cont", c + k + rest + matched, seq([
    gens, @tactics.disch_then(h => @tactics.accept_tac(@drule.match_mp(call)(h))),
  ]))
  lemma("rtlgen_tr_cont_of_stacks", c + k + after + (
    $|rtlgen_match_stacks(k, cs) → \{keep} →
    #|  rtlgen_tr_cont(c, map, k, nret, NIL, ngoto, nret, rret, cs)
  ), seq([
    gens, @tactics.disch_then(h => seq([
      @tactics.assume_tac(h), @tactics.strip_assume_tac(
        @simp.once_rewrite_rule(@list.List([thm("rtlgen_match_stacks_cases")]))(h)),
    ])),
    subst_vars(), op_meson([rules[2], rules[3]]),
  ]))
  lemma("rtlgen_tr_cont_call_cont", c + k + rest + (
    #|rtlgen_tr_cont(c, map, cminorsel_call_cont(k), nret, NIL, ngoto, nret, rret, cs)
  ), seq([gens, @tactics.disch_then(h => {
    let (stack, code) = @bool.conj_pair(@drule.match_mp(call)(h))
    @tactics.match_accept_tac(cminorgen_apply("rtlgen_tr_cont_of_stacks", [stack, code]))
  })]))
}

///|
// Label lookup descends into both arms of a sequence or conditional,
// preserving the continuation for the arm where it finds the label.
fn prove_rtlgen_find_label() -> Unit raise {
  let pair = "(Cminorsel_stmt, Cminorsel_cont)"
  let opt = "Option[\{pair}]"
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let split = @tactics.prove(@common.tm((
    $|∀ a : \{opt}, ∀ b : \{opt}, ∀ sk : \{pair},
    #|(match a { SOME(x) => SOME(x); NONE => b }) == SOME(sk) →
    #|  a == SOME(sk) || b == SOME(sk)
  )), seq([gens, cases_on("a", opt, "option"), rw([]), op_meson([])]))
  let cont = @bool.conjuncts_rule(thm("rtlgen_tr_cont_rules")).to_array()
  let loop_rule = @bool.conjuncts_rule(thm("rtlgen_tr_stmt_rules")).to_array()[10]
  let find = thm("cminorsel_find_label")
  let inv = cminorgen_invert("rtlgen_tr_stmt", [
    @ind_types.distinctness("cminorsel_stmt"), @ind_types.injectivity("cminorsel_stmt"),
  ])
  let leaf = rw([find, @ind_types.distinctness("option")])
  let nested = (rules : Array[@kernel.Thm]) => seq([
    gens, @tactics.disch_tac, gens, rw([find]), @tactics.disch_tac,
    @tactics.disch_tac, @tactics.disch_tac, inv, op_meson(rules),
  ])
  let branch = (rules : Array[@kernel.Thm]) => seq([
    gens, @tactics.strip_tac, gens, rw([find]),
    @tactics.disch_then(h => @tactics.strip_assume_tac(@drule.match_mp(split)(h))),
    @tactics.disch_tac, @tactics.disch_tac, inv, op_meson(rules),
  ])
  let label = seq([
    gens, @tactics.disch_tac, gens, rw([find]), @class.cond_cases_tac,
    rw([@ind_types.injectivity("option"), @pair.thm("PAIR_EQ")]),
    @tactics.strip_tac, @tactics.disch_tac, @tactics.disch_tac, subst_vars(),
    inv, op_meson([@ind_types.injectivity("option")]),
  ])
  lemma("rtlgen_tr_find_label", (
    #|∀ c : Ptree_tree[Rtl_instruction], ∀ map : Rtlgen_mapping, ∀ lbl : Positive, ∀ n : Positive,
    #|∀ ngoto : Ptree_tree[Positive], ∀ nret : Positive, ∀ rret : Option[Positive],
    #|∀ s' : Cminorsel_stmt, ∀ k' : Cminorsel_cont, ∀ cs : List[Rtl_stackframe],
    #|ptree_get(lbl, ngoto) == SOME(n) →
    #|  (∀ s : Cminorsel_stmt, ∀ k : Cminorsel_cont, ∀ ns1 : Positive, ∀ nd1 : Positive, ∀ nexits1 : List[Positive],
    #|   cminorsel_find_label(lbl, s, k) == SOME((s', k')) →
    #|   rtlgen_tr_stmt(c, map, s, ns1, nd1, nexits1, ngoto, nret, rret) →
    #|   rtlgen_tr_cont(c, map, k, nd1, nexits1, ngoto, nret, rret, cs) →
    #|    (∃ ns2 : Positive, ∃ nd2 : Positive, ∃ nexits2 : List[Positive],
    #|      ptree_get(n, c) == SOME(Inop(ns2)) &&
    #|      rtlgen_tr_stmt(c, map, s', ns2, nd2, nexits2, ngoto, nret, rret) &&
    #|      rtlgen_tr_cont(c, map, k', nd2, nexits2, ngoto, nret, rret, cs)))
  ), seq([
    gens, @tactics.disch_tac, @tactics.match_mp_tac(thm("cminorsel_stmt_induct")),
    @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
      leaf, leaf, leaf, leaf, leaf, leaf,
      stage("Sseq", branch([cont[0]])), stage("Sifthenelse", branch([])),
      stage("Sloop", nested([cont[0], loop_rule])), stage("Sblock", nested([cont[1]])),
      leaf, leaf, leaf, stage("Slabel", label), leaf,
    ])),
  ]))
}

///|
fn prove_rtlgen_cont() -> Unit raise {
  prove_rtlgen_call_cont()
  prove_rtlgen_find_label()
}

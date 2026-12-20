// CompCert v3.18, RTLgen.v and RTLgenspec.v, state growth and
// monadic inversion. See rtlgen.mbt for the license.

///|
fn prove_rtlgen_state() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let inc = thm("rtlgen_state_incr")
  let ctx = "∀ s1 : Rtlgen_state, ∀ s2 : Rtlgen_state, "
  lemma("rtlgen_state_incr_refl", "∀ s : Rtlgen_state, rtlgen_state_incr(s, s)",
    rw([inc, thm("Ple_refl")]))
  let keep = @tactics.prove(@common.tm((
    #|∀ a : Option[Rtl_instruction], ∀ b : Option[Rtl_instruction], ∀ c : Option[Rtl_instruction],
    #|(a == NONE || b == a) → (b == NONE || c == b) → (a == NONE || c == a)
  )), op_meson([]))
  lemma("rtlgen_state_incr_trans", ctx + (
    #|∀ s3 : Rtlgen_state, rtlgen_state_incr(s1, s2) → rtlgen_state_incr(s2, s3) →
    #|  rtlgen_state_incr(s1, s3)
  ), seq([
    gens, rw([inc]), @tactics.strip_tac, @tactics.strip_tac,
    @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
      op_meson([thm("Ple_trans")]), op_meson([thm("Ple_trans")]), op_meson([keep]),
    ])),
  ]))
  lemma("rtlgen_instr_at_incr", ctx + (
    #|∀ n : Positive, ∀ i : Rtl_instruction,
    #|rtlgen_state_incr(s1, s2) → ptree_get(n, rtlgen_st_code(s1)) == SOME(i) →
    #|  ptree_get(n, rtlgen_st_code(s2)) == SOME(i)
  ), seq([rw([inc]), op_meson([@ind_types.distinctness("option")])]))
  lemma("rtlgen_new_reg_incr", ctx + (
    #|∀ r : Positive, rtlgen_new_reg(s1) == OK((r, s2)) → rtlgen_state_incr(s1, s2)
  ), seq([
    gens, rw([thm("rtlgen_new_reg"), @ind_types.injectivity("res"), @pair.thm("PAIR_EQ")]),
    @tactics.strip_tac, subst_vars(),
    rw([inc, thm("rtlgen_st_nextnode"), thm("rtlgen_st_nextreg"), thm("rtlgen_st_code"),
      thm("Ple_refl"), thm("Ple_succ")]),
  ]))
  let invert = (name : String, rule : String) => seq([
    gens, rw([thm(name)]), @tactics.disch_then(h => {
      let success = cminorgen_apply(rule, [h])
      let unpack = @simp.rewrite_rule(@list.List([
        @pair.thm("EXISTS_PAIR_THM"), @pair.thm("FST"), @pair.thm("SND"),
      ]))(success)
      @tactics.accept_tac(unpack)
    }),
  ])
  lemma("rtlgen_bind_inversion", (
    $|∀ f : \{rtlgen_mon("A")}, ∀ g : (A) -> \{rtlgen_mon("B")}, ∀ y : B,
    #|∀ s1 : Rtlgen_state, ∀ s3 : Rtlgen_state, rtlgen_bind(f, g, s1) == OK((y, s3)) →
    #|  (∃ x : A, ∃ s2 : Rtlgen_state, f(s1) == OK((x, s2)) && g(x, s2) == OK((y, s3)))
  ), invert("rtlgen_bind", "bind_inversion"))
  lemma("rtlgen_bind2_inversion", (
    $|∀ f : \{rtlgen_mon("(A, B)")}, ∀ g : (A, B) -> \{rtlgen_mon("C")}, ∀ z : C,
    #|∀ s1 : Rtlgen_state, ∀ s3 : Rtlgen_state, rtlgen_bind2(f, g, s1) == OK((z, s3)) →
    #|  (∃ x : A, ∃ y : B, ∃ s2 : Rtlgen_state, f(s1) == OK(((x, y), s2)) && g(x, y, s2) == OK((z, s3)))
  ), invert("rtlgen_bind2", "rtlgen_bind_inversion"))
}

///|
/// A reserved node is below nextnode and has no instruction. The
/// second check prevents replacing code even at an old node.
fn prove_rtlgen_operations() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let wf = thm("rtlgen_st_wf")
  let inc = thm("rtlgen_state_incr")
  let fields = [thm("rtlgen_st_code"), thm("rtlgen_st_nextreg"), thm("rtlgen_st_nextnode")]
  let grow = fields + [inc, thm("Ple_refl"), thm("Ple_succ")]
  let ok = [@ind_types.injectivity("res"), @ind_types.distinctness("res"), @pair.thm("PAIR_EQ")]
  let ctx = "∀ s1 : Rtlgen_state, ∀ s2 : Rtlgen_state, "
  let writes = "∀ i : Rtl_instruction, ∀ n : Positive, "
  let valid = "rtlgen_st_wf(s1) → "
  let lookup = "ptree_get(n, rtlgen_st_code(s2)) == SOME(i)"
  let add = "rtlgen_add_instr(i, s1) == OK((n, s2)) → "
  let reserve = "rtlgen_reserve_instr(s1) == OK((n, s2)) → "
  let update = "rtlgen_update_instr(n, i, s1) == OK((u, s2)) → "
  let reg = "rtlgen_new_reg(s1) == OK((r, s2)) → "
  let end_wf = "rtlgen_st_wf(s2)"
  let end_incr = "rtlgen_state_incr(s1, s2)"
  let inv = (name : String) => seq([
    gens, rw([thm("rtlgen_" + name), thm("rtlgen_check_empty_node")] + ok),
    @tactics.try_tac(@class.cond_cases_tac), rw(ok),
    @tactics.repeat_tac(@tactics.disch_then(@tactics.strip_assume_tac)), subst_vars(),
  ])
  lemma("rtlgen_init_state_wf", "rtlgen_st_wf(rtlgen_init_state)",
    rw(fields + [thm("rtlgen_init_state"), wf, thm("ptree_gempty")]))
  let next = @tactics.prove(@common.tm((
    #|∀ s : Rtlgen_state, rtlgen_st_wf(s) → ptree_get(rtlgen_st_nextnode(s), rtlgen_st_code(s)) == NONE
  )), seq([rw([wf]), op_meson([thm("Plt_strict")])]))
  let advance = @tactics.prove(@common.tm((
    #|∀ s : Rtlgen_state, rtlgen_st_wf(s) →
    #|  (∀ pc : Positive, plt(pc, pos_succ(rtlgen_st_nextnode(s))) || ptree_get(pc, rtlgen_st_code(s)) == NONE)
  )), seq([rw([wf]), op_meson([thm("Plt_trans_succ")])]))
  let write = (rules : Array[@kernel.Thm]) => seq([
    rw(fields + [wf, thm("ptree_gsspec")]), gens, @class.cond_cases_tac, subst_vars(),
    op_meson(rules),
  ])
  lemma("rtlgen_add_instr_wf", ctx + writes + valid + add + end_wf,
    seq([inv("add_instr"), write([advance, thm("Plt_succ")])]))
  lemma("rtlgen_add_instr_incr", ctx + writes + valid + add + end_incr, seq([
    inv("add_instr"), rw(grow + [thm("ptree_gsspec")]), gens, @class.cond_cases_tac,
    subst_vars(), rw([]), op_meson([next]),
  ]))
  lemma("rtlgen_add_instr_at", ctx + writes + add + lookup,
    seq([inv("add_instr"), rw(fields + [thm("ptree_gss")])]))
  let node = ctx + "∀ n : Positive, "
  lemma("rtlgen_reserve_instr_wf", node + valid + reserve + end_wf,
    seq([inv("reserve_instr"), rw(fields + [wf]), op_meson([advance])]))
  lemma("rtlgen_reserve_instr_incr", node + reserve + end_incr,
    seq([inv("reserve_instr"), rw(grow)]))
  lemma("rtlgen_reserve_instr_empty", node + valid + reserve +
    "(plt(n, rtlgen_st_nextnode(s2)) && rtlgen_check_empty_node(s2, n))", seq([
      inv("reserve_instr"), rw(fields + [thm("rtlgen_check_empty_node"), thm("Plt_succ")]),
      op_meson([next]),
    ]))
  let fill = ctx + writes + "∀ u : Unit, "
  lemma("rtlgen_update_instr_wf", fill + valid + update + end_wf, seq([
    inv("update_instr"), @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([wf]))), write([]),
  ]))
  lemma("rtlgen_update_instr_incr", fill + update + end_incr, seq([
    inv("update_instr"), rw(grow + [thm("ptree_gsspec")]), gens, @class.cond_cases_tac,
    subst_vars(), rw([]), op_meson([]),
  ]))
  lemma("rtlgen_update_instr_at", fill + update + lookup,
    seq([inv("update_instr"), rw(fields + [thm("ptree_gss")])]))
  lemma("rtlgen_new_reg_wf", ctx + "∀ r : Positive, " + valid + reg + end_wf, seq([
    inv("new_reg"), rw(fields + [wf]), op_meson([wf]),
  ]))
}

///|
/// Recover the dependent success condition for composite operations.
/// An error handler receives the original state, even if the first
/// computation allocated nodes before failing.
fn prove_rtlgen_monad() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let comp = rtlgen_mon("A")
  let ok = [@ind_types.injectivity("res"), @ind_types.distinctness("res"), @pair.thm("PAIR_EQ")]
  let bind = thm("rtlgen_bind_inversion")
  let inv = "rtlgen_preserves"
  def(inv, (
    $|∀ f : \{comp}, rtlgen_preserves(f) ==
    #|  (∀ s : Rtlgen_state, ∀ x : A, ∀ t : Rtlgen_state, rtlgen_st_wf(s) → f(s) == OK((x, t)) →
    #|    rtlgen_st_wf(t) && rtlgen_state_incr(s, t))
  ))
  let pass = thm(inv)
  lemma("rtlgen_ret_preserves", "∀ x : A, rtlgen_preserves(rtlgen_ret(x))", seq([
    rw([pass, thm("rtlgen_ret")] + ok), @tactics.repeat_tac(@tactics.strip_tac), subst_vars(),
    @simp.asm_rewrite_tac(@list.List([thm("rtlgen_state_incr_refl")])),
  ]))
  lemma("rtlgen_error_preserves", (
    $|∀ err : List[Errcode], rtlgen_preserves((rtlgen_error(err) : \{comp}))
  ), rw([pass, thm("rtlgen_error")] + ok))
  lemma("rtlgen_bind_preserves", (
    $|∀ f : \{comp}, ∀ g : (A) -> \{rtlgen_mon("B")}, rtlgen_preserves(f) →
    #|  (∀ x : A, rtlgen_preserves(g(x))) → rtlgen_preserves(rtlgen_bind(f, g))
  ), seq([
    gens, rw([pass]), cminorgen_intros(2, ops => seq([
      gens, cminorgen_intros(2, hs => @tactics.choose_then(x => @tactics.choose_then(pair => {
        let (f, g) = @bool.conj_pair(pair)
        let first = @drule.match_mp(@drule.match_mp(ops[0])(hs[0]))(f)
        let second = @drule.match_mp(@drule.match_mp(ops[1])(@bool.conjunct1(first)))(g)
        let growth = cminorgen_apply("rtlgen_state_incr_trans", [@bool.conjunct2(first), @bool.conjunct2(second)])
        @tactics.accept_tac(@bool.conj(@bool.conjunct1(second), growth))
      })(x))(@drule.match_mp(bind)(hs[1]))),
    ])),
  ]))
  lemma("rtlgen_bind2_preserves", (
    $|∀ f : \{rtlgen_mon("(A, B)")}, ∀ g : (A, B) -> \{rtlgen_mon("C")}, rtlgen_preserves(f) →
    #|  (∀ x : A, ∀ y : B, rtlgen_preserves(g(x, y))) → rtlgen_preserves(rtlgen_bind2(f, g))
  ), seq([
    gens, cminorgen_intros(2, ops => {
      let next = @common.tm("((xy : (A, B)) => (g : (A, B) -> \{rtlgen_mon("C")})(FST(xy), SND(xy)))")
      let apply = @bool.ispecl(@list.List([@common.tm("(f : \{rtlgen_mon("(A, B)")})"), next]),
        thm("rtlgen_bind_preserves"))
      let rule = @bool.mp(apply, ops[0])
      let opened = @simp.rewrite_rule(@list.List([pass]))(rule)
      seq([
        rw([pass, thm("rtlgen_bind2")]), @tactics.match_mp_tac(opened),
        rw([@pair.thm("FORALL_PAIR_THM"), @pair.thm("FST"), @pair.thm("SND")]),
        @tactics.accept_tac(@simp.rewrite_rule(@list.List([pass]))(ops[1])),
      ])
    }),
  ]))
  let handle = "∀ f : \{comp}, ∀ g : \{comp}, "
  lemma("rtlgen_handle_error_inversion", handle + (
    #|∀ s : Rtlgen_state, ∀ x : A, ∀ t : Rtlgen_state,
    #|rtlgen_handle_error(f, g, s) == OK((x, t)) →
    #|  f(s) == OK((x, t)) || (∃ err : List[Errcode], f(s) == Error(err) && g(s) == OK((x, t)))
  ), seq([
    gens, rw([thm("rtlgen_handle_error")]),
    @tactics.struct_cases_tac(@bool.ispec(@common.tm("(f : \{comp})((s : Rtlgen_state))"), @ind_types.cases("res"))),
    rw(ok), op_meson([]),
  ]))
  lemma("rtlgen_handle_error_preserves", handle + (
    #|rtlgen_preserves(f) → rtlgen_preserves(g) → rtlgen_preserves(rtlgen_handle_error(f, g))
  ), seq([
    gens, rw([pass]), cminorgen_intros(2, ops => seq([
      gens, cminorgen_intros(2, hs => @tactics.disj_cases_then2(
        done => @tactics.accept_tac(@drule.match_mp(@drule.match_mp(ops[0])(hs[0]))(done)),
        @tactics.choose_then(h =>
          @tactics.accept_tac(@drule.match_mp(@drule.match_mp(ops[1])(hs[0]))(@bool.conjunct2(h)))),
      )(cminorgen_apply("rtlgen_handle_error_inversion", [hs[1]]))),
    ])),
  ]))
  for (name, params, fn1) in [
    ("add_instr", "∀ i : Rtl_instruction, ", "rtlgen_add_instr(i)"),
    ("reserve_instr", "", "rtlgen_reserve_instr"),
    ("update_instr", "∀ n : Positive, ∀ i : Rtl_instruction, ", "rtlgen_update_instr(n, i)"),
    ("new_reg", "", "rtlgen_new_reg"),
  ] {
    let op = "rtlgen_" + name
    lemma(op + "_preserves", params + "rtlgen_preserves(\{fn1})", seq([
      rw([pass]), gens, cminorgen_intros(2, hs => {
        let wf = cminorgen_apply(op + "_wf", hs)
        let inc = cminorgen_apply(op + "_incr", if name == "add_instr" { hs } else { [hs[1]] })
        @tactics.accept_tac(@bool.conj(wf, inc))
      }),
    ]))
  }
}

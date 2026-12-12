// CompCert v3.18, Cminorgenproof.v, binding arguments.
// See cminorgen.mbt for the license. We fix the final target
// environment throughout the induction to avoid a second fold. At
// each source binding we consume one already installed target parameter.
// Distinct names ensure the remaining parameters keep their values.

///|
fn prove_cminorgen_set_locals() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let vars = "∀ temps : List[Positive], "
  let args = vars + "∀ te : Cminor_env, ∀ id : Positive, "
  let get = "ptree_get(id, cminor_set_locals(temps, te))"
  let defs = [thm("cminor_set_locals"), thm("ptree_gsspec"), @lists.thm("MEM")]
  lemma("cminorgen_set_locals_get",
    args + "\{get} == (if MEM(id, temps) { SOME(Vundef) } else { ptree_get(id, te) })",
    seq([
      @lists.list_induct_tac, gens, @simp.asm_rewrite_tac(@list.List(defs)),
      @class.cond_cases_tac, @simp.asm_rewrite_tac(@list.List([])),
    ]))
  for (name, clause) in [
    ("inside", "MEM(id, temps) → \{get} == SOME(Vundef)"),
    ("outside", "!MEM(id, temps) → \{get} == ptree_get(id, te)"),
  ] {
    lemma("cminorgen_set_locals_" + name, args + clause, seq([
      gens, @tactics.disch_tac, @simp.asm_rewrite_tac(@list.List([thm("cminorgen_set_locals_get")])),
    ]))
  }
  lemma("cminorgen_create_undef_temps",
    vars + "csharpminor_create_undef_temps(temps) == cminor_set_locals(temps, ptree_empty)",
    seq([@lists.list_induct_tac, @simp.asm_rewrite_tac(@list.List([
      thm("csharpminor_create_undef_temps"), thm("cminor_set_locals"),
    ]))]))
  lemma("cminorgen_create_undef_temps_val",
    vars + (
      #|∀ id : Positive, ∀ v : Val, ptree_get(id, csharpminor_create_undef_temps(temps)) == SOME(v) →
      #|  MEM(id, temps) && v == Vundef
    ),
    seq([
      gens, rw([thm("cminorgen_create_undef_temps"), thm("cminorgen_set_locals_get"), thm("ptree_gempty")]),
      @class.cond_cases_tac, @simp.asm_rewrite_tac(@list.List([
        @ind_types.injectivity("option"), @ind_types.distinctness("option"),
      ])), op_meson([]),
    ]))
  lemma("cminorgen_match_undef_temps",
    vars + (
      $|∀ f : \{op_injection_type}, ∀ te : Cminor_env,
      $|cminorgen_match_temps(f, csharpminor_create_undef_temps(temps), cminor_set_locals(temps, te))
    ),
    seq([
      rw([thm("cminorgen_match_temps")]), gens, @tactics.disch_then(h => {
        let (present, eq) = @bool.conj_pair(cminorgen_apply("cminorgen_create_undef_temps_val", [h]))
        seq([@tactics.exists_tac(@common.tm("Vundef")),
          rw([thm("cminorgen_set_locals_get"), present, eq, thm("val_inject_undef_l")])])
      }),
    ]))
}

///|
fn prove_cminorgen_params_present() -> Unit raise {
  let inj = op_injection_type
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let params = "∀ params : List[Positive], ∀ vs : List[Val], "
  let pred = "cminorgen_params_present"
  def(pred, params + (
    #|∀ te : Cminor_env, cminorgen_params_present(params, vs, te) ==
    #|  (∀ id : Positive, MEM(id, params) → ptree_get(id, te) == ptree_get(id, cminor_set_params(vs, params)))
  ))
  lemma("cminorgen_params_present_locals",
    params + (
      #|∀ temps : List[Positive], list_disjoint(params, temps) →
      #|cminorgen_params_present(params, vs, cminor_set_locals(temps, cminor_set_params(vs, params)))
    ),
    seq([rw([thm(pred), thm("list_disjoint")]), strip, @tactics.match_mp_tac(thm("cminorgen_set_locals_outside")), op_meson([])]))
  let head = "∀ id : Positive, ∀ v : Val, ∀ te : Cminor_env, "
  let cons = "\{pred}(CONS(id, params), CONS(v, vs), te)"
  let unfold = seq([
    rw([thm(pred), @lists.thm("MEM"), thm("cminor_set_params")]),
    @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv)),
  ])
  lemma("cminorgen_params_present_head",
    params + head + "\{cons} → ptree_get(id, te) == SOME(v)",
    seq([
      unfold, gens, @tactics.disch_then(h => {
        let value = @bool.spec(@common.tm("(id : Positive)"), h)
        @tactics.accept_tac(@simp.rewrite_rule(@list.List([thm("ptree_gss")]))(value))
      }),
    ]))
  lemma("cminorgen_params_present_tail",
    params + head + "!MEM(id, params) → \{cons} → \{pred}(params, vs, te)",
    seq([unfold, strip, op_meson([thm("ptree_gso")])]))
  lemma("cminorgen_match_temps_bound",
    (
      $|∀ f : \{inj}, ∀ le : Csharpminor_temp_env, ∀ te : Cminor_env, ∀ id : Positive, ∀ v : Val, ∀ tv : Val,
      $|cminorgen_match_temps(f, le, te) → val_inject(f, v, tv) → ptree_get(id, te) == SOME(tv) →
      $|  cminorgen_match_temps(f, ptree_set(id, v, le), te)
    ),
    seq([
      rw([thm("cminorgen_match_temps"), thm("ptree_gsspec")]), gens,
      @tactics.disch_tac, @tactics.disch_tac, @tactics.disch_tac, gens, @class.cond_cases_tac,
      @simp.asm_rewrite_tac(@list.List([])), op_meson([@ind_types.injectivity("option")]),
    ]))
}

///|
fn prove_cminorgen_bind_parameters() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let args = "∀ params : List[Positive], ∀ vs : List[Val], ∀ tvs : List[Val], ∀ f : \{op_injection_type}, "
  let bind = "csharpminor_bind_parameters(params, vs, le)"
  let inject = "val_inject_list(f, vs, tvs)"
  let target = "cminor_set_locals(temps, cminor_set_params(tvs, params))"
  lemma("cminorgen_bind_parameters_agree_rec",
    args + (
      $|∀ le : Csharpminor_temp_env, ∀ le' : Csharpminor_temp_env, ∀ te : Cminor_env,
      $|\{bind} == SOME(le') → \{inject} → list_norepet(params) →
      $|cminorgen_match_temps(f, le, te) → cminorgen_params_present(params, tvs, te) →
      $|cminorgen_match_temps(f, le', te)
    ),
    seq([
      @lists.list_induct_tac, gens, cases_on("vs", "List[Val]", "list"),
      rw([thm("csharpminor_bind_parameters"), thm("list_norepet_cons_iff")]),
      @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv)),
      rw([@ind_types.distinctness("option"), @ind_types.injectivity("option"), thm("val_inject_list_cons_l")]),
      strip, subst_vars(), @simp.asm_rewrite_tac(@list.List([])),
      op_meson([thm("cminorgen_params_present_head"), thm("cminorgen_params_present_tail"),
        thm("cminorgen_match_temps_bound")]),
    ]))
  lemma("cminorgen_bind_parameters_agree",
    args + (
      $|∀ temps : List[Positive], ∀ le : Csharpminor_temp_env,
      $|csharpminor_bind_parameters(params, vs, csharpminor_create_undef_temps(temps)) == SOME(le) →
      $|\{inject} → list_norepet(params) → list_disjoint(params, temps) →
      $|cminorgen_match_temps(f, le, \{target})
    ),
    seq([
      gens, @tactics.disch_then(bound => @tactics.disch_then(injected => @tactics.disch_then(nodup => {
        let step = cminorgen_apply("cminorgen_bind_parameters_agree_rec", [bound, injected, nodup])
        seq([@tactics.disch_tac, op_meson([step, thm("cminorgen_match_undef_temps"), thm("cminorgen_params_present_locals")])])
      }))),
    ]))
}

///|
fn prove_cminorgen_function_entry() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let apply = cminorgen_apply
  let fields = [@pair.thm("FST"), @pair.thm("SND")]
  let args = "∀ src : Csharpminor_function, ∀ ce : Cminorgen_compilenv, ∀ tf : Cminor_function, "
  let size = "cminor_fn_stackspace(tf)"
  let built = "cminorgen_build_compilenv(src) == (ce, \{size})"
  let vars = "csharpminor_fn_vars(src)"
  let params = "csharpminor_fn_params(src)"
  let temps = "csharpminor_fn_temps(src)"
  let args_ok = "list_norepet(MAP(FST, \{vars}))"
  let te = "cminor_set_locals(\{temps}, cminor_set_params(targs, \{params}))"
  let frame = "Cminorgen_Frame(ce, tf, e, le, \{te}, sp, mem_nextblock(m), mem_nextblock(m'))"
  lemma("cminorgen_function_entry_domain",
    args + "\{built} → (∀ id : Positive, !MEM(id, MAP(FST, \{vars})) → ptree_get(id, ce) == NONE)",
    seq([
      gens, @tactics.disch_then(h => {
        let dom = @bool.spec(@common.tm("(src : Csharpminor_function)"), thm("cminorgen_build_compilenv_domain"))
        let rule = @simp.rewrite_rule(@list.List([h] + fields))(dom)
        rw([rule])
      }),
    ]))
  lemma("cminorgen_match_callstack_function_entry",
    cminorgen_stack_args + args + (
      $|∀ e : Csharpminor_env, ∀ m' : Mem, ∀ tm' : Mem, ∀ sp : Positive, ∀ cs : Cminorgen_callstack,
      $|∀ args : List[Val], ∀ targs : List[Val], ∀ le : Csharpminor_temp_env,
      $|\{built} → \{size} <= two_power_nat(64) - int_of_num(1) →
      $|\{args_ok} → list_norepet(\{params}) → list_disjoint(\{params}, \{temps}) →
      $|csharpminor_alloc_variables(csharpminor_empty_env, m, \{vars}, e, m') →
      $|csharpminor_bind_parameters(\{params}, args, csharpminor_create_undef_temps(\{temps})) == SOME(le) →
      $|val_inject_list(f, args, targs) → mem_alloc(tm, int_of_num(0), \{size}) == (tm', sp) →
      $|cminorgen_match_callstack(ge, f, m, tm, cs, mem_nextblock(m), mem_nextblock(tm)) →
      $|mem_inject(f, m, tm) →
      $|  (∃ g : \{op_injection_type},
      $|    cminorgen_match_callstack(ge, g, m', tm', CONS(\{frame}, cs), mem_nextblock(m'), mem_nextblock(tm')) &&
      $|    mem_inject(g, m', tm'))
    ),
    seq([
      gens, cminorgen_intros(11, h => {
        let built = h[0]
        let sound = apply("cminorgen_build_compilenv_sound", [h[2]])
        let (compat, sep) = @bool.conj_pair(@simp.rewrite_rule(@list.List([built] + fields))(sound))
        let dom = apply("cminorgen_function_entry_domain", [built])
        let temps = apply("cminorgen_bind_parameters_agree", [h[6], h[7], h[3], h[4]])
        @tactics.accept_tac(apply("cminorgen_match_callstack_alloc_variables",
          [h[5], h[8], h[1], h[2], compat, sep, dom, h[10], h[9], temps]))
      }),
    ]))
}

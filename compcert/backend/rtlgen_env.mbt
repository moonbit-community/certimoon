// CompCert v3.18, backend/RTLgenproof.v, matching environments.
// See rtlgen.mbt for the license. Variables are looked up in the
// compilation mapping. Let-bound variables use its ordered register stack.

///|
let rtlgen_rs : String = "(Val, Ptree_tree[Val])"

///|
let rtlgen_env_ctx : String =
  "∀ m : Rtlgen_mapping, ∀ e : Cminor_env, ∀ le : Cminorsel_letenv, ∀ rs : \{rtlgen_rs}, "

///|
fn define_rtlgen_env() -> Unit raise {
  def("rtlgen_match_env", rtlgen_env_ctx + (
    #|rtlgen_match_env(m, e, le, rs) ==
    #|  ((∀ id : Positive, ∀ v : Val, ptree_get(id, e) == SOME(v) →
    #|    (∃ r : Positive, ptree_get(id, rtlgen_map_vars(m)) == SOME(r) && val_lessdef(v, pmap_get(r, rs)))) &&
    #|   val_lessdef_list(le, MAP((r : Positive) => pmap_get(r, rs), rtlgen_map_letvars(m))))
  ))
  // RTLgenspec.v, result destinations of assignments and builtins.
  relation("rtlgen_reg_map_ok", "(Rtlgen_mapping, Positive, Option[Positive]) -> Bool", [
    "∀ m : Rtlgen_mapping, ∀ r : Positive, !rtlgen_reg_in_map(m, r) → rtlgen_reg_map_ok(m, r, NONE)",
    (
      #|∀ m : Rtlgen_mapping, ∀ r : Positive, ∀ id : Positive,
      #|ptree_get(id, rtlgen_map_vars(m)) == SOME(r) → rtlgen_reg_map_ok(m, r, SOME(id))
    ),
  ])
  relation("rtlgen_tr_builtin_res", "(Rtlgen_mapping, Builtin_res[Positive], Builtin_res[Positive]) -> Bool", [
    (
      #|∀ m : Rtlgen_mapping, ∀ id : Positive, ∀ r : Positive,
      #|ptree_get(id, rtlgen_map_vars(m)) == SOME(r) → rtlgen_tr_builtin_res(m, BR(id), BR(r))
    ),
    "∀ m : Rtlgen_mapping, rtlgen_tr_builtin_res(m, BR_none, BR_none)",
    "∀ m : Rtlgen_mapping, ∀ r : Positive, !rtlgen_reg_in_map(m, r) → rtlgen_tr_builtin_res(m, BR_none, BR(r))",
  ])
}

///|
fn prove_rtlgen_env_lookup() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let env = thm("rtlgen_match_env")
  let some = @ind_types.injectivity("option")
  let none = @ind_types.distinctness("option")
  let le = "MAP((r : Positive) => pmap_get(r, rs), rtlgen_map_letvars(m))"
  lemma("rtlgen_mk_match_env", rtlgen_env_ctx + (
    #|(∀ id : Positive, ∀ v : Val, ptree_get(id, e) == SOME(v) →
    #|  (∃ r : Positive, ptree_get(id, rtlgen_map_vars(m)) == SOME(r) && val_lessdef(v, pmap_get(r, rs)))) →
    $|val_lessdef_list(le, \{le}) → rtlgen_match_env(m, e, le, rs)
  ), seq([gens, rw([env]), @tactics.disch_then(get =>
    @tactics.disch_then(lets => @tactics.accept_tac(@bool.conj(get, lets))))]))
  lemma("rtlgen_me_vars", rtlgen_env_ctx + (
    #|rtlgen_match_env(m, e, le, rs) →
    #|  (∀ id : Positive, ∀ v : Val, ptree_get(id, e) == SOME(v) →
    #|   (∃ r : Positive, ptree_get(id, rtlgen_map_vars(m)) == SOME(r) && val_lessdef(v, pmap_get(r, rs))))
  ), seq([gens, rw([env]), @tactics.disch_then(h => @tactics.accept_tac(@bool.conjunct1(h)))]))
  lemma("rtlgen_me_letvars", rtlgen_env_ctx +
    "rtlgen_match_env(m, e, le, rs) → val_lessdef_list(le, \{le})",
    seq([gens, rw([env]), @tactics.disch_then(h => @tactics.accept_tac(@bool.conjunct2(h)))]))
  lemma("rtlgen_match_env_find_var", rtlgen_env_ctx + (
    #|∀ id : Positive, ∀ v : Val, ∀ r : Positive, rtlgen_match_env(m, e, le, rs) →
    #|ptree_get(id, e) == SOME(v) → ptree_get(id, rtlgen_map_vars(m)) == SOME(r) →
    #|  val_lessdef(v, pmap_get(r, rs))
  ), seq([gens, cminorgen_intros(3, hs => @tactics.choose_then(h =>
    op_meson([h, hs[2], some]))(cminorgen_apply("rtlgen_me_vars", [hs[0], hs[1]])))]))
  let nth = @tactics.prove(@common.tm((
    #|∀ l : List[Val], ∀ t : List[Val], val_lessdef_list(l, t) →
    #|  (∀ n : Int, ∀ v : Val, ∀ tv : Val,
    #|    list_nth_z(l, n) == SOME(v) → list_nth_z(t, n) == SOME(tv) → val_lessdef(v, tv))
  )), seq([
    @tactics.match_mp_tac(thm("val_lessdef_list_induct")), @tactics.conj_tac,
    rw([thm("list_nth_z"), none]), gens, @tactics.strip_tac, gens,
    @class.cond_cases_tac, rw([some]), strip, subst_vars(), op_meson([]),
  ]))
  lemma("rtlgen_match_env_find_letvar", rtlgen_env_ctx + (
    #|∀ idx : Num, ∀ v : Val, ∀ r : Positive, rtlgen_match_env(m, e, le, rs) →
    #|list_nth_z(le, int_of_num(idx)) == SOME(v) →
    #|list_nth_z(rtlgen_map_letvars(m), int_of_num(idx)) == SOME(r) →
    #|  val_lessdef(v, pmap_get(r, rs))
  ), seq([gens, cminorgen_intros(3, hs => {
    let related = cminorgen_apply("rtlgen_me_letvars", [hs[0]])
    let result = @drule.match_mp(@drule.match_mp(nth)(related))(hs[1])
    let got = @simp.rewrite_rule(@list.List([thm("list_nth_z_map"), hs[2], thm("option_map"), some]))(result)
    op_meson([got])
  })]))
}

///|
fn prove_rtlgen_env_updates() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let some = @ind_types.injectivity("option")
  let none = @ind_types.distinctness("option")
  let env = thm("rtlgen_match_env")
  let mapped = thm("rtlgen_reg_in_map")
  let wf = thm("rtlgen_map_wf")
  let gso = thm("pmap_gso")
  let sets = [thm("ptree_gsspec"), some]
  let proj = [thm("rtlgen_map_vars"), thm("rtlgen_map_letvars")]
  let regs = (rs : String) => "MAP((r : Positive) => pmap_get(r, \{rs}), rtlgen_map_letvars(m))"
  let unchanged = @tactics.prove(@common.tm((
    $|∀ m : Rtlgen_mapping, ∀ rs : \{rtlgen_rs}, ∀ rs' : \{rtlgen_rs},
    #|(∀ r : Positive, MEM(r, rtlgen_map_letvars(m)) → pmap_get(r, rs') == pmap_get(r, rs)) →
    $|  \{regs("rs'")} == \{regs("rs")}
  )), seq([
    gens, @tactics.disch_tac, @tactics.match_mp_tac(@lists.thm("MAP_EQ")),
    rw([@equal.gsym(@lists.thm("ALL_MEM"))]), @tactics.first_assum(h => @tactics.accept_tac(h)),
  ]))
  let preserve = @tactics.prove(@common.tm((
    $|∀ m : Rtlgen_mapping, ∀ rs : \{rtlgen_rs}, ∀ rs' : \{rtlgen_rs}, ∀ le : Cminorsel_letenv,
    $|val_lessdef_list(le, \{regs("rs")}) →
    #|(∀ r : Positive, MEM(r, rtlgen_map_letvars(m)) → pmap_get(r, rs') == pmap_get(r, rs)) →
    $|  val_lessdef_list(le, \{regs("rs'")})
  )), seq([
    gens, @tactics.disch_then(old => @tactics.disch_then(same =>
      rw([@drule.match_mp(unchanged)(same), old]))),
  ]))
  let keep_lets = @tactics.first_assum(h => @tactics.match_mp_tac(@drule.match_mp(preserve)(h)))
  lemma("rtlgen_match_env_invariant", rtlgen_env_ctx + (
    $|∀ rs' : \{rtlgen_rs}, rtlgen_match_env(m, e, le, rs) →
    #|(∀ r : Positive, rtlgen_reg_in_map(m, r) → pmap_get(r, rs') == pmap_get(r, rs)) →
    #|  rtlgen_match_env(m, e, le, rs')
  ), seq([
    gens, rw([env, mapped]), @tactics.strip_tac, @tactics.disch_tac,
    @tactics.thenl(@tactics.conj_tac, @list.List([
      op_meson([]), seq([keep_lets, op_meson([])]),
    ])),
  ]))
  lemma("rtlgen_match_env_update_temp", rtlgen_env_ctx + (
    #|∀ r : Positive, ∀ v : Val, rtlgen_match_env(m, e, le, rs) → !rtlgen_reg_in_map(m, r) →
    #|  rtlgen_match_env(m, e, le, pmap_set(r, v, rs))
  ), seq([
    gens, @tactics.disch_then(h => seq([
      @tactics.disch_tac, @tactics.match_mp_tac(@drule.match_mp(thm("rtlgen_match_env_invariant"))(h)),
      op_meson([gso]),
    ])),
  ]))
  let update = "∀ id : Positive, ∀ r : Positive, ∀ v : Val, ∀ tv : Val, "
  let written = seq([
    strip, subst_vars(), @tactics.exists_tac(@common.tm("(r : Positive)")),
    @simp.asm_rewrite_tac(@list.List([thm("pmap_gss")])),
  ])
  lemma("rtlgen_match_env_update_var", rtlgen_env_ctx + update + (
    #|val_lessdef(v, tv) → rtlgen_map_wf(m) → ptree_get(id, rtlgen_map_vars(m)) == SOME(r) →
    #|rtlgen_match_env(m, e, le, rs) →
    #|  rtlgen_match_env(m, ptree_set(id, v, e), le, pmap_set(r, tv, rs))
  ), seq([
    gens, rw([env, wf]), @tactics.disch_tac, @tactics.strip_tac, @tactics.disch_tac, @tactics.strip_tac,
    @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([gens, rw(sets), @tactics.thenl(@class.cond_cases_tac, @list.List([
        seq([rw([some]), written]),
        @tactics.disch_then(get => @tactics.first_assum(vars => {
          let old = @drule.match_mp(vars)(get)
          guard @basics.is_exists(@kernel.concl(old)) else { raise Failure("expected old variable") }
          let other = @common.tm("(other : Positive)")
          @tactics.x_choose_then(other)(h => {
            let (found, less) = @bool.conj_pair(h)
            seq([
              @tactics.exists_tac(other), rw([found, thm("pmap_gsspec")]),
              @tactics.thenl(@class.cond_cases_tac, @list.List([
                op_meson([found]), @tactics.accept_tac(less),
              ])),
            ])
          })(old)
        })),
      ]))]),
      seq([keep_lets, op_meson([gso])]),
    ])),
  ]))
  let updates = [thm("rtlgen_match_env_update_temp"), thm("rtlgen_match_env_update_var")]
  lemma("rtlgen_match_env_update_dest", rtlgen_env_ctx + (
    #|∀ dst : Option[Positive], ∀ r : Positive, ∀ v : Val, ∀ tv : Val,
    #|val_lessdef(v, tv) → rtlgen_map_wf(m) → rtlgen_reg_map_ok(m, r, dst) →
    #|rtlgen_match_env(m, e, le, rs) →
    #|  rtlgen_match_env(m, cminor_set_optvar(dst, v, e), le, pmap_set(r, tv, rs))
  ), seq([
    gens, rw([thm("rtlgen_reg_map_ok_cases")]), strip, subst_vars(),
    rw([thm("cminor_set_optvar")]), op_meson(updates),
  ]))
  lemma("rtlgen_match_env_update_res", (
    #|∀ m : Rtlgen_mapping, ∀ res : Builtin_res[Positive], ∀ v : Val, ∀ e : Cminor_env,
    $|∀ le : Cminorsel_letenv, ∀ tres : Builtin_res[Positive], ∀ tv : Val, ∀ rs : \{rtlgen_rs},
    #|val_lessdef(v, tv) → rtlgen_map_wf(m) → rtlgen_tr_builtin_res(m, res, tres) →
    #|rtlgen_match_env(m, e, le, rs) →
    #|  rtlgen_match_env(m, cminorsel_set_builtin_res(res, v, e), le, regmap_setres(tres, tv, rs))
  ), seq([
    gens, rw([thm("rtlgen_tr_builtin_res_cases")]), strip, subst_vars(),
    rw([thm("cminorsel_set_builtin_res"), thm("regmap_setres")]), op_meson(updates),
  ]))
  let letvar = "rtlgen_match_env(rtlgen_add_letvar(m, r), e, CONS(v, le), rs)"
  let args = rtlgen_env_ctx + "∀ r : Positive, ∀ v : Val, "
  let push = rw(proj + [env, thm("rtlgen_add_letvar"), @lists.thm("MAP"), thm("val_lessdef_list_cons")])
  lemma("rtlgen_match_env_bind_letvar", args +
    "rtlgen_match_env(m, e, le, rs) → val_lessdef(v, pmap_get(r, rs)) → " + letvar,
    seq([gens, push, op_meson([])]))
  lemma("rtlgen_match_env_unbind_letvar", args + letvar + " → rtlgen_match_env(m, e, le, rs)",
    seq([gens, push, op_meson([])]))
  lemma("rtlgen_match_env_empty", (
    #|∀ m : Rtlgen_mapping, rtlgen_map_letvars(m) == NIL →
    #|  rtlgen_match_env(m, ptree_empty, NIL, pmap_init(Vundef))
  ), seq([
    gens, @tactics.disch_tac, @simp.asm_rewrite_tac(@list.List([
      env, thm("ptree_gempty"), none, @lists.thm("MAP"), thm("val_lessdef_list_nil"),
    ])),
  ]))
}

///|
/// Extend the mapping and the source environment together. This permits
/// repeated parameter names. The outermost assignment wins in both maps.
fn prove_rtlgen_env_extend() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let apply = cminorgen_apply
  let args = rtlgen_env_ctx + (
    #|∀ id : Positive, ∀ s : Rtlgen_state, ∀ r : Positive, ∀ m' : Rtlgen_mapping, ∀ s' : Rtlgen_state,
  )
  let add = "rtlgen_add_var(m, id, s) == OK(((r, m'), s')) → "
  let old = "rtlgen_match_env(m, e, le, rs) → "
  lemma("rtlgen_match_env_add_var", args + "∀ v : Val, " + add + old + (
    #|val_lessdef(v, pmap_get(r, rs)) → rtlgen_match_env(m', ptree_set(id, v, e), le, rs)
  ), seq([
    gens, @tactics.disch_then(h => rw([
      @bool.conjunct2(apply("rtlgen_add_var_inv", [h])), thm("rtlgen_match_env"),
      thm("rtlgen_map_vars"), thm("rtlgen_map_letvars"),
    ])),
    @tactics.strip_tac, @tactics.disch_tac,
    @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([gens, rw([thm("ptree_gsspec")]), @class.cond_cases_tac,
        rw([@ind_types.injectivity("option")]), op_meson([])]),
      @tactics.first_assum(h => @tactics.accept_tac(h)),
    ])),
  ]))
  lemma("rtlgen_match_env_add_param", args + "∀ v : Val, ∀ tv : Val, " + add +
    "rtlgen_map_valid(m, s) → " + old + (
    #|(∀ q : Positive, rtlgen_reg_fresh(q, s) → pmap_get(q, rs) == Vundef) →
    #|val_lessdef(v, tv) →
    #|  (rtlgen_match_env(m', ptree_set(id, v, e), le, pmap_set(r, tv, rs)) &&
    #|   (∀ q : Positive, rtlgen_reg_fresh(q, s') → pmap_get(q, pmap_set(r, tv, rs)) == Vundef))
  ), seq([
    gens, cminorgen_intros(5, hs => {
      guard hs is [alloc, valid, matched, unused, less] else { raise Failure("parameter premises") }
      let fresh = @bool.conjunct1(apply("rtlgen_add_var_inv", [alloc]))
      let free = apply("rtlgen_new_reg_not_in_map", [fresh, valid])
      let set = @bool.spec(@common.tm("(tv : Val)"), apply("rtlgen_match_env_update_temp", [matched, free]))
      let extended = apply("rtlgen_match_env_add_var", [alloc, set])
      let new_env = @drule.match_mp(@simp.rewrite_rule(@list.List([thm("pmap_gss")]))(extended))(less)
      let incr = apply("rtlgen_add_var_incr", [alloc])
      let used = apply("rtlgen_new_reg_valid", [fresh])
      seq([
        rw([new_env]), @tactics.gen_tac, @tactics.disch_then(h => {
          let distinct = apply("rtlgen_valid_fresh_different", [used, h])
          let before = apply("rtlgen_reg_fresh_decr", [incr, h])
          rw([thm("pmap_gsspec"), @equal.gsym(distinct), @drule.match_mp(unused)(before)])
        }),
      ])
    }),
  ]))
}

///|
fn prove_rtlgen_env_init() -> Unit raise {
  let tm = @common.tm
  let apply = cminorgen_apply
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let cons_inv = (run : @kernel.Thm, next : (@kernel.Thm, @kernel.Thm) -> @tactics.Tactic raise) => {
    let parts = apply("rtlgen_add_vars_cons_inv", [run])
    let unwrap = (h : @kernel.Thm) => {
      let (tail, rest) = @bool.conj_pair(h)
      let (head, regs) = @bool.conj_pair(rest)
      seq([rw([regs]), next(tail, head)])
    }
    @tactics.choose_then(@tactics.choose_then(@tactics.choose_then(@tactics.choose_then(unwrap))))(parts)
  }
  let nil_alloc = rw([thm("rtlgen_add_vars"), thm("rtlgen_ret"), @ind_types.injectivity("res"),
    @pair.thm("PAIR_EQ")])
  let nil_regs = @tactics.prove(tm(
    "∀ rl : List[Positive], rtl_init_regs(NIL, rl) == pmap_init(Vundef)"),
    seq([gens, cases_on("rl", "List[Positive]", "list"), rw([thm("rtl_init_regs")])]))
  let init = (s : String) => @bool.spec(tm("(\{s} : Rtlgen_state)"), thm("rtlgen_init_mapping_valid"))
  let undef = @bool.conjunct2(thm("val_lessdef_rules"))
  let extend_undef = (head : @kernel.Thm, old : @kernel.Thm) => {
    let rule = @bool.spec(tm("Vundef"), apply("rtlgen_match_env_add_var", [head, old]))
    seq([@tactics.match_mp_tac(rule), rw([undef])])
  }
  let params = thm("cminor_set_params")
  let regs = thm("rtl_init_regs")
  let empty = seq([
    gens, nil_alloc, @tactics.strip_tac, subst_vars(), @tactics.disch_tac,
    rw([params, regs, thm("pmap_gi")]), @tactics.match_mp_tac(thm("rtlgen_match_env_empty")),
    rw([thm("rtlgen_init_mapping"), thm("rtlgen_map_letvars")]),
  ])
  // Allocation and register initialization both recurse from the tail.
  // Once arguments run out, all remaining parameters receive Vundef.
  let step = seq([gens, @tactics.pop_assum(ih => @tactics.disch_then(run =>
    cons_inv(run, (tail, head) => {
      let previous = @drule.match_mp(ih)(tail)
      let valid = @bool.conjunct2(apply("rtlgen_add_vars_valid", [tail, init("s1")]))
      let absent = @bool.mp(@bool.specl(
        @list.List(["(NIL : List[Val])", "(NIL : List[Val])"].map(tm)), previous),
        @bool.conjunct1(thm("val_lessdef_list_rules")))
      let initial = @simp.rewrite_rule(@list.List([nil_regs]))(@bool.conjunct1(absent))
      let args = seq([
        cases_on("vl", "List[Val]", "list"), cases_on("tvl", "List[Val]", "list"),
        rw([thm("val_lessdef_list_nil"), thm("val_lessdef_list_cons"), @ind_types.distinctness("list"),
          params, regs, thm("pmap_gi")]),
      ])
      @tactics.thenl(args, @list.List([
        extend_undef(head, initial),
        @tactics.disch_then(less => {
          let (value, rest) = @bool.conj_pair(less)
          let (old, free) = @bool.conj_pair(@drule.match_mp(previous)(rest))
          @tactics.accept_tac(apply("rtlgen_match_env_add_param", [head, valid, old, free, value]))
        }),
      ]))
    })))])
  lemma("rtlgen_match_set_params_init_regs", (
    #|∀ il : List[Positive], ∀ rl : List[Positive], ∀ s1 : Rtlgen_state,
    #|∀ m2 : Rtlgen_mapping, ∀ s2 : Rtlgen_state, ∀ vl : List[Val], ∀ tvl : List[Val],
    #|rtlgen_add_vars(rtlgen_init_mapping, il, s1) == OK(((rl, m2), s2)) → val_lessdef_list(vl, tvl) →
    #|  (rtlgen_match_env(m2, cminor_set_params(vl, il), NIL, rtl_init_regs(tvl, rl)) &&
    #|   (∀ r : Positive, rtlgen_reg_fresh(r, s2) → pmap_get(r, rtl_init_regs(tvl, rl)) == Vundef))
  ), @tactics.thenl(@lists.list_induct_tac, @list.List([empty, step])))

  let locals = thm("cminor_set_locals")
  let local_nil = seq([
    gens, @tactics.disch_tac, @tactics.disch_tac, nil_alloc, @tactics.strip_tac, subst_vars(),
    @simp.asm_rewrite_tac(@list.List([locals])),
  ])
  // A local starts at Vundef, which is less defined than any register
  // value. Extending the mapping therefore suffices at each step.
  let local_cons = seq([
    gens, @tactics.pop_assum(ih => cminorgen_intros(3, hs =>
      cons_inv(hs[2], (tail, head) => {
        let matched = @drule.match_mp(@drule.match_mp(@drule.match_mp(ih)(hs[0]))(hs[1]))(tail)
        seq([rw([locals]), extend_undef(head, matched)])
      }))),
  ])
  lemma("rtlgen_match_set_locals", (
    #|∀ m1 : Rtlgen_mapping, ∀ s1 : Rtlgen_state, rtlgen_map_wf(m1) →
    #|  (∀ il : List[Positive], ∀ rl : List[Positive], ∀ m2 : Rtlgen_mapping, ∀ s2 : Rtlgen_state,
    $|   ∀ e : Cminor_env, ∀ le : Cminorsel_letenv, ∀ rs : \{rtlgen_rs},
    #|   rtlgen_match_env(m1, e, le, rs) → (∀ r : Positive, rtlgen_reg_fresh(r, s1) → pmap_get(r, rs) == Vundef) →
    #|   rtlgen_add_vars(m1, il, s1) == OK(((rl, m2), s2)) →
    #|     rtlgen_match_env(m2, cminor_set_locals(il, e), le, rs))
  ), seq([
    gens, @tactics.disch_then(_ =>
      @tactics.thenl(@lists.list_induct_tac, @list.List([local_nil, local_cons]))),
  ]))
  lemma("rtlgen_match_init_env_init_reg", (
    #|∀ params : List[Positive], ∀ s0 : Rtlgen_state, ∀ rparams : List[Positive],
    #|∀ m1 : Rtlgen_mapping, ∀ s1 : Rtlgen_state, ∀ vars : List[Positive],
    #|∀ rvars : List[Positive], ∀ m2 : Rtlgen_mapping, ∀ s2 : Rtlgen_state,
    #|∀ vparams : List[Val], ∀ tvparams : List[Val],
    #|rtlgen_add_vars(rtlgen_init_mapping, params, s0) == OK(((rparams, m1), s1)) →
    #|rtlgen_add_vars(m1, vars, s1) == OK(((rvars, m2), s2)) → val_lessdef_list(vparams, tvparams) →
    #|  rtlgen_match_env(m2, cminor_set_locals(vars, cminor_set_params(vparams, params)),
    #|    NIL, rtl_init_regs(tvparams, rparams))
  ), seq([gens, cminorgen_intros(3, hs => {
    let (matched, free) = @bool.conj_pair(apply("rtlgen_match_set_params_init_regs", [hs[0], hs[2]]))
    let wf = apply("rtlgen_add_vars_wf", [hs[0], thm("rtlgen_init_mapping_wf"), init("s0")])
    @tactics.accept_tac(apply("rtlgen_match_set_locals", [wf, matched, free, hs[1]]))
  })]))
}

///|
fn prove_rtlgen_env() -> Unit raise {
  prove_rtlgen_env_lookup()
  prove_rtlgen_env_updates()
  prove_rtlgen_env_extend()
  prove_rtlgen_env_init()
}

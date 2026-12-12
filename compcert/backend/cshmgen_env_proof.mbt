// Cshmgenproof.v, matching global and local environments.
// See cshmgenproof.mbt for the license.

///|
fn prove_cshmgen_globalenvs() -> Unit raise {
  let tm = @common.tm
  let ge = "genv_globalenv(ctypes_program_of_program((p : Clight_program)))"
  let tge = "genv_globalenv((tp : Csharpminor_program))"
  let premises = "∀ p : Clight_program, ∀ tp : Csharpminor_program, cshmgen_match_prog(p, tp) → "
  let fix_program = @simp.rewrite_rule(@list.List([thm("cshmgen_match_prog")]))
  for (name, rule, body) in [
    ("symbols_preserved", "genv_find_symbol_match", "∀ s : Positive, genv_find_symbol(\{tge}, s) == genv_find_symbol(\{ge}, s)"),
    ("senv_preserved", "genv_senv_match", "senv_equiv(genv_to_senv(\{ge}), genv_to_senv(\{tge}))"),
    ("function_ptr_translated", "genv_find_funct_ptr_match",
      "∀ b : Positive, ∀ f : Clight_fundef, genv_find_funct_ptr(\{ge}, b) == SOME(f) → (∃ cu : Clight_program, ∃ tf : Csharpminor_fundef, genv_find_funct_ptr(\{tge}, b) == SOME(tf) && cshmgen_match_fundef(cu, f, tf) && ctypes_linkorder_program(cu, p))"),
    ("functions_translated", "genv_find_funct_match",
      "∀ v : Val, ∀ f : Clight_fundef, genv_find_funct(\{ge}, v) == SOME(f) → (∃ cu : Clight_program, ∃ tf : Csharpminor_fundef, genv_find_funct(\{tge}, v) == SOME(tf) && cshmgen_match_fundef(cu, f, tf) && ctypes_linkorder_program(cu, p))"),
  ] {
    let result = @bool.ispecl(@list.List([
      tm("(ctypes_linkorder_program : (Clight_program, Clight_program) -> Bool)"), tm("cshmgen_match_fundef"),
      tm("cshmgen_match_varinfo"), tm("(p : Clight_program)"),
      tm("ctypes_program_of_program((p : Clight_program))"), tm("(tp : Csharpminor_program)"),
    ]), thm(rule))
    lemma("cshmgen_" + name, premises + "("+ body + ")", seq([
      @tactics.gen_tac, @tactics.gen_tac,
      @tactics.disch_then(h => @tactics.accept_tac(@bool.mp(result, fix_program(h)))),
    ]))
  }
}

///|
fn prove_cshmgen_match_env() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let matched_env = "cshmgen_match_env(ce, e, te)"
  let args = "∀ ce : Ctypes_composite_env, ∀ e : Clight_env, ∀ te : Csharpminor_env, "
  let forward = "∀ id : Positive, ∀ b : Positive, ∀ t : Ctypes_type, ptree_get(id, e) == SOME((b, t)) → ptree_get(id, te) == SOME((b, ctypes_sizeof(ce, t)))"
  let backward = "∀ id : Positive, ∀ b : Positive, ∀ sz : Int, ptree_get(id, te) == SOME((b, sz)) → (∃ t : Ctypes_type, ptree_get(id, e) == SOME((b, t)))"
  def("cshmgen_match_env", "\{args} \{matched_env} == ((\{forward}) && (\{backward}))")
  let unfold = thm("cshmgen_match_env")
  let rewrite = @simp.rewrite_rule(@list.List([unfold]))
  lemma("cshmgen_me_local", "\{args} \{matched_env} → (\{forward})",
    seq([@tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac,
      @tactics.disch_then(h => @tactics.accept_tac(@bool.conjunct1(rewrite(h))))]))
  lemma("cshmgen_me_local_inv", "\{args} \{matched_env} → (\{backward})",
    seq([@tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac,
      @tactics.disch_then(h => @tactics.accept_tac(@bool.conjunct2(rewrite(h))))]))
  let options = @ind_types.cases("option")
  let get = "ptree_get((id : Positive), (te : Csharpminor_env))"
  let inv = @bool.specl(@list.List(["(ce : Ctypes_composite_env)", "(e : Clight_env)", "(te : Csharpminor_env)"].map(tm)), thm("cshmgen_me_local_inv"))
  lemma("cshmgen_match_env_globals",
    "\{args} ∀ id : Positive, \{matched_env} → ptree_get(id, e) == NONE → ptree_get(id, te) == NONE",
    seq([
      gens, strip,
      @tactics.disj_cases_then(h => @tactics.strip_assume_tac(h))(@bool.ispec(tm(get), options)),
      @simp.asm_rewrite_tac(@list.List([])),
      @tactics.first_assum(h => {
          let (l, r) = @kernel.dest_eq(@kernel.concl(h))
          guard @basics.aconv(l, tm(get)) && r is Comb((Const("SOME", _) as some), pair) else { raise Failure("expected a local binding") }
          let rebuilt = @bool.ispec(pair, @pair.thm("PAIR"))
          let h = @kernel.trans(h, @equal.ap_term(some, @equal.sym(rebuilt)))
          @tactics.first_assum(matched => {
            let rule = @bool.mp(inv, matched)
            @tactics.mp_tac(@drule.match_mp(rule)(h))
          })
      }),
      @simp.asm_rewrite_tac(@list.List([@ind_types.distinctness("option")])),
    ]))
  lemma("cshmgen_match_env_empty",
    "∀ ce : Ctypes_composite_env, cshmgen_match_env(ce, clight_empty_env, csharpminor_empty_env)",
    rw([unfold, thm("clight_empty_env"), thm("csharpminor_empty_env"), thm("ptree_gempty"), @ind_types.distinctness("option")]))
}

///|
fn prove_cshmgen_temps() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (ts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(ts))
  let induction = tactic => @tactics.thenl(@lists.list_induct_tac, @list.List([tactic, seq([strip, tactic])]))
  let list_map = @lists.thm("MAP")
  lemma("cshmgen_create_undef_temps_match",
    "∀ temps : List[(Positive, Ctypes_type)], csharpminor_create_undef_temps(MAP(FST, temps)) == clight_create_undef_temps(temps)",
    induction(asm_rw([thm("csharpminor_create_undef_temps"), thm("clight_create_undef_temps"), list_map])))
  let arg_cases = @tactics.struct_cases_tac(@bool.ispec(tm("(vals : List[Val])"), @ind_types.cases("list")))
  let eval_bind = seq([
    gens, arg_cases,
    rw([list_map, thm("csharpminor_bind_parameters"), thm("clight_bind_parameter_temps")]),
    cshmgen_match_conv(),
    rw([@ind_types.distinctness("option")]),
    @tactics.try_tac(seq([
      @tactics.disch_tac, @tactics.first_assum(h => @tactics.match_mp_tac(h)), asm_rw([]),
    ])),
  ])
  lemma("cshmgen_bind_parameter_temps_match",
    "∀ vars : List[(Positive, Ctypes_type)], ∀ vals : List[Val], ∀ le1 : Clight_temp_env, ∀ le2 : Clight_temp_env, clight_bind_parameter_temps(vars, vals, le1) == SOME(le2) → csharpminor_bind_parameters(MAP(FST, vars), vals, le1) == SOME(le2)",
    seq([@lists.list_induct_tac, eval_bind]))
}

///|
fn prove_cshmgen_env_blocks() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let asm_rw = (ts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(ts))
  let same = "cshmgen_match_env(ce, e, te)"
  let args = "∀ ce : Ctypes_composite_env, ∀ e : Clight_env, ∀ te : Csharpminor_env, "
  let convert = "((bt : (Positive, Ctypes_type)) => (FST(bt), ctypes_sizeof(ce, SND(bt))))"
  let lookup = "ptree_get((id : Positive), (e : Clight_env))"
  let components = [@pair.thm("FST"), @pair.thm("SND")]
  let get = (name : String, lookup_eq : @kernel.Thm) => @tactics.first_assum(invariant => {
    let projection = @drule.match_mp(thm("cshmgen_" + name))(invariant)
    @tactics.assume_tac(@drule.match_mp(projection)(lookup_eq))
  })
  let option_map = thm("option_map")
  let option_cases = @ind_types.cases("option")
  let get_map = "cshmgen_match_env_map"
  lemma(get_map,
    "\{args} \{same} → te == ptree_map1(\{convert}, e)",
    seq([
      gens, @tactics.disch_tac, @tactics.match_mp_tac(thm("ptree_extensionality")), @tactics.x_gen_tac(tm("(id : Positive)")),
      rw([thm("ptree_gmap1")]),
      @tactics.thenl(@tactics.disj_cases_then(h => @tactics.strip_assume_tac(h))(@bool.ispec(tm(lookup), option_cases)), @list.List([
        seq([
          @tactics.first_assum(h => {
            let (lhs, rhs) = @kernel.dest_eq(@kernel.concl(h))
            guard @basics.aconv(lhs, tm(lookup)) && rhs is Const("NONE", _) else { raise Failure("expected an empty binding") }
            @tactics.first_assum(inv => {
              let rule = @drule.match_mp(thm("cshmgen_match_env_globals"))(inv)
              @tactics.assume_tac(@drule.match_mp(rule)(h))
            })
          }), asm_rw([option_map]),
        ]),
        seq([
          @tactics.first_assum(h => {
            let (lhs, rhs) = @kernel.dest_eq(@kernel.concl(h))
            guard @basics.aconv(lhs, tm(lookup)) && rhs is Comb(head, pair) else { raise Failure("expected a local binding") }
            let eq = @kernel.trans(h, @equal.ap_term(head, @equal.sym(@bool.ispec(pair, @pair.thm("PAIR")))))
            get("me_local", eq)
          }),
          asm_rw([option_map]),
        ]),
      ])),
    ]))
  let ce = "clight_genv_cenv(ge)"
  let envs = "∀ ge : Clight_genv, ∀ e : Clight_env, ∀ te : Csharpminor_env, "
  let source = "clight_blocks_of_env(ge, e)"
  let target = "csharpminor_blocks_of_env(te)"
  let invariant = "cshmgen_match_env(\{ce}, e, te)"
  let pointwise = @tactics.prove(tm(
    "∀ ge : Clight_genv, ∀ binding : (Positive, (Positive, Ctypes_type)), csharpminor_block_of_binding((FST(binding), (FST(SND(binding)), ctypes_sizeof(clight_genv_cenv(ge), SND(SND(binding)))))) == clight_block_of_binding(ge, binding)",
  ), seq([
    gens, rw([thm("csharpminor_block_of_binding"), thm("clight_block_of_binding")] + components),
    cshmgen_match_conv(), rw([]),
  ]))
  let map_twice = @tactics.prove(tm(
    "∀ f : (A) -> B, ∀ g : (B) -> C, ∀ xs : List[A], MAP(g, MAP(f, xs)) == MAP((x : A) => g(f(x)), xs)",
  ), seq([@tactics.gen_tac, @tactics.gen_tac, @lists.list_induct_tac, asm_rw([@lists.thm("MAP")])]))
  lemma("cshmgen_match_env_same_blocks", "\{envs} \{invariant} → \{target} == \{source}",
    seq([
      gens, @tactics.disch_then(h => @tactics.subst_all_tac(@drule.match_mp(thm(get_map))(h))),
      rw([thm("csharpminor_blocks_of_env"), thm("clight_blocks_of_env"), thm("ptree_elements_map1")]),
      rw([map_twice] + components + [pointwise]),
      rw([@class.thm("ETA_AX")]),
    ]))
  lemma("cshmgen_match_env_free_blocks",
    "\{envs} ∀ m : Mem, ∀ m' : Mem, \{invariant} → mem_free_list(m, \{source}) == SOME(m') → mem_free_list(m, \{target}) == SOME(m')",
    seq([gens, @tactics.disch_then(h => rw([@drule.match_mp(thm("cshmgen_match_env_same_blocks"))(h)]))]))
}

///|
fn prove_cshmgen_alloc() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (ts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(ts))
  let inject = @ind_types.injectivity("res")
  let distinct = @ind_types.distinctness("res")
  let res_cases = @ind_types.cases("res")
  let match_ctx = "∀ ce : Ctypes_composite_env, ∀ e : Clight_env, ∀ te : Csharpminor_env,"
  let bound = "ctypes_sizeof(ce, t)"
  let same = "cshmgen_match_env(ce, e, te)"
  let ptree_match_bound = "cshmgen_match_env_set"
  lemma(ptree_match_bound,
    (
      $|\{match_ctx} ∀ id : Positive, ∀ b : Positive, ∀ t : Ctypes_type, \{same} →
      $|cshmgen_match_env(ce, ptree_set(id, (b, t), e), ptree_set(id, (b, \{bound}), te))
    ), seq([
      gens, @tactics.disch_then(h => {
        let rule = @simp.rewrite_rule(@list.List([thm("cshmgen_match_env")]))(h)
        seq([@tactics.assume_tac(@bool.conjunct1(rule)), @tactics.assume_tac(@bool.conjunct2(rule))])
      }),
      rw([thm("cshmgen_match_env")]), @tactics.conj_tac, gens,
      rw([thm("ptree_gsspec")]), @class.cond_cases_tac,
      asm_rw([@ind_types.injectivity("option"), @pair.thm("PAIR_EQ")]),
      strip, subst_vars(), asm_rw([]),
      @tactics.first(@list.List([
        seq([@tactics.first_assum(h => @tactics.match_mp_tac(h)), asm_rw([])]),
        seq([@tactics.exists_tac(tm("(t : Ctypes_type)")), asm_rw([])]),
      ])),
    ]))
  let ce = "ctypes_prog_comp_env((cu : Clight_program))"
  let ce_big = "ctypes_prog_comp_env((prog : Clight_program))"
  let link = "ctypes_linkorder_program(cu, prog)"
  let binding = "(id, t)"
  let args = "∀ cu : Clight_program, ∀ prog : Clight_program, ∀ id : Positive, ∀ t : Ctypes_type, ∀ tv : (Positive, Int), "
  let var_ok = "cshmgen_transl_var(\{ce}, \{binding}) == OK(tv)"
  let projected = "∀ ce : Ctypes_composite_env, ∀ v : (Positive, Ctypes_type), ∀ tv : (Positive, Int), "
  let var_shape = "cshmgen_transl_var_shape"
  let some_sz = "(ctypes_sizeof(\{ce_big}, t) : Int)"
  lemma(var_shape,
    "\{projected} cshmgen_transl_var(ce, v) == OK(tv) → (∃ sz : Int, cshmgen_sizeof(ce, SND(v)) == OK(sz) && tv == (FST(v), sz))",
    seq([
      gens,
      @tactics.strip_assume_tac(@bool.ispec(tm("cshmgen_sizeof((ce : Ctypes_composite_env), SND((v : (Positive, Ctypes_type))))"), res_cases)),
      asm_rw([thm("cshmgen_transl_var"), thm("bind"), inject, distinct]), strip, subst_vars(),
      @tactics.first_assum(h => {
        let (_, rhs) = @kernel.dest_eq(@kernel.concl(h))
        guard rhs is Comb(Const("OK", _), n) else { raise Failure("expected a translated size") }
        @tactics.exists_tac(n)
      }),
      asm_rw([]),
    ]))
  lemma("cshmgen_transl_var_size",
    "\{args} \{link} → \{var_ok} → tv == (id, \{some_sz})",
    seq([
      gens, @tactics.disch_tac, @tactics.disch_then(h => @tactics.strip_assume_tac(@drule.match_mp(thm(var_shape))(h))),
      @tactics.first_assum(h => {
        let (_, rhs) = @kernel.dest_eq(@kernel.concl(h))
        guard rhs is Comb(Const("OK", _), n) else { raise Failure("expected a translated size") }
        let reduced = @simp.rewrite_rule(@list.List([@pair.thm("SND")]))(h)
        let size = @bool.specl(@list.List(["(cu : Clight_program)", "(prog : Clight_program)", "(t : Ctypes_type)"].map(tm)), thm("cshmgen_transl_sizeof"))
        @tactics.first_assum(l => @tactics.assume_tac(@bool.mp(@bool.mp(@bool.spec(n, size), l), reduced)))
      }),
      asm_rw([@pair.thm("FST")]),
    ]))
}

///|
fn prove_cshmgen_alloc_variables() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let args = "∀ cu : Clight_program, ∀ prog : Clight_program, "
  let envs = "∀ ge : Clight_genv, ∀ e1 : Clight_env, ∀ m1 : Mem, ∀ vars : List[(Positive, Ctypes_type)], ∀ e2 : Clight_env, ∀ m2 : Mem, "
  let cenv = "ctypes_prog_comp_env((cu : Clight_program))"
  let alloc = "clight_alloc_variables(ge, e1, m1, vars, e2, m2)"
  let ctx = "ctypes_linkorder_program(cu, prog)"
  let ge = "clight_globalenv(prog)"
  let va = "cshmgen_transl_var(\{cenv})"
  let result = "∃ te2 : Csharpminor_env, csharpminor_alloc_variables(te1, m1, tvars, te2, m2) && cshmgen_match_env(ctypes_prog_comp_env(prog), e2, te2)"
  let more = "∀ tvars : List[(Positive, Int)], ∀ te1 : Csharpminor_env, "
  let pairwise = "list_forall2(((v : (Positive, Ctypes_type)) => (tv : (Positive, Int)) => \{va}(v) == OK(tv)), vars, tvars)"
  let matched = "cshmgen_match_env(ctypes_prog_comp_env(prog), e1, te1)"
  let alloc_from_pairs = "cshmgen_match_env_alloc_variables_pairwise"
  let lst_cases = thm("list_forall2_cases")
  let ds = @lists.thm("NOT_CONS_NIL")
  let alloc_rules = @bool.conjuncts_rule(thm("csharpminor_alloc_variables_rules")).to_array()
  let invert_list = seq([
    @tactics.first_x_assum(h => {
      let (head, _) = @basics.strip_comb(@kernel.concl(h))
      guard head is Const("list_forall2", _) else { raise Failure("expected the pairwise translation") }
      @tactics.mp_tac(@simp.once_rewrite_rule(@list.List([lst_cases]))(h))
    }),
    rw([ds, @equal.gsym(ds), @lists.thm("CONS_11"), @pair.thm("PAIR_EQ")]), strip, subst_vars(),
  ])
  let orig = "(te1 : Csharpminor_env)"
  let ce_big = "ctypes_prog_comp_env((prog : Clight_program))"
  let id = "(id : Positive)"
  let ty = "(ty : Ctypes_type)"
  let b = "(b1 : Positive)"
  let newe = "ptree_set(\{id}, (\{b}, ctypes_sizeof(\{ce_big}, \{ty})), \{orig})"
  let choose_var_size = @tactics.first_assum(h => {
    let (left, right) = @kernel.dest_eq(@kernel.concl(h))
    let (head, _) = @basics.strip_comb(left)
    guard head is Const("cshmgen_transl_var", _) &&
      right is Comb(Const("OK", _), target) else { raise Failure("expected a translated variable") }
    let size = @bool.specl(@list.List([
      tm("(cu : Clight_program)"), tm("(prog : Clight_program)"), tm(id), tm(ty), target,
    ]), thm("cshmgen_transl_var_size"))
    @tactics.first_assum(link => @tactics.assume_tac(@bool.mp(@bool.mp(size, link), h)))
  })
  let bound = (parts : Array[String]) => @list.List(parts.map(tm))
  let build_env = @tactics.first_assum(h => {
    let v = @bool.specl(bound([
      ce_big, "(e : Clight_env)", orig, id, b, ty,
    ]), thm("cshmgen_match_env_set"))
    @tactics.assume_tac(@bool.mp(v, h))
  })
  let find_recursion = @tactics.first_assum(h => {
    let (eq, _) = @basics.dest_imp(@kernel.concl(h))
    let (l, _) = @kernel.dest_eq(eq)
    let rule = @bool.specl(bound(["(bl : List[(Positive, Int)])", newe]),
      @bool.mp(h, @kernel.refl(l)))
    @tactics.first_assum(pairs => {
      let next = @bool.mp(rule, pairs)
      @tactics.first_assum(inv => @tactics.strip_assume_tac(@bool.mp(next, inv)))
    })
  })
  let carry_env = @tactics.first_assum(h => {
    let (head, args) = @basics.strip_comb(@kernel.concl(h))
    guard head is Const("csharpminor_alloc_variables", _) else { raise Failure("expected the recursive allocation") }
    @tactics.exists_tac(args.unsafe_nth(3))
  })
  let simplified = @simp.rewrite_rule(@list.List([thm("clight_globalenv"), thm("clight_genv_cenv")]))
  lemma(alloc_from_pairs,
    "\{args} \{ctx} → (\{envs} \{alloc} → ge == \{ge} → (\{more} \{pairwise} → \{matched} → (\{result})))",
    seq([
      @tactics.gen_tac, @tactics.gen_tac, @tactics.disch_tac,
      @tactics.thenl(@tactics.match_mp_tac(thm("clight_alloc_variables_induct")), @list.List([
        @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([
            strip, subst_vars(), invert_list,
            @tactics.exists_tac(tm("(te1 : Csharpminor_env)")),
            @simp.asm_rewrite_tac(@list.List([alloc_rules[0]])),
          ]),
          seq([
            strip, subst_vars(), invert_list,
            choose_var_size, subst_vars(), build_env, find_recursion, carry_env,
            @tactics.rule_assum_tac(simplified),
            @tactics.conj_tac,
            @tactics.first(@list.List([
              @tactics.first_assum(h => @tactics.accept_tac(h)),
              seq([
                @tactics.match_mp_tac(alloc_rules[1]),
                @tactics.exists_tac(tm("(m1 : Mem)")), @tactics.exists_tac(tm(b)),
                @simp.asm_rewrite_tac(@list.List([])),
              ]),
            ])),
          ]),
        ])),
      ])),
    ]))
  let vars = "∀ e1 : Clight_env, ∀ m1 : Mem, ∀ vars : List[(Positive, Ctypes_type)], ∀ e2 : Clight_env, ∀ m2 : Mem, "
  let alloc = "clight_alloc_variables(\{ge}, e1, m1, vars, e2, m2)"
  lemma("cshmgen_match_env_alloc_variables",
    "\{args} \{ctx} → (\{vars} \{alloc} → (\{more} mmap(\{va}, vars) == OK(tvars) → \{matched} → (\{result})))",
    seq([
      gens, strip,
      @tactics.first_assum(link => {
        let rule = @drule.match_mp(thm(alloc_from_pairs))(link)
        @tactics.first_assum(al => {
          let next = @drule.match_mp(rule)(al)
          let allocates = @bool.specl(bound(["(tvars : List[(Positive, Int)])", orig]), @bool.mp(next, @kernel.refl(tm(ge))))
          @tactics.first_assum(translated => {
            let pairwise = @drule.match_mp(thm("mmap_inversion"))(translated)
            @tactics.match_mp_tac(@bool.mp(allocates, pairwise))
          })
        })
      }),
      @simp.asm_rewrite_tac(@list.List([])),
    ]))

}

///|
fn prove_cshmgen_vars_names() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (ts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(ts))
  let ctx = "∀ ce : Ctypes_composite_env, ∀ vars : List[(Positive, Ctypes_type)], ∀ tvars : List[(Positive, Int)], "
  let v = "cshmgen_transl_var(ce)"
  let result = "MAP(FST, tvars) == clight_var_names(vars)"
  lemma("cshmgen_transl_vars_names_pairwise",
    "\{ctx} list_forall2((a : (Positive, Ctypes_type)) => (b : (Positive, Int)) => \{v}(a) == OK(b), vars, tvars) → \{result}",
    seq([
      @tactics.gen_tac, @tactics.match_mp_tac(thm("list_forall2_induct_at")),
      rw([thm("clight_var_names"), @lists.thm("MAP"), @lists.thm("CONS_11")]),
      strip,
      @tactics.first_assum(h => @tactics.strip_assume_tac(@drule.match_mp(thm("cshmgen_transl_var_shape"))(h))),
      asm_rw([@pair.thm("FST")]),
    ]))
  lemma("cshmgen_transl_vars_names",
    "\{ctx} mmap(\{v}, vars) == OK(tvars) → \{result}",
    seq([
      gens, @tactics.disch_then(h => @tactics.accept_tac(
        @drule.match_mp(thm("cshmgen_transl_vars_names_pairwise"))(@drule.match_mp(thm("mmap_inversion"))(h)),
      )),
    ]))
}

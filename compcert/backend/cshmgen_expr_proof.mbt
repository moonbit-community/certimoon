// Cshmgenproof.v, field access and expression evaluation.
// See cshmgenproof.mbt for the license.

///|
fn prove_cshmgen_field_access() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (rules : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(rules))
  let sm = "ctypes_prog_comp_env((cu : Clight_program))"
  let big = "ctypes_prog_comp_env((prog : Clight_program))"
  let first = "ptree_get((id : Positive), \{sm})"
  let ident = "(id : Positive)"
  let linked = "ctypes_linkorder_program(cu, prog)"
  let compile = "cshmgen_make_field_access(\{sm}, Ctypes_"
  let code = "Csharpminor_Ebinop(Cminor_Oaddl, a, cshmgen_make_longconst(integers_repr(delta)))"
  let rs = [@ind_types.distinctness("res"), @ind_types.injectivity("res"), @pair.thm("PAIR_EQ"), @ind_types.distinctness("option")]
  let prefix = (
    #|∀ cu : Clight_program, ∀ prog : Clight_program, ∀ id : Positive, ∀ f : Positive,
    #|∀ attr : Ctypes_attr, ∀ co : Ctypes_composite, ∀ delta : Int,
    #|∀ bf : Ctypes_bitfield, ∀ bf' : Ctypes_bitfield,
    #|∀ a : Csharpminor_expr, ∀ ta : Csharpminor_expr,
  )
  let unfold_link = @simp.rewrite_rule(@list.List([thm("ctypes_linkorder_program")]))
  let extend_composites = @tactics.disch_then(h => @tactics.assume_tac(@bool.conjunct2(unfold_link(h))))
  let complete = @drule.match_mp(thm("ctypes_build_composite_env_members_complete"))(
    @bool.ispec(tm("(cu : Clight_program)"), thm("ctypes_prog_comp_env_eq")),
  )
  let destruct_lookup = @tactics.disj_cases_then(h => @tactics.strip_assume_tac(h))(
    @bool.ispec(tm(first), @ind_types.cases("option")),
  )
  let complete_members = @tactics.first_assum(h => {
    let (l, r) = @kernel.dest_eq(@kernel.concl(h))
    guard @basics.aconv(l, tm(first)) && r is Comb(Const("SOME", _), _) else {
      raise Failure("expected a composite in the compilation unit")
    }
    @tactics.assume_tac(@drule.match_mp(complete)(h))
  })
  let agree_on_composite = @tactics.first_assum(h => {
    let (l, r) = @kernel.dest_eq(@kernel.concl(h))
    guard @basics.aconv(l, tm(first)) && r is Comb(Const("SOME", _), _) else {
      raise Failure("expected a composite in the compilation unit")
    }
    @tactics.first_assum(e => {
      let equation = @drule.match_mp(e)(h)
      @tactics.first_assum(b => @tactics.assume_tac(
        @simp.rewrite_rule(@list.List([@ind_types.injectivity("option")]))(
          @kernel.trans(@equal.sym(equation), b),
        ),
      ))
    })
  })
  for (kind, name) in [("Tstruct", "field_offset"), ("Tunion", "union_field_offset")] {
    let offset = "ctypes_\{name}"
    let offset_rule = @bool.specl(@list.List([tm(sm), tm(big)]), thm(offset + "_stable"))
    let same_offset = @tactics.first_assum(e => {
      let rule = @drule.match_mp(offset_rule)(e)
      let at = @bool.spec(tm("(f : Positive)"), rule)
      @tactics.first_assum(h => @tactics.assume_tac(@equal.sym(@drule.match_mp(at)(h))))
    })
    lemma("cshmgen_" + name + "_stable",
      (
        $|∀ cu : Clight_program, ∀ prog : Clight_program, ∀ id : Positive, ∀ co : Ctypes_composite, ∀ f : Positive,
        $|\{linked} → \{first} == SOME(co) →
        $|ptree_get(\{ident}, \{big}) == SOME(co) &&
        $|\{offset}(\{big}, f, ctypes_co_members(co)) == \{offset}(\{sm}, f, ctypes_co_members(co))
      ),
      seq([
        gens, extend_composites, @tactics.disch_tac, complete_members, same_offset,
        @tactics.conj_tac,
        @tactics.first(@list.List([
          @tactics.first_assum(ext => @tactics.first_assum(h => @tactics.accept_tac(@drule.match_mp(ext)(h)))),
          asm_rw([]),
        ])),
      ]))
    lemma("cshmgen_make_field_access_" + name,
      (
        $|\{prefix} \{linked} → ptree_get(\{ident}, \{big}) == SOME(co) →
        $|\{offset}(\{big}, f, ctypes_co_members(co)) == OK((delta, bf)) →
        $|\{compile}\{kind}(id, attr), f, a) == OK((ta, bf')) →
        $|ta == \{code} && bf' == bf
      ), seq([
        gens, extend_composites, @tactics.disch_tac, @tactics.disch_tac,
        rw([thm("cshmgen_make_field_access"), thm("archi_ptr64")]), cshmgen_match_conv(),
        @tactics.thenl(destruct_lookup, @list.List([
          seq([asm_rw([]), cshmgen_match_conv(), rw([thm("bind2"), thm("bind")] + rs)]),
          seq([
            complete_members, agree_on_composite, subst_vars(), same_offset,
            asm_rw([]), cshmgen_match_conv(),
            rw([thm("bind2"), thm("bind")] + rs), asm_rw([]),
        strip, subst_vars(), rw([]),
          ]),
        ])),
      ]))
  }
  lemma("cshmgen_eval_field_access",
    (
      #|∀ ge : Csharpminor_genv, ∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ m : Mem,
      #|∀ a : Csharpminor_expr, ∀ b : Positive, ∀ ofs : Word[64], ∀ delta : Int,
      #|csharpminor_eval_expr(ge, e, le, m, a, Vptr(b, ofs)) →
      #|csharpminor_eval_expr(ge, e, le, m, Csharpminor_Ebinop(Cminor_Oaddl, a,
      #|cshmgen_make_longconst(integers_repr(delta))), Vptr(b, integers_add(ofs, integers_repr(delta))))
    ), seq([
      gens, strip,
      cshmgen_eval_constructed([
        "cminor_eval_binop", "val_addl", "cshmgen_make_longconst", "csharpminor_eval_constant", "archi_ptr64", "ptrofs_of_int64", "integers_repr_unsigned",
      ].map(thm)),
    ]))
}

///|
fn cshmgen_invert_bind(name : String) -> @tactics.Tactic {
  @tactics.first_x_assum(h => {
    let (l, _) = @kernel.dest_eq(@kernel.concl(h))
    let (head, _) = @basics.strip_comb(l)
    guard head is Const(actual, _) && actual == name else { raise Failure("expected " + name) }
    let opened = @drule.match_mp(thm(name + "_inversion"))(h)
    @tactics.strip_assume_tac(@equal.conv_rule(@equal.depth_conv(@equal.beta_conv), opened))
  })
}

///|
fn cshmgen_translation_expression_rewrites() -> Array[@kernel.Thm] {
  ["cshmgen_transl_expr", "cshmgen_transl_lvalue", "cshmgen_transl_expr_pair", "clight_typeof"].map(thm) +
    [@pair.thm("FST"), @pair.thm("SND")]
}

///|
fn cshmgen_field_translation_shape(name : String) -> @tactics.Tactic {
  let receiver_type = @tactics.first_assum(h => {
    let (l, _) = @kernel.dest_eq(@kernel.concl(h))
    let (head, _) = @basics.strip_comb(l)
    guard head is Const("clight_typeof", _) else { raise Failure("expected the type of the field's receiver") }
    seq([@tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([h]))), @tactics.assume_tac(h)])
  })
  seq([receiver_type, @tactics.first_assum(link => {
    let by_link = @drule.match_mp(thm("cshmgen_make_field_access_" + name))(link)
    @tactics.first_assum(co => {
      let by_co = @drule.match_mp(by_link)(co)
      @tactics.first_assum(offset => {
        let by_offset = @drule.match_mp(by_co)(offset)
        @tactics.first_assum(h => @tactics.strip_assume_tac(@drule.match_mp(by_offset)(h)))
      })
    })
  })])
}

///|
fn prove_cshmgen_transl_expr_lvalue() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (rules : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(rules))
  let tx = cshmgen_translation_expression_rewrites()
  let ce = "ctypes_prog_comp_env(cu)"
  let ctx = (
    #|∀ cu : Clight_program, ∀ prog : Clight_program, ∀ e : Clight_env, ∀ le : Clight_temp_env,
    #|∀ m : Mem, ∀ a : Clight_expr, ∀ b : Positive, ∀ ofs : Word[64], ∀ bf : Ctypes_bitfield,
    #|∀ ta : Csharpminor_expr,
  )
  let reduction = @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List(tx)))
  let choose_addr = (source : String) => @tactics.first_assum(h => {
    let (l, r) = @kernel.dest_eq(@kernel.concl(h))
    let (head, _) = @basics.strip_comb(l)
    guard head is Const(name, _) && name == source &&
      r is Comb(Const("OK", _), operand) else { raise Failure("expected " + source + " to have succeeded") }
    let address = if source == "cshmgen_make_field_access" { @pair.dest_pair(operand).0 } else { operand }
    @tactics.exists_tac(address)
  })
  let choose_eval_addr = @tactics.first_assum(h => {
    let (head, args) = @basics.strip_comb(@kernel.concl(h))
    guard head is Const("clight_eval_lvalue", _) else { raise Failure("expected a Clight lvalue evaluation") }
    let (head, fields) = @basics.strip_comb(args.unsafe_nth(4))
    guard head is Const("Clight_Evar", _) else { raise Failure("expected a variable lvalue") }
    @tactics.exists_tac(@kernel.mk_comb(tm("Csharpminor_Eaddrof"), fields.unsafe_nth(0)))
  })
  let variable = seq([choose_eval_addr, asm_rw(tx)])
  let deref = seq([cshmgen_invert_bind("bind"), choose_addr("FST"), asm_rw(tx + [thm("bind")])])
  let field = (name : String) => seq([
    cshmgen_invert_bind("bind"), cshmgen_invert_bind("bind2"),
    @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([thm("clight_globalenv"), thm("clight_genv_cenv")]))),
    stage("resolve source bitfield", cshmgen_field_translation_shape(name)), subst_vars(),
    choose_addr("cshmgen_make_field_access"), asm_rw(tx + [thm("bind"), thm("bind2")]),
  ])
  lemma("cshmgen_transl_expr_lvalue",
    (
      $|\{ctx} ctypes_linkorder_program(cu, prog) →
      $|clight_eval_lvalue(clight_globalenv(prog), e, le, m, a, b, ofs, bf) →
      $|cshmgen_transl_expr(\{ce}, a) == OK(ta) →
      $| (∃ tb : Csharpminor_expr, cshmgen_transl_lvalue(\{ce}, a) == OK((tb, bf)) &&
      $|   cshmgen_make_load(tb, clight_typeof(a), bf) == OK(ta))
    ),
    seq([
      gens, strip, @tactics.thenl(seq([cshmgen_invert("clight_eval_lvalue"), subst_vars(), reduction]),
        @list.List([stage("local variable", variable), stage("global variable", variable), stage("dereference", deref), stage("struct field", field("field_offset")), stage("union field", field("union_field_offset"))]),
      ),
    ]))
}

///|
fn cshmgen_apply_facts(rule : @kernel.Thm, premises : Int, finish : @tactics.ThmTactic) -> @tactics.Tactic raise {
  if premises == 0 {
    finish(rule)
  } else {
    @tactics.first_assum(h => cshmgen_apply_facts(@drule.match_mp(rule)(h), premises - 1, finish))
  }
}

///|
fn prove_cshmgen_expr_preservation() -> Unit raise {
  let introduce = @tactics.repeat_tac(@tactics.first(@list.List([
    @tactics.gen_tac, @tactics.disch_then(h => @tactics.strip_assume_tac(h)),
  ])))
  let asm_rw = (rules : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(rules))
  let ce = "ctypes_prog_comp_env(cu)"
  let pce = "ctypes_prog_comp_env(prog)"
  let ctx = "∀ cu : Clight_program, ∀ prog : Clight_program, ∀ tp : Csharpminor_program, "
  let link = "ctypes_linkorder_program(cu, prog) → cshmgen_match_prog(prog, tp) → "
  let rel = "∀ ge : Clight_genv, ∀ e : Clight_env, ∀ le : Clight_temp_env, ∀ m : Mem, ∀ a : Clight_expr, "
  let eval = "csharpminor_eval_expr(genv_globalenv(tp), te, le, m,"
  let source_expr = "clight_eval_expr(ge, e, le, m, a, v)"
  let source_lval = "clight_eval_lvalue(ge, e, le, m, a, b, ofs, bf)"
  let target = "∀ te : Csharpminor_env, ∀ ta : Csharpminor_expr, "
  let matched = "ge == clight_globalenv(prog) → cshmgen_match_env(\{pce}, e, te) → "
  let expr = "(\{rel} ∀ v : Val, \{source_expr} → (\{target} \{matched} cshmgen_transl_expr(\{ce}, a) == OK(ta) → \{eval}ta, v)))"
  let lval = "(\{rel} ∀ b : Positive, ∀ ofs : Word[64], ∀ bf : Ctypes_bitfield, \{source_lval} → (\{target} ∀ bf' : Ctypes_bitfield, \{matched} cshmgen_transl_lvalue(\{ce}, a) == OK((ta, bf')) → bf == bf' && \{eval}ta, Vptr(b, ofs))))"
  let eval_rules = @bool.conjuncts_rule(thm("clight_eval_expr_rules")).to_array()
  let addr_rules = @bool.conjuncts_rule(thm("clight_eval_lvalue_rules")).to_array()
  let induction = @ind_defs.derive_strong_induction((
    unusedglob_conjoin(eval_rules + addr_rules), thm("clight_eval_expr_lvalue_ind"),
  ))
  let csm_rules = @bool.conjuncts_rule(thm("csharpminor_eval_expr_rules")).to_array()
  let tgt_addr_rules = @bool.conjuncts_rule(thm("csharpminor_eval_var_addr_rules")).to_array()
  let inject = [@ind_types.injectivity("res"), @pair.thm("PAIR_EQ"), @ind_types.distinctness("option")]
  let defs = cshmgen_translation_expression_rewrites()
  let normalize_ge = @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([
    thm("clight_globalenv"), thm("clight_genv_genv"), thm("clight_genv_cenv"),
  ])))
  let reduce = @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List(defs + inject)))
  let bind = cshmgen_invert_bind("bind")
  let bind_pair = cshmgen_invert_bind("bind2")
  fn consequent(term : @kernel.Term) -> @kernel.Term raise {
    if @basics.is_imp(term) { consequent(@basics.dest_imp(term).1) } else { term }
  }
  let ih : @tactics.Tactic = goal => {
    let apply = @tactics.first_assum(h => {
      let (_, body) = @basics.strip_forall(@kernel.concl(h))
      let tail = consequent(body)
      let (head, _) = @basics.strip_comb(tail)
      guard head is Const("csharpminor_eval_expr", _) else { raise Failure("expected an expression induction hypothesis") }
      cshmgen_apply_facts(h, 2, fact => {
        guard !goal.0.any(a => @basics.aconv(@kernel.concl(a.1), @kernel.concl(fact))) else {
          raise Failure("evaluation already established")
        }
        @tactics.assume_tac(fact)
      })
    })
    apply(goal)
  }
  let lvalue_ih : @tactics.Tactic = goal => {
    let apply = @tactics.first_assum(h => {
      let (_, body) = @basics.strip_forall(@kernel.concl(h))
      let tail = consequent(body)
      let (_, result) = @basics.dest_conj(tail)
      let (head, _) = @basics.strip_comb(result)
      guard head is Const("csharpminor_eval_expr", _) else { raise Failure("expected a lvalue induction hypothesis") }
      cshmgen_apply_facts(h, 2, fact => @tactics.strip_assume_tac(fact))
    })
    apply(goal)
  }
  let exact : @tactics.ThmTactic = h => @tactics.accept_tac(h)
  let constant = (kind : String) => seq([
    reduce, subst_vars(), @tactics.match_accept_tac(thm("cshmgen_make_" + kind + "const_correct")),
  ])
  let vars = seq([
    reduce, subst_vars(), @tactics.match_mp_tac(csm_rules[0]), asm_rw([]),
  ])
  let addrof = seq([
    reduce, bind_pair,
    @tactics.rule_assum_tac(h => @equal.conv_rule(@equal.depth_conv(@ind_types.match_conv), h)),
    @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List(inject + [@ind_types.distinctness("res")]))),
    lvalue_ih, subst_vars(),
    @tactics.rule_assum_tac(h => {
      let simplified = @simp.rewrite_rule(@list.List([]))(h)
      let computed = @equal.conv_rule(@equal.depth_conv(@ind_types.match_conv), simplified)
      @simp.rewrite_rule(@list.List(inject))(computed)
    }),
    subst_vars(), asm_rw([]),
  ])
  let operator = (kind : String, inputs : Int, premises : Int) => seq([
    reduce, bind, if inputs == 2 { bind } else { @tactics.all_tac },
    ih, if inputs == 2 { ih } else { @tactics.all_tac },
    normalize_ge, cshmgen_apply_facts(thm("cshmgen_" + kind + "_correct"), premises, exact),
  ])
  let metric = (kind : String) => seq([
    reduce, bind, @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List(inject))), subst_vars(),
    cshmgen_apply_facts(thm("cshmgen_transl_" + kind), 2, h => @tactics.subst_all_tac(h)),
    normalize_ge, rw([thm("clight_globalenv"), thm("clight_genv_cenv")]),
    @tactics.match_accept_tac(thm("cshmgen_make_ptrofsconst_correct")),
  ])
  let split_facts = @tactics.repeat_tac(@tactics.first_x_assum(h => {
    guard @basics.is_conj(@kernel.concl(h)) else { raise Failure("expected a conjunctive fact") }
    @tactics.strip_assume_tac(h)
  }))
  let local_addr = seq([
    reduce, split_facts, subst_vars(), asm_rw([]),
    @tactics.match_mp_tac(csm_rules[1]),
    cshmgen_apply_facts(thm("cshmgen_me_local"), 2, h => seq([
      @tactics.assume_tac(h), @tactics.match_mp_tac(tgt_addr_rules[0]),
      @tactics.first_assum(t => {
        let (_, r) = @kernel.dest_eq(@kernel.concl(t))
        guard r is Comb(Const("SOME", _), pair) else { raise Failure("expected a local address") }
        @tactics.exists_tac(@pair.dest_pair(pair).1)
      }),
      asm_rw([]),
    ])),
  ])
  let global_addr = seq([
    reduce, split_facts, subst_vars(), asm_rw([]),
    @tactics.match_mp_tac(csm_rules[1]), @tactics.match_mp_tac(tgt_addr_rules[1]),
    @tactics.conj_tac,
    @tactics.first(@list.List([
      cshmgen_apply_facts(thm("cshmgen_match_env_globals"), 2, exact),
      cshmgen_apply_facts(thm("cshmgen_symbols_preserved"), 1, h => seq([
        normalize_ge, rw([h]), asm_rw([]),
      ])),
    ])),
  ])
  let deref = seq([
    reduce,
    stage("open dereference translation", bind), @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List(inject))), split_facts, subst_vars(),
    asm_rw([]),
    stage("induction on dereferenced expression", ih), asm_rw([]),
  ])
  let field = (name : String) => seq([
    reduce, stage("open field translation", bind), stage("field receiver evaluation", ih),
    normalize_ge, stage("field translation", cshmgen_field_translation_shape(name)), subst_vars(),
    asm_rw([]),
    stage("evaluate field address", cshmgen_apply_facts(thm("cshmgen_eval_field_access"), 1,
      h => @tactics.match_accept_tac(h))),
  ])
  let from_lvalue = seq([
    cshmgen_apply_facts(thm("cshmgen_transl_expr_lvalue"), 3, h => @tactics.strip_assume_tac(h)),
    reduce, lvalue_ih, subst_vars(),
    cshmgen_apply_facts(thm("cshmgen_make_load_correct"), 3, exact),
  ])
  lemma("cshmgen_transl_expr_lvalue_correct", "\{ctx} \{link} (\{expr} && \{lval})", seq([
    @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, @tactics.disch_tac, @tactics.disch_tac,
    @tactics.thenl(seq([stage("mutual expression induction", @tactics.match_mp_tac(induction)), @tactics.repeat_tac(@tactics.conj_tac), introduce, subst_vars()]),
      @list.List([
        constant("int"), constant("float"), constant("single"), constant("long"),
        vars, addrof, operator("transl_unop", 1, 3), operator("transl_binop", 2, 5),
        operator("make_cast", 1, 3), metric("sizeof"), metric("alignof"), from_lvalue,
        local_addr, global_addr, deref, field("field_offset"), field("union_field_offset"),
      ].mapi((i, tactic) => stage("expression rule " + i.to_string(), tactic))),
    ),
  ]))
  for (name, body, projection) in [
    ("transl_expr_correct", expr, @bool.conjunct1),
    ("transl_lvalue_correct", lval, @bool.conjunct2),
  ] {
    lemma("cshmgen_" + name, "\{ctx} \{link} \{body}", seq([
      @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, @tactics.disch_tac, @tactics.disch_tac,
      cshmgen_apply_facts(thm("cshmgen_transl_expr_lvalue_correct"), 2, h => @tactics.accept_tac(projection(h))),
    ]))
  }
}

///|
fn prove_cshmgen_arglists() -> Unit raise {
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (rules : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(rules))
  let scope = "∀ ge : Clight_genv, ∀ e : Clight_env, ∀ le : Clight_temp_env, ∀ m : Mem, ∀ al : List[Clight_expr], ∀ tyl : List[Ctypes_type], ∀ vl : List[Val], "
  let src = "clight_eval_exprlist(ge, e, le, m, al, tyl, vl) → "
  let ind = @tactics.match_mp_tac(thm("clight_eval_exprlist_induct"))
  let tgt = @bool.conjuncts_rule(thm("csharpminor_eval_exprlist_rules")).to_array()
  let typs = "MAP(ctypes_argtype_of_type, tyl)"
  let tx = thm("cshmgen_transl_arglist")
  let inject = @ind_types.injectivity("res")
  let map = @lists.thm("MAP")
  let shape = thm("val_has_argtype_list")
  let types = @bool.conjuncts_rule(thm("list_forall2_rules")).to_array()
  let match_reduce = @tactics.rule_assum_tac(h => @equal.conv_rule(@equal.depth_conv(@ind_types.match_conv), h))
  let simple_reduce = @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([tx, inject])))
  lemma("cshmgen_transl_arglist_typed", scope + src + "val_has_argtype_list(vl, \{typs})",
    seq([
      ind, @tactics.conj_tac, strip, rw([shape, map]),
      @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([shape]))),
      @tactics.first(@list.List([
        @tactics.match_accept_tac(types[0]),
        seq([
          @tactics.match_mp_tac(types[1]), @tactics.conj_tac, @tactics.beta_tac,
          @tactics.first(@list.List([
            @tactics.first_assum(h => @tactics.accept_tac(h)),
            cshmgen_apply_facts(thm("cop_cast_val_is_casted"), 1, h =>
              @tactics.accept_tac(@drule.match_mp(thm("cop_val_casted_has_argtype"))(h))),
          ])),
        ]),
      ])),
    ]))
  lemma("cshmgen_typlist_of_arglist_eq", scope + src + "cshmgen_typlist_of_arglist(al, tyl) == \{typs}",
    seq([
      ind, @tactics.conj_tac, strip,
      rw([thm("cshmgen_typlist_of_arglist"), map]), cshmgen_match_conv(), asm_rw([]),
    ]))

  let ce = "ctypes_prog_comp_env(cu)"
  let pc = "ctypes_prog_comp_env(prog)"
  let common = "∀ cu : Clight_program, ∀ prog : Clight_program, ∀ tp : Csharpminor_program, "
  let link = "ctypes_linkorder_program(cu, prog) → cshmgen_match_prog(prog, tp) → "
  let ctx = "∀ te : Csharpminor_env, ∀ tal : List[Csharpminor_expr], "
  let matched = "ge == clight_globalenv(prog) → cshmgen_match_env(\{pc}, e, te) → "
  let result = "csharpminor_eval_exprlist(genv_globalenv(tp), te, le, m, tal, vl)"
  let rhs = "cshmgen_transl_arglist(\{ce}, al, tyl) == OK(tal) → \{result}"
  let get_cast = cshmgen_apply_facts(thm("cshmgen_make_cast_correct"), 3, h => @tactics.accept_tac(h))
  let induction_consequence = @tactics.first_assum(rule => {
    cshmgen_apply_facts(rule, 2, h => @tactics.accept_tac(h))
  })
  let head = seq([
    cshmgen_apply_facts(thm("cshmgen_transl_expr_correct"), 3, h =>
      cshmgen_apply_facts(@simp.rewrite_rule(@list.List([]))(h), 2, v => @tactics.assume_tac(v))),
    get_cast,
  ])
  lemma("cshmgen_transl_arglist_correct",
    "\{common} \{link} (\{scope} \{src} (\{ctx} \{matched} \{rhs}))",
    seq([
      @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, @tactics.disch_tac, @tactics.disch_tac,
      ind, @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([
          strip, subst_vars(), simple_reduce, match_reduce,
          @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([inject]))), subst_vars(),
          @tactics.match_accept_tac(tgt[0]),
        ]),
        seq([
          strip, subst_vars(), simple_reduce, match_reduce,
          stage("first argument", cshmgen_invert_bind("bind")),
          stage("cast argument", cshmgen_invert_bind("bind")),
          stage("remaining arguments", cshmgen_invert_bind("bind")),
          @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([inject]))), subst_vars(),
          @tactics.match_mp_tac(tgt[1]), @tactics.conj_tac,
          @tactics.first(@list.List([head, induction_consequence])),
        ]),
      ])),
    ]))
}

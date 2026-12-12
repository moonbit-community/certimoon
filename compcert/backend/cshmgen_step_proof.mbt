// Cshmgenproof.v, the positive-step simulation.
// See cshmgenproof.mbt for the license.

///|
fn prove_cshmgen_store_target() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (ts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(ts))
  let store = "cshmgen_make_store(ce, tb, ty, bf, rhs)"
  let prefix = (
    #|∀ ce : Ctypes_composite_env, ∀ tb : Csharpminor_expr, ∀ ty : Ctypes_type,
    #|∀ bf : Ctypes_bitfield, ∀ rhs : Csharpminor_expr, ∀ code : Csharpminor_stmt,
    #|∀ body : Csharpminor_stmt,
  )
  let defs = ["cshmgen_make_store", "cshmgen_make_memcpy", "cshmgen_make_store_bitfield"].map(thm)
  let mode = @bool.ispec(tm("ctypes_access_mode((ty : Ctypes_type))"), @ind_types.cases("ctypes_mode"))
  let inject = [@ind_types.injectivity("res"), @ind_types.distinctness("res")]
  lemma("cshmgen_make_store_no_block", "\{prefix} \{store} == OK(code) → !(code == Csharpminor_Sblock(body))",
    seq([
      gens, @tactics.thenl(cases_on("bf", "Ctypes_bitfield", "ctypes_bitfield"), @list.List([
        seq([
          @tactics.disj_cases_then(h => @tactics.strip_assume_tac(h))(mode),
          asm_rw(defs), cshmgen_match_conv(), rw(defs + inject), strip, subst_vars(),
          @tactics.try_tac(cshmgen_invert_bind("bind")),
          @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List(inject))), subst_vars(),
          rw([@ind_types.distinctness("csharpminor_stmt")]),
          @tactics.try_tac(@tactics.disch_then(h => @tactics.contr_tac(@simp.rewrite_rule(@list.List([@ind_types.distinctness("csharpminor_stmt")]))(@equal.sym(h))))),
          @tactics.first_assum(h => @tactics.contr_tac(
            @simp.rewrite_rule(@list.List([@ind_types.distinctness("csharpminor_stmt")]))(h),
          )),
        ]),
        seq([
          rw(defs), cshmgen_match_conv(),
          @class.cond_cases_tac, asm_rw(inject), strip, subst_vars(),
          rw([@ind_types.distinctness("csharpminor_stmt")]),
          @tactics.try_tac(@tactics.disch_then(h => @tactics.contr_tac(@simp.rewrite_rule(@list.List([@ind_types.distinctness("csharpminor_stmt")]))(@equal.sym(h))))),
          @tactics.first_assum(h => @tactics.contr_tac(
            @simp.rewrite_rule(@list.List([@ind_types.distinctness("csharpminor_stmt")]))(h),
          )),
        ]),
      ])),
    ]))
}

///|
fn prove_cshmgen_unwrapped_statement() -> Unit raise {
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  lemma("cshmgen_match_transl_unwrapped",
    (
      #|∀ s : Csharpminor_stmt, ∀ k : Csharpminor_cont, ∀ s' : Csharpminor_stmt, ∀ k' : Csharpminor_cont,
      #|cshmgen_match_transl(s, k, s', k') →
      #|(∀ a : Csharpminor_stmt, !(s == Csharpminor_Sblock(a))) → s' == s && k' == k
    ),
    seq([
      strip, cshmgen_invert("cshmgen_match_transl"), subst_vars(), rw([]),
      @tactics.first_assum(h => {
        let (binder, body) = @basics.dest_forall(@kernel.concl(h))
        let (lhs, _) = @kernel.dest_eq(@basics.dest_neg(body))
        guard lhs is Comb(Const("Csharpminor_Sblock", _), a) && binder != a else {
          raise Failure("expected the statement without a leading block")
        }
        @tactics.mp_tac(@bool.spec(a, h))
      }),
      rw([]),
    ]))
}

///|
fn prove_cshmgen_steps() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (rules : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(rules))
  let source = "clight_step2(clight_globalenv(prog), s1, t, s2)"
  let target = "smallstep_plus(csharpminor_step, genv_globalenv(tp), t1, t, t2)"
  let invert = (name : String, reductions : Array[@kernel.Thm]) => @tactics.first_x_assum(h => {
    let (head, _) = @basics.strip_comb(@kernel.concl(h))
    guard head is Const(id, _) && name == id else { raise Failure("expected " + name) }
    let cases = @simp.once_rewrite_rule(@list.List([thm(name + "_cases")]))(h)
    seq([
      @tactics.assume_tac(h), @tactics.mp_tac(cases),
      asm_rw(reductions), @tactics.strip_tac, subst_vars(),
    ])
  })
  let state_inversions = [
    @ind_types.distinctness("clight_state"), @ind_types.injectivity("clight_state"),
    @ind_types.distinctness("clight_statement"), @ind_types.injectivity("clight_statement"),
    @ind_types.distinctness("csharpminor_state"), @ind_types.injectivity("csharpminor_state"),
    @ind_types.injectivity("res"), @ind_types.distinctness("res"),
  ]
  let reduced = [thm("cshmgen_transl_statement"), @ind_types.injectivity("res")]
  let normalize_translation = @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List(reduced)))
  let bind = cshmgen_invert_bind("bind")
  let bind2 = cshmgen_invert_bind("bind2")
  let tm = @common.tm
  let finish = (name : String, count : Int) =>
    cshmgen_apply_facts(thm(name), count, h => @tactics.match_accept_tac(h))
  let establish = (name : String, count : Int) =>
    cshmgen_apply_facts(thm(name), count, h => @tactics.assume_tac(h))
  let unfold_ge = @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([
    thm("clight_globalenv"), thm("clight_genv_cenv"), thm("clight_genv_genv"),
  ])))
  let lvalue_semantics = cshmgen_apply_facts(thm("cshmgen_transl_lvalue_correct"), 3, h =>
    cshmgen_apply_facts(@simp.rewrite_rule(@list.List([]))(h), 2, derivation =>
      @tactics.strip_assume_tac(derivation),
    ),
  )
  let expression_semantics = cshmgen_apply_facts(thm("cshmgen_transl_expr_correct"), 3, h =>
    cshmgen_apply_facts(@simp.rewrite_rule(@list.List([]))(h), 2, derivation =>
      @tactics.assume_tac(derivation),
    ),
  )
  let unwrapped = seq([
    cshmgen_apply_facts(thm("cshmgen_match_transl_unwrapped"), 2, h => @tactics.strip_assume_tac(h)),
    subst_vars(),
  ])
  let steps = @bool.conjuncts_rule(thm("csharpminor_step_rules")).to_array()
  let skip_state = (temps : String) =>
    @tactics.exists_tac(tm("Csharpminor_State((tf : Csharpminor_function), Csharpminor_Sskip, (tk : Csharpminor_cont), (te : Csharpminor_env), \{temps}, (m' : Mem))"))
  let plus_skip = (step : @tactics.Tactic) => @tactics.thenl(@tactics.conj_tac, @list.List([
    seq([@tactics.match_mp_tac(thm("smallstep_plus_one")), step]),
    finish("cshmgen_match_states_skip", 4),
  ]))
  // Direct translations of assignment, calls and sequence.
  let assignment = seq([
    normalize_translation, bind2, bind, bind,
    establish("cshmgen_make_store_no_block", 1), unwrapped,
    lvalue_semantics, subst_vars(), expression_semantics, establish("cshmgen_make_cast_correct", 3),
    unfold_ge, skip_state("(le' : Clight_temp_env)"),
    plus_skip(finish("cshmgen_make_store_correct", 5)),
  ])
  let set = seq([
    normalize_translation, bind,
    @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))), subst_vars(),
    cshmgen_have(
      "∀ q : Csharpminor_stmt, !(Csharpminor_Sset((id : Positive), (x : Csharpminor_expr)) == Csharpminor_Sblock(q))",
      rw([@ind_types.distinctness("csharpminor_stmt")]),
    ),
    unwrapped, expression_semantics, skip_state("ptree_set((id : Positive), (v : Val), (le' : Clight_temp_env))"),
    plus_skip(seq([
      @tactics.match_mp_tac(steps[3]), asm_rw([]),
    ])),
  ])
  let recognize_call = @tactics.first_assum(h => {
    let (l, _) = @kernel.dest_eq(@kernel.concl(h))
    let (hd, _) = @basics.strip_comb(l)
    guard hd is Const("cop_classify_fun", _) else { raise Failure("expected a callable type") }
    @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([h])))
  })
  let recover_callee = cshmgen_apply_facts(thm("cshmgen_functions_translated"), 2,
    h => @tactics.strip_assume_tac(h),
  )
  let argument_semantics = cshmgen_apply_facts(thm("cshmgen_transl_arglist_correct"), 3, h =>
    cshmgen_apply_facts(@simp.rewrite_rule(@list.List([]))(h), 2, v => @tactics.assume_tac(v)),
  )
  let cont_rules = @bool.conjuncts_rule(thm("cshmgen_match_cont_rules")).to_array()
  let match_rules = @bool.conjuncts_rule(thm("cshmgen_match_states_rules")).to_array()
  let no_outer_block = @tactics.first_assum(h => {
    let (hd, fields) = @basics.strip_comb(@kernel.concl(h))
    guard hd is Const("cshmgen_match_transl", _) else { raise Failure("expected the compiled statement") }
    let stmt = @common.show(fields.unsafe_nth(0))
    cshmgen_have("∀ q : Csharpminor_stmt, !(\{stmt} == Csharpminor_Sblock(q))",
      rw([@ind_types.distinctness("csharpminor_stmt")]))
  })
  let enter_call = @tactics.first_assum(h => {
    let (lhs, rhs) = @kernel.dest_eq(@kernel.concl(h))
    let (hd, _) = @basics.strip_comb(lhs)
    guard hd is Const("genv_find_funct", _) && rhs is Comb(Const("SOME", _), fd) &&
      @kernel.type_of(fd) == @term_syntax.parse_type("Csharpminor_fundef") else {
      raise Failure("expected the translated callee")
    }
    let tf = @common.show(fd)
    @tactics.exists_tac(tm("Csharpminor_Callstate(\{tf}, (vargs : List[Val]), Csharpminor_Kcall((optid : Option[Positive]), (tf : Csharpminor_function), (te : Csharpminor_env), (le' : Clight_temp_env), (tk : Csharpminor_cont)), (m' : Mem))"))
  })
  let call_signature = "cop_classify_fun(clight_type_of_fundef((fd : Clight_fundef))) == Cop_fun_case_f((tyargs : List[Ctypes_type]), (tyres : Ctypes_type), (cconv : Calling_convention))"
  let call = seq([
    normalize_translation, recognize_call,
    @tactics.rule_assum_tac(h => @equal.conv_rule(@equal.depth_conv(@ind_types.match_conv), h)),
    bind, bind,
    @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([@ind_types.injectivity("res"), thm("cshmgen_make_funcall_call")]))), subst_vars(),
    no_outer_block, unwrapped,
    expression_semantics, argument_semantics,
    establish("cshmgen_typlist_of_arglist_eq", 1), establish("cshmgen_transl_arglist_typed", 1),
    unfold_ge, recover_callee,
    cshmgen_have(call_signature, seq([
      asm_rw([thm("cop_classify_fun")]), cshmgen_match_conv(), rw([]),
    ])),
    establish("cshmgen_transl_fundef_sig1", 2), enter_call,
    @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([
        @tactics.match_mp_tac(thm("smallstep_plus_one")), @tactics.match_mp_tac(steps[5]),
        @tactics.exists_tac(tm("(vf : Val)")),
        asm_rw([thm("ctypes_signature_of_type")]),
      ]),
      seq([
        @tactics.match_mp_tac(match_rules[1]),
        @tactics.exists_tac(tm("(cu' : Clight_program)")),
        @tactics.exists_tac(tm("ctypes_prog_comp_env((cu' : Clight_program))")),
        @tactics.exists_tac(tm("(tyargs : List[Ctypes_type])")),
        @tactics.exists_tac(tm("(tyres : Ctypes_type)")),
        @tactics.exists_tac(tm("(cconv : Calling_convention)")),
        rw([thm("clight_is_call_cont")]), cshmgen_match_conv(), asm_rw([]),
        @tactics.match_mp_tac(cont_rules[5]),
        @tactics.exists_tac(tm("(nbrk : Num)")), @tactics.exists_tac(tm("(ncnt : Num)")),
        @tactics.exists_tac(tm("(cu : Clight_program)")),
        asm_rw([]),
      ]),
    ])),
  ])
  let opttemp = @tactics.prove(tm(
    (
      #|∀ id : Option[Positive], ∀ v : Val, ∀ le : Clight_temp_env,
      #|cminor_set_optvar(id, v, le) == clight_set_opttemp(id, v, le)
    ),
  ), seq([
    gens, cases_on("id", "Option[Positive]", "option"),
    rw([thm("clight_set_opttemp"), thm("cminor_set_optvar")]), cshmgen_match_conv(), rw([]),
  ]))
  let builtin = seq([
    normalize_translation, bind,
    @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))), subst_vars(),
    no_outer_block, unwrapped, argument_semantics, unfold_ge,
    establish("cshmgen_senv_preserved", 1), establish("external_call_symbols_preserved", 2),
    skip_state("cminor_set_optvar((optid : Option[Positive]), (vres : Val), (le' : Clight_temp_env))"),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([
        @tactics.match_mp_tac(thm("smallstep_plus_one")), @tactics.match_mp_tac(steps[6]),
        @tactics.exists_tac(tm("(vargs : List[Val])")), asm_rw([]),
      ]),
      seq([rw([opttemp]), finish("cshmgen_match_states_skip", 4)]),
    ])),
  ])
  let seq_cont = "Csharpminor_Kseq((x' : Csharpminor_stmt), (tk : Csharpminor_cont))"
  let result_seq = "Csharpminor_State((tf : Csharpminor_function), (x : Csharpminor_stmt), \{seq_cont}, (te : Csharpminor_env), (le' : Clight_temp_env), (m' : Mem))"
  let sequence = seq([
    normalize_translation, bind, bind,
    @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))), subst_vars(),
    no_outer_block, unwrapped, @tactics.exists_tac(tm(result_seq)),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([@tactics.match_mp_tac(thm("smallstep_plus_one")), @tactics.match_accept_tac(steps[7])]),
      seq([
        @tactics.match_mp_tac(match_rules[0]),
        @tactics.exists_tac(tm("(cu : Clight_program)")), @tactics.exists_tac(tm(seq_cont)),
        @tactics.exists_tac(tm("(nbrk : Num)")), @tactics.exists_tac(tm("(ncnt : Num)")),
        @tactics.exists_tac(tm("(x : Csharpminor_stmt)")),
        asm_rw([thm("cshmgen_match_transl_rules")]),
        @tactics.match_mp_tac(cont_rules[1]), asm_rw([]),
      ]),
    ])),
  ])
  let inject_result = @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([
    @ind_types.injectivity("res"),
  ])))
  let state = (stmt : String, cont : String) =>
    "Csharpminor_State((tf : Csharpminor_function), \{stmt}, \{cont}, (te : Csharpminor_env), (le' : Clight_temp_env), (m' : Mem))"
  let running_match = (stmt : String, cont : String) => seq([
    @tactics.match_mp_tac(match_rules[0]),
    @tactics.exists_tac(tm("(cu : Clight_program)")), @tactics.exists_tac(tm(cont)),
    @tactics.exists_tac(tm("(nbrk : Num)")), @tactics.exists_tac(tm("(ncnt : Num)")),
    @tactics.exists_tac(tm(stmt)),
    asm_rw([thm("cshmgen_match_transl_rules"), thm("cshmgen_transl_statement")]),
  ])
  let pop_seq = (fixed_stmt : String, step_rule : Int) => seq([
    normalize_translation, subst_vars(), no_outer_block, unwrapped,
    invert("cshmgen_match_cont", [@ind_types.distinctness("clight_cont"), @ind_types.injectivity("clight_cont")]),
    @tactics.first_assum(h => {
      let (head, args) = @basics.strip_comb(@kernel.concl(h))
      guard head is Const("cshmgen_match_cont", _) else { raise Failure("expected a matching continuation") }
      let (target_head, fields) = @basics.strip_comb(args.unsafe_nth(7))
      guard target_head is Const("Csharpminor_Kseq", _) else { raise Failure("expected a sequence continuation") }
      let stmt = if fixed_stmt == "" { @common.show(fields.unsafe_nth(0)) } else { fixed_stmt }
      let tail = @common.show(fields.unsafe_nth(1))
      seq([
        @tactics.exists_tac(tm(state(stmt, tail))),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([@tactics.match_mp_tac(thm("smallstep_plus_one")), @tactics.match_accept_tac(steps[step_rule])]),
          running_match(stmt, tail),
        ])),
      ])
    }),
  ])
  let conditional = seq([
    normalize_translation, bind, bind, bind, inject_result, subst_vars(), no_outer_block, unwrapped,
    expression_semantics,
    cshmgen_apply_facts(thm("cshmgen_make_boolean_correct"), 2, h => @tactics.strip_assume_tac(h)),
    @tactics.exists_tac(tm(state("if (b : Bool) { (x' : Csharpminor_stmt) } else { (x'' : Csharpminor_stmt) }", "(tk : Csharpminor_cont)"))),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([
        @tactics.match_mp_tac(thm("smallstep_plus_one")), @tactics.match_mp_tac(steps[8]),
        @tactics.exists_tac(tm("(vb : Val)")), asm_rw([]),
      ]),
      seq([
        @tactics.thenl(@class.cond_cases_tac, @list.List([
          running_match("(x' : Csharpminor_stmt)", "(tk : Csharpminor_cont)"),
          running_match("(x'' : Csharpminor_stmt)", "(tk : Csharpminor_cont)"),
        ])),
      ]),
    ])),
  ])
  let reduce_matches = @tactics.rule_assum_tac(h => @equal.conv_rule(@equal.depth_conv(@ind_types.match_conv), h))
  let translate_free = cshmgen_apply_facts(
    @simp.rewrite_rule(@list.List([thm("clight_globalenv"), thm("clight_genv_cenv")]))(
      @bool.spec(tm("clight_globalenv((prog : Clight_program))"), thm("cshmgen_match_env_free_blocks"))),
    2, h => @tactics.assume_tac(h),
  )
  let undef_typed = @bool.conjuncts_rule(thm("ctyping_wt_val_rules")).to_array()[13]
  let return_body = (value : String, step_rule : Int, is_skip : Bool) => {
    let tk = "(tk : Csharpminor_cont)"
    let cont = if is_skip { tk } else { "csharpminor_call_cont(\{tk})" }
    let ce = "ctypes_prog_comp_env((cu : Clight_program))"
    let rt = "clight_fn_return((f' : Clight_function))"
    let is_call = cshmgen_apply_facts(thm("cshmgen_match_cont_is_call_cont"), 2, h => {
      let full = @bool.specl(@list.List([tm(ce), tm("0"), tm("0")]), h)
      @tactics.strip_assume_tac(full)
    })
    let match_return = seq([
      @tactics.match_mp_tac(match_rules[2]), @tactics.exists_tac(tm(ce)), @tactics.exists_tac(tm(rt)),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        if is_skip { asm_rw([]) } else { finish("cshmgen_match_cont_call_cont", 1) },
        if value == "Vundef" { @tactics.match_accept_tac(undef_typed) } else {
          seq([@tactics.match_mp_tac(thm("ctyping_wt_val_casted")), finish("cop_cast_val_is_casted", 1)])
        },
      ])),
    ])
    seq([
      stage("transfer free list", seq([unfold_ge, translate_free])),
      if is_skip { is_call } else { @tactics.all_tac },
      @tactics.exists_tac(tm("Csharpminor_Returnstate(\{value}, \{cont}, (m' : Mem))")),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([@tactics.match_mp_tac(thm("smallstep_plus_one")), @tactics.match_mp_tac(steps[step_rule]), asm_rw([])]),
        match_return,
      ])),
    ])
  }
  let return_none = seq([
    normalize_translation, reduce_matches, inject_result, subst_vars(), no_outer_block, unwrapped,
    return_body("Vundef", 15, false),
  ])
  let return_some = seq([
    normalize_translation, reduce_matches, bind, bind, inject_result, subst_vars(), no_outer_block, unwrapped,
    expression_semantics, establish("cshmgen_make_cast_correct", 3),
    return_body("(v' : Val)", 16, false),
  ])
  let skip_call = seq([
    normalize_translation, subst_vars(), no_outer_block, unwrapped,
    return_body("Vundef", 2, true),
  ])
  let e0 = tm("(NIL : List[Event])")
  let ge = "genv_globalenv((tp : Csharpminor_program))"
  // Sequence silent steps with their intermediate state fixed explicitly.
  let compose_silent = (composition : String, mid : String, first : @tactics.Tactic, second : @tactics.Tactic) => {
    let silent = @tactics.prove(tm("(NIL : List[Event]) == eapp(NIL, NIL)"), rw([thm("eapp"), @lists.thm("APPEND")]))
    (g : @tactics.Goal) => {
      let (_, args) = @basics.strip_comb(g.1)
      let rule = @bool.ispecl(@list.List([
        tm("csharpminor_step"), tm(ge), args.unsafe_nth(2), e0, tm(mid), e0, args.unsafe_nth(4), e0,
      ]), thm(composition))
      let (p, after_first) = @basics.dest_imp(@kernel.concl(rule))
      let (q, _) = @basics.dest_imp(after_first)
      let premises = @bool.mk_conj(p, q)
      let both = @kernel.assume_rule(premises)
      let composed = @bool.mp(@bool.mp(@bool.mp(rule, @bool.conjunct1(both)), @bool.conjunct2(both)), silent)
      let combine = @bool.disch(premises, composed)
      @tactics.thenl(seq([@tactics.match_mp_tac(combine), @tactics.conj_tac]), @list.List([first, second]))(g)
    }
  }
  // The target loop wraps each phase in the corresponding block or sequence.
  let loop_enter = {
    let ts1 = "(x : Csharpminor_stmt)"
    let ts2 = "(x' : Csharpminor_stmt)"
    let tk = "(tk : Csharpminor_cont)"
    let block = (s : String) => "Csharpminor_Sblock(\{s})"
    let kblock = (k : String) => "Csharpminor_Kblock(\{k})"
    let seqk = (s : String, k : String) => "Csharpminor_Kseq(\{s}, \{k})"
    let body = "Csharpminor_Sseq(\{block(ts1)}, \{ts2})"
    let loop_stmt = "Csharpminor_Sloop(\{body})"
    let tail = seqk(loop_stmt, kblock(tk))
    let cont = kblock(seqk(ts2, tail))
    seq([
      normalize_translation, bind, bind, inject_result, subst_vars(),
      @tactics.exists_tac(tm(state(ts1, cont))),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        compose_silent("smallstep_star_plus_trans", state(loop_stmt, kblock(tk)),
          seq([rw([@equal.sym(thm("e0"))]), finish("cshmgen_match_transl_step", 1)]),
          compose_silent("smallstep_plus_left", state(body, tail), @tactics.match_accept_tac(steps[9]),
            compose_silent("smallstep_star_left", state(block(ts1), seqk(ts2, tail)), @tactics.match_accept_tac(steps[7]),
              seq([@tactics.match_mp_tac(thm("smallstep_star_one")), @tactics.match_accept_tac(steps[10])]),
            ),
          ),
        ),
        seq([
          @tactics.match_mp_tac(match_rules[0]),
          @tactics.exists_tac(tm("(cu : Clight_program)")), @tactics.exists_tac(tm(cont)),
          @tactics.exists_tac(tm("1")), @tactics.exists_tac(tm("0")), @tactics.exists_tac(tm(ts1)),
          asm_rw([thm("cshmgen_match_transl_rules")]),
          @tactics.match_mp_tac(cont_rules[2]),
          @tactics.exists_tac(tm("(nbrk : Num)")), @tactics.exists_tac(tm("(ncnt : Num)")), asm_rw([]),
        ]),
      ])),
    ])
  }
  let num = (id : String) => "(\{id} : Num)"
  let kblock = (k : String) => "Csharpminor_Kblock(\{k})"
  let kseq = (s : String, k : String) => "Csharpminor_Kseq(\{s}, \{k})"
  let sexit = (n : String) => "Csharpminor_Sexit(\{n})"
  let skip = "Csharpminor_Sskip"
  let run_match_at = (original : String, cont : String, br : String, cn : String, extra : @tactics.Tactic) => seq([
    @tactics.match_mp_tac(match_rules[0]),
    @tactics.exists_tac(tm("(cu : Clight_program)")), @tactics.exists_tac(tm(cont)),
    @tactics.exists_tac(tm(br)), @tactics.exists_tac(tm(cn)), @tactics.exists_tac(tm(original)),
    asm_rw([thm("cshmgen_match_transl_rules"), thm("cshmgen_transl_statement"), thm("bind")]),
    extra,
  ])
  let pop_cont = invert("cshmgen_match_cont", [@ind_types.distinctness("clight_cont"), @ind_types.injectivity("clight_cont")])
  let one = @tactics.prove(tm("SUC(0) == 1"), @tactics.conv_tac(@calc_num.num_reduce_conv))
  let plain_step = (i : Int) => @tactics.match_accept_tac(@simp.rewrite_rule(@list.List([one]))(steps[i]))
  let star_step = (i : Int) => seq([@tactics.match_mp_tac(thm("smallstep_star_one")), plain_step(i)])
  let plus_step = (i : Int) => seq([@tactics.match_mp_tac(thm("smallstep_plus_one")), plain_step(i)])
  let inspect_cont = (ctor : String, continue_with : (@list.List[@kernel.Term]) -> @tactics.Tactic raise) =>
    @tactics.first_assum(h => {
      let (h0, args) = @basics.strip_comb(@kernel.concl(h))
      guard h0 is Const("cshmgen_match_cont", _) else { raise Failure("expected a matching continuation") }
      let (hd, fields) = @basics.strip_comb(args.unsafe_nth(7))
      guard hd is Const(id, _) && id == ctor else { raise Failure("expected " + ctor) }
      continue_with(fields)
    })
  let leave_loop1 = (step_rule : Int) => seq([
    normalize_translation, subst_vars(), no_outer_block, unwrapped, pop_cont,
    inspect_cont("Csharpminor_Kblock", fields => {
      let (hd, next) = @basics.strip_comb(fields.unsafe_nth(0))
      guard hd is Const("Csharpminor_Kseq", _) else { raise Failure("expected the second half of the loop") }
      let stmt2 = @common.show(next.unsafe_nth(0))
      let (h1, after) = @basics.strip_comb(next.unsafe_nth(1))
      guard h1 is Const("Csharpminor_Kseq", _) else { raise Failure("expected to resume the loop") }
      let head = @common.show(after.unsafe_nth(0))
      let scoped = @common.show(after.unsafe_nth(1))
      let (_, out) = @basics.strip_comb(after.unsafe_nth(1))
      let tail = @common.show(out.unsafe_nth(0))
      let inner = @common.show(fields.unsafe_nth(0))
      if step_rule == 13 {
        seq([
          @tactics.exists_tac(tm(state(skip, tail))),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            compose_silent("smallstep_plus_left", state(sexit("0"), inner), seq([rw([@equal.sym(one)]), @tactics.match_accept_tac(steps[13])]),
              compose_silent("smallstep_star_left", state(sexit("0"), kseq(head, scoped)), plain_step(11),
                compose_silent("smallstep_star_left", state(sexit("0"), scoped), plain_step(11), star_step(12)))),
            finish("cshmgen_match_states_skip", 4),
          ])),
        ])
      } else {
        let cont = @common.show(next.unsafe_nth(1))
        seq([
          @tactics.exists_tac(tm(state(stmt2, cont))),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            compose_silent("smallstep_plus_left", state(skip, inner), plain_step(step_rule), star_step(0)),
            run_match_at(stmt2, cont, "0", "SUC(\{num("ncnt'")})", seq([
              @tactics.match_mp_tac(cont_rules[3]), @tactics.exists_tac(tm(num("nbrk'"))), asm_rw([]),
            ])),
          ])),
        ])
      }
    }),
  ])
  let leave_loop2 = (is_break : Bool) => seq([
    normalize_translation, subst_vars(), no_outer_block, unwrapped, pop_cont,
    inspect_cont("Csharpminor_Kseq", fields => {
      let head = @common.show(fields.unsafe_nth(0))
      let scope = @common.show(fields.unsafe_nth(1))
      let (_, out) = @basics.strip_comb(fields.unsafe_nth(1))
      let tail = @common.show(out.unsafe_nth(0))
      if is_break {
        seq([
          @tactics.exists_tac(tm(state(skip, tail))),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            compose_silent("smallstep_plus_left", state(sexit("0"), scope), plain_step(11), star_step(12)),
            finish("cshmgen_match_states_skip", 4),
          ])),
        ])
      } else {
        seq([
          @tactics.exists_tac(tm(state(head, scope))),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            plus_step(0),
            run_match_at("Csharpminor_Sblock(\{head})", tail, num("nbrk'"), num("ncnt'"), @tactics.all_tac),
          ])),
        ])
      }
    }),
  ])
  let unfold_sem_switch = @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([thm("cop_sem_switch_arg")])))
  let reduce_with = (h : @kernel.Thm) => @tactics.rule_assum_tac(fact =>
    @equal.conv_rule(@equal.depth_conv(@ind_types.match_conv), @simp.rewrite_rule(@list.List([h]))(fact)))
  let classify_switch = tm("cop_classify_switch(clight_typeof((a : Clight_expr)))")
  let switch_case = (is_long : Bool) => {
    let branch = if is_long { "T" } else { "F" }
    let v = "(v : Val)"
    let n = "(n : Int)"
    let tk = "(tk : Csharpminor_cont)"
    let code = "(x : Csharpminor_expr)"
    let labs = "(x' : Csharpminor_lbl_stmt)"
    let switch_stmt = "Csharpminor_Sswitch(\{branch}, \{code}, \{labs})"
    let next = "csharpminor_seq_of_lbl_stmt(csharpminor_select_switch(\{n}, \{labs}))"
    let cont = kblock(tk)
    let ctor = if is_long { "Vlong" } else { "Vint" }
    let accepts = @bool.conjuncts_rule(thm("switch_argument_rules")).to_array()[if is_long { 1 } else { 0 }]
    let select = @bool.specl(@list.List([
      "ctypes_prog_comp_env((cu : Clight_program))", "clight_fn_return((f' : Clight_function))", "0", "SUC((ncnt : Num))",
      "(sl : Clight_labeled_statements)", labs, n,
    ].map(tm)), thm("cshmgen_transl_lbl_stmt_1"))
    let selected_statement = cshmgen_apply_facts(select, 1, h =>
      @tactics.assume_tac(@drule.match_mp(thm("cshmgen_transl_lbl_stmt_2"))(h)),
    )
    let valid_arg = g => {
      let eqs = [@ind_types.distinctness("option"), @equal.gsym(@ind_types.distinctness("option")), @ind_types.injectivity("option")]
      let transfer = @tactics.prove(tm(
        "∀ v : Val, ∀ n : Int, (match v { \{ctor}(i) => SOME(integers_unsigned(i)); other => NONE }) == SOME(n) → switch_argument(\{branch}, v, n)",
      ), seq([
        gens, cases_on("v", "Val", "val"), cshmgen_match_conv(), rw(eqs), strip, subst_vars(),
        @tactics.match_accept_tac(accepts),
      ]))
      let normalized = @equal.conv_rule(@equal.depth_conv(@ind_types.match_conv), transfer)
      cshmgen_apply_facts(normalized, 1, h => @tactics.assume_tac(h))(g)
    }
    seq([
      stage("switch argument correspondence", valid_arg),
      stage("switch translation inversion", seq([bind, bind, inject_result, subst_vars()])),
      stage("switch expression evaluation", expression_semantics),
      stage("switch case-list preservation", selected_statement),
      @tactics.exists_tac(tm(state(next, cont))),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        stage("take the translated switch", compose_silent("smallstep_star_plus_trans", state(switch_stmt, cont),
          seq([rw([@equal.sym(thm("e0"))]), finish("cshmgen_match_transl_step", 1)]),
          seq([
            @tactics.match_mp_tac(thm("smallstep_plus_one")), @tactics.match_mp_tac(steps[14]),
            stage("switch discriminator", @tactics.exists_tac(tm(v))), asm_rw([]),
          ]),
        )),
        stage("match the selected case", run_match_at(next, cont, "0", "SUC(\{num("ncnt")})", seq([
          @tactics.match_mp_tac(cont_rules[4]), stage("switch break index", @tactics.exists_tac(tm(num("nbrk")))), asm_rw([]),
        ]))),
      ])),
    ])
  }
  let classify_branch : (@tactics.Tactic) -> @tactics.ThmTactic = tac => h => seq([reduce_with(h), tac])
  let invalid_switch = @tactics.first_assum(h => @tactics.contr_tac(
    @simp.rewrite_rule(@list.List([@ind_types.distinctness("option"), @equal.gsym(@ind_types.distinctness("option"))]))(h),
  ))
  let switch_enter = seq([
    normalize_translation, unfold_sem_switch,
    @tactics.disj_cases_then2(
      classify_branch(stage("switch int", switch_case(false))),
      @tactics.disj_cases_then2(
        classify_branch(stage("switch long", switch_case(true))),
        classify_branch(stage("switch invalid type", invalid_switch)),
      ),
    )(@bool.ispec(classify_switch, @ind_types.cases("cop_classify_switch_cases"))),
  ])
  let switch_leave = (rule : Int) => seq([
    normalize_translation, subst_vars(), no_outer_block, unwrapped, pop_cont,
    inspect_cont("Csharpminor_Kblock", fields => {
      let tail = @common.show(fields.unsafe_nth(0))
      let cont = if rule == 13 { sexit(num("ncnt'")) } else { skip }
      seq([
        @tactics.exists_tac(tm(state(cont, tail))),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          plus_step(rule),
          if rule == 13 {
            run_match_at(cont, tail, num("nbrk'"), num("ncnt'"), @tactics.all_tac)
          } else { finish("cshmgen_match_states_skip", 4) },
        ])),
      ])
    }),
  ])
  let label = seq([
    normalize_translation, bind, inject_result, subst_vars(), no_outer_block, unwrapped,
    @tactics.exists_tac(tm(state("(x : Csharpminor_stmt)", "(tk : Csharpminor_cont)"))),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      plus_step(17), running_match("(x : Csharpminor_stmt)", "(tk : Csharpminor_cont)"),
    ])),
  ])
  let goto = {
    let prog = "(prog : Clight_program)"
    let tp = "(tp : Csharpminor_program)"
    let ce = "ctypes_prog_comp_env((cu : Clight_program))"
    let rt = "clight_fn_return((f' : Clight_function))"
    let goto_rule = @bool.specl(@list.List([tm(prog), tm(tp), tm(ce), tm(rt), tm("(lbl : Positive)")]), thm("cshmgen_transl_find_label"))
    let body_translation = @tactics.first_assum(h => {
      let (l, _) = @kernel.dest_eq(@kernel.concl(h))
      let (hd, _) = @basics.strip_comb(l)
      guard hd is Const("cshmgen_transl_function", _) else { raise Failure("expected the translated function") }
      @tactics.assume_tac(@simp.rewrite_rule(@list.List([thm("cshmgen_transl_function")]))(h))
    })
    let stmt = "(qt : Csharpminor_stmt)"
    let cont = "(kt : Csharpminor_cont)"
    seq([
      normalize_translation, subst_vars(), no_outer_block, unwrapped,
      body_translation, bind, bind, inject_result, subst_vars(),
      cshmgen_apply_facts(thm("cshmgen_match_cont_call_cont"), 1, h =>
        @tactics.assume_tac(@bool.specl(@list.List([tm(ce), tm("1"), tm("0")]), h))),
      stage("resolve goto", cshmgen_apply_facts(goto_rule, 2, h => seq([
        @tactics.mp_tac(h), asm_rw([]), cshmgen_match_conv(), rw([@pair.thm("FST"), @pair.thm("SND")]), strip,
      ]))),
      @tactics.exists_tac(tm("Csharpminor_State(Csharpminor_Mkfunction(cshmgen_signature_of_function((f' : Clight_function)), MAP(FST, clight_fn_params(f')), (x' : List[(Positive, Int)]), MAP(FST, clight_fn_temps(f')), (x : Csharpminor_stmt)), \{stmt}, \{cont}, (te : Csharpminor_env), (le' : Clight_temp_env), (m' : Mem))")),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        stage("target goto step", seq([@tactics.match_mp_tac(thm("smallstep_plus_one")), @tactics.match_mp_tac(steps[18]), asm_rw([thm("csharpminor_fn_body")])])),
        stage("match the resolved label", run_match_at(stmt, cont, num("br'"), num("cn'"), @tactics.all_tac)),
      ])),
    ])
  }
  let ce = "ctypes_prog_comp_env((cu : Clight_program))"
  let result_return = (v : String) => "Csharpminor_Returnstate(\{v}, (tk : Csharpminor_cont), (m' : Mem))"
  let open_fundef = invert("cshmgen_match_fundef", [
    @ind_types.distinctness("ctypes_fundef"), @ind_types.injectivity("ctypes_fundef"),
  ])
  let open_fundef_type = @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([
    thm("clight_type_of_fundef"), thm("clight_type_of_function"), thm("ctypes_type_of_params"),
    @ind_types.injectivity("ctypes_type"),
  ])))
  let adjust_call_cont = (new_ce : String, br : String, cn : String) =>
    cshmgen_apply_facts(thm("cshmgen_match_cont_is_call_cont"), 2, h =>
      @tactics.strip_assume_tac(@bool.specl(@list.List([new_ce, br, cn].map(tm)), h)))
  let develop_fn = @tactics.first_assum(h => {
    let (l, _) = @kernel.dest_eq(@kernel.concl(h))
    let (hd, _) = @basics.strip_comb(l)
    guard hd is Const("cshmgen_transl_function", _) else { raise Failure("expected the translated function") }
    @tactics.assume_tac(@simp.rewrite_rule(@list.List([thm("cshmgen_transl_function")]))(h))
  })
  let csharpminor_fields = ["sig", "params", "vars", "temps", "body"].map(s => thm("csharpminor_fn_" + s))
  let internal_call = {
    let empty = @bool.spec(tm("ctypes_prog_comp_env((prog : Clight_program))"), thm("cshmgen_match_env_empty"))
    let source = "(f' : Clight_function)"
    let temp = "(le : Clight_temp_env)"
    let alloc_temps = cshmgen_apply_facts(thm("cshmgen_match_env_alloc_variables"), 4, h => @tactics.strip_assume_tac(h))
    let tbody = "(x : Csharpminor_stmt)"
    let tvars = "(x' : List[(Positive, Int)])"
    let targetfn = "Csharpminor_Mkfunction(cshmgen_signature_of_function(\{source}), MAP(FST, clight_fn_params(\{source})), \{tvars}, MAP(FST, clight_fn_temps(\{source})), \{tbody})"
    let target = "Csharpminor_State(\{targetfn}, csharpminor_fn_body(\{targetfn}), (tk : Csharpminor_cont), (te2 : Csharpminor_env), \{temp}, (m1 : Mem))"
    let fields = csharpminor_fields + [thm("cshmgen_signature_of_function"), thm("sig_args"), thm("cshmgen_create_undef_temps_match")]
    seq([
      stage("internal entry", seq([open_fundef, open_fundef_type, subst_vars(), invert("clight_function_entry2", [])])),
      stage("internal call continuation", adjust_call_cont(ce, "1", "0")),
      stage("internal function translation", seq([develop_fn, bind, bind, inject_result, subst_vars()])),
      @tactics.assume_tac(empty), stage("allocate target locals", alloc_temps),
      establish("cshmgen_transl_vars_names", 1), establish("cshmgen_bind_parameter_temps_match", 1),
      @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([thm("clight_var_names")]))),
      @tactics.exists_tac(tm(target)),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        stage("target function entry", seq([@tactics.match_mp_tac(thm("smallstep_plus_one")), @tactics.match_mp_tac(steps[19]), asm_rw(fields)])),
        stage("match the internal entry", seq([rw([thm("csharpminor_fn_body")]), run_match_at(tbody, "(tk : Csharpminor_cont)", "1", "0", @tactics.all_tac)])),
      ])),
    ])
  }
  let external_call = seq([
    open_fundef, open_fundef_type,
    @tactics.first_assum(h => {
      let (l, _) = @basics.dest_conj(@kernel.concl(h))
      let (lhs, _) = @kernel.dest_eq(l)
      guard @kernel.type_of(lhs) == @term_syntax.parse_type("List[Ctypes_type]") else { raise Failure("expected the fundef type equality") }
      @tactics.strip_assume_tac(h)
    }), subst_vars(),
    unfold_ge, establish("cshmgen_senv_preserved", 1), establish("external_call_symbols_preserved", 2),
    establish("external_call_well_typed_gen", 1), @tactics.exists_tac(tm(result_return("(vres : Val)"))),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      stage("target external call", seq([@tactics.match_mp_tac(thm("smallstep_plus_one")), @tactics.match_mp_tac(steps[20]), asm_rw([])])),
      stage("match external return", seq([
        @tactics.match_mp_tac(match_rules[2]), @tactics.exists_tac(tm("(ce : Ctypes_composite_env)")),
        @tactics.first_assum(h => {
          let (hd, terms) = @basics.strip_comb(@kernel.concl(h))
          guard hd is Const("cshmgen_match_cont", _) else { raise Failure("expected a matching external call continuation") }
          @tactics.exists_tac(terms.unsafe_nth(3))
        }), asm_rw([]),
        @tactics.match_mp_tac(thm("ctyping_has_rettype_wt_val")),
        @tactics.first_assum(h => {
          let (l, _) = @kernel.dest_eq(@kernel.concl(h))
          let (hd, _) = @basics.strip_comb(l)
          guard hd is Const("ef_sig", _) else { raise Failure("expected the external signature equality") }
          @tactics.first_assum(typed => @tactics.match_accept_tac(@simp.rewrite_rule(@list.List([h,
            thm("ctypes_signature_of_type"), thm("sig_res"),
          ]))(typed)))
        }),
      ])),
    ])),
  ])
  let set_twice = @tactics.prove(tm(
    "∀ id : Positive, ∀ v : Val, ∀ le : Clight_temp_env, ptree_set(id, v, ptree_set(id, v, le)) == ptree_set(id, v, le)",
  ), seq([
    gens, @tactics.match_mp_tac(thm("ptree_extensionality")), gens, rw([thm("ptree_gsspec")]),
    @class.cond_cases_tac, asm_rw([]),
  ]))
  let restore_caller = seq([
    pop_cont,
    @tactics.first_assum(h => {
      let (head, args) = @basics.strip_comb(@kernel.concl(h))
      guard head is Const("cshmgen_match_cont", _) else { raise Failure("expected the caller continuation") }
      let (hd, k) = @basics.strip_comb(args.unsafe_nth(7))
      guard hd is Const("Csharpminor_Kcall", _) else { raise Failure("expected a target call continuation") }
      let id = @common.show(k.unsafe_nth(0))
      let f = @common.show(k.unsafe_nth(1))
      let te = @common.show(k.unsafe_nth(2))
      let le = @common.show(k.unsafe_nth(3))
      let cont = @common.show(k.unsafe_nth(4))
      let v = "(v' : Val)"
      let temps = "cminor_set_optvar(\{id}, \{v}, \{le})"
      let state_at = (s : String, k : String, e : String) => "Csharpminor_State(\{f}, \{s}, \{k}, \{te}, \{e}, (m' : Mem))"
      let (frame, fields) = @basics.strip_comb(k.unsafe_nth(4))
      let take = if frame is Const("Csharpminor_Kseq", _) {
        let set = @common.show(fields.unsafe_nth(0))
        let tail = @common.show(fields.unsafe_nth(1))
        let temp_id = @common.show(@kernel.rand(k.unsafe_nth(0)))
        let normalized = "ptree_set(\{temp_id}, \{v}, \{temps})"
        seq([
          @tactics.exists_tac(tm(state_at(skip, tail, normalized))),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            stage("target normalized return", compose_silent("smallstep_plus_left", state_at(skip, cont, temps), plain_step(21),
              compose_silent("smallstep_star_left", state_at(set, tail, temps), plain_step(0), seq([
                @tactics.match_mp_tac(thm("smallstep_star_one")), @tactics.match_mp_tac(steps[3]),
                rw([thm("cminor_set_optvar")]), cshmgen_match_conv(), rw([]),
                @tactics.first_assum(eval => {
                  let (bs, _) = @basics.strip_forall(@kernel.concl(eval))
                  guard bs.length() == 4 else { raise Failure("expected normalized result evaluation") }
                  let expr = @bool.specl(@list.List([v, te, "ptree_set(\{temp_id}, \{v}, \{le})", "(m' : Mem)"].map(tm)), eval)
                  @tactics.first_assum(wt => {
                    let need = @bool.mp(expr, wt)
                    let loaded = @tactics.prove(@basics.dest_imp(@kernel.concl(need)).0, rw([thm("ptree_gss")]))
                    @tactics.match_accept_tac(@bool.mp(need, loaded))
                  })
                }),
              ])))),
            stage("match normalized return", seq([rw([thm("cminor_set_optvar"), thm("clight_set_opttemp")]), cshmgen_match_conv(), rw([set_twice]), finish("cshmgen_match_states_skip", 4)])),
          ])),
        ])
      } else {
        seq([
          @tactics.exists_tac(tm(state_at(skip, cont, temps))),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            plus_step(21), seq([rw([opttemp]), finish("cshmgen_match_states_skip", 4)]),
          ])),
        ])
      }
      take
    }),
  ])
  let initial = seq([
    gens, rw([thm("clight_step2")]), strip,
    invert("clight_step", []),
    invert("cshmgen_match_states", state_inversions),
  ])
  lemma("cshmgen_transl_step",
    (
      $|∀ prog : Clight_program, ∀ tp : Csharpminor_program, cshmgen_match_prog(prog, tp) →
      $|(∀ s1 : Clight_state, ∀ t : List[Event], ∀ s2 : Clight_state, \{source} →
      $| (∀ t1 : Csharpminor_state, cshmgen_match_states(prog, tp, s1, t1) →
      $| (∃ t2 : Csharpminor_state, \{target} && cshmgen_match_states(prog, tp, s2, t2))))
    ),
    seq([
      @tactics.thenl(initial, @list.List([
        stage("assignment simulation", assignment), stage("temporary assignment simulation", set), stage("call simulation", call),
        stage("builtin simulation", builtin), stage("sequence simulation", sequence),
        stage("skip sequence", pop_seq("", 0)),
        stage("continue sequence", pop_seq("Csharpminor_Sexit((ncnt : Num))", 11)),
        stage("break sequence", pop_seq("Csharpminor_Sexit((nbrk : Num))", 11)),
        stage("ifthenelse simulation", conditional),
        stage("loop entry", loop_enter),
        stage("skip loop1", leave_loop1(1)), stage("continue loop1", leave_loop1(12)),
        stage("break loop1", leave_loop1(13)), stage("skip loop2", leave_loop2(false)),
        stage("break loop2", leave_loop2(true)),
        stage("return without a value", return_none), stage("return with a value", return_some), stage("skip at call return", skip_call),
        stage("switch entry", switch_enter), stage("skip switch", switch_leave(1)),
        stage("break switch", switch_leave(12)), stage("continue switch", switch_leave(13)),
        stage("label", label), stage("goto", goto),
        stage("internal function", internal_call), stage("external function", external_call),
        stage("return to caller", restore_caller),
      ])),
    ]))
}

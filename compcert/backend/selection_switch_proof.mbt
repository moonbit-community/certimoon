// Selectionproof.v, correctness of the recursive switch translation.
// See selection_switch.mbt for provenance and license.

///|
fn selection_switch_params() -> String {
  let binary = selection_switch_binary
  "∀ cmp_eq : \{binary}, ∀ cmp_ltu : \{binary}, ∀ sub : \{binary}, " +
    "∀ to_int : \{selection_switch_unary}, ∀ md : Int, ∀ rel : (Int, Val) -> Bool, " + selectop_ctx
}

///|
// Hypotheses of Section SEL_SWITCH, specialized to the current state.
fn selection_switch_hypotheses() -> String {
  let eval = selectop_eval
  let head = "∀ le : Cminorsel_letenv, ∀ a : Cminorsel_expr, ∀ v : Val, ∀ i : Int, "
  let fixed = "\{eval}a, v) → rel(i, v) → "
  let arg = head + "∀ n : Int, " + fixed + "int_of_num(0) <= n && n < md → "
  [
    arg + "\{eval}cmp_eq(a, n), val_of_bool(i == n))",
    arg + "\{eval}cmp_ltu(a, n), val_of_bool(i < n))",
    arg + "(∃ w : Val, \{eval}sub(a, n), w) && rel(zmod(i - n, md), w))",
    head + fixed + "(∃ w : Val, \{eval}to_int(a), w) && selection_rint(zmod(i, two_power_nat(32)), w))",
  ].map(s => "(" + s + ")").join(" && ")
}

///|
fn prove_selection_switch_rec() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let exit = @bool.conjuncts_rule(thm("cminorsel_eval_exitexpr_rules")).to_array()
  let variable = @bool.conjuncts_rule(thm("cminorsel_eval_expr_rules")).to_array()[5]
  let nonzero = @drule.match_mp(thm("integers_eq_false"))(thm("integers_one_not_zero"))
  let boolean = @tactics.prove(tm("∀ b : Bool, val_bool_of_val(val_of_bool(b), b)"), seq([
    gens, @tactics.thenl(@class.bool_cases_tac(tm("(b : Bool)")), @list.List(
      ["one", "zero"].map(n => {
        let word = tm("(integers_" + n + " : Word[32])")
        let rule = @bool.spec(word, thm("val_bool_of_val_rules"))
        seq([rw([thm("val_of_bool"), thm("vtrue"), thm("vfalse")]),
          @tactics.match_accept_tac(@simp.rewrite_rule(@list.List([thm("integers_eq_true"), nonzero]))(rule))])
      })
    )),
  ]))
  let test_eval = @tactics.prove(tm(cminorsel_eval_context + (
    #|∀ a : Cminorsel_expr, ∀ b : Bool,
    $|\{selectop_eval}a, val_of_bool(b)) →
    #|cminorsel_eval_condexpr(ge, sp, e, m, le, selection_condexpr_of_expr(a), b)
  )), seq([gens, @tactics.disch_then(h => {
    let run = @drule.match_mp(thm("selection_eval_condexpr_of_expr"))(h)
    @tactics.match_accept_tac(@drule.match_mp(run)(@bool.spec(tm("(b : Bool)"), boolean)))
  })]))
  let top = @tactics.prove(tm(cminorsel_eval_context +
    "∀ w : Val, cminorsel_eval_expr(ge, sp, e, m, CONS(w, le), CminorSel_Eletvar(0), w)"),
    seq([gens, @tactics.match_mp_tac(variable), rw([thm("list_nth_z")])]))
  let nth_suc = @tactics.prove(tm((
    #|∀ a : Val, ∀ le : List[Val], ∀ n : Num,
    #|  list_nth_z(CONS(a, le), int_of_num(SUC(n))) == list_nth_z(le, int_of_num(n))
  )), seq([
    rw([thm("list_nth_z"), @int.thm("INT_OF_NUM_EQ"), @nums.thm("NOT_SUC")]),
    rw([@equal.gsym(@int.thm("INT_OF_NUM_SUC")), @int.arith_rule(tm("∀ x : Int, ∀ y : Int, x + y - y == x"))]),
  ]))
  let base = seq([
    rw([@ind_types.injectivity("option")]), gens, @tactics.disch_tac, @tactics.disch_tac,
    subst_vars(), rw([exit[0]]),
  ])
  let inputs = seq([gens, @tactics.strip_tac, gens, @tactics.strip_tac, @tactics.disch_tac])
  let pivot = (cmp : @kernel.Thm) => seq([
    inputs, @tactics.disch_then(h => {
      let (b, _) = @class.dest_cond(@equal.lhs(@kernel.concl(h)))
      seq([
        @tactics.match_mp_tac(exit[2]), @tactics.exists_tac(b),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([@tactics.match_mp_tac(test_eval), op_meson([cmp, variable])]),
          seq([@tactics.mp_tac(h), @class.cond_cases_tac, rw([@ind_types.injectivity("option")]),
            @tactics.disch_tac, subst_vars(), rw([exit[0]]), op_meson([])]),
        ])),
      ])
    }),
  ])
  let sel = "selection_sel_switch(cmp_eq, cmp_ltu, sub, to_int, arg, t)"
  lemma("selection_sel_switch_correct_rec", selection_switch_params() +
    "(" + selection_switch_hypotheses() + ") → (" + (
    #|∀ varg : Val, ∀ i : Int, ∀ x : Num, rel(i, varg) →
    #|  (∀ t : Switch_comptree, ∀ arg : Num, ∀ le : Cminorsel_letenv,
    #|    switch_wf_comptree(md, t) → list_nth_z(le, int_of_num(arg)) == SOME(varg) →
    #|    switch_comptree_match(md, i, t) == SOME(x) →
    $|    cminorsel_eval_exitexpr(ge, sp, e, m, le, \{sel}, x)))
  ), seq([
    gens, @tactics.disch_then(h => {
      let ops = @bool.conjuncts_rule(h).to_array()
      // The offset is bound once. Its value is at index zero, and the
      // original switch argument moves to SUC(arg) in the fallback.
      let offset = tm("(a0 : Int)")
      let flatten = @simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))
      let subtract = @bool.specl(@list.List([
        tm("(le : Cminorsel_letenv)"), tm("CminorSel_Eletvar((arg : Num))"),
        tm("(varg : Val)"), tm("(i : Int)"), offset,
      ]), flatten(ops[2]))
      let table = seq([
        inputs, @tactics.disch_then(hmatch => {
          let (b, _) = @class.dest_cond(@equal.lhs(@kernel.concl(hmatch)))
          let lookup = @tactics.choose_then(h => {
            let (run, value) = @bool.conj_pair(h)
            let w = @kernel.rand(@kernel.concl(run))
            let head = @bool.specl(@list.List([
              tm("(ge : Cminorsel_genv)"), tm("(sp : Val)"), tm("(e : Cminor_env)"), tm("(m : Mem)"),
              tm("(le : Cminorsel_letenv)"), w,
            ]), top)
            let low = @drule.match_mp(@drule.match_mp(ops[3])(head))(value)
            let inside = seq([
              @tactics.strip_assume_tac(@simp.rewrite_rule(@list.List([thm("selection_rint")]))(low)),
              subst_vars(), rw([]), @tactics.match_mp_tac(exit[1]), op_meson([]),
            ])
            let outside = seq([rw([]), op_meson([nth_suc])])
            seq([
              @tactics.match_mp_tac(exit[3]), @tactics.exists_tac(w),
              @tactics.thenl(@tactics.conj_tac, @list.List([
                @tactics.accept_tac(run), @tactics.match_mp_tac(exit[2]),
              ])),
              @tactics.exists_tac(b), @tactics.thenl(@tactics.conj_tac, @list.List([
                seq([@tactics.match_mp_tac(test_eval), op_meson([ops[1], value, head])]),
                seq([@tactics.mp_tac(hmatch), @tactics.thenl(@class.cond_cases_tac, @list.List([
                  seq([@tactics.disch_tac, inside]), seq([@tactics.disch_tac, outside]),
                ]))]),
              ])),
            ])
          })
          seq([@tactics.subgoal_then(@basics.dest_imp(@kernel.concl(subtract)).0,
            hsub => lookup(@bool.mp(subtract, hsub))), op_meson([variable])])
        }),
      ])
      seq([
        gens, @tactics.disch_tac, @tactics.match_mp_tac(thm("switch_comptree_induct")),
        rw([thm("selection_sel_switch"), thm("switch_comptree_match"), thm("switch_wf_comptree")]),
        @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
          base, pivot(ops[0]), pivot(ops[1]), table,
        ])),
      ])
    }),
  ]))
}

///|
fn prove_selection_switch_validated() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let bind = @bool.conjuncts_rule(thm("cminorsel_eval_exitexpr_rules")).to_array()[3]
  let sel = "selection_sel_switch(cmp_eq, cmp_ltu, sub, to_int, 0, t)"
  lemma("selection_sel_switch_correct", selection_switch_params() +
    "(" + selection_switch_hypotheses() + ") → (" + (
    #|∀ dfl : Num, ∀ cases : Switch_table, ∀ arg : Cminorsel_expr, ∀ varg : Val, ∀ i : Int,
    #|∀ t : Switch_comptree, ∀ le : Cminorsel_letenv, switch_validate_switch(md, dfl, cases, t) →
    $|\{selectop_eval}arg, varg) → rel(i, varg) → int_of_num(0) <= i && i < md →
    $|cminorsel_eval_exitexpr(ge, sp, e, m, le, CminorSel_XElet(arg, \{sel}), switch_target(i, dfl, cases)))
  ), seq([
    gens, @tactics.disch_then(h => {
      let rec_rule = @drule.match_mp(thm("selection_sel_switch_correct_rec"))(h)
      seq([
        gens, @tactics.disch_then(v => {
          let validated = @drule.match_mp(thm("switch_validate_switch_correct"))(v)
          @tactics.strip_assume_tac(@simp.rewrite_rule(@list.List([thm("switch_table_tree_agree")]))(validated))
        }),
        @tactics.disch_tac, @tactics.disch_then(rel => seq([
          @tactics.disch_tac, @tactics.match_mp_tac(bind),
          @tactics.exists_tac(@common.tm("(varg : Val)")), @simp.asm_rewrite_tac(@list.List([])),
          @tactics.match_mp_tac(@simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))(
            @drule.match_mp(rec_rule)(rel))),
          rw([thm("list_nth_z")]), op_meson([]),
        ])),
      ])
    }),
  ]))
}

///|
// Only the Vlong input case of SplitLongproof.eval_lowlong is needed here.
fn prove_selection_switch_lowlong() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let lo = @tactics.prove(@common.tm((
    #|∀ x : Val, ∀ y : Val, ∀ n : Word[64],
    #|  val_longofwords(x, y) == Vlong(n) → y == Vint(int64_loword(n))
  )), seq([
    gens, cases_on("x", "Val", "val"), cases_on("y", "Val", "val"),
    rw([thm("val_longofwords"), @ind_types.distinctness("val"), @ind_types.injectivity("val")]),
    @tactics.disch_tac, subst_vars(), rw([thm("int64_lo_ofwords")]),
  ]))
  let rules = selectop_eval_rules()
  let folded = seq([rw(rules), @tactics.strip_tac, op_meson([lo])])
  let plain = seq([@tactics.disch_tac, rw(rules), @tactics.exists_tac(@common.tm("Vlong((n : Word[64]))")),
    @simp.asm_rewrite_tac(@list.List([thm("val_loword")]))])
  lemma("selection_switch_eval_lowlong", cminorsel_eval_context + (
    #|∀ a : Cminorsel_expr, ∀ n : Word[64],
    $|\{selectop_eval}a, Vlong(n)) → \{selectop_eval}selection_switch_lowlong(a), Vint(int64_loword(n)))
  ), seq([gens, rw([thm("selection_switch_lowlong")]), selectop_match([folded, plain])]))
}

///|
// The backend has native long operations. Its binary selector already
// handles both widths and comparisons, with the usual lessdef conclusion.
// Here each operation returns a defined value, making that result exact.
fn prove_selection_switch_width(long : Bool) -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let (width, name, suffix) = if long { (64, "long", "l") } else { (32, "int", "") }
  let dim = @words.thm("DIMINDEX_\{width}")
  let mod = "two_power_nat(\{width})"
  let ty = "Word[\{width}]"
  let rel = "selection_r" + name
  let sel = "selection_sel_switch_" + name
  let ge = ["(ge : Cminorsel_genv)", "(sp : Val)", "(e : Cminor_env)", "(m : Mem)"]
  let le = "(le : Cminorsel_letenv)"
  let ops = selection_switch_ops(long)
  let generic = @bool.specl(@list.List((ops + [mod, rel] + ge).map(tm)), thm("selection_sel_switch_correct"))
  let k = "(k : \{ty})"
  let arg = "V\{name}(\{k})"
  let literal = "integers_repr((n : Int))"
  let const_expr = if long { "selectlong_longconst(\{literal})" } else {
    "CminorSel_Eop(Ointconst(\{literal}), CminorSel_Enil)"
  }
  let repr = @tactics.prove(tm((
    $|∀ n : Int, int_of_num(0) <= n && n < \{mod} → (integers_unsigned((integers_repr(n) : \{ty})) == n)
  )), seq([gens, @tactics.disch_then(h => seq([
    @tactics.match_mp_tac(thm("integers_unsigned_repr")), rw([dim]), @tactics.mp_tac(h), @int.int_arith_tac,
  ]))]))
  let input = seq([
    gens, @tactics.disch_tac, @tactics.disch_then(h =>
      @tactics.x_choose_then(tm(k))(@tactics.strip_assume_tac)(@simp.rewrite_rule(@list.List([thm(rel)]))(h))),
    subst_vars(),
  ])
  let word = seq([input, @tactics.disch_then(h => @tactics.assume_tac(@drule.match_mp(repr)(h)))])
  let defined = @tactics.prove(tm("∀ b : Bool, !(val_of_bool(b) == Vundef)"), seq([
    gens, rw([thm("val_of_bool")]), @class.cond_cases_tac, rw([thm("vtrue"), thm("vfalse"), @ind_types.distinctness("val")]),
  ]))
  let of_some = @tactics.prove(tm("∀ b : Bool, val_of_optbool(SOME(b)) == val_of_bool(b)"),
    rw([thm("val_of_optbool"), thm("val_of_bool")]))
  let binary = (op : String, result : String) => {
    let args = ge + [le, "F", "Cminor_O" + op, "(a : Cminorsel_expr)", const_expr,
      arg, "V\{name}(\{literal})", result]
    let step = @bool.specl(@list.List(args.map(tm)), thm("selection_eval_sel_binop"))
    seq([
      @tactics.mp_tac(step),
      @simp.asm_rewrite_tac(@list.List(selectop_eval_rules() + [
        thm("selection_sel_binop"), thm("selectlong_eval_longconst"), thm("cminor_eval_binop"),
        thm("val_sub" + suffix), thm("val_cmp" + suffix), thm("val_cmp" + suffix + "_bool"),
        thm("val_cmp" + suffix + "u"), thm("val_cmp" + suffix + "u_bool"), of_some,
        thm("option_map"), thm("integers_cmp"), thm("integers_cmpu"), thm("integers_eq"),
        thm("integers_ltu"), thm("val_lessdef_iff"), defined, @ind_types.distinctness("val"),
      ])),
      @tactics.strip_tac, subst_vars(), @simp.asm_rewrite_tac(@list.List([])),
    ])
  }
  let eq = binary("cmp" + suffix + "(Ceq)", "val_of_bool(integers_unsigned(\{k}) == (n : Int))")
  let lt = binary("cmp" + suffix + "u(Clt)", "val_of_bool(integers_unsigned(\{k}) < (n : Int))")
  let diff = "integers_sub(\{k}, \{literal})"
  let w = "V\{name}(\{diff})"
  let sub = seq([
    word, @tactics.exists_tac(tm(w)), @tactics.thenl(@tactics.conj_tac, @list.List([
      binary("sub" + suffix, w),
      seq([rw([thm(rel)]), @tactics.exists_tac(tm(diff)),
        @simp.asm_rewrite_tac(@list.List([thm("integers_sub")])), rw([thm("integers_unsigned_repr_eq"), dim])]),
    ])),
  ])
  let lo = if long { "int64_loword(\{k})" } else { k }
  let low = seq([
    input, @tactics.exists_tac(tm("Vint(\{lo})")), @tactics.thenl(@tactics.conj_tac, @list.List([
      op_meson([thm("selection_switch_eval_lowlong")]),
      seq([rw([thm("selection_rint")]), @tactics.exists_tac(tm("(integers_repr(integers_unsigned(\{k})) : Word[32])")),
        rw([thm("int64_loword"), thm("integers_unsigned_repr_eq"), @words.thm("DIMINDEX_32")]), rw([thm("integers_repr_unsigned")])]),
    ])),
  ])
  let sound = @tactics.prove(@basics.dest_imp(@kernel.concl(generic)).0, seq([
    rw([]), @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
      seq([word, eq]), seq([word, lt]), sub, low,
    ])),
  ]))
  let i = "(i : \{ty})"
  let args = ["(dfl : Num)", "(cases : Switch_table)", "(arg : Cminorsel_expr)", "V\{name}(\{i})",
    "integers_unsigned(\{i})", "(t : Switch_comptree)", le]
  let result = @bool.specl(@list.List(args.map(tm)), @bool.mp(generic, sound))
  let intro = @tactics.prove(tm("\{rel}(integers_unsigned(\{i}), V\{name}(\{i}))"),
    seq([rw([thm(rel)]), @tactics.exists_tac(tm(i)), rw([])]))
  let range = @simp.rewrite_rule(@list.List([dim]))(@bool.ispec(tm(i), thm("integers_unsigned_range")))
  lemma(sel + "_correct", cminorsel_eval_context + (
    $|∀ dfl : Num, ∀ cases : Switch_table, ∀ arg : Cminorsel_expr, ∀ i : \{ty}, ∀ t : Switch_comptree,
    $|switch_validate_switch(\{mod}, dfl, cases, t) → \{selectop_eval}arg, V\{name}(i)) →
    $|  cminorsel_eval_exitexpr(ge, sp, e, m, le, CminorSel_XElet(arg, \{sel}(0, t)),
    #|    switch_target(integers_unsigned(i), dfl, cases))
  ), seq([
    gens, rw([thm(sel)]), @tactics.match_accept_tac(@simp.rewrite_rule(@list.List([intro, range]))(result)),
  ]))
}

///|
fn prove_selection_switch() -> Unit raise {
  prove_selection_switch_rec()
  prove_selection_switch_validated()
  prove_selection_switch_lowlong()
  prove_selection_switch_width(false)
  prove_selection_switch_width(true)
}

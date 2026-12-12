// SelectOpproof.v and SelectLongproof.v, composition of immediate shifts.
// See selectop.mbt and selectlong.mbt for the licenses.

///|
fn prove_selectop_shift_composition() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let counts = "∀ k : Word[32], ∀ n : Word[32], "
  let width = [
    @words.thm("DIMINDEX_32"), @words.thm("DIMINDEX_64"), thm("two_power_nat_two_p"), thm("two_p_num"),
  ]
  let reduce = seq([
    rw(width), @tactics.conv_tac(@calc_num.num_reduce_conv), @tactics.conv_tac(@int.int_reduce_conv),
  ])
  // RV64 operations still take 32-bit shift counts. Widening the count
  // preserves its unsigned value, including for out-of-range counts.
  let widen = @tactics.prove(tm((
    #|∀ k : Word[32], integers_unsigned((integers_repr(integers_unsigned(k)) : Word[64])) == integers_unsigned(k)
  )), seq([
    gens, @tactics.match_mp_tac(thm("integers_unsigned_repr")),
    @tactics.mp_tac(@bool.ispec(tm("(k : Word[32])"), thm("integers_unsigned_range"))),
    reduce, @int.int_arith_tac,
  ]))
  let wide = @tactics.prove(tm("integers_unsigned(int64_iwordsize') == int_of_num(64)"),
    seq([rw([thm("int64_iwordsize'")]), @tactics.match_mp_tac(thm("integers_unsigned_repr")), reduce]))
  let add = [thm("integers_add_word"), @words.thm("VAL_WORD_ADD_CASES")]
  for long in [false, true] {
    let (prefix, _, word, _, _) = selectop_width(long)
    let limit = if long { "int64_iwordsize'" } else { "integers_iwordsize" }
    let small = "integers_ltu(k, \{limit}) → integers_ltu(n, \{limit}) → "
    let sum = @tactics.prove(tm(counts + small + "val(integers_add(n, k)) == val(k) + val(n)"), seq([
      gens, rw([thm("integers_ltu"), wide, thm("integers_unsigned_repr_wordsize")] + add),
      rw([thm("integers_unsigned"), @int.thm("INT_OF_NUM_LT"), @words.thm("DIMINDEX_32")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv), @class.cond_cases_tac,
      @tactics.pop_assum(h => @tactics.mp_tac(h)), @int.arith_tac,
    ]))
    for (narrow, wide_name, word_op) in selectop_shifts {
      let (name, shift, _) = selectop_shift_ops(long, narrow, wide_name)
      let bridge = thm("integers_" + narrow + "_word")
      let word_shift = if long {
        let same = @tactics.prove(tm((
          $|∀ x : Word[64], ∀ k : Word[32], \{shift}(x, k) ==
          $|  integers_\{narrow}(x, integers_repr(integers_unsigned(k)))
        )), rw([thm(shift), thm("integers_" + narrow), widen]))
        let val_widen = @simp.rewrite_rule(@list.List([thm("integers_unsigned"), @int.thm("INT_OF_NUM_EQ")]))(widen)
        @simp.rewrite_rule(@list.List([bridge, thm("integers_unsigned"), val_widen]))(same)
      } else { bridge }
      let compose = @tactics.prove(tm("∀ x : \{word}, " + counts + small +
        "\{shift}(\{shift}(x, k), n) == \{shift}(x, integers_add(n, k))"), seq([
        gens, @tactics.disch_tac, @tactics.disch_tac,
        @simp.asm_simp_tac(@list.List([word_shift, @words.thm("WORD_" + word_op + "_COMPOSE"), sum])),
      ]))
      let sem = "val_" + name
      // The inner count might itself be out of range. In that case
      // the original expression yields Vundef, so lessdef still holds.
      lemma(prefix + name + "_combine", "∀ x : Val, " + counts + (
        $|integers_ltu(integers_add(n, k), \{limit}) →
        $|  val_lessdef(\{sem}(\{sem}(x, Vint(k)), Vint(n)), \{sem}(x, Vint(integers_add(n, k))))
      ), seq([
        gens, @tactics.disch_tac, cases_on("x", "Val", "val"),
        @simp.asm_rewrite_tac(@list.List([thm(sem), thm("val_lessdef_iff")])),
        @tactics.repeat_tac(@class.cond_cases_tac),
        @simp.asm_simp_tac(@list.List([thm(sem), compose])), @class.cond_cases_tac, rw([]),
      ]))
    }
  }
}

///|
fn prove_selectop_shifts() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let unary = thm("selectop_unary_constructor_sound")
  let binary = thm("selectop_binary_constructor_sound")
  let eval = selectop_eval_rules()
  let asm_rw = (rules : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(rules))
  let direct = seq([@tactics.disch_tac, selectop_exact(), rw(eval), op_meson([])])
  for long in [false, true] {
    let (prefix, _, _, _, _) = selectop_width(long)
    for (narrow, wide, _) in selectop_shifts {
      let (name, shift, _) = selectop_shift_ops(long, narrow, wide)
      let imm = prefix + name + "imm"
      let value = "val_" + name
      let sem = thm(value)
      let result = "\{value}((x : Val), Vint((n : Word[32])))"
      let zero = seq([
        subst_vars(), @tactics.disch_tac, @tactics.exists_tac(tm("(x : Val)")), asm_rw([]),
        cases_on("x", "Val", "val"), rw([sem, thm(shift + "_zero"), thm("val_lessdef_iff")]),
        @class.cond_cases_tac, rw([]),
      ])
      let constant = seq([
        rw(eval), @tactics.disch_tac, subst_vars(), selectop_exact(), asm_rw([sem]),
      ])
      let plain = seq([@tactics.disch_tac, selectop_eop(result, "[(x : Val)]", [])])
      let combine = seq([
        rw(eval), @tactics.strip_tac, subst_vars(),
        @tactics.exists_tac(tm("\{value}((x' : Val), Vint(integers_add(n, k)))")),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          op_meson([]), seq([@tactics.match_mp_tac(thm(prefix + name + "_combine")), asm_rw([])]),
        ])),
      ])
      let nested = @tactics.thenl(@class.cond_cases_tac, @list.List([combine, plain]))
      let small = selectop_match([constant, nested, plain])
      lemma(prefix + "eval_" + name + "imm", selectop_ctx + (
        $|∀ n : Word[32], selectop_unary_constructor_sound(ge, sp, e, m,
        $|  (a : Cminorsel_expr) => \{imm}(a, n), (x : Val) => \{value}(x, Vint(n)))
      ), seq([
        rw([unary, thm(imm)]), gens, @tactics.thenl(@class.cond_cases_tac, @list.List([
          zero, @tactics.thenl(@class.cond_cases_tac, @list.List([small, direct])),
        ])),
      ]))
      let immediate = @simp.rewrite_rule(@list.List([unary]))(thm(prefix + "eval_" + name + "imm"))
      lemma(prefix + "eval_" + name, selectop_ctx +
        "selectop_binary_constructor_sound(ge, sp, e, m, \{prefix}\{name}, \{value})", seq([
        rw([binary, thm(prefix + name)]), gens, selectop_match([
          seq([rw(eval), @tactics.disch_tac, @tactics.disch_tac, subst_vars(),
            @tactics.match_mp_tac(immediate), asm_rw([])]),
          seq([@tactics.disch_tac, direct]),
        ]),
      ]))
    }
  }
}

///|
fn prove_selectop_shrx() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let eval = selectop_eval
  let width = @tactics.prove(@common.tm("int_of_num(dimindex((UNIV : (32) -> Bool))) > int_of_num(1)"),
    seq([rw([@words.thm("DIMINDEX_32")]), @int.int_arith_tac]))
  for (prefix, op, shift) in [
    ("selectop_", "shrx", @drule.match_mp(thm("integers_shrx_zero"))(width)),
    ("selectlong_", "shrxl", thm("int64_shrx'_zero")),
  ] {
    let zero = @tactics.prove(@common.tm((
      $|∀ x : Val, ∀ z : Val, val_\{op}(x, Vint(integers_zero)) == SOME(z) → x == z
    )), seq([
      gens, cases_on("x", "Val", "val"),
      rw([thm("val_" + op), shift, @ind_types.distinctness("option")]),
      @class.cond_cases_tac, rw([@ind_types.injectivity("option"), @ind_types.distinctness("option")]),
    ]))
    let imm = prefix + op + "imm"
    lemma(prefix + "eval_" + op + "imm", cminorsel_eval_context + (
      $|∀ a : Cminorsel_expr, ∀ n : Word[32], ∀ x : Val, ∀ z : Val,
      $|\{eval}a, x) → val_\{op}(x, Vint(n)) == SOME(z) →
      $|  (∃ v : Val, \{eval}\{imm}(a, n), v) && val_lessdef(z, v))
    ), seq([
      gens, rw([thm(imm)]), @tactics.thenl(@class.cond_cases_tac, @list.List([
        seq([subst_vars(), @tactics.disch_tac, @tactics.disch_tac, selectop_exact(), op_meson([zero])]),
        seq([@tactics.disch_tac, @tactics.disch_tac, selectop_exact(), rw(selectop_eval_rules()), op_meson([])]),
      ])),
    ]))
  }
}

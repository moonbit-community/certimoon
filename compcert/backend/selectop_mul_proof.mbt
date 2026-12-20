// SelectOpproof.v and SelectLongproof.v, multiplication by a constant.
// See selectop.mbt and selectlong.mbt for the licenses.

///|
/// Compose the value approximations of the two operands with the one
/// supplied by the selected addition (or addition by an immediate).
fn selectop_mul_sum(
  add : String,
  left : @kernel.Thm,
  right : @kernel.Thm,
  result : @kernel.Thm,
  finish : (@kernel.Thm) -> @kernel.Thm raise,
) -> @tactics.Tactic raise {
  let mp = @drule.match_mp
  let terms = mp(mp(thm(add + "_lessdef"))(left))(right)
  @tactics.choose_then(h => {
    let value = mp(mp(thm("lessdef_trans"))(terms))(@bool.conjunct2(h))
    let evaluation = finish(@bool.conjunct1(h))
    seq([
      @tactics.exists_tac(@kernel.rand(@kernel.concl(value))),
      @tactics.accept_tac(@bool.conj(evaluation, value)),
    ])
  })(result)
}

///|
/// Both shifts read the value bound at index zero. Neither the input
/// expression nor any free let variable in it moves under the binding.
fn prove_selectop_mul_shifts() -> Unit raise {
  let tm = @common.tm
  let mp = @drule.match_mp
  let rules = @bool.conjuncts_rule(thm("cminorsel_eval_expr_rules")).to_array()
  let local_arg = "CminorSel_Eletvar(0)"
  let read = @tactics.prove(tm((
    #|cminorsel_eval_expr((ge : Cminorsel_genv), (sp : Val), (e : Cminor_env), (m : Mem),
    $|  CONS((x : Val), (le : Cminorsel_letenv)), \{local_arg}, x)
  )), seq([@tactics.match_mp_tac(rules[5]), rw([thm("list_nth_z")])]))
  let unary = @simp.rewrite_rule(@list.List([thm("selectop_unary_constructor_sound")]))
  let binary = @simp.rewrite_rule(@list.List([thm("selectop_binary_constructor_sound")]))
  for long in [false, true] {
    let (prefix, suffix, _, _, _) = selectop_width(long)
    let add = "add" + suffix
    let shl = "shl" + suffix
    let sum = binary(thm(prefix + "eval_" + add))
    let shift = mp(unary(thm(prefix + "eval_" + shl + "imm")))(read)
    let first = @bool.spec(tm("(i : Word[32])"), shift)
    let second = @bool.spec(tm("(j : Word[32])"), shift)
    let arg = (i : String) => "\{prefix}\{shl}imm(\{local_arg}, \{i})"
    let body = "\{prefix}\{add}(\{arg("i")}, \{arg("j")})"
    let eval = selectop_eval
    lemma(prefix + "eval_mul" + suffix + "_shifts", cminorsel_eval_context + (
      #|∀ a : Cminorsel_expr, ∀ x : Val, ∀ i : Word[32], ∀ j : Word[32],
      $|\{eval}a, x) → (∃ v : Val, \{eval}CminorSel_Elet(a, \{body}), v) &&
      $|  val_lessdef(val_\{add}(val_\{shl}(x, Vint(i)), val_\{shl}(x, Vint(j))), v))
    ), seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(input => @tactics.x_choose_then(tm("(u1 : Val)"))(h1 =>
        @tactics.x_choose_then(tm("(u2 : Val)"))(h2 => {
          let result = mp(mp(sum)(@bool.conjunct1(h1)))(@bool.conjunct1(h2))
          selectop_mul_sum(add, @bool.conjunct2(h1), @bool.conjunct2(h2), result,
            h => mp(rules[4])(@bool.conj(input, h)))
        })(second))(first)),
    ]))
  }
}

///|
fn prove_selectop_mulimm_base() -> Unit raise {
  let tm = @common.tm
  let unary = thm("selectop_unary_constructor_sound")
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let discard = @tactics.disch_then(_ => @tactics.all_tac)
  for long in [false, true] {
    let (prefix, suffix, word, ctor, _) = selectop_width(long)
    let (shl, _, bound) = selectop_shift_ops(long, "shl", "shll")
    let bits = if long { "int64_one_bits'" } else { "integers_one_bits" }
    let value = if long { "int64_int_of_one_bits'" } else { "integers_int_of_one_bits" }
    let mul = "mul" + suffix
    let name = prefix + mul
    let n = tm("(n : \{word})")
    let shift = @simp.rewrite_rule(@list.List([unary]))(thm(prefix + "eval_" + shl + "imm"))
    // Specialize the range and reconstruction properties to the same
    // list before splitting it into the one-, two- and other-bit cases.
    let small = (i : String) => "integers_ltu((\{i} : Word[32]), \{bound})"
    let apply = (counts : String, law : String, eval : @kernel.Thm) => seq([
      rw([thm(value), thm("integers_add_zero"), @lists.thm("MEM")]),
      @tactics.disch_tac, @tactics.disch_tac, subst_vars(),
      @tactics.thenl(@tactics.subgoal_then(tm(counts), h =>
        rw([@drule.match_mp(thm(name + law))(h)])), @list.List([
        op_meson([]), seq([@tactics.match_mp_tac(eval), op_meson([])]),
      ])),
    ])
    let single = apply(small("i"), "_shift", shift)
    let pair = apply(small("i") + " && " + small("j"), "_shifts", thm(prefix + "eval_" + mul + "_shifts"))
    let k = tm("\{ctor}((n : \{word}))")
    let x = tm("(x : Val)")
    let plain = seq([
      discard, discard, selectop_exact(), rw([thm("selectlong_longconst")] + selectop_eval_rules()),
      @tactics.exists_tac(if long { x } else { k }), @tactics.exists_tac(if long { k } else { x }),
      @simp.asm_rewrite_tac(@list.List([thm(name + "_const")])),
    ])
    lemma(prefix + "eval_" + mul + "imm_base", selectop_ctx + (
      $|∀ n : \{word}, selectop_unary_constructor_sound(ge, sp, e, m,
      $|  \{name}imm_base(n), (x : Val) => val_\{mul}(x, \{ctor}(n)))
    ), seq([
      rw([unary, thm(name + "imm_base")]), gens, @tactics.disch_tac,
      @tactics.mp_tac(@bool.ispec(n, thm(bits + "_decomp"))),
      @tactics.mp_tac(@bool.ispec(n, thm(bits + "_range"))),
      @tactics.spec_tac(tm("\{bits}((n : \{word}))"), tm("(l : List[Word[32]])")),
      @tactics.gen_tac, selectop_match([single, pair, plain]),
    ]))
  }
}

///|
fn prove_selectop_mul() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let eval = selectop_eval_rules()
  let unary = thm("selectop_unary_constructor_sound")
  let unfold = @simp.rewrite_rule(@list.List([unary]))
  let binary = thm("selectop_binary_constructor_sound")
  let mp = @drule.match_mp
  let cond = (yes : @tactics.Tactic, no : @tactics.Tactic) =>
    @tactics.thenl(@class.cond_cases_tac, @list.List([yes, no]))
  for long in [false, true] {
    let (prefix, suffix, word, ctor, _) = selectop_width(long)
    let mul = "mul" + suffix
    let add = "add" + suffix
    let name = prefix + mul
    let sem = thm("val_" + mul)
    let base = unfold(thm(prefix + "eval_" + mul + "imm_base"))
    let addimm = unfold(thm(prefix + "eval_" + add + "imm"))
    let zero = seq([
      subst_vars(), @tactics.disch_tac, @tactics.exists_tac(tm("\{ctor}(integers_zero)")),
      rw(eval), cases_on("x", "Val", "val"), rw([sem, thm("integers_mul_zero"), thm("val_lessdef_iff")]),
    ])
    let one = seq([
      subst_vars(), @tactics.disch_tac, @tactics.exists_tac(tm("(x : Val)")), @simp.asm_rewrite_tac(@list.List([])),
      cases_on("x", "Val", "val"), rw([sem, thm("integers_mul_one"), thm("val_lessdef_iff")]),
    ])
    let constant = seq([
      rw(eval), @tactics.disch_tac, subst_vars(), selectop_exact(), rw([sem, thm("integers_mul_commut")]),
    ])
    let n = tm("(n : \{word})")
    let k = tm("integers_mul((n : \{word}), (k : \{word}))")
    let same = @bool.spec(tm("\{ctor}(integers_mul(n, k))"), @bool.conjunct1(thm("val_lessdef_rules")))
    let nested = seq([
      rw(eval), @tactics.disch_then(@tactics.choose_then(h => seq([
        @tactics.subst1_tac(@equal.sym(@bool.conjunct2(h))), rw([thm(name + "_offset")]),
        @tactics.x_choose_then(tm("(u : Val)"))(prod => {
          let result = @bool.spec(k, mp(addimm)(@bool.conjunct1(prod)))
          selectop_mul_sum(add, @bool.conjunct2(prod), same, result, h => h)
        })(@bool.spec(n, mp(base)(@bool.conjunct1(h)))),
      ]))),
    ])
    let plain = @tactics.match_accept_tac(base)
    lemma(prefix + "eval_" + mul + "imm", selectop_ctx + (
      $|∀ n : \{word}, selectop_unary_constructor_sound(ge, sp, e, m,
      $|  \{name}imm(n), (x : Val) => val_\{mul}(x, \{ctor}(n)))
    ), seq([
      rw([unary, thm(name + "imm")]), gens, cond(zero, cond(one, selectop_match([constant, nested, plain]))),
    ]))
    let imm = unfold(thm(prefix + "eval_" + mul + "imm"))
    let apply = seq([@tactics.match_mp_tac(imm), op_meson([])])
    let inputs = seq([rw(eval), @tactics.disch_tac, @tactics.disch_tac, subst_vars()])
    lemma(prefix + "eval_" + mul, selectop_ctx +
      "selectop_binary_constructor_sound(ge, sp, e, m, \{name}, val_\{mul})", seq([
      rw([binary, thm(name)]), gens, selectop_match([
        seq([inputs, rw([thm(name + "_const")]), apply]), seq([inputs, apply]),
        seq([inputs, selectop_exact(), rw(eval), op_meson([])]),
      ]),
    ]))
  }
}

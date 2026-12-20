// SelectOpproof.v and SelectLongproof.v, integer comparisons.
// See selectop.mbt and selectlong.mbt.

///|
fn prove_selectlong_comparisons() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let eval = selectop_eval
  let ok = @tactics.prove(@common.tm((
    #|∀ ob : Option[Bool], ∀ v : Val, option_map(val_of_bool, ob) == SOME(v) → val_of_optbool(ob) == v
  )), seq([
    gens, cases_on("ob", "Option[Bool]", "option"), rw([thm("option_map"), thm("val_of_bool"),
      thm("val_of_optbool"), @ind_types.distinctness("option"), @ind_types.injectivity("option")]),
  ]))
  let rules = selectop_eval_rules()
  for u in ["", "u"] {
    let name = "cmpl" + u
    let ptr = if u == "" { "" } else { "mem_valid_pointer(m), " }
    let sem = "val_" + name
    let inputs = seq([
      rw(rules + [thm(sem)]), @tactics.disch_tac, @tactics.disch_tac, subst_vars(),
      @tactics.disch_then(h => @tactics.subst1_tac(@equal.sym(@drule.match_mp(ok)(h)))),
    ])
    let both = seq([
      inputs, rw([thm(sem + "_bool"), thm("val_of_optbool"), thm("vtrue"), thm("vfalse")]),
      @class.cond_cases_tac, rw([]),
    ])
    let operation = seq([
      inputs, rw([thm("eval_condition"), thm("swap_" + name + "_bool")]), op_meson([]),
    ])
    lemma("selectlong_eval_" + name, cminorsel_eval_context + (
      #|∀ c : Comparison, ∀ a : Cminorsel_expr, ∀ x : Val, ∀ b : Cminorsel_expr, ∀ y : Val, ∀ v : Val,
      $|\{eval}a, x) → \{eval}b, y) → \{sem}(\{ptr}c, x, y) == SOME(v) →
      $|  \{eval}selectlong_\{name}(c, a, b), v)
    ), seq([
      gens, rw([thm("selectlong_" + name)]), selectop_match([both, operation, operation, operation]),
    ]))
  }
}

///|
/// Equality and disequality on a comparison result test a Boolean value
/// encoded as an integer. An undefined comparison gives Vundef. In that
/// case a constant result for n outside {0, 1} is also permitted.
fn selectop_compare_bool(u : String, eq : Bool) -> @kernel.Thm raise {
  let tm = @common.tm
  let ptr = if u == "" { "" } else { "mem_valid_pointer(m), " }
  let op = "val_cmp" + u
  let c = if eq { "Ceq" } else { "Cne" }
  let same = "val_of_optbool(ob)"
  let neg = "val_of_optbool(option_map((b : Bool) => !b, ob))"
  let (zero, one, other) = if eq { (neg, same, "integers_zero") } else { (same, neg, "integers_one") }
  let equality = @tactics.prove(tm("∀ x : Word[32], ∀ n : Word[32], integers_eq(x, n) == (n == x)"),
    op_meson([thm("integers_eq_true"), thm("integers_eq_false")]))
  let one_zero = thm("integers_one_not_zero")
  let zero_one = @tactics.prove(tm("!((integers_zero : Word[32]) == integers_one)"), op_meson([one_zero]))
  let laws = [thm(op), thm(op + "_bool"), thm("val_of_optbool"), thm("vtrue"), thm("vfalse"),
    thm("val_lessdef_iff"), thm("option_map"), thm("integers_cmp" + u), equality, one_zero, zero_one]
  let reduce = @simp.asm_rewrite_tac(@list.List(laws))
  let ctx = if u == "" { "" } else { "∀ m : Mem, " }
  @tactics.prove(tm(ctx + (
    $|∀ ob : Option[Bool], ∀ n : Word[32], val_lessdef(\{op}(\{ptr}\{c}, \{same}, Vint(n)),
    $|  if n == integers_zero { \{zero} } else if n == integers_one { \{one} } else { Vint(\{other}) })
  )), seq([
    @tactics.repeat_tac(@tactics.gen_tac), cases_on("ob", "Option[Bool]", "option"), reduce,
    @class.bool_cases_tac(tm("(a : Bool)")), reduce,
    @tactics.repeat_tac(seq([@class.cond_cases_tac, subst_vars(), reduce])),
  ]))
}

///|
/// Specialize the Boolean result law to the evaluated condition and
/// reuse the same argument list for the original or negated operation.
fn selectop_compare_result(u : String, eq : Bool) -> @tactics.Tactic raise {
  let op = [thm("selectop_eval_op"), thm("eval_operation"), thm("eval_operation_with_symbols"),
    @ind_types.injectivity("option")]
  let unpack = @simp.rewrite_rule(@list.List(op))
  let apply = @drule.part_match(t => @basics.strip_comb(t).1.unsafe_nth(0), selectop_compare_bool(u, eq))
  let evaluate = seq([
    @tactics.repeat_tac(seq([@class.cond_cases_tac, rw([])])),
    rw([thm("selectop_eval_nullary"), thm("eval_negate_condition")] + op), op_meson([]),
  ])
  seq([
    @tactics.disch_then(h => @tactics.strip_assume_tac(unpack(h))), subst_vars(),
    g => {
      let less = @basics.dest_conj(@basics.dest_exists(g.1).1).1
      let law = apply(@basics.strip_comb(less).1.unsafe_nth(0))
      let value = @basics.strip_comb(@kernel.concl(law)).1.unsafe_nth(1)
      seq([
        @tactics.exists_tac(value),
        @tactics.thenl(@tactics.conj_tac, @list.List([evaluate, @tactics.accept_tac(law)])),
      ])(g)
    },
  ])
}

///|
fn prove_selectop_compimm() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let eval = selectop_eval
  let rules = selectop_eval_rules()
  for u in ["", "u"] {
    let ptr = if u == "" { "" } else { "mem_valid_pointer(m), " }
    let sem = "val_cmp" + u
    let imm = "selectop_compimm(Ccomp\{u}imm, integers_cmp\{u}, "
    let fold = seq([
      rw(rules), @tactics.disch_tac, subst_vars(), selectop_exact(),
      rw([thm(sem), thm(sem + "_bool"), thm("val_of_optbool"), thm("vtrue"), thm("vfalse")]),
      @class.cond_cases_tac, rw([]),
    ])
    let direct = seq([
      @tactics.disch_tac, selectop_exact(), rw(rules + [thm(sem), thm("eval_condition")]), op_meson([]),
    ])
    lemma("selectop_eval_comp" + u + "imm", cminorsel_eval_context + (
      #|∀ c : Comparison, ∀ a : Cminorsel_expr, ∀ n : Word[32], ∀ x : Val,
      $|\{eval}a, x) → (∃ v : Val, \{eval}\{imm}c, a, n), v) && val_lessdef(\{sem}(\{ptr}c, x, Vint(n)), v))
    ), seq([
      gens, rw([thm("selectop_compimm")]),
      selectop_match([fold, selectop_compare_result(u, true), selectop_compare_result(u, false), direct]),
    ]))
  }
}

///|
fn prove_selectop_comparisons() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let rules = selectop_eval_rules()
  let inputs = seq([rw(rules), @tactics.disch_tac, @tactics.disch_tac, subst_vars()])
  for u in ["", "u"] {
    let name = "comp" + u
    let sem = "val_cmp" + u
    let ptr = if u == "" { "" } else { "mem_valid_pointer(m), " }
    let ctx = if u == "" { "" } else { "∀ m : Mem, " }
    let swap = @tactics.prove(@common.tm(ctx + (
      #|∀ c : Comparison, ∀ x : Val, ∀ n : Word[32],
      $|\{sem}(\{ptr}c, Vint(n), x) == \{sem}(\{ptr}swap_comparison(c), x, Vint(n))
    )), rw([thm(sem), thm("swap_cmp" + u + "_bool")]))
    let imm = @tactics.match_mp_tac(thm("selectop_eval_" + name + "imm"))
    let left = seq([inputs, @simp.once_rewrite_tac(@list.List([swap])), imm, op_meson([])])
    let right = seq([inputs, imm, op_meson([])])
    let direct = seq([
      inputs, selectop_exact(), rw(rules + [thm(sem), thm("eval_condition")]), op_meson([]),
    ])
    lemma("selectop_eval_" + name, selectop_ctx + (
      $|∀ c : Comparison, selectop_binary_constructor_sound(ge, sp, e, m, selectop_\{name}(c), \{sem}(\{ptr}c))
    ), seq([
      rw([thm("selectop_binary_constructor_sound"), thm("selectop_" + name)]),
      gens, selectop_match([left, right, direct]),
    ]))
  }
}

// SelectOpproof.v and SelectLongproof.v, addition and subtraction.
// See selectop.mbt and selectlong.mbt for the licenses.

///|
fn prove_selectop_addimm() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let eval = selectop_eval_rules()
  let arith = selectop_add_arith()
  // Both address folds are valid even if adding the machine integer
  // to the original pointer was undefined at this width.
  let address = seq([
    rw(eval), @tactics.disch_tac, subst_vars(),
    g => @tactics.exists_tac(@equal.lhs(@basics.dest_conj(@basics.dest_exists(g.1).1).0))(g),
    rw([]),
  ])
  let stack = seq([address, cases_on("sp", "Val", "val"), arith])
  let symbol = seq([
    address, rw([thm("genv_symbol_address")]),
    @tactics.struct_cases_tac(@bool.ispec(@common.tm("genv_find_symbol((ge : Cminorsel_genv), id)"),
      @ind_types.cases("option"))), arith,
  ])
  let plain = seq([@tactics.disch_tac, selectop_exact(), rw(eval), op_meson([])])
  for long in [false, true] {
    let (prefix, suffix, word, ctor, _) = selectop_width(long)
    let op = "add" + suffix
    let name = prefix + op
    let sem = "val_" + op
    let zero = seq([
      subst_vars(), @tactics.disch_tac, @tactics.exists_tac(@common.tm("(x : Val)")),
      @simp.asm_rewrite_tac(@list.List([thm(name + "_zero")])),
    ])
    let constant = seq([
      rw(eval), @tactics.disch_tac, subst_vars(), selectop_exact(), rw([thm(sem), thm("integers_add_commut")]),
    ])
    let nested = seq([
      rw(eval), @tactics.strip_tac, subst_vars(), rw([thm(name + "_imm")]), selectop_exact(), op_meson([]),
    ])
    lemma(prefix + "eval_" + op + "imm", selectop_ctx + (
      $|∀ n : \{word}, selectop_unary_constructor_sound(ge, sp, e, m, \{name}imm(n), (x : Val) => \{sem}(x, \{ctor}(n)))
    ), seq([
      rw([thm("selectop_unary_constructor_sound"), thm(name + "imm")]), gens,
      @tactics.thenl(@class.cond_cases_tac, @list.List([zero, selectop_match([constant, symbol, stack, nested, plain])])),
    ]))
  }
}

///|
fn prove_selectop_add_sub() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let eval = selectop_eval_rules()
  let invert = @simp.rewrite_rule(@list.List(eval))
  let inputs = @tactics.disch_then(h => @tactics.strip_assume_tac(invert(h)))
  let raw = seq([inputs, inputs, selectop_exact(), rw(eval), op_meson([])])
  let binary = thm("selectop_binary_constructor_sound")
  for long in [false, true] {
    let (prefix, suffix, _, _, _) = selectop_width(long)
    let add = "add" + suffix
    let sub = "sub" + suffix
    let imm = @simp.rewrite_rule(@list.List([thm("selectop_unary_constructor_sound")]))(
      thm(prefix + "eval_" + add + "imm"))
    let apply = (law : String) => seq([
      inputs, inputs, subst_vars(), rw([thm(prefix + law)]),
      @tactics.match_mp_tac(imm), rw(eval), op_meson([]),
    ])
    let stack = (law : String) => seq([
      inputs, inputs, subst_vars(), rw([thm(prefix + add + "_stack_" + law)]),
      selectop_exact(), rw(eval), op_meson([]),
    ])
    lemma(prefix + "eval_" + add, selectop_ctx +
      "selectop_binary_constructor_sound(ge, sp, e, m, \{prefix}\{add}, val_\{add})", seq([
      rw([binary, thm(prefix + add)]), gens, selectop_match([
        apply(add + "_const"), seq([inputs, inputs, subst_vars(), @tactics.match_mp_tac(imm), op_meson([])]),
        apply(add + "_both"), stack("left"), stack("right"), apply(add + "_left"), apply(add + "_right"), raw,
      ]),
    ]))
    lemma(prefix + "eval_" + sub, selectop_ctx +
      "selectop_binary_constructor_sound(ge, sp, e, m, \{prefix}\{sub}, val_\{sub})", seq([
      rw([binary, thm(prefix + sub)]), gens, selectop_match([
        apply(sub + "_const"), apply(sub + "_both"), apply(sub + "_left"), apply(sub + "_right"), raw,
      ]),
    ]))
  }
}

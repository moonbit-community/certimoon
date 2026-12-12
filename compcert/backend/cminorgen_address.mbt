// CompCert v3.18, Cminorgenproof.v, constants and variable addresses.
// See cminorgen.mbt for the license. Factor lookup through the two
// forms of match_var before applying the current frame's invariants.

///|
fn prove_cminorgen_constant() -> Unit raise {
  let f = "∀ f : \{op_injection_type}, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let scalars = ["int", "long", "float", "single"].map(k => thm("val_inject_" + k + "_l"))
  lemma("cminorgen_bool_of_val_inject",
    "∀ v : Val, ∀ b : Bool, val_bool_of_val(v, b) → (" + f +
    "∀ tv : Val, val_inject(f, v, tv) → val_bool_of_val(tv, b))",
    seq([
      @tactics.match_mp_tac(thm("val_bool_of_val_induct")), rw(scalars), strip, subst_vars(),
      @tactics.match_accept_tac(thm("val_bool_of_val_rules")),
    ]))
  lemma("cminorgen_transl_constant_correct",
    f + (
      #|∀ ge : Cminor_genv, ∀ sp : Val, ∀ c : Csharpminor_constant, ∀ v : Val,
      #|csharpminor_eval_constant(c) == SOME(v) →
      #|  (∃ tv : Val, cminor_eval_constant(ge, sp, cminorgen_transl_constant(c)) == SOME(tv) &&
      #|     val_inject(f, v, tv))
    ),
    seq([
      gens, cases_on("c", "Csharpminor_constant", "csharpminor_constant"),
      rw([thm("csharpminor_eval_constant"), thm("cminorgen_transl_constant"), thm("cminor_eval_constant")]),
      @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv)), rw([@ind_types.injectivity("option")]),
      strip, subst_vars(), op_meson(scalars),
    ]))
}

///|
fn prove_cminorgen_address() -> Unit raise {
  let f = "∀ f : \{op_injection_type}, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let match_conv = @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv))
  let eval = @bool.conjuncts_rule(thm("cminor_eval_expr_rules")).to_array()[1]
  let args = f + (
    #|∀ tge : Cminor_genv, ∀ ce : Cminorgen_compilenv, ∀ sp : Positive, ∀ te : Cminor_env,
    #|∀ tm : Mem, ∀ id : Positive, ∀ b : Positive,
  )
  let goal = (
    #|(∃ tv : Val, cminor_eval_expr(tge, Vptr(sp, integers_zero), te, tm, cminorgen_var_addr(ce, id), tv) &&
    #|  val_inject(f, Vptr(b, integers_zero), tv))
  )
  let asm_rw = (rules : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(rules))
  let address = thm("cminorgen_var_addr")
  let const_eval = thm("cminor_eval_constant")
  let zero = thm("integers_add_zero_l")
  let opt = [@ind_types.distinctness("option"), @ind_types.injectivity("option"), @pair.thm("PAIR_EQ")]
  lemma("cminorgen_addr_stack",
    args + (
      $|∀ ofs : Int, ptree_get(id, ce) == SOME(ofs) →
      $|val_inject(f, Vptr(b, integers_zero), Vptr(sp, integers_repr(ofs))) → \{goal}
    ),
    seq([
      strip, @tactics.exists_tac(@common.tm("Vptr((sp : Positive), integers_repr((ofs : Int)))")),
      asm_rw([address]), match_conv, @tactics.match_mp_tac(eval),
      rw([const_eval]), match_conv, rw([thm("val_offset_ptr")]), match_conv, rw([zero]),
    ]))
  lemma("cminorgen_addr_symbol",
    args + (
      $|ptree_get(id, ce) == NONE → genv_find_symbol(tge, id) == SOME(b) →
      $|f(b) == SOME((b, int_of_num(0))) → \{goal}
    ),
    seq([
      strip, @tactics.exists_tac(@common.tm("Vptr((b : Positive), integers_zero)")),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([
          asm_rw([address]), match_conv, @tactics.match_mp_tac(eval), rw([const_eval]), match_conv,
          asm_rw([thm("genv_symbol_address")]), match_conv, rw([]),
        ]),
        seq([
          rw([thm("val_inject_ptr_l")]), @tactics.exists_tac(@common.tm("(b : Positive)")),
          @tactics.exists_tac(@common.tm("int_of_num(0)")), asm_rw([thm("val_integers_add_repr_zero")]),
        ]),
      ])),
    ]))
  let src = "∀ ge : Csharpminor_genv, ∀ e : Csharpminor_env, "
  let symbols = "(∀ s : Positive, genv_find_symbol(tge, s) == genv_find_symbol(ge, s))"
  lemma("cminorgen_var_addr_correct",
    args + src + (
      $|\{symbols} → meminj_preserves_globals(ge, f) →
      $|cminorgen_match_var(f, sp, ptree_get(id, e), ptree_get(id, ce)) →
      $|csharpminor_eval_var_addr(ge, e, id, b) → \{goal}
    ),
    seq([
      gens, cminorgen_intros(3, h => {
        let globals = @bool.conjunct1(@simp.rewrite_rule(@list.List([thm("meminj_preserves_globals")]))(h[1]))
        let vars = @simp.rewrite_rule(@list.List([thm("cminorgen_match_var")]))(h[2])
        seq([
          rw([thm("csharpminor_eval_var_addr_cases")]), strip,
          @tactics.mp_tac(vars), @simp.asm_rewrite_tac(@list.List(opt)), strip, subst_vars(),
          op_meson([h[0], globals, thm("cminorgen_addr_stack"), thm("cminorgen_addr_symbol")]),
        ])
      }),
    ]))
}

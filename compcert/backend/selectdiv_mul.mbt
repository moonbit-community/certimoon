// SelectDiv.vp and SelectDivproof.v, expressions inside the let
// binding for a constant divisor. See selectdiv.mbt for the license.

///|
fn selectdiv_literal(n : String) -> String {
  "CminorSel_Eop(Ointconst(\{n}), CminorSel_Enil)"
}

///|
fn define_selectdiv_mul() -> Unit raise {
  let input = "CminorSel_Eletvar(0)"
  for (op, width, signed) in selectdiv_ops {
    let long = width == 64
    let (prefix, suffix, _, _, _) = selectop_width(long)
    let mul = "mul" + suffix
    let name = "selectdiv_" + op + "_" + mul
    let m = if long { "integers_repr(k)" } else { selectdiv_literal("integers_repr(k)") }
    let high = prefix + mul + (if signed { "hs" } else { "hu" }) + "(\{input}, \{m})"
    let shr = prefix + "shr" + suffix
    let body = if signed {
      let add = prefix + "add" + suffix
      let bits = "int_of_num(\{width - 1})"
      let adjusted = "(if k < two_p(\{bits}) { \{high} } else { \{add}(\{high}, \{input}) })"
      let sign = "\{shr}uimm(\{input}, integers_repr(\{bits}))"
      "\{add}(\{shr}imm(\{adjusted}, integers_repr(p)), \{sign})"
    } else { "\{shr}uimm(\{high}, integers_repr(p))" }
    def(name, "∀ p : Int, ∀ k : Int, \{name}(p, k) == \{body}")
  }
  for long in [false, true] {
    let (prefix, suffix, word, _, _) = selectop_width(long)
    let name = "selectdiv_mod\{suffix}_from_div\{suffix}"
    let prod = "\{prefix}mul\{suffix}imm(n, a)"
    let body = if long { "selectlong_subl(\{input}, \{prod})" } else {
      "CminorSel_Eop(Osub, CminorSel_Econs(\{input}, CminorSel_Econs(\{prod}, CminorSel_Enil)))"
    }
    def(name, "∀ a : Cminorsel_expr, ∀ n : \{word}, \{name}(a, n) == \{body}")
  }
}

///|
/// A defined machine integer has no strictly more defined value.
/// This recovers exact evaluations from the smart-constructor lemmas.
fn selectdiv_exact(ctor : String, word : String) -> @kernel.Thm raise {
  let eval = selectop_eval
  @tactics.prove(@common.tm(cminorsel_eval_context + (
    $|∀ a : Cminorsel_expr, ∀ x : \{word},
    $|(∃ v : Val, \{eval}a, v) && val_lessdef(\{ctor}(x), v)) → \{eval}a, \{ctor}(x))
  )), seq([
    rw([thm("val_lessdef_iff"), @ind_types.distinctness("val")]),
    @tactics.repeat_tac(@tactics.strip_tac), subst_vars(), op_meson([]),
  ]))
}

///|
fn selectdiv_count(width : Int) -> @kernel.Thm raise {
  let long = width == 64
  let limit = if long { "int64_iwordsize'" } else { "integers_iwordsize" }
  let w = "int_of_num(\{width})"
  let arith = selectdiv_arith()
  let bound = if long {
    @tactics.prove(@common.tm("integers_unsigned(\{limit}) == \{w}"), seq([
      rw([thm(limit)]), @tactics.match_mp_tac(thm("integers_unsigned_repr")), arith,
    ]))
  } else { thm("integers_unsigned_repr_wordsize") }
  @tactics.prove(@common.tm((
    $|∀ p : Int, int_of_num(0) <= p && p < \{w} → integers_ltu((integers_repr(p) : Word[32]), \{limit})
  )), seq([
    @tactics.repeat_tac(@tactics.strip_tac),
    selectdiv_have("integers_unsigned((integers_repr(p) : Word[32])) == p",
      seq([@tactics.match_mp_tac(thm("integers_unsigned_repr")), arith])),
    @simp.asm_rewrite_tac(@list.List([thm("integers_ltu"), bound])), arith,
  ]))
}

///|
fn prove_selectdiv_mul() -> Unit raise {
  let tm = @common.tm
  let mp = @drule.match_mp
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let unary = @simp.rewrite_rule(@list.List([thm("selectop_unary_constructor_sound")]))
  let binary = @simp.rewrite_rule(@list.List([thm("selectop_binary_constructor_sound")]))
  let context = ["(ge : Cminorsel_genv)", "(sp : Val)", "(e : Cminor_env)", "(m : Mem)", "(le : Cminorsel_letenv)"]
  let read = @bool.specl(@list.List((context + ["0"]).map(tm)),
    @bool.conjuncts_rule(thm("cminorsel_eval_expr_rules")).to_array()[5])
  let literal = @tactics.prove(tm((
    $|cminorsel_eval_expr(\{context.join(", ")}, \{selectdiv_literal("integers_repr(k)")}, Vint(integers_repr(k)))
  )), rw(selectop_eval_rules()))
  for width in [32, 64] {
    let long = width == 64
    let (prefix, suffix, word, ctor, _) = selectop_width(long)
    let exact = selectdiv_exact(ctor, word)
    let count = selectdiv_count(width)
    let add = "add" + suffix
    let mul = "mul" + suffix
    let shr = "shr" + suffix
    let shru = shr + "u"
    let arg = "list_nth_z(le, int_of_num(0)) == SOME(\{ctor}(x))"
    let eval = selectop_eval
    let ctx = cminorsel_eval_context + "∀ x : \{word}, ∀ y : \{word}, "
    let x = tm("(x : \{word})")
    let combine = (op : String, a : @kernel.Thm, b : @kernel.Thm) => {
      let law = binary(thm(prefix + "eval_" + op))
      mp(exact)(@simp.rewrite_rule(@list.List([thm("val_" + op)]))(mp(mp(law)(a))(b)))
    }
    let immediate = (op : String, a : @kernel.Thm, n : String, facts : Array[@kernel.Thm]) => {
      let law = unary(thm(prefix + "eval_" + op))
      let instance = @bool.spec(tm(n), mp(law)(a))
      mp(exact)(@simp.rewrite_rule(@list.List(facts))(instance))
    }
    let shift = (op : String, a : @kernel.Thm, n : String, valid : @kernel.Thm) =>
      immediate(op + "imm", a, "(integers_repr(\{n}) : Word[32])", [thm("val_" + op), valid])
    let top = "int_of_num(\{width - 1})"
    let valid_top = @tactics.prove(tm(
      "int_of_num(0) <= \{top} && \{top} < int_of_num(\{width})"), @int.int_arith_tac)
    for signed in [false, true] {
      let s = if signed { "s" } else { "u" }
      let op = "div" + suffix + s
      let name = op + "_" + mul
      let base = "selectdiv_" + op
      let high = mul + "h" + s
      let value = if signed { "integers_signed" } else { "integers_unsigned" }
      let body = "selectdiv_" + name
      lemma("selectdiv_eval_" + name, ctx + (
        #|∀ p : Int, ∀ k : Int,
        $|\{base}_mul_params(\{value}(y)) == SOME((p, k)) → \{arg} →
        $|  \{eval}\{body}(p, k), \{ctor}(integers_div\{s}(x, y)))
      ), seq([
        gens, rw([thm(body)]), @tactics.disch_then(params => @tactics.disch_then(h => {
          let input = mp(read)(h)
          let product = if long {
            immediate(high, input, "(integers_repr(k) : Word[64])", [thm("val_" + high)])
          } else { combine(high, input, literal) }
          let formula = (variant : String) =>
            @bool.spec(x, mp(thm(base + "_mul_shift" + variant))(params))
          let finish = (rule : @kernel.Thm, a : @kernel.Thm) => {
            let facts = @bool.conjuncts_rule(rule).to_array()
            let small = mp(count)(@bool.conj(facts[0], facts[1]))
            let result = if signed {
              let correction = shift(shru, input, top, mp(count)(valid_top))
              combine(add, shift(shr, a, "p", small), correction)
            } else { shift(shru, a, "p", small) }
            seq([rw([facts[2]]), @tactics.accept_tac(result)])
          }
          if signed {
            @tactics.thenl(@class.cond_cases_tac, @list.List([
              @tactics.pop_assum(small => finish(@bool.mp(formula("_1"), small), product)),
              @tactics.pop_assum(large => {
                let second = formula("_2")
                let order = @int.int_arith(tm("!((k : Int) < two_p(\{top})) → two_p(\{top}) <= k"))
                let ge = @bool.mp(order, large)
                finish(@bool.mp(second, ge), combine(add, product, input))
              }),
            ]))
          } else { finish(formula(""), product) }
        })),
      ]))
    }
    // Remainder is computed from a quotient with the same bound input.
    // SelectDiv uses a raw Osub for integers and the smart subl for longs.
    let mod = "mod\{suffix}_from_div\{suffix}"
    lemma("selectdiv_eval_" + mod, ctx + (
      #|∀ a : Cminorsel_expr,
      $|∀ n : \{word}, \{eval}a, \{ctor}(y)) → \{arg} →
      $|  \{eval}selectdiv_\{mod}(a, n), \{ctor}(integers_sub(x, integers_mul(y, n))))
    ), seq([
      gens, rw([thm("selectdiv_" + mod)]),
      @tactics.disch_then(quotient => @tactics.disch_then(h => {
        let input = mp(read)(h)
        let prod = immediate(mul + "imm", quotient, "(n : \{word})", [thm("val_" + mul)])
        if long {
          @tactics.accept_tac(combine("subl", input, prod))
        } else {
          seq([
            rw(selectop_eval_rules()), @tactics.exists_tac(tm("Vint(x)")),
            @tactics.exists_tac(tm("Vint(integers_mul(y, n))")), rw([input, prod, thm("val_sub")]),
          ])
        }
      })),
    ]))
  }
}

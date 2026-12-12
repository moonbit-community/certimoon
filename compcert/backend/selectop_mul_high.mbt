// SelectOpproof.v, the high half of a 32-bit product on RV64.
// See selectop.mbt for the license.

///|
fn prove_selectop_mul_high() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let modulus = (w : Int) => "two_power_nat(dimindex((UNIV : (\{w}) -> Bool)))"
  let m = modulus(32)
  let wide = modulus(64)
  let numeric = seq([
    rw([thm("two_power_nat"), @words.thm("DIMINDEX_32"), @words.thm("DIMINDEX_64")]),
    @tactics.conv_tac(@calc_num.num_reduce_conv), @tactics.conv_tac(@int.int_reduce_conv),
  ])
  let square = @tactics.prove(tm("\{wide} == \{m} * \{m}"), numeric)
  let pos = @tactics.prove(tm("int_of_num(0) < \{m}"), numeric)
  let nz = @tactics.prove(tm("!(\{m} == int_of_num(0))"), numeric)
  // Two representatives of the same 64-bit word differ by k * 2^64.
  // After division by 2^32 the difference is k * 2^32, so truncation
  // gives the same word even for negative signed products.
  let ctx = "∀ a : Int, ∀ b : Int, eqmod(\{wide}, a, b) → "
  let split = seq([gens, rw([square, thm("eqmod")]), @tactics.strip_tac, subst_vars()])
  let low = @tactics.prove(tm(ctx + "eqmod(\{m}, a, b)"), seq([
    split, @tactics.exists_tac(tm("(k : Int) * \{m}")), rw([@int.thm("INT_MUL_ASSOC")]),
  ]))
  let high = @tactics.prove(tm(ctx + "eqmod(\{m}, zdiv(a, \{m}), zdiv(b, \{m}))"), seq([
    split, @tactics.exists_tac(tm("(k : Int)")),
    @simp.simp_tac(@list.List([pos, nz, thm("zdiv_pos"), @int.thm("INT_MUL_ASSOC"),
      @bool.conjunct1(@int.thm("INT_DIV_MUL_ADD"))])),
  ]))
  let narrow = @tactics.prove(tm((
    #|∀ x : Int, int64_loword(integers_repr(x)) == integers_repr(x)
  )), seq([
    gens, rw([thm("int64_loword")]), @tactics.match_mp_tac(thm("integers_eqm_samerepr")),
    @tactics.match_mp_tac(low), @tactics.match_mp_tac(thm("integers_eqm_sym")),
    rw([thm("integers_eqm_unsigned_repr")]),
  ]))
  let signed = @tactics.prove(tm((
    $|∀ a : Int, ∀ p : Word[64], eqmod(\{wide}, a, integers_unsigned(p)) →
    $|  eqmod(\{wide}, a, integers_signed(p))
  )), seq([
    gens, @tactics.disch_tac, @tactics.match_mp_tac(thm("integers_eqm_trans")),
    @tactics.exists_tac(tm("integers_unsigned((p : Word[64]))")),
    @simp.asm_rewrite_tac(@list.List([])), @tactics.match_mp_tac(thm("integers_eqm_sym")),
    rw([thm("integers_eqm_signed_unsigned")]),
  ]))
  let count = "integers_repr(int_of_num(32))"
  let unsigned = (n : Int) => @tactics.prove(tm(
    "integers_unsigned((integers_repr(int_of_num(\{n})) : Word[32])) == int_of_num(\{n})"),
    seq([@tactics.match_mp_tac(thm("integers_unsigned_repr")), numeric]))
  let limit = @tactics.prove(tm("integers_ltu(\{count}, int64_iwordsize')"), seq([
    rw([thm("integers_ltu"), thm("int64_iwordsize'"), unsigned(32), unsigned(64)]), numeric,
  ]))
  let scale = @tactics.prove(tm("two_p(integers_unsigned((\{count} : Word[32]))) == \{m}"),
    rw([unsigned(32), thm("two_power_nat_two_p"), @words.thm("DIMINDEX_32")]))
  for (op, suffix) in [("mulhs", ""), ("mulhu", "u")] {
    let shift = "int64_shr" + suffix + "'"
    let read = if suffix == "" { @tactics.match_mp_tac(signed) } else { @tactics.all_tac }
    let product = @tactics.prove(tm((
      $|∀ a : Int, ∀ b : Int, integers_repr(zdiv(a * b, \{m})) ==
      $|  int64_loword(\{shift}(integers_mul(integers_repr(a), integers_repr(b)), \{count}))
    )), seq([
      gens, rw([thm(shift), narrow, scale]), @tactics.match_mp_tac(thm("integers_eqm_samerepr")),
      @tactics.match_mp_tac(high), read, rw([thm("integers_mul")]),
      @tactics.match_mp_tac(thm("integers_eqm_unsigned_repr_r")),
      @tactics.match_mp_tac(thm("integers_eqm_mult")), rw([thm("integers_eqm_unsigned_repr")]),
    ]))
    let cast = "val_longofint" + suffix
    let shr = "val_shrl" + suffix
    let wide_product = "val_mull(\{cast}(x), \{cast}(y))"
    lemma("selectop_" + op + "_wide", (
      $|∀ x : Val, ∀ y : Val, val_\{op}(x, y) ==
      $|  val_loword(\{shr}(\{wide_product}, Vint(\{count})))
    ), seq([
      gens, cases_on("x", "Val", "val"), cases_on("y", "Val", "val"),
      rw([thm("val_" + op), thm("integers_" + op), thm(cast), thm("val_mull"), thm(shr),
        limit, thm("val_loword"), product]),
    ]))
    let p = "val_mull(\{cast}((x : Val)), \{cast}((y : Val)))"
    let arg = (x : String) => @tactics.exists_tac(tm("\{cast}((\{x} : Val))"))
    let operand = (x : String) => seq([
      @tactics.exists_tac(tm("(\{x} : Val)")), @simp.asm_rewrite_tac(@list.List([])),
    ])
    lemma("selectop_eval_" + op, selectop_ctx +
      "selectop_binary_constructor_sound(ge, sp, e, m, selectop_\{op}, val_\{op})", seq([
      rw([thm("selectop_binary_constructor_sound"), thm("selectop_" + op)]),
      gens, @tactics.disch_tac, @tactics.disch_tac, selectop_exact(),
      rw([thm("selectop_" + op + "_wide")] + selectop_eval_rules()),
      @tactics.exists_tac(tm("\{shr}(\{p}, Vint(\{count}))")), rw([]),
      @tactics.exists_tac(tm(p)), rw([]), arg("x"), arg("y"), rw([]),
      @tactics.thenl(@tactics.conj_tac, @list.List([operand("x"), operand("y")])),
    ]))
  }
}

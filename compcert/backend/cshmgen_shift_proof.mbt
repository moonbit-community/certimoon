// Cshmgenproof.v, mixed-width shifts. See cshmgenproof.mbt for the license.

///|
fn prove_cshmgen_shift_amounts() -> Unit raise {
  let tm = @common.tm
  let have = (statement : String, proof : @tactics.Tactic) => @tactics.thenl(
    @tactics.subgoal_then(tm(statement), h => @tactics.assume_tac(h)), @list.List([proof, @tactics.all_tac]))
  let unsigned = thm("integers_unsigned_repr")
  let width = thm("integers_unsigned_repr_wordsize")
  let nonneg = thm("integers_unsigned_range")
  let ltu = thm("integers_ltu")
  let lo = thm("int64_loword")
  let rewrites = [
    @words.thm("DIMINDEX_32"), @words.thm("DIMINDEX_64"), thm("two_power_nat_two_p"),
    thm("two_p_num"), thm("int64_iwordsize'"),
  ]
  let reduce = seq([
    rw(rewrites), @tactics.conv_tac(@calc_num.num_reduce_conv),
    @tactics.conv_tac(@int.int_reduce_conv),
  ])
  let asm_arith = seq([@tactics.repeat_tac(@tactics.pop_assum(h => @tactics.mp_tac(h))), @int.int_arith_tac])
  let bounded =
    (ty : String) => seq([
      @tactics.match_mp_tac(unsigned),
      @tactics.mp_tac(@bool.ispec(tm("(i : Word[" + ty + "])"), nonneg)),
      reduce, asm_arith,
    ])
  let lower32 = "integers_unsigned(int64_loword((i : Word[64]))) == integers_unsigned(i)"
  let wide_amount = "(integers_iwordsize : Word[64])"
  let word32 = "(integers_iwordsize : Word[32])"
  let rewrite_width = rw([width] + rewrites)
  lemma("cshmgen_small_shift_amount_1",
    "∀ i : Word[64], integers_ltu(i, \{wide_amount}) → integers_ltu(int64_loword(i), int64_iwordsize') && integers_unsigned(i) == integers_unsigned(int64_loword(i))",
    seq([
      @tactics.gen_tac, rw([ltu, width] + rewrites), @tactics.disch_tac,
      have(lower32, seq([rw([lo]), bounded("64")])),
      have("integers_unsigned((integers_repr(int_of_num(64)) : Word[32])) == int_of_num(64)",
        seq([@tactics.match_mp_tac(unsigned), reduce])),
      @simp.asm_rewrite_tac(@list.List([])),
      rewrite_width, @tactics.try_tac(asm_arith),
    ]))
  lemma("cshmgen_small_shift_amount_2",
    "∀ i : Word[64], integers_ltu(i, integers_repr(int_of_num(32))) → integers_ltu(int64_loword(i), \{word32})",
    seq([
      @tactics.gen_tac,
      have("integers_unsigned((integers_repr(int_of_num(32)) : Word[64])) == int_of_num(32)", seq([
        @tactics.match_mp_tac(unsigned), reduce,
      ])),
      rw([ltu, width] + rewrites), @simp.asm_rewrite_tac(@list.List([])),
      @tactics.disch_tac,
      have(lower32, seq([rw([lo]), bounded("64")])),
      @simp.asm_rewrite_tac(@list.List([])),
    ]))
  lemma("cshmgen_small_shift_amount_3",
    "∀ i : Word[32], integers_ltu(i, int64_iwordsize') → integers_unsigned((integers_repr(integers_unsigned(i)) : Word[64])) == integers_unsigned(i)",
    seq([
      @tactics.gen_tac, @tactics.disch_tac,
      @tactics.match_mp_tac(unsigned),
      @tactics.mp_tac(@bool.ispec(tm("(i : Word[32])"), nonneg)),
      reduce, asm_arith,
    ]))
}

///|
fn prove_cshmgen_shifts() -> Unit raise {
  let tm = @common.tm
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  let res = [@ind_types.distinctness("res"), @ind_types.injectivity("res")]
  let option = [@ind_types.distinctness("option"), @ind_types.injectivity("option")]
  let matches = [
    @theorems.thm("EXISTS_UNIQUE_REFL"), @class.thm("SELECT_REFL"),
    @ind_types.distinctness("val"), @ind_types.injectivity("val"),
    @ind_types.distinctness("ctypes_signedness"),
  ]
  let reduce = @tactics.conv_tac(@equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(@simp.rewrite_conv(@list.List(res + option + matches))),
    @equal.changed_conv(@ind_types.unwind_conv), @ind_types.match_conv, @equal.beta_conv,
  ]))))
  let split_sign : @tactics.Tactic = goal => {
    let ty = @term_syntax.parse_type("Ctypes_signedness")
    for v in @kernel.frees(goal.1) {
      if @kernel.type_of(v) == ty {
        return @tactics.struct_cases_tac(@bool.ispec(v, @ind_types.cases("ctypes_signedness")))(goal)
      }
    }
    @tactics.all_tac(goal)
  }
  let facts = [
    "cminor_eval_binop", "cminor_eval_unop", "val_loword",
    "val_shl", "val_shr", "val_shru", "val_shll", "val_shrl", "val_shrlu",
    "int64_shl'", "int64_shr'", "int64_shru'", "integers_shl", "integers_shr", "integers_shru",
  ].map(thm)
  let record_shift : @tactics.Tactic = goal => {
    let apply_rule = (rule : @kernel.Thm) => @tactics.first_assum(h => @tactics.strip_assume_tac(@drule.match_mp(rule)(h)))
    let get = (i : Int) => apply_rule(thm("cshmgen_small_shift_amount_\{i}"))
    @tactics.try_tac(@tactics.first(@list.List([get(1), get(2), get(3)])))(goal)
  }
  for op in ["shl", "shr"] {
    let make = "cshmgen_make_\{op}"
    let sem = "cop_sem_\{op}"
    lemma(make + "_correct",
      "∀ ge : Csharpminor_genv, cshmgen_shift_constructor_correct(ge, \{make}, \{sem})",
      seq([
        rw([thm("cshmgen_shift_constructor_correct")]), gen,
        rw([thm(make), thm(sem), thm("cop_sem_shift")]),
        @tactics.struct_cases_tac(@bool.ispec(tm("cop_classify_shift((tya : Ctypes_type), (tyb : Ctypes_type))"), @ind_types.cases("cop_classify_shift_cases"))),
        split_sign, cases_on("va", "Val", "val"), cases_on("vb", "Val", "val"),
        reduce, rw(res + option), @class.cond_cases_tac, asm_rw(option),
        strip, subst_vars(), record_shift,
        cshmgen_eval_constructed(facts),
      ]))
  }
}

// CompCert v3.18, riscV/Asmgenproof1.v, integer casts.
// See asmgen.mbt for the license.

///|
fn prove_asmgen_cast() -> Unit raise {
  let tm = @common.tm
  let arith = selectdiv_arith()
  let v = "∀ v : Val, "
  let cases = seq([@tactics.gen_tac, cases_on("v", "Val", "val")])
  let count = (amount : Int) => "integers_repr(int_of_num(\{amount}))"
  let dim = @words.thm("DIMINDEX_32")
  let numerals = [thm("integers_repr"), thm("integers_unsigned"),
    @equal.gsym(@words.thm("WORD_IWORD")), @words.thm("VAL_WORD"), dim, @words.thm("DIMINDEX_64")]
  let small = (amount : Int, limit : String) => @tactics.prove(
    tm("integers_ltu((\{count(amount)} : Word[32]), \{limit})"), seq([
      rw([thm("integers_ltu"), thm("integers_iwordsize"), thm("int64_iwordsize'")] + numerals),
      @tactics.conv_tac(@calc_num.num_reduce_conv), @tactics.conv_tac(@int.int_reduce_conv),
    ]))
  // Signed casts extract the low field at bit position zero.
  for width in [8, 16] {
    let amount = 32 - width
    let n = "Vint(\{count(amount)})"
    let extract = kildall_spec_at(thm("integers_signed_bitfield_extract_by_shifts"),
      ["int_of_num(0)", "int_of_num(\{width})", "(x : Word[32])"])
    let discharge = (h : @kernel.Thm) => @bool.mp(h, @tactics.prove(@basics.dest_imp(@kernel.concl(h)).0, arith))
    let rule = @equal.conv_rule(@int.int_reduce_conv, discharge(discharge(discharge(extract))))
    let signed = @simp.rewrite_rule(@list.List([thm("integers_signed_bitfield_extract"),
      @equal.gsym(thm("integers_zero")), thm("integers_shru_zero")]))(rule)
    lemma("asmgen_cast\{width}signed", v +
      "val_shr(val_shl(v, \{n}), \{n}) == val_sign_ext(int_of_num(\{width}), v)",
      seq([cases, rw([thm("val_shl"), thm("val_shr"), thm("val_sign_ext"),
        small(amount, "integers_iwordsize"), signed])]))
  }
  // The two shifts retain exactly the low 32 bits. Expressing zero
  // extension through loword also identifies what remains after sign
  // extending a 32-bit source.
  let low = @tactics.prove(tm((
    #|∀ x : Word[64], integers_zero_ext(int_of_num(32), x) ==
    #|  integers_repr(integers_unsigned(int64_loword(x)))
  )), seq([
    rw([thm("integers_zero_ext"), thm("zzero_ext"), thm("int64_loword"),
      thm("integers_unsigned_repr_eq"), dim, thm("two_power_nat"), thm("two_p_num")]),
    @tactics.conv_tac(@int.int_reduce_conv),
  ]))
  let bits = [thm("int64_loword"), thm("integers_signed_ival"),
    @equal.gsym(@words.thm("word_sx")), @equal.gsym(@words.thm("word_zx"))] + numerals
  let blast = seq([
    rw(bits), @tactics.conv_tac(@calc_num.num_reduce_conv),
    g => @tactics.accept_tac(@words.bitblast_rule(g.1))(g),
  ])
  lemma("asmgen_cast32unsigned_from_cast32signed", (
    #|∀ i : Word[32], (integers_repr(integers_unsigned(i)) : Word[64]) ==
    #|  integers_zero_ext(int_of_num(32), integers_repr(integers_signed(i)))
  ), seq([rw([low]), blast]))
  let shifts = []
  let amount = count(32)
  for op in ["shl", "shru"] {
    shifts.push(@tactics.prove(tm((
      $|∀ x : Word[64], int64_\{op}'(x, \{amount}) == integers_\{op}(x, \{amount})
    )), seq([
      rw([thm("int64_" + op + "'"), thm("integers_" + op)] + numerals),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
    ])))
  }
  let restore = @tactics.prove(tm((
    $|∀ x : Word[64], int64_shru'(int64_shl'(x, \{amount}), \{amount}) ==
    #|  integers_zero_ext(int_of_num(32), x)
  )), seq([rw(shifts + [thm("integers_shl_word"), thm("integers_shru_word"), low]), blast]))
  let n = "Vint(\{amount})"
  lemma("asmgen_cast32unsigned", v +
    "val_shrlu(val_shll(val_longofint(v), \{n}), \{n}) == val_longofintu(v)", seq([
      cases, rw([thm("val_shrlu"), thm("val_shll"), thm("val_longofint"), thm("val_longofintu"),
        small(32, "int64_iwordsize'"), restore, thm("asmgen_cast32unsigned_from_cast32signed")]),
    ]))
}

// CompCert v3.18, lib/Integers.v, Make.one_bits and Int64.one_bits'.
// See integers.mbt. The primed form describes a 64-bit word using
// 32-bit shift counts, as required by SelectLong.

///|
fn prove_integers_one_bits() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let numeric = seq([
    rw([@words.thm("DIMINDEX_32"), @words.thm("DIMINDEX_64"), thm("two_power_nat")]),
    @tactics.conv_tac(@calc_num.num_reduce_conv), int_arith(),
  ])
  for long in [false, true] {
    let (word, index, width, prefix, suffix) = if long {
      ("Word[64]", "Word[32]", "dimindex((UNIV : (64) -> Bool))", "int64_", "'")
    } else { (w, w, dim, "integers_", "") }
    let limit = "int_of_num(\{width})"
    let bits = prefix + "one_bits" + suffix
    let value = prefix + "int_of_one_bits" + suffix
    let size = prefix + "iwordsize" + suffix
    let shl = prefix + "shl" + suffix
    let repr = "(integers_repr : (Int) -> \{index})"
    let positions = "z_one_bits(\{width}, integers_unsigned((x : \{word})), int_of_num(0))"
    let one_bits = def(bits, (
      $|∀ x : \{word}, \{bits}(x) == MAP(\{repr}, \{positions})
    ))
    let of_bits = def(value, (
      $|(\{value} : (List[\{index}]) -> \{word})(NIL) == integers_zero &&
      $|\{value}(CONS(i, l)) == integers_add(\{shl}(integers_one, i), \{value}(l))
    ))
    // Every position, and the exclusive upper bound itself, fit in
    // the shift-count word even for the mixed-width case.
    let fits = if long {
      @tactics.prove(tm("\{limit} <= two_power_nat(dimindex((UNIV : (32) -> Bool))) - int_of_num(1)"), numeric)
    } else { thm("integers_wordsize_max_unsigned") }
    let size_eq = if long {
      @tactics.prove(tm("integers_unsigned(\{size}) == \{limit}"), seq([
        rw([thm(size), @words.thm("DIMINDEX_64")]), @tactics.match_mp_tac(thm("integers_unsigned_repr")), numeric,
      ]))
    } else { thm("integers_unsigned_repr_wordsize") }
    let valid = (k : String) => "int_of_num(0) <= \{k} && \{k} < \{limit}"
    let exact = @tactics.prove(tm((
      $|∀ i : Int, \{valid("i")} → integers_unsigned(\{repr}(i)) == i
    )), seq([
      strip(), @tactics.match_mp_tac(thm("integers_unsigned_repr")), @tactics.mp_tac(fits), asm_int_arith(),
    ]))
    let range = thm("z_one_bits_range")
    let _ = lemma(bits + "_range", (
      $|∀ x : \{word}, ∀ i : \{index}, MEM(i, \{bits}(x)) → integers_ltu(i, \{size})
    ), seq([
      rw([one_bits, @lists.thm("MEM_MAP"), thm("integers_ltu"), size_eq]), gens,
      @tactics.disch_then(h => @tactics.choose_then(pair => {
        let bounds = @drule.match_mp(range)(@bool.conjunct1(pair))
        seq([@tactics.subst1_tac(@bool.conjunct2(pair)), rw([@drule.match_mp(exact)(bounds)]),
          @tactics.accept_tac(@bool.conjunct2(bounds))])
      })(h)),
    ]))
    let all = (l : String) => "∀ i : Int, MEM(i, \{l}) → \{valid("i")}"
    let total = (l : String) => "\{value}(MAP(\{repr}, \{l})) == (integers_repr : (Int) -> \{word})(powerserie(\{l}))"
    let mapped = @tactics.prove(tm("∀ l : List[Int], (\{all("l")}) → \{total("l")}"), seq([
      @lists.list_induct_tac,
      rw([@lists.thm("MEM"), @lists.thm("MAP"), of_bits, thm("powerserie"), thm("integers_zero")]),
      @tactics.disch_tac,
      have(valid("h"), meson([])), have(total("t"), meson([])),
      asm_simp([thm(shl), thm("integers_unsigned_one"), @int.thm("INT_MUL_LID"), exact]),
      rw([thm("integers_add_word"), thm("integers_repr"), @words.thm("IWORD_INT_ADD")]),
    ]))
    let reconstruct = @drule.match_mp(thm("z_one_bits_powerserie"))(
      @bool.ispec(tm("(x : \{word})"), thm("integers_unsigned_range")),
    )
    let _ = lemma(bits + "_decomp", "∀ x : \{word}, x == \{value}(\{bits}(x))", seq([
      gens, have(total(positions), seq([@tactics.match_mp_tac(mapped), meson([range])])),
      asm_rw([one_bits, @equal.sym(reconstruct), thm("integers_repr_unsigned")]),
    ]))
  }
}

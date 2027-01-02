///|
fn define_bits() -> Unit raise {
  // HOL's word library already owns bit(index, word).
  def_q(
    "stream_bit",
    q(
      (
        #|stream_bit((input : List[Word[8]]), p) ==
        #|  MOD(DIV(val(EL(DIV(p, 8), input)), EXP(2, MOD(p, 8))), 2)
      ),
    ),
  )
  lift_in_bits()
  prim_q(
    "le_bits",
    q(
      (
        #|le_bits((input : List[Word[8]]), (p : Num), 0) == 0 &&
        #|  le_bits(input, p, SUC(k)) == stream_bit(input, p) + 2 * le_bits(input, p + 1, k)
      ),
    ),
  )
  def_q(
    "readLE",
    q(
      (
        #|readLE(input, p, k) ==
        #|  (if in_bits(input, p, k) { SOME(le_bits(input, p, k)) } else { NONE })
      ),
    ),
  )
  lift_align_byte()
  let _ = lemma_q(
    "readLE_bounds",
    q(
      (
        #|∀ input : List[Word[8]], ∀ p : Num, ∀ k : Num, ∀ x : Num,
        #|  readLE(input, p, k) == SOME(x) →
        #|  p + k <= 8 * LENGTH(input)
      ),
    ),
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      rw([@logic.thm("readLE"), @logic.thm("in_bits")]),
      @class.cond_cases_tac,
      arw([
        @ind_types.thm("option_DISTINCT"),
        @equal.gsym(@ind_types.thm("option_DISTINCT")),
      ]),
    ]),
  )
  let _ = lemma_q(
    "align_byte_bounds",
    q("∀ p : Num, p <= align_byte(p) && align_byte(p) < p + 8"),
    seq([
      @tactics.gen_tac,
      rw([@logic.thm("align_byte")]),
      mp_at(@arith.thm("DIVISION"), [q("p + 7"), q("8")]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma_q(
    "stream_bit_bound",
    q("∀ input : List[Word[8]], ∀ p : Num, stream_bit(input, p) < 2"),
    rw([
      @logic.thm("stream_bit"),
      @arith.thm("MOD_LT_EQ"),
      arith_q(q("!(2 == 0)")),
    ]),
  )
  let _ = lemma_q(
    "le_bits_bound",
    q(
      (
        #|∀ k : Num, ∀ input : List[Word[8]], ∀ p : Num,
        #|  le_bits(input, p, k) < EXP(2, k)
      ),
    ),
    seq([
      @nums.induct_tac,
      rw([@logic.thm("le_bits"), @arith.thm("EXP"), arith_q(q("0 < 1"))]),
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.first_x_assum(th => mp_at(th, [q("input"), q("p + 1")])),
      mp_at(thm("stream_bit_bound"), [q("input"), q("p")]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma_q(
    "num_of_bytes_bound",
    q("∀ bs : List[Word[8]], num_of_bytes(bs) < EXP(256, LENGTH(bs))"),
    seq([
      @lists.list_induct_tac,
      rw([@wasm.thm("num_of_bytes"), @lists.thm("LENGTH"), @arith.thm("EXP")]),
      @tactics.try_tac(@int.arith_tac),
      mp_at(@words.thm("VAL_BOUND"), [q("(h : Word[8])")]),
      rw([@words.thm("DIMINDEX_8")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.pop_assum(th => @tactics.mp_tac(th)),
      @int.arith_tac,
    ]),
  )
  let _ = lemma_q(
    "val_word_small",
    q("∀ m : Num, m < 4294967296 → val((word(m) : Word[32])) == m"),
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.match_mp_tac(@arith.thm("MOD_LT")),
      @tactics.first_assum(th => @tactics.accept_tac(th)),
    ]),
  )
}

///|
fn define_bits() -> Unit raise {
  // HOL's word library already owns bit(index, word).
  def(
    "stream_bit",
    "stream_bit((input : \{bs}), p) == MOD(DIV(val(EL(DIV(p, 8), input)), EXP(2, MOD(p, 8))), 2)",
  )
  def(
    "in_bits",
    "in_bits((input : \{bs}), p, k) == (p + k <= 8 * LENGTH(input))",
  )
  prim(
    "le_bits",
    "le_bits((input : \{bs}), (p : Num), 0) == 0 && le_bits(input, p, SUC(k)) == stream_bit(input, p) + 2 * le_bits(input, p + 1, k)",
  )
  def(
    "readLE", "readLE(input, p, k) == (if in_bits(input, p, k) { SOME(le_bits(input, p, k)) } else { NONE })",
  )
  def("align_byte", "align_byte(p) == 8 * DIV(p + 7, 8)")
  let _ = lemma(
    "readLE_bounds",
    "∀ input : \{bs}, ∀ p : Num, ∀ k : Num, ∀ x : Num, readLE(input, p, k) == SOME(x) → p + k <= 8 * LENGTH(input)",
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
  let _ = lemma(
    "align_byte_bounds",
    "∀ p : Num, p <= align_byte(p) && align_byte(p) < p + 8",
    seq([
      @tactics.gen_tac,
      rw([@logic.thm("align_byte")]),
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List([tm("(p : Num) + 7"), tm("8")]),
          @arith.thm("DIVISION"),
        ),
      ),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "stream_bit_bound",
    "∀ input : \{bs}, ∀ p : Num, stream_bit(input, p) < 2",
    rw([@logic.thm("stream_bit"), @arith.thm("MOD_LT_EQ"), arith("!(2 == 0)")]),
  )
  let _ = lemma(
    "le_bits_bound",
    "∀ k : Num, ∀ input : \{bs}, ∀ p : Num, le_bits(input, p, k) < EXP(2, k)",
    seq([
      @nums.induct_tac,
      rw([@logic.thm("le_bits"), @arith.thm("EXP"), arith("0 < 1")]),
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.first_x_assum(th => {
        @tactics.mp_tac(
          @bool.ispecl(
            @list.List([tm("(input : \{bs})"), tm("(p : Num) + 1")]),
            th,
          ),
        )
      }),
      @tactics.mp_tac(at("stream_bit_bound", ["(input : \{bs})", "(p : Num)"])),
      @int.arith_tac,
    ]),
  )
}

// CompCert's lib/Integers.v (v3.18): machine integers. This file has the
// comparisons, the functor Make's definitions (Integers.v lines 61-320) and
// its first properties: modulus and ranges, modulo arithmetic, the
// coercions between Z and int, zero and one, equality, addition,
// negation, subtraction and multiplication (lines 320-860).
//
// Differences from Coq:
// - The functor `Make(WS)` is HOL's polymorphism over the word size: a
//   machine integer of wordsize n is a word, `Word[N]` with
//   dimindex(UNIV : N -> Bool) = n, from library/words. Int is
//   `Word[32]`, Int64 `Word[64]`, Byte `Word[8]`, and Ptrofs `Word[64]`
//   (RISC-V with Archi.ptr64 true).
// - Int.x (for every instance of Make) is integers_x: the obvious int_x
//   clashes with HOL's own int_add, int_sub, ... on Int. Coq's lemma
//   Int.add_commut is integers_add_commut.
// - wordsize, zwordsize, modulus, half_modulus, max_unsigned, max_signed
//   and min_signed are not constants: their type does not mention N, which
//   HOL requires of a polymorphic constant. They are written out (as
//   dimindex(UNIV : N -> Bool), two_power_nat(...), and so on, with Coq's
//   definitions), and so is eqm, which is eqmod(modulus, x, y).
// - The record `int` (a Z with a range proof) is the word: `unsigned` is
//   int_of_num(val(x)) and `repr` is iword. signed keeps Coq's definition;
//   integers_signed_ival relates it to the words library's ival.
// - and, or and xor are word_and, word_or and word_xor (HOL's Int has no
//   bitwise operations), and rol and ror are word_rol and word_ror by
//   unsigned(y), which take the amount modulo wordsize as Coq does. The
//   other operations keep Coq's definitions, with Z.shiftl by y as
//   multiplication by two_p(y) and Z.shiftr as zdiv by two_p(y). The
//   lemmas integers_add_word ... integers_neg_word (not in Coq) prove the
//   arithmetic operations equal to the word operations, so that the
//   algebraic lemmas follow by word_rule.
// - Coq's bool results (eq, lt, ltu, cmp, ...) are HOL's bool, and
//   is_false and is_true are equations.
// - testbit x i is bit(num_of_int(i), x) for 0 <= i (Coq: Z.testbit of
//   unsigned x, which is false above the word size, as bit is).
// - integers_one_bits.mbt proves the range and decomposition lemmas for
//   one_bits and Int64.one_bits' used by the RISC-V instruction selectors.
// - integers_power2.mbt relates the singleton-bit recognizer to
//   Z_is_power2. integers_pow2_ops.mbt proves the multiplication,
//   division and mask identities, including the 32-bit shift counts
//   for RV64 division.
// - Not ported yet: divmodu2 and divmods2 (x86 only);
//   the lemmas stated with Z.testbit (eqm_same_bits, same_bits_eqm,
//   testbit_repr, bits_signed); sign_bit_of_unsigned,
//   two_wordsize_max_unsigned and max_signed_unsigned; sub_add_not_3,
//   sub_borrow_add_carry and the add/or connections (Z_add_is_or ...
//   add_and); bits_shl, bits_shru, bits_shr, and/or/xor with shr, the
//   shift compositions (shl_shl, shru_shru, shr_shr, and_shr_shru,
//   shr_and_shru_and, shru_lt_zero, shr_lt_zero) and the rotations;
//   shifted_or_is_add; shrx_shr, shrx_shr_2 and shrx_carry; bits_zero_ext,
//   bits_sign_ext, the widen and narrow lemmas (but
//   zero_ext_idem, sign_ext_idem and sign_ext_zero_ext, which Coq derives
//   from them, are proved directly, through integers_zzero_ext_idem and
//   integers_zsign_ext_eqmod, not in Coq), shru_shl, shr_shl and the shift/extension lemmas after them;
//   lt_sub_overflow, no_overlap and no_overlap_sound; and size.
//   The three bitfield operations at lines 3443-3453 are included for
//   Cop.v. The 32-bit extraction-by-shifts and insertion lemmas, including
//   zero_ext_and, are in integers_bitfield.mbt for Cshmgen.
//   From Int64: the bit-level lemmas (bits_shl'
//   ...), the shift compositions and extensions with primed shifts,
//   shrx'_carry, shrx'_shr_2, or_ror', bits_hiword, bits_ofwords,
//   ofwords_add'', the decompositions
//   of shifts, add, sub, mul and comparisons, mul'_mulhu and int_sub_ltu.
//   From Ptrofs: the section AGREE32 (Archi.ptr64 = false), and
//   modulus_eq64 and eqm64, which say Int64's modulus is Ptrofs', true by
//   definition here.
// - Int64 and Ptrofs additions are int64_x and ptrofs_x at Word[64], with
//   Int.int as Word[32]; int64_ofwords_join (not in Coq) proves ofwords
//   equal to the words library's word_join, and ptrofs_agree64_eq that
//   agree64 is equality.
// - integers_half_modulus_exp and two_power_nat_S_half (not in Coq) give
//   half_modulus as a power of 2.

///|
/// The word type of the functor's instance, with its size N.
let w : String = "Word[N]"

///|
let dim : String = "dimindex((UNIV : (N) -> Bool))"

///|
let zwordsize : String = "int_of_num(\{dim})"

///|
let modulus : String = "two_power_nat(\{dim})"

///|
let half_modulus : String = "zdiv(\{modulus}, int_of_num(2))"

///|
let max_unsigned : String = "(\{modulus} - int_of_num(1))"

///|
let max_signed : String = "(\{half_modulus} - int_of_num(1))"

///|
let min_signed : String = "(-\{half_modulus})"

///|
fn define_integers() -> Unit raise {
  let _ = datatype("comparison", "enum Comparison { Ceq; Cne; Clt; Cle; Cgt; Cge }")
  let _ = def(
    "negate_comparison",
    "(negate_comparison : (Comparison) -> Comparison)(Ceq) == Cne && negate_comparison(Cne) == Ceq && negate_comparison(Clt) == Cge && negate_comparison(Cle) == Cgt && negate_comparison(Cgt) == Cle && negate_comparison(Cge) == Clt",
  )
  let _ = def(
    "swap_comparison",
    "(swap_comparison : (Comparison) -> Comparison)(Ceq) == Ceq && swap_comparison(Cne) == Cne && swap_comparison(Clt) == Cgt && swap_comparison(Cle) == Cge && swap_comparison(Cgt) == Clt && swap_comparison(Cge) == Cle",
  )
  let u = (x : String) => "integers_unsigned(\{x})"
  let s = (x : String) => "integers_signed(\{x})"
  let _ = def("integers_unsigned", "∀ x : \{w}, integers_unsigned(x) == int_of_num(val(x))")
  let _ = def(
    "integers_signed",
    "∀ x : \{w}, integers_signed(x) == (if \{u("x")} < \{half_modulus} { \{u("x")} } else { \{u("x")} - \{modulus} })",
  )
  let _ = def("integers_repr", "∀ z : Int, (integers_repr : (Int) -> \{w})(z) == iword(z)")
  let _ = def("integers_zero", "(integers_zero : \{w}) == integers_repr(int_of_num(0))")
  let _ = def("integers_one", "(integers_one : \{w}) == integers_repr(int_of_num(1))")
  let _ = def("integers_mone", "(integers_mone : \{w}) == integers_repr(-int_of_num(1))")
  let _ = def("integers_iwordsize", "(integers_iwordsize : \{w}) == integers_repr(\{zwordsize})")
  let bin = (name : String, rhs : String) => def(
    "integers_" + name,
    "∀ x : \{w}, ∀ y : \{w}, (integers_\{name} : (\{w}, \{w}) -> \{w})(x, y) == \{rhs}",
  )
  let rel = (name : String, rhs : String) => def(
    "integers_" + name,
    "∀ x : \{w}, ∀ y : \{w}, integers_\{name}(x, y) == (\{rhs})",
  )
  let _ = rel("eq", "(\{u("x")} == \{u("y")})")
  let _ = rel("lt", "\{s("x")} < \{s("y")}")
  let _ = rel("ltu", "\{u("x")} < \{u("y")}")
  let _ = def("integers_neg", "∀ x : \{w}, (integers_neg : (\{w}) -> \{w})(x) == integers_repr(-\{u("x")})")
  let _ = bin("add", "integers_repr(\{u("x")} + \{u("y")})")
  let _ = bin("sub", "integers_repr(\{u("x")} - \{u("y")})")
  let _ = bin("mul", "integers_repr(\{u("x")} * \{u("y")})")
  let _ = bin("divs", "integers_repr(zquot(\{s("x")}, \{s("y")}))")
  let _ = bin("mods", "integers_repr(zrem(\{s("x")}, \{s("y")}))")
  let _ = bin("divu", "integers_repr(zdiv(\{u("x")}, \{u("y")}))")
  let _ = bin("modu", "integers_repr(zmod(\{u("x")}, \{u("y")}))")
  let _ = bin("and", "word_and(x, y)")
  let _ = bin("or", "word_or(x, y)")
  let _ = bin("xor", "word_xor(x, y)")
  let _ = def("integers_not", "∀ x : \{w}, (integers_not : (\{w}) -> \{w})(x) == integers_xor(x, integers_mone)")
  let _ = bin("shl", "integers_repr(\{u("x")} * two_p(\{u("y")}))")
  let _ = bin("shru", "integers_repr(zdiv(\{u("x")}, two_p(\{u("y")})))")
  let _ = bin("shr", "integers_repr(zdiv(\{s("x")}, two_p(\{u("y")})))")
  let _ = bin("rol", "word_rol(x, val(y))")
  let _ = bin("ror", "word_ror(x, val(y))")
  let _ = def(
    "integers_rolm",
    "∀ x : \{w}, ∀ a : \{w}, ∀ m : \{w}, (integers_rolm : (\{w}, \{w}, \{w}) -> \{w})(x, a, m) == integers_and(integers_rol(x, a), m)",
  )
  let _ = bin("shrx", "integers_divs(x, integers_shl(integers_one, y))")
  let _ = bin("mulhu", "integers_repr(zdiv(\{u("x")} * \{u("y")}, \{modulus}))")
  let _ = bin("mulhs", "integers_repr(zdiv(\{s("x")} * \{s("y")}, \{modulus}))")
  let _ = def(
    "integers_negative",
    "∀ x : \{w}, (integers_negative : (\{w}) -> \{w})(x) == (if integers_lt(x, integers_zero) { integers_one } else { integers_zero })",
  )
  let tern = (name : String, c : String, rhs : String) => def(
    "integers_" + name,
    "∀ x : \{w}, ∀ y : \{w}, ∀ \{c} : \{w}, (integers_\{name} : (\{w}, \{w}, \{w}) -> \{w})(x, y, \{c}) == \{rhs}",
  )
  let in_signed = (e : String) => "\{min_signed} <= \{e} && \{e} <= \{max_signed}"
  let _ = tern(
    "add_carry",
    "cin",
    "(if \{u("x")} + \{u("y")} + \{u("cin")} < \{modulus} { integers_zero } else { integers_one })",
  )
  let _ = tern(
    "add_overflow",
    "cin",
    "(if \{in_signed("(" + s("x") + " + " + s("y") + " + " + s("cin") + ")")} { integers_zero } else { integers_one })",
  )
  let _ = tern(
    "sub_borrow",
    "bin",
    "(if \{u("x")} - \{u("y")} - \{u("bin")} < int_of_num(0) { integers_one } else { integers_zero })",
  )
  let _ = tern(
    "sub_overflow",
    "bin",
    "(if \{in_signed("(" + s("x") + " - " + s("y") + " - " + s("bin") + ")")} { integers_zero } else { integers_one })",
  )
  let _ = bin(
    "shr_carry",
    "(if integers_lt(x, integers_zero) && !integers_eq(integers_and(x, integers_sub(integers_shl(integers_one, y), integers_one)), integers_zero) { integers_one } else { integers_zero })",
  )
  let _ = def(
    "integers_zero_ext",
    "∀ n : Int, ∀ x : \{w}, (integers_zero_ext : (Int, \{w}) -> \{w})(n, x) == integers_repr(zzero_ext(n, \{u("x")}))",
  )
  let _ = def(
    "integers_sign_ext",
    "∀ n : Int, ∀ x : \{w}, (integers_sign_ext : (Int, \{w}) -> \{w})(n, x) == integers_repr(zsign_ext(n, \{u("x")}))",
  )
  let fields = "∀ pos : Int, ∀ width : Int, ∀ n : \{w}"
  let shifted = "integers_shru(n, integers_repr(pos))"
  let _ = def(
    "integers_unsigned_bitfield_extract",
    "\{fields}, integers_unsigned_bitfield_extract(pos, width, n) == integers_zero_ext(width, \{shifted})",
  )
  let _ = def(
    "integers_signed_bitfield_extract",
    "\{fields}, integers_signed_bitfield_extract(pos, width, n) == integers_sign_ext(width, \{shifted})",
  )
  let _ = def(
    "integers_bitfield_insert",
    (
      $|\{fields}, ∀ p : \{w}, integers_bitfield_insert(pos, width, n, p) ==
      $|  ((mask : \{w}) => integers_or(integers_shl(integers_zero_ext(width, p), integers_repr(pos)),
      $|    integers_and(n, integers_not(mask))))(integers_shl(integers_repr(two_p(width) - int_of_num(1)), integers_repr(pos)))
    ),
  )
  let cmp = (name : String, lt : String) => def(
    "integers_" + name,
    "(integers_\{name} : (Comparison, \{w}, \{w}) -> Bool)(Ceq, x, y) == integers_eq(x, y) && integers_\{name}(Cne, x, y) == !integers_eq(x, y) && integers_\{name}(Clt, x, y) == \{lt}(x, y) && integers_\{name}(Cle, x, y) == !\{lt}(y, x) && integers_\{name}(Cgt, x, y) == \{lt}(y, x) && integers_\{name}(Cge, x, y) == !\{lt}(x, y)",
  )
  let _ = cmp("cmp", "integers_lt")
  let _ = cmp("cmpu", "integers_ltu")
  let _ = def("integers_is_false", "∀ x : \{w}, integers_is_false(x) == (x == integers_zero)")
  let _ = def("integers_is_true", "∀ x : \{w}, integers_is_true(x) == !(x == integers_zero)")
  let _ = def(
    "integers_notbool",
    "∀ x : \{w}, (integers_notbool : (\{w}) -> \{w})(x) == (if integers_eq(x, integers_zero) { integers_one } else { integers_zero })",
  )
}

///|
fn prove_integers() -> Unit raise {
  let tpn = thm("two_power_nat")
  let unsigned = thm("integers_unsigned")
  let signed = thm("integers_signed")
  let repr = thm("integers_repr")
  let iword_word = @equal.gsym(@words.thm("WORD_IWORD"))
  let of_num_pow = @equal.gsym(@int.thm("INT_OF_NUM_POW"))
  let dim_ge_1 = @bool.ispec(tm("(UNIV : (N) -> Bool)"), @cart.thm("DIMINDEX_GE_1"))
  // half_modulus is 2^(wordsize - 1)
  let half_succ = lemma(
    "two_power_nat_S_half",
    "∀ m : Num, zdiv(two_power_nat(m + 1), int_of_num(2)) == int_of_num(EXP(2, m))",
    seq([
      @tactics.gen_tac,
      rw([tpn, @arith.thm("EXP_ADD"), @arith.thm("EXP_1"), arith_rule("∀ a : Num, a * 2 == 2 * a")]),
      have("int_of_num(0) < int_of_num(2)", int_arith()),
      asm_simp([thm("zdiv_pos")]),
      @tactics.match_mp_tac(@int.thm("INT_DIV_UNIQ")),
      @tactics.exists_tac(tm("int_of_num(0)")),
      rw([@equal.gsym(@int.thm("INT_OF_NUM_MUL"))]),
      int_arith(),
    ]),
  )
  let half = lemma(
    "integers_half_modulus_exp",
    "\{half_modulus} == int_of_num(EXP(2, \{dim} - 1))",
    seq([
      @tactics.mp_tac(@bool.ispec(tm("\{dim} - 1"), half_succ)),
      @tactics.mp_tac(dim_ge_1),
      @tactics.disch_then(th => rw([@drule.match_mp(arith_rule("∀ n : Num, 1 <= n → n - 1 + 1 == n"))(th)])),
      rw([]),
    ]),
  )
  // the moduli as powers of 2 in Int, as the words library writes them
  let norm = rw([half, tpn, of_num_pow])
  let pow_pos = have(
    "int_of_num(0) < pow(int_of_num(2), \{dim})",
    seq([@tactics.match_mp_tac(@int.thm("INT_POW_LT")), int_arith()]),
  )
  let asm_norm_arith = seq([
    @tactics.repeat_tac(@tactics.first_x_assum(th => @tactics.mp_tac(th))),
    norm,
    int_arith(),
  ])
  // bridges to the words library
  let signed_ival = lemma(
    "integers_signed_ival",
    "∀ x : \{w}, integers_signed(x) == ival(x)",
    rw([signed, unsigned, @words.thm("ival"), half, tpn, @int.thm("INT_OF_NUM_POW"), @int.thm("INT_OF_NUM_LT")]),
  )
  let wordify = (name : String, stmt : String, defs : Array[@kernel.Thm]) => lemma(
    name,
    stmt,
    rw(
      defs +
      [
        repr,
        unsigned,
        @words.thm("IWORD_INT_ADD"),
        @words.thm("IWORD_INT_SUB"),
        @words.thm("IWORD_INT_MUL"),
        @words.thm("IWORD_INT_NEG"),
        iword_word,
        @words.thm("WORD_VAL"),
      ],
    ),
  )
  let add_word = wordify(
    "integers_add_word",
    "∀ x : \{w}, ∀ y : \{w}, integers_add(x, y) == word_add(x, y)",
    [thm("integers_add")],
  )
  let sub_word = wordify(
    "integers_sub_word",
    "∀ x : \{w}, ∀ y : \{w}, integers_sub(x, y) == word_sub(x, y)",
    [thm("integers_sub")],
  )
  let mul_word = wordify(
    "integers_mul_word",
    "∀ x : \{w}, ∀ y : \{w}, integers_mul(x, y) == word_mul(x, y)",
    [thm("integers_mul")],
  )
  let neg_word = wordify("integers_neg_word", "∀ x : \{w}, integers_neg(x) == word_neg(x)", [
    thm("integers_neg"),
  ])
  let zero_word = wordify("integers_zero_word", "(integers_zero : \{w}) == word(0)", [
    thm("integers_zero"),
  ])
  let one_word = wordify("integers_one_word", "(integers_one : \{w}) == word(1)", [
    thm("integers_one"),
  ])
  let mone_word = wordify("integers_mone_word", "(integers_mone : \{w}) == word_neg(word(1))", [
    thm("integers_mone"),
  ])
  let to_words = [add_word, sub_word, mul_word, neg_word, zero_word, one_word, mone_word]
  let by_words = seq([rw(to_words), by_rule(@words.word_rule)])
  // properties of modulus, max_unsigned, etc.
  let _ = lemma(
    "integers_half_modulus_modulus",
    "\{modulus} == int_of_num(2) * \{half_modulus}",
    seq([
      have(
        "EXP(2, \{dim}) == 2 * EXP(2, \{dim} - 1)",
        seq([
          @tactics.mp_tac(dim_ge_1),
          @tactics.spec_tac(tm(dim), tm("(n : Num)")),
          @nums.induct_tac,
          rw([@arith.thm("EXP"), arith_rule("∀ n : Num, SUC(n) - 1 == n"), arith_rule("!(1 <= 0)")]),
        ]),
      ),
      asm_rw([half, tpn, @equal.gsym(@int.thm("INT_OF_NUM_MUL"))]),
    ]),
  )
  let _ = lemma(
    "integers_half_modulus_pos",
    "\{half_modulus} > int_of_num(0)",
    seq([norm, @tactics.mp_tac(@bool.ispec(tm("\{dim} - 1"), @bool.ispec(tm("int_of_num(2)"), @int.thm("INT_POW_LT")))), int_arith()]),
  )
  let _ = lemma(
    "integers_min_signed_neg",
    "\{min_signed} < int_of_num(0)",
    seq([norm, @tactics.mp_tac(@bool.ispec(tm("\{dim} - 1"), @bool.ispec(tm("int_of_num(2)"), @int.thm("INT_POW_LT")))), int_arith()]),
  )
  let _ = lemma(
    "integers_max_signed_pos",
    "\{max_signed} >= int_of_num(0)",
    seq([norm, @tactics.mp_tac(@bool.ispec(tm("\{dim} - 1"), @bool.ispec(tm("int_of_num(2)"), @int.thm("INT_POW_LT")))), int_arith()]),
  )
  let _ = lemma(
    "integers_wordsize_max_unsigned",
    "\{zwordsize} <= \{max_unsigned}",
    seq([
      rw([tpn]),
      @tactics.mp_tac(@bool.ispec(tm(dim), @arith.thm("LT_POW2_REFL"))),
      rw([@equal.gsym(@int.thm("INT_OF_NUM_LT"))]),
      int_arith(),
    ]),
  )
  let unsigned_repr_eq = lemma(
    "integers_unsigned_repr_eq",
    "∀ x : Int, integers_unsigned((integers_repr : (Int) -> \{w})(x)) == zmod(x, \{modulus})",
    seq([
      @tactics.gen_tac,
      norm,
      pow_pos,
      asm_simp([thm("zmod_pos")]),
      rw([unsigned, repr]),
      @simp.once_rewrite_tac(ths([@equal.gsym(@words.thm("IWORD_REM_SIZE"))])),
      rw([@words.thm("INT_VAL_IWORD_EQ")]),
      have("!(pow(int_of_num(2), \{dim}) == int_of_num(0))", asm_int_arith()),
      asm_simp([@int.thm("INT_REM_POS"), @int.thm("INT_LT_REM")]),
    ]),
  )
  let _ = lemma(
    "integers_signed_repr_eq",
    "∀ x : Int, integers_signed((integers_repr : (Int) -> \{w})(x)) == (if zmod(x, \{modulus}) < \{half_modulus} { zmod(x, \{modulus}) } else { zmod(x, \{modulus}) - \{modulus} })",
    rw([signed, unsigned_repr_eq]),
  )
  // modulo arithmetic: eqm is eqmod(modulus, _, _)
  let eqm = (x : String, y : String) => "eqmod(\{modulus}, \{x}, \{y})"
  let tpn_pos = thm("two_power_nat_pos")
  let eqmod_lemmas = [
    thm("eqmod_refl"),
    thm("eqmod_refl2"),
    thm("eqmod_sym"),
    thm("eqmod_trans"),
    thm("eqmod_small_eq"),
    thm("eqmod_add"),
    thm("eqmod_neg"),
    thm("eqmod_sub"),
    thm("eqmod_mult"),
    tpn_pos,
  ]
  let by_eqmod = meson(eqmod_lemmas)
  let i = (v : String) => "∀ \{v} : Int, "
  let _ = lemma("integers_eqm_refl", i("x") + eqm("x", "x"), by_eqmod)
  let _ = lemma("integers_eqm_refl2", i("x") + i("y") + "x == y → " + eqm("x", "y"), by_eqmod)
  let _ = lemma("integers_eqm_sym", i("x") + i("y") + eqm("x", "y") + " → " + eqm("y", "x"), by_eqmod)
  let _ = lemma(
    "integers_eqm_trans",
    i("x") + i("y") + i("z") + eqm("x", "y") + " && " + eqm("y", "z") + " → " + eqm("x", "z"),
    by_eqmod,
  )
  let _ = lemma(
    "integers_eqm_small_eq",
    i("x") + i("y") + eqm("x", "y") + " && int_of_num(0) <= x && x < \{modulus} && int_of_num(0) <= y && y < \{modulus} → x == y",
    by_eqmod,
  )
  let four = i("a") + i("b") + i("c") + i("d")
  let _ = lemma(
    "integers_eqm_add",
    four + eqm("a", "b") + " && " + eqm("c", "d") + " → " + eqm("a + c", "b + d"),
    by_eqmod,
  )
  let _ = lemma("integers_eqm_neg", i("x") + i("y") + eqm("x", "y") + " → " + eqm("-x", "-y"), by_eqmod)
  let _ = lemma(
    "integers_eqm_sub",
    four + eqm("a", "b") + " && " + eqm("c", "d") + " → " + eqm("a - c", "b - d"),
    by_eqmod,
  )
  let _ = lemma(
    "integers_eqm_mult",
    four + eqm("a", "c") + " && " + eqm("b", "d") + " → " + eqm("a * b", "c * d"),
    by_eqmod,
  )
  // the coercions between Z and int
  let r = (x : String) => "(integers_repr : (Int) -> \{w})(\{x})"
  let samerepr = lemma(
    "integers_eqm_samerepr",
    i("x") + i("y") + eqm("x", "y") + " → " + r("x") + " == " + r("y"),
    seq([rw([thm("eqmod"), repr, @words.thm("IWORD_EQ"), tpn, of_num_pow]), by_rule(@int.integer_rule)]),
  )
  let eqm_unsigned_repr = lemma(
    "integers_eqm_unsigned_repr",
    i("z") + eqm("z", "integers_unsigned(" + r("z") + ")"),
    seq([rw([unsigned_repr_eq]), meson([thm("eqmod_sym"), thm("eqmod_mod"), tpn_pos])]),
  )
  let _ = lemma(
    "integers_eqm_unsigned_repr_l",
    i("a") + i("b") + eqm("a", "b") + " → " + eqm("integers_unsigned(" + r("a") + ")", "b"),
    meson(eqmod_lemmas + [eqm_unsigned_repr]),
  )
  let _ = lemma(
    "integers_eqm_unsigned_repr_r",
    i("a") + i("b") + eqm("a", "b") + " → " + eqm("a", "integers_unsigned(" + r("b") + ")"),
    meson(eqmod_lemmas + [eqm_unsigned_repr]),
  )
  let _ = lemma(
    "integers_eqm_signed_unsigned",
    "∀ x : \{w}, " + eqm("integers_signed(x)", "integers_unsigned(x)"),
    seq([
      rw([signed, thm("eqmod")]),
      @tactics.gen_tac,
      @class.cond_cases_tac,
      @tactics.first(@list.List([
        seq([@tactics.exists_tac(tm("int_of_num(0)")), int_arith()]),
        seq([@tactics.exists_tac(tm("-int_of_num(1)")), int_arith()]),
      ])),
    ]),
  )
  let unsigned_range = lemma(
    "integers_unsigned_range",
    "∀ i : \{w}, int_of_num(0) <= integers_unsigned(i) && integers_unsigned(i) < \{modulus}",
    seq([@tactics.gen_tac, rw([unsigned, tpn, @int.thm("INT_OF_NUM_LE"), @int.thm("INT_OF_NUM_LT"), @words.thm("VAL_BOUND")]), arith()]),
  )
  let _ = lemma(
    "integers_unsigned_range_2",
    "∀ i : \{w}, int_of_num(0) <= integers_unsigned(i) && integers_unsigned(i) <= \{max_unsigned}",
    seq([@tactics.gen_tac, @tactics.mp_tac(@bool.ispec(tm("(i : \{w})"), unsigned_range)), int_arith()]),
  )
  let _ = lemma(
    "integers_signed_range",
    "∀ i : \{w}, \{min_signed} <= integers_signed(i) && integers_signed(i) <= \{max_signed}",
    seq([
      @tactics.gen_tac,
      rw([signed_ival]),
      @tactics.mp_tac(@bool.ispec(tm("(i : \{w})"), @words.thm("IVAL_BOUND"))),
      norm,
      int_arith(),
    ]),
  )
  let repr_unsigned = lemma(
    "integers_repr_unsigned",
    "∀ i : \{w}, integers_repr(integers_unsigned(i)) == i",
    rw([repr, unsigned, iword_word, @words.thm("WORD_VAL")]),
  )
  let _ = lemma(
    "integers_repr_signed",
    "∀ i : \{w}, integers_repr(integers_signed(i)) == i",
    rw([repr, signed_ival, @words.thm("IWORD_IVAL")]),
  )
  let _ = lemma(
    "integers_eqm_repr_eq",
    "∀ x : Int, ∀ y : \{w}, " + eqm("x", "integers_unsigned(y)") + " → integers_repr(x) == y",
    seq([strip(), @tactics.first_x_assum(th => rw([@drule.match_mp(samerepr)(th), repr_unsigned]))]),
  )
  let unsigned_repr = lemma(
    "integers_unsigned_repr",
    "∀ z : Int, int_of_num(0) <= z && z <= \{max_unsigned} → integers_unsigned(" + r("z") + ") == z",
    seq([strip(), rw([unsigned, repr, @words.thm("INT_VAL_IWORD_EQ")]), asm_norm_arith]),
  )
  let signed_repr = lemma(
    "integers_signed_repr",
    "∀ z : Int, \{min_signed} <= z && z <= \{max_signed} → integers_signed(" + r("z") + ") == z",
    seq([strip(), rw([signed_ival, repr]), @tactics.match_mp_tac(@words.thm("IVAL_IWORD")), asm_norm_arith]),
  )
  let _ = lemma(
    "integers_signed_eq_unsigned",
    "∀ x : \{w}, integers_unsigned(x) <= \{max_signed} → integers_signed(x) == integers_unsigned(x)",
    seq([strip(), have("integers_unsigned((x : \{w})) < \{half_modulus}", asm_int_arith()), asm_rw([signed])]),
  )
  let _ = lemma(
    "integers_signed_positive",
    "∀ x : \{w}, (integers_signed(x) >= int_of_num(0)) == (integers_unsigned(x) <= \{max_signed})",
    seq([
      @tactics.gen_tac,
      @tactics.mp_tac(@bool.ispec(tm("(x : \{w})"), unsigned_range)),
      rw([signed]),
      @class.cond_cases_tac,
      asm_int_arith(),
    ]),
  )
  // zero, one, minus one
  let unsigned_zero = lemma(
    "integers_unsigned_zero",
    "integers_unsigned((integers_zero : \{w})) == int_of_num(0)",
    rw([unsigned, zero_word, @words.thm("VAL_WORD_0")]),
  )
  let unsigned_one = lemma(
    "integers_unsigned_one",
    "integers_unsigned((integers_one : \{w})) == int_of_num(1)",
    rw([unsigned, one_word, @words.thm("VAL_WORD_1")]),
  )
  let _ = lemma(
    "integers_unsigned_mone",
    "integers_unsigned((integers_mone : \{w})) == \{modulus} - int_of_num(1)",
    seq([
      rw([thm("integers_mone"), unsigned_repr_eq]),
      norm,
      pow_pos,
      asm_simp([thm("zmod_pos")]),
      @tactics.match_mp_tac(@int.thm("INT_REM_UNIQ")),
      @tactics.exists_tac(tm("-int_of_num(1)")),
      asm_int_arith(),
    ]),
  )
  let _ = lemma(
    "integers_signed_zero",
    "integers_signed((integers_zero : \{w})) == int_of_num(0)",
    rw([signed_ival, zero_word, @words.thm("IVAL_WORD_0")]),
  )
  let exp_pos = have(
    "0 < EXP(2, \{dim} - 1)",
    seq([rw([@arith.thm("EXP_LT_0")]), @tactics.conv_tac(@calc_num.num_reduce_conv), rw([])]),
  )
  let _ = lemma(
    "integers_signed_one",
    "\{zwordsize} > int_of_num(1) → integers_signed((integers_one : \{w})) == int_of_num(1)",
    seq([
      strip(),
      rw([thm("integers_one")]),
      @tactics.match_mp_tac(signed_repr),
      have(
        "EXP(2, 1) <= EXP(2, \{dim} - 1)",
        seq([
          rw([@arith.thm("LE_EXP")]),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          @tactics.repeat_tac(@tactics.first_x_assum(th => @tactics.mp_tac(th))),
          rw([int_arith_rule("∀ x : Int, ∀ y : Int, (x > y) == (y < x)"), @int.thm("INT_OF_NUM_LT")]),
          arith(),
        ]),
      ),
      @tactics.repeat_tac(@tactics.first_x_assum(th => @tactics.mp_tac(th))),
      rw([half, @arith.thm("EXP_1"), @equal.gsym(@int.thm("INT_OF_NUM_LE"))]),
      int_arith(),
    ]),
  )
  let _ = lemma(
    "integers_signed_mone",
    "integers_signed((integers_mone : \{w})) == -int_of_num(1)",
    seq([
      rw([thm("integers_mone")]),
      @tactics.match_mp_tac(signed_repr),
      exp_pos,
      @tactics.repeat_tac(@tactics.first_x_assum(th => @tactics.mp_tac(th))),
      rw([half, @equal.gsym(@int.thm("INT_OF_NUM_LT"))]),
      int_arith(),
    ]),
  )
  let _ = lemma(
    "integers_one_not_zero",
    "!((integers_one : \{w}) == integers_zero)",
    seq([rw([one_word, zero_word, @equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0"), @words.thm("VAL_WORD_1")]), arith()]),
  )
  let _ = lemma(
    "integers_unsigned_repr_wordsize",
    "integers_unsigned((integers_iwordsize : \{w})) == \{zwordsize}",
    seq([
      rw([thm("integers_iwordsize")]),
      @tactics.match_mp_tac(unsigned_repr),
      rw([tpn]),
      @tactics.mp_tac(@bool.ispec(tm(dim), @arith.thm("LT_POW2_REFL"))),
      rw([@equal.gsym(@int.thm("INT_OF_NUM_LT"))]),
      int_arith(),
    ]),
  )
  // equality
  let eq = thm("integers_eq")
  let eq_word = [eq, unsigned, @int.thm("INT_OF_NUM_EQ"), @words.thm("VAL_EQ")]
  let _ = lemma(
    "integers_eq_sym",
    "∀ x : \{w}, ∀ y : \{w}, integers_eq(x, y) == integers_eq(y, x)",
    seq([rw([eq]), int_arith()]),
  )
  let _ = lemma(
    "integers_eq_spec",
    "∀ x : \{w}, ∀ y : \{w}, (if integers_eq(x, y) { x == y } else { !(x == y) })",
    seq([rw(eq_word), @tactics.repeat_tac(@tactics.gen_tac), @class.cond_cases_tac, asm_rw([])]),
  )
  let _ = lemma("integers_eq_true", "∀ x : \{w}, integers_eq(x, x)", rw([eq]))
  let _ = lemma("integers_eq_false", "∀ x : \{w}, ∀ y : \{w}, !(x == y) → !integers_eq(x, y)", rw(eq_word))
  let _ = lemma("integers_same_if_eq", "∀ x : \{w}, ∀ y : \{w}, integers_eq(x, y) → x == y", rw(eq_word))
  let _ = lemma(
    "integers_eq_signed",
    "∀ x : \{w}, ∀ y : \{w}, integers_eq(x, y) == (integers_signed(x) == integers_signed(y))",
    rw(eq_word + [signed_ival, @words.thm("IVAL_EQ")]),
  )
  // addition, negation, subtraction, multiplication
  let xyz = "∀ x : \{w}, ∀ y : \{w}, ∀ z : \{w}, "
  let xy = "∀ x : \{w}, ∀ y : \{w}, "
  let x1 = "∀ x : \{w}, "
  let _ = lemma(
    "integers_add_unsigned",
    xy + "integers_add(x, y) == integers_repr(integers_unsigned(x) + integers_unsigned(y))",
    rw([thm("integers_add")]),
  )
  let via_ival = (name : String, op : String, iword_op : @kernel.Thm, bridge : @kernel.Thm) => lemma(
    name,
    xy + "integers_\{op}(x, y) == integers_repr(integers_signed(x) \{if op == "add" { "+" } else if op == "sub" { "-" } else { "*" }} integers_signed(y))",
    rw([bridge, repr, signed_ival, iword_op, @words.thm("IWORD_IVAL")]),
  )
  let _ = via_ival("integers_add_signed", "add", @words.thm("IWORD_INT_ADD"), add_word)
  let _ = lemma("integers_add_commut", xy + "integers_add(x, y) == integers_add(y, x)", by_words)
  let _ = lemma("integers_add_zero", x1 + "integers_add(x, integers_zero) == x", by_words)
  let _ = lemma("integers_add_zero_l", x1 + "integers_add(integers_zero, x) == x", by_words)
  let _ = lemma(
    "integers_add_assoc",
    xyz + "integers_add(integers_add(x, y), z) == integers_add(x, integers_add(y, z))",
    by_words,
  )
  let _ = lemma(
    "integers_add_permut",
    xyz + "integers_add(x, integers_add(y, z)) == integers_add(y, integers_add(x, z))",
    by_words,
  )
  let _ = lemma("integers_add_neg_zero", x1 + "integers_add(x, integers_neg(x)) == integers_zero", by_words)
  let carry = seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.mp_tac(@bool.ispec(tm("(x : \{w})"), unsigned_range)),
    @tactics.mp_tac(@bool.ispec(tm("(y : \{w})"), unsigned_range)),
    have("int_of_num(0) < \{modulus}", seq([@tactics.mp_tac(@bool.ispec(tm(dim), tpn_pos)), int_arith()])),
    asm_simp([thm("zmod_pos")]),
    @class.cond_cases_tac,
    rw([unsigned_zero, unsigned_one]),
    strip(),
    @tactics.match_mp_tac(@int.thm("INT_REM_UNIQ")),
    @tactics.first(@list.List([
      seq([@tactics.exists_tac(tm("int_of_num(0)")), asm_int_arith()]),
      seq([@tactics.exists_tac(tm("int_of_num(1)")), asm_int_arith()]),
      seq([@tactics.exists_tac(tm("-int_of_num(1)")), asm_int_arith()]),
    ])),
  ])
  let add_carry_th = lemma(
    "integers_unsigned_add_carry",
    xy + "integers_unsigned(integers_add(x, y)) == integers_unsigned(x) + integers_unsigned(y) - integers_unsigned(integers_add_carry(x, y, integers_zero)) * \{modulus}",
    seq([rw([thm("integers_add"), unsigned_repr_eq, thm("integers_add_carry"), unsigned_zero]), carry]),
  )
  let _ = lemma(
    "integers_unsigned_add_either",
    xy + "integers_unsigned(integers_add(x, y)) == integers_unsigned(x) + integers_unsigned(y) || integers_unsigned(integers_add(x, y)) == integers_unsigned(x) + integers_unsigned(y) - \{modulus}",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.mp_tac(@bool.ispec(tm("(y : \{w})"), @bool.ispec(tm("(x : \{w})"), add_carry_th))),
      rw([thm("integers_add_carry")]),
      @class.cond_cases_tac,
      rw([unsigned_zero, unsigned_one]),
      int_arith(),
    ]),
  )
  let _ = lemma(
    "integers_neg_repr",
    "∀ z : Int, integers_neg(" + r("z") + ") == integers_repr(-z)",
    rw([neg_word, repr, @words.thm("IWORD_INT_NEG")]),
  )
  let _ = lemma("integers_neg_zero", "integers_neg((integers_zero : \{w})) == integers_zero", by_words)
  let _ = lemma("integers_neg_involutive", x1 + "integers_neg(integers_neg(x)) == x", by_words)
  let _ = lemma(
    "integers_neg_add_distr",
    xy + "integers_neg(integers_add(x, y)) == integers_add(integers_neg(x), integers_neg(y))",
    by_words,
  )
  let _ = lemma("integers_sub_zero_l", x1 + "integers_sub(x, integers_zero) == x", by_words)
  let _ = lemma("integers_sub_zero_r", x1 + "integers_sub(integers_zero, x) == integers_neg(x)", by_words)
  let _ = lemma("integers_sub_add_opp", xy + "integers_sub(x, y) == integers_add(x, integers_neg(y))", by_words)
  let _ = lemma("integers_sub_idem", x1 + "integers_sub(x, x) == integers_zero", by_words)
  let _ = lemma(
    "integers_sub_add_l",
    xyz + "integers_sub(integers_add(x, y), z) == integers_add(integers_sub(x, z), y)",
    by_words,
  )
  let _ = lemma(
    "integers_sub_add_r",
    xyz + "integers_sub(x, integers_add(y, z)) == integers_add(integers_sub(x, z), integers_neg(y))",
    by_words,
  )
  let _ = lemma(
    "integers_sub_shifted",
    xyz + "integers_sub(integers_add(x, z), integers_add(y, z)) == integers_sub(x, y)",
    by_words,
  )
  let _ = via_ival("integers_sub_signed", "sub", @words.thm("IWORD_INT_SUB"), sub_word)
  let _ = lemma(
    "integers_unsigned_sub_borrow",
    xy + "integers_unsigned(integers_sub(x, y)) == integers_unsigned(x) - integers_unsigned(y) + integers_unsigned(integers_sub_borrow(x, y, integers_zero)) * \{modulus}",
    seq([rw([thm("integers_sub"), unsigned_repr_eq, thm("integers_sub_borrow"), unsigned_zero]), carry]),
  )
  let _ = lemma("integers_mul_commut", xy + "integers_mul(x, y) == integers_mul(y, x)", by_words)
  let _ = lemma("integers_mul_zero", x1 + "integers_mul(x, integers_zero) == integers_zero", by_words)
  let _ = lemma("integers_mul_one", x1 + "integers_mul(x, integers_one) == x", by_words)
  let _ = lemma("integers_mul_mone", x1 + "integers_mul(x, integers_mone) == integers_neg(x)", by_words)
  let _ = lemma(
    "integers_mul_assoc",
    xyz + "integers_mul(integers_mul(x, y), z) == integers_mul(x, integers_mul(y, z))",
    by_words,
  )
  let _ = lemma(
    "integers_mul_add_distr_l",
    xyz + "integers_mul(integers_add(x, y), z) == integers_add(integers_mul(x, z), integers_mul(y, z))",
    by_words,
  )
  let _ = lemma(
    "integers_mul_add_distr_r",
    xyz + "integers_mul(x, integers_add(y, z)) == integers_add(integers_mul(x, y), integers_mul(x, z))",
    by_words,
  )
  let _ = lemma(
    "integers_neg_mul_distr_l",
    xy + "integers_neg(integers_mul(x, y)) == integers_mul(integers_neg(x), y)",
    by_words,
  )
  let _ = lemma(
    "integers_neg_mul_distr_r",
    xy + "integers_neg(integers_mul(x, y)) == integers_mul(x, integers_neg(y))",
    by_words,
  )
  let _ = via_ival("integers_mul_signed", "mul", @words.thm("IWORD_INT_MUL"), mul_word)
}

///|
/// Integers.v: division and modulus (lines 860-1128), and the bitwise
/// algebra of and, or, xor and not (lines 1250-1560), the latter by
/// word_bitwise_rule.
fn prove_integers_div_bits() -> Unit raise {
  let unsigned = thm("integers_unsigned")
  let repr = thm("integers_repr")
  let signed_ival = thm("integers_signed_ival")
  let iword_word = @equal.gsym(@words.thm("WORD_IWORD"))
  let add_word = thm("integers_add_word")
  let sub_word = thm("integers_sub_word")
  let mul_word = thm("integers_mul_word")
  let neg_word = thm("integers_neg_word")
  let zero_word = thm("integers_zero_word")
  let one_word = thm("integers_one_word")
  let xy = "∀ x : \{w}, ∀ y : \{w}, "
  let xyz = "∀ x : \{w}, ∀ y : \{w}, ∀ z : \{w}, "
  let x1 = "∀ x : \{w}, "
  // Coq's Z.quot_1_r and Z.quot_m1_r
  let quot = thm("zquot")
  let abs1 = [@int.thm("INT_ABS_NEG"), @int.thm("INT_ABS_NUM"), @int.thm("INT_DIV_1")]
  let quot_1 = lemma(
    "zquot_1_r",
    "∀ a : Int, zquot(a, int_of_num(1)) == a",
    seq([@tactics.gen_tac, rw([quot] + abs1), @class.cond_cases_tac, asm_int_arith()]),
  )
  let quot_m1 = lemma(
    "zquot_m1_r",
    "∀ a : Int, zquot(a, -int_of_num(1)) == -a",
    seq([@tactics.gen_tac, rw([quot] + abs1), @class.cond_cases_tac, asm_int_arith()]),
  )
  // the quotient and remainder add up: words with the quotient as an atom
  let euclid = seq([
    strip(),
    rw([
      thm("integers_divu"),
      thm("integers_modu"),
      thm("integers_divs"),
      thm("integers_mods"),
      thm("zmod"),
      thm("zrem"),
      add_word,
      sub_word,
      mul_word,
      repr,
      unsigned,
      signed_ival,
      @words.thm("IWORD_INT_SUB"),
      @words.thm("IWORD_INT_MUL"),
      iword_word,
      @words.thm("WORD_VAL"),
      @words.thm("IWORD_IVAL"),
    ]),
    by_rule(@words.word_rule),
  ])
  let _ = lemma(
    "integers_modu_divu_Euclid",
    xy + "!(y == integers_zero) → x == integers_add(integers_mul(integers_divu(x, y), y), integers_modu(x, y))",
    euclid,
  )
  let _ = lemma(
    "integers_modu_divu",
    xy + "!(y == integers_zero) → integers_modu(x, y) == integers_sub(x, integers_mul(integers_divu(x, y), y))",
    euclid,
  )
  let _ = lemma(
    "integers_mods_divs_Euclid",
    xy + "x == integers_add(integers_mul(integers_divs(x, y), y), integers_mods(x, y))",
    euclid,
  )
  let _ = lemma(
    "integers_mods_divs",
    xy + "integers_mods(x, y) == integers_sub(x, integers_mul(integers_divs(x, y), y))",
    euclid,
  )
  let unsigned_one = thm("integers_unsigned_one")
  let one_pos = have("int_of_num(0) < int_of_num(1)", int_arith())
  let _ = lemma(
    "integers_divu_one",
    x1 + "integers_divu(x, integers_one) == x",
    seq([
      @tactics.gen_tac,
      one_pos,
      asm_simp([thm("integers_divu"), unsigned_one, thm("zdiv_pos"), @int.thm("INT_DIV_1"), thm("integers_repr_unsigned")]),
    ]),
  )
  let _ = lemma(
    "integers_divs_one",
    x1 + "\{zwordsize} > int_of_num(1) → integers_divs(x, integers_one) == x",
    seq([
      strip(),
      asm_simp([thm("integers_divs"), thm("integers_signed_one"), quot_1, thm("integers_repr_signed")]),
    ]),
  )
  let _ = lemma(
    "integers_modu_one",
    x1 + "integers_modu(x, integers_one) == integers_zero",
    seq([
      @tactics.gen_tac,
      one_pos,
      asm_simp([thm("integers_modu"), thm("zmod"), unsigned_one, thm("zdiv_pos"), @int.thm("INT_DIV_1")]),
      rw([thm("integers_zero"), int_arith_rule("∀ a : Int, a - int_of_num(1) * a == int_of_num(0)")]),
    ]),
  )
  let _ = lemma(
    "integers_divs_mone",
    x1 + "integers_divs(x, integers_mone) == integers_neg(x)",
    rw([
      thm("integers_divs"),
      thm("integers_signed_mone"),
      quot_m1,
      neg_word,
      repr,
      signed_ival,
      @words.thm("IWORD_INT_NEG"),
      @words.thm("IWORD_IVAL"),
    ]),
  )
  let _ = lemma(
    "integers_mods_mone",
    x1 + "integers_mods(x, integers_mone) == integers_zero",
    rw([
      thm("integers_mods"),
      thm("zrem"),
      thm("integers_signed_mone"),
      quot_m1,
      thm("integers_zero"),
      int_arith_rule("∀ a : Int, a - -int_of_num(1) * -a == int_of_num(0)"),
    ]),
  )
  let _ = lemma(
    "integers_unsigned_signed",
    "∀ n : \{w}, integers_unsigned(n) == (if integers_lt(n, integers_zero) { integers_signed(n) + \{modulus} } else { integers_signed(n) })",
    seq([
      @tactics.gen_tac,
      @tactics.mp_tac(@bool.ispec(tm("(n : \{w})"), thm("integers_unsigned_range"))),
      @tactics.mp_tac(thm("integers_half_modulus_pos")),
      @tactics.mp_tac(thm("integers_half_modulus_modulus")),
      rw([thm("integers_lt"), thm("integers_signed_zero")]),
      rw([thm("integers_signed")]),
      @tactics.repeat_tac(@class.cond_cases_tac),
      asm_int_arith(),
    ]),
  )
  // bitwise and, or, xor, not: as word operations
  let mone_not = lemma(
    "integers_mone_not",
    "(integers_mone : \{w}) == word_not(word(0))",
    seq([rw([thm("integers_mone_word")]), by_rule(@words.word_rule)]),
  )
  let not_word = lemma(
    "integers_not_word",
    x1 + "integers_not(x) == word_not(x)",
    seq([rw([thm("integers_not"), thm("integers_xor"), mone_not]), by_rule(@words.word_bitwise_rule)]),
  )
  let to_bits = [
    thm("integers_and"),
    thm("integers_or"),
    thm("integers_xor"),
    not_word,
    zero_word,
    one_word,
    mone_not,
  ]
  let by_bits = seq([rw(to_bits), by_rule(@words.word_bitwise_rule)])
  let bits = (name : String, stmt : String) => lemma("integers_" + name, stmt, by_bits)
  let _ = bits("and_commut", xy + "integers_and(x, y) == integers_and(y, x)")
  let _ = bits("and_assoc", xyz + "integers_and(integers_and(x, y), z) == integers_and(x, integers_and(y, z))")
  let _ = bits("and_zero", x1 + "integers_and(x, integers_zero) == integers_zero")
  let _ = bits("and_zero_l", x1 + "integers_and(integers_zero, x) == integers_zero")
  let _ = bits("and_mone", x1 + "integers_and(x, integers_mone) == x")
  let _ = bits("and_mone_l", x1 + "integers_and(integers_mone, x) == x")
  let _ = bits("and_idem", x1 + "integers_and(x, x) == x")
  let _ = bits("or_commut", xy + "integers_or(x, y) == integers_or(y, x)")
  let _ = bits("or_assoc", xyz + "integers_or(integers_or(x, y), z) == integers_or(x, integers_or(y, z))")
  let _ = bits("or_zero", x1 + "integers_or(x, integers_zero) == x")
  let _ = bits("or_zero_l", x1 + "integers_or(integers_zero, x) == x")
  let _ = bits("or_mone", x1 + "integers_or(x, integers_mone) == integers_mone")
  let _ = bits("or_idem", x1 + "integers_or(x, x) == x")
  let _ = bits(
    "and_or_distrib",
    xyz + "integers_and(x, integers_or(y, z)) == integers_or(integers_and(x, y), integers_and(x, z))",
  )
  let _ = bits(
    "and_or_distrib_l",
    xyz + "integers_and(integers_or(x, y), z) == integers_or(integers_and(x, z), integers_and(y, z))",
  )
  let _ = bits(
    "or_and_distrib",
    xyz + "integers_or(x, integers_and(y, z)) == integers_and(integers_or(x, y), integers_or(x, z))",
  )
  let _ = bits(
    "or_and_distrib_l",
    xyz + "integers_or(integers_and(x, y), z) == integers_and(integers_or(x, z), integers_or(y, z))",
  )
  let _ = bits("and_or_absorb", xy + "integers_and(x, integers_or(x, y)) == x")
  let _ = bits("or_and_absorb", xy + "integers_or(x, integers_and(x, y)) == x")
  let _ = bits("xor_commut", xy + "integers_xor(x, y) == integers_xor(y, x)")
  let _ = bits("xor_assoc", xyz + "integers_xor(integers_xor(x, y), z) == integers_xor(x, integers_xor(y, z))")
  let _ = bits("xor_zero", x1 + "integers_xor(x, integers_zero) == x")
  let _ = bits("xor_zero_l", x1 + "integers_xor(integers_zero, x) == x")
  let _ = bits("xor_idem", x1 + "integers_xor(x, x) == integers_zero")
  let _ = bits("xor_zero_one", "integers_xor((integers_zero : \{w}), integers_one) == integers_one")
  let _ = bits("xor_one_one", "integers_xor((integers_one : \{w}), integers_one) == integers_zero")
  let xor_eq_0 = [thm("integers_xor"), zero_word, @words.thm("WORD_XOR_EQ_0")]
  let _ = lemma("integers_xor_zero_equal", xy + "integers_xor(x, y) == integers_zero → x == y", rw(xor_eq_0))
  let _ = lemma(
    "integers_xor_is_zero",
    xy + "integers_eq(integers_xor(x, y), integers_zero) == integers_eq(x, y)",
    rw([thm("integers_eq"), unsigned, @int.thm("INT_OF_NUM_EQ"), @words.thm("VAL_EQ")] + xor_eq_0),
  )
  let _ = bits(
    "and_xor_distrib",
    xyz + "integers_and(x, integers_xor(y, z)) == integers_xor(integers_and(x, y), integers_and(x, z))",
  )
  let _ = lemma(
    "integers_and_le",
    xy + "integers_unsigned(integers_and(x, y)) <= integers_unsigned(x)",
    rw([thm("integers_and"), unsigned, @int.thm("INT_OF_NUM_LE"), @words.thm("VAL_WORD_AND_LE")]),
  )
  let _ = lemma(
    "integers_or_le",
    xy + "integers_unsigned(x) <= integers_unsigned(integers_or(x, y))",
    rw([thm("integers_or"), unsigned, @int.thm("INT_OF_NUM_LE"), @words.thm("VAL_WORD_OR_LE")]),
  )
  let _ = bits("not_involutive", x1 + "integers_not(integers_not(x)) == x")
  let _ = bits("not_zero", "integers_not((integers_zero : \{w})) == integers_mone")
  let _ = bits("not_mone", "integers_not((integers_mone : \{w})) == integers_zero")
  let _ = bits(
    "not_or_and_not",
    xy + "integers_not(integers_or(x, y)) == integers_and(integers_not(x), integers_not(y))",
  )
  let _ = bits(
    "not_and_or_not",
    xy + "integers_not(integers_and(x, y)) == integers_or(integers_not(x), integers_not(y))",
  )
  let _ = bits("and_not_self", x1 + "integers_and(x, integers_not(x)) == integers_zero")
  let _ = bits("or_not_self", x1 + "integers_or(x, integers_not(x)) == integers_mone")
  let _ = bits("xor_not_self", x1 + "integers_xor(x, integers_not(x)) == integers_mone")
  let _ = lemma(
    "integers_unsigned_not",
    x1 + "integers_unsigned(integers_not(x)) == \{max_unsigned} - integers_unsigned(x)",
    seq([
      @tactics.gen_tac,
      have(
        "val(word_not((x : \{w}))) + val(x) + 1 == EXP(2, \{dim})",
        seq([
          @tactics.mp_tac(@bool.ispec(tm("(x : \{w})"), @words.thm("VAL_BOUND"))),
          rw([@words.thm("VAL_WORD_NOT")]),
          arith(),
        ]),
      ),
      @tactics.pop_assum(th => @tactics.mp_tac(th)),
      rw([
        not_word,
        unsigned,
        thm("two_power_nat"),
        @equal.gsym(@int.thm("INT_OF_NUM_EQ")),
        @equal.gsym(@int.thm("INT_OF_NUM_ADD")),
      ]),
      int_arith(),
    ]),
  )
  let by_arith_bits = seq([
    rw(to_bits + [add_word, sub_word, neg_word, @words.thm("WORD_NOT_AS_SUB")]),
    by_rule(@words.word_rule),
  ])
  let _ = lemma(
    "integers_not_neg",
    x1 + "integers_not(x) == integers_add(integers_neg(x), integers_mone)",
    by_arith_bits,
  )
  let _ = lemma(
    "integers_neg_not",
    x1 + "integers_neg(x) == integers_add(integers_not(x), integers_one)",
    by_arith_bits,
  )
  let _ = lemma(
    "integers_sub_add_not",
    xy + "integers_sub(x, y) == integers_add(integers_add(x, integers_not(y)), integers_one)",
    by_arith_bits,
  )
}

///|
/// Integers.v: testbit and the bit-level properties (lines 1129-1250),
/// the bit-level view of and, or, xor and not, and shifts by zero and their
/// interaction with the bitwise operations (lines 1620-1800).
fn prove_integers_testbit() -> Unit raise {
  let testbit = def(
    "integers_testbit",
    "∀ x : \{w}, ∀ i : Int, integers_testbit(x, i) == (int_of_num(0) <= i && bit(num_of_int(i), x))",
  )
  let unsigned = thm("integers_unsigned")
  let repr = thm("integers_repr")
  let iword_word = @equal.gsym(@words.thm("WORD_IWORD"))
  let le0 = arith_rule("∀ n : Num, 0 <= n")
  let xy = "∀ x : \{w}, ∀ y : \{w}, "
  let x1 = "∀ x : \{w}, "
  let testbit_num = lemma(
    "integers_testbit_num",
    "∀ x : \{w}, ∀ k : Num, integers_testbit(x, int_of_num(k)) == bit(k, x)",
    rw([testbit, @int.thm("INT_OF_NUM_LE"), le0, @int.thm("NUM_OF_INT_OF_NUM")]),
  )
  let pops = @tactics.repeat_tac(@tactics.first_x_assum(th => @tactics.mp_tac(th)))
  let num_facts = [@int.thm("INT_OF_NUM_LE"), @int.thm("INT_OF_NUM_LT"), @int.thm("INT_OF_NUM_GE"), le0]
  let _ = lemma(
    "integers_same_bits_eq",
    xy + "(∀ i : Int, int_of_num(0) <= i && i < \{zwordsize} → integers_testbit(x, i) == integers_testbit(y, i)) → x == y",
    seq([
      strip(),
      rw([@words.thm("WORD_EQ_BITS")]),
      @tactics.gen_tac,
      @simp.once_rewrite_tac(ths([@words.thm("BIT_GUARD")])),
      @tactics.first_x_assum(th => @tactics.mp_tac(@bool.ispec(tm("int_of_num(i)"), th))),
      rw([testbit_num] + num_facts),
      meson([]),
    ]),
  )
  let _ = lemma(
    "integers_bits_above",
    x1 + "∀ i : Int, i >= \{zwordsize} → !integers_testbit(x, i)",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_tac,
      nonneg("i"),
      have("\{dim} <= num_of_int(i)", seq([pops, rw(num_facts), arith()])),
      asm_simp([testbit_num, @words.thm("BIT_TRIVIAL")]),
    ]),
  )
  let _ = lemma(
    "integers_bits_below",
    x1 + "∀ i : Int, i < int_of_num(0) → !integers_testbit(x, i)",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_tac,
      have("!(int_of_num(0) <= i)", asm_int_arith()),
      asm_rw([testbit]),
    ]),
  )
  let zero_word = thm("integers_zero_word")
  let one_word = thm("integers_one_word")
  let mone_not = thm("integers_mone_not")
  let _ = lemma(
    "integers_bits_zero",
    "∀ i : Int, !integers_testbit((integers_zero : \{w}), i)",
    rw([testbit, zero_word, @words.thm("BIT_WORD_0")]),
  )
  let _ = lemma(
    "integers_bits_one",
    "∀ n : Int, integers_testbit((integers_one : \{w}), n) == (n == int_of_num(0))",
    seq([
      @tactics.gen_tac,
      @class.asm_cases_tac(tm("int_of_num(0) <= (n : Int)")),
      @tactics.first(@list.List([
        seq([
          nonneg("n"),
          rw([testbit_num, one_word, @words.thm("BIT_WORD_1"), @int.thm("INT_OF_NUM_EQ")]),
        ]),
        seq([asm_rw([testbit]), asm_int_arith()]),
      ])),
    ]),
  )
  // 0 <= i < zwordsize, with i a num below dimindex
  let in_range = seq([
    strip(),
    nonneg("i"),
    have("num_of_int(i) < \{dim}", seq([pops, rw(num_facts), arith()])),
  ])
  let range = "∀ i : Int, int_of_num(0) <= i && i < \{zwordsize} → "
  let _ = lemma(
    "integers_bits_mone",
    range + "integers_testbit((integers_mone : \{w}), i)",
    seq([in_range, asm_rw([testbit_num, mone_not, @words.thm("BIT_WORD_NOT"), @words.thm("BIT_WORD_0")])]),
  )
  let bitop = (name : String, stmt : String, defs : Array[@kernel.Thm]) => lemma(
    "integers_" + name,
    stmt,
    seq([in_range, asm_rw([testbit_num] + defs)]),
  )
  let _ = bitop(
    "bits_and",
    xy + range + "integers_testbit(integers_and(x, y), i) == (integers_testbit(x, i) && integers_testbit(y, i))",
    [thm("integers_and"), @words.thm("BIT_WORD_AND")],
  )
  let _ = bitop(
    "bits_or",
    xy + range + "integers_testbit(integers_or(x, y), i) == (integers_testbit(x, i) || integers_testbit(y, i))",
    [thm("integers_or"), @words.thm("BIT_WORD_OR")],
  )
  let _ = bitop(
    "bits_xor",
    xy + range + "integers_testbit(integers_xor(x, y), i) == !(integers_testbit(x, i) == integers_testbit(y, i))",
    [thm("integers_xor"), @words.thm("BIT_WORD_XOR")],
  )
  let _ = bitop(
    "bits_not",
    x1 + range + "integers_testbit(integers_not(x), i) == !integers_testbit(x, i)",
    [thm("integers_not_word"), @words.thm("BIT_WORD_NOT")],
  )
  let _ = lemma(
    "integers_bits_le",
    xy + "(∀ i : Int, int_of_num(0) <= i && i < \{zwordsize} && integers_testbit(x, i) → integers_testbit(y, i)) → integers_unsigned(x) <= integers_unsigned(y)",
    seq([
      strip(),
      rw([unsigned, @int.thm("INT_OF_NUM_LE")]),
      @tactics.match_mp_tac(@words.thm("VAL_LE_BITS")),
      strip(),
      @tactics.first_x_assum(th => @tactics.mp_tac(@bool.ispec(tm("int_of_num(i)"), th))),
      rw([testbit_num] + num_facts),
      meson([]),
    ]),
  )
  // shifts as word operations
  let tp_num = thm("two_p_num")
  let exp_pos = have(
    "∀ n : Num, int_of_num(0) < int_of_num(EXP(2, n))",
    seq([rw([@int.thm("INT_OF_NUM_LT"), @arith.thm("EXP_LT_0")]), @tactics.conv_tac(@calc_num.num_reduce_conv), rw([])]),
  )
  let shl_word = lemma(
    "integers_shl_word",
    xy + "integers_shl(x, y) == word_shl(x, val(y))",
    rw([thm("integers_shl"), repr, unsigned, tp_num, @int.thm("INT_OF_NUM_MUL"), iword_word, @equal.gsym(@words.thm("word_shl"))]),
  )
  let shru_word = lemma(
    "integers_shru_word",
    xy + "integers_shru(x, y) == word_ushr(x, val(y))",
    seq([
      exp_pos,
      asm_simp([thm("integers_shru"), repr, unsigned, tp_num, thm("zdiv_pos")]),
      rw([@int.thm("INT_OF_NUM_DIV"), iword_word, @equal.gsym(@words.thm("word_ushr"))]),
    ]),
  )
  let shr_word = lemma(
    "integers_shr_word",
    xy + "integers_shr(x, y) == word_ishr(x, val(y))",
    seq([
      exp_pos,
      asm_simp([thm("integers_shr"), repr, unsigned, tp_num, thm("zdiv_pos")]),
      rw([thm("integers_signed_ival"), @equal.gsym(@int.thm("INT_OF_NUM_POW")), @equal.gsym(@words.thm("word_ishr"))]),
    ]),
  )
  let zero0 = [zero_word, @words.thm("VAL_WORD_0")]
  let _ = lemma("integers_shl_zero", x1 + "integers_shl(x, integers_zero) == x", rw([shl_word, @words.thm("WORD_SHL_ZERO")] + zero0))
  let _ = lemma("integers_shru_zero", x1 + "integers_shru(x, integers_zero) == x", rw([shru_word, @words.thm("WORD_USHR_ZERO")] + zero0))
  let _ = lemma("integers_shr_zero", x1 + "integers_shr(x, integers_zero) == x", rw([shr_word, @words.thm("WORD_ISHR_ZERO")] + zero0))
  // the bitwise operations commute with shifts, bit by bit
  let bit_lemmas = [
    @words.thm("WORD_EQ_BITS"),
    thm("integers_and"),
    thm("integers_or"),
    thm("integers_xor"),
    @words.thm("BIT_WORD_AND"),
    @words.thm("BIT_WORD_OR"),
    @words.thm("BIT_WORD_XOR"),
    @words.thm("BIT_WORD_SHL"),
    @words.thm("BIT_WORD_USHR"),
  ]
  let by_bit = (shift : @kernel.Thm, facts : Array[@kernel.Thm]) => seq([
    rw([shift] + bit_lemmas),
    strip(),
    meson([@words.thm("BIT_GUARD")] + facts),
  ])
  let sub_lt = arith_rule("∀ i : Num, ∀ n : Num, ∀ d : Num, i < d → i - n < d")
  let add_lt = arith_rule("∀ i : Num, ∀ n : Num, ∀ d : Num, i + n < d → i < d")
  let xyn = "∀ x : \{w}, ∀ y : \{w}, ∀ n : \{w}, "
  for op in ["and", "or", "xor"] {
    let _ = lemma(
      "integers_\{op}_shl",
      xyn + "integers_\{op}(integers_shl(x, n), integers_shl(y, n)) == integers_shl(integers_\{op}(x, y), n)",
      by_bit(shl_word, [sub_lt]),
    )
    let _ = lemma(
      "integers_\{op}_shru",
      xyn + "integers_\{op}(integers_shru(x, n), integers_shru(y, n)) == integers_shru(integers_\{op}(x, y), n)",
      by_bit(shru_word, [add_lt]),
    )
  }
  let ltu = thm("integers_ltu")
  let range_th = thm("integers_unsigned_range")
  let _ = lemma(
    "integers_ltu_inv",
    xy + "integers_ltu(x, y) → int_of_num(0) <= integers_unsigned(x) && integers_unsigned(x) < integers_unsigned(y)",
    seq([rw([ltu]), strip(), @tactics.mp_tac(@bool.ispec(tm("(x : \{w})"), range_th)), asm_int_arith()]),
  )
  let _ = lemma(
    "integers_ltu_iwordsize_inv",
    x1 + "integers_ltu(x, integers_iwordsize) → int_of_num(0) <= integers_unsigned(x) && integers_unsigned(x) < \{zwordsize}",
    seq([
      rw([ltu, thm("integers_unsigned_repr_wordsize")]),
      strip(),
      @tactics.mp_tac(@bool.ispec(tm("(x : \{w})"), range_th)),
      asm_int_arith(),
    ]),
  )
  let _ = lemma(
    "integers_sub_ltu",
    xy + "integers_ltu(x, y) → int_of_num(0) <= integers_unsigned(y) - integers_unsigned(x) && integers_unsigned(y) - integers_unsigned(x) <= integers_unsigned(y)",
    seq([rw([ltu]), strip(), @tactics.mp_tac(@bool.ispec(tm("(x : \{w})"), range_th)), asm_int_arith()]),
  )
}

///|
/// Integers.v: shifts as multiplication and division by powers of 2
/// (lines 2250-2330), shrx and shr on positive numbers, mulhu and mulhs,
/// and the zero and sign extension lemmas that do not need testbit (lines
/// 2440-2700).
fn prove_integers_ext() -> Unit raise {
  let unsigned = thm("integers_unsigned")
  let repr = thm("integers_repr")
  let iword_word = @equal.gsym(@words.thm("WORD_IWORD"))
  let xy = "∀ x : \{w}, ∀ y : \{w}, "
  let x1 = "∀ x : \{w}, "
  let nx = "∀ n : Int, ∀ x : \{w}, "
  let pops = @tactics.repeat_tac(@tactics.first_x_assum(th => @tactics.mp_tac(th)))
  let ux = "integers_unsigned((x : \{w}))"
  let range_th = thm("integers_unsigned_range")
  let range_x = @tactics.mp_tac(@bool.ispec(tm("(x : \{w})"), range_th))
  let mod_pos = have(
    "int_of_num(0) < \{modulus}",
    seq([@tactics.mp_tac(@bool.ispec(tm(dim), thm("two_power_nat_pos"))), int_arith()]),
  )
  let tpn_tp = thm("two_power_nat_two_p")
  let tp_mono = thm("two_p_monotone")
  // the powers of 2 up to the word size
  let half_power = lemma(
    "integers_half_modulus_power",
    "\{half_modulus} == two_p(\{zwordsize} - int_of_num(1))",
    seq([
      @tactics.mp_tac(@bool.ispec(tm("(UNIV : (N) -> Bool)"), @cart.thm("DIMINDEX_GE_1"))),
      @tactics.disch_then(th => rw([@drule.match_mp(@int.thm("INT_OF_NUM_SUB"))(th)])),
      rw([thm("two_p_num"), thm("integers_half_modulus_exp")]),
    ]),
  )
  let tp_le = lemma(
    "integers_two_p_le_modulus",
    "∀ n : Int, int_of_num(0) <= n && n <= \{zwordsize} → two_p(n) <= \{modulus}",
    seq([strip(), rw([tpn_tp]), @tactics.match_mp_tac(tp_mono), asm_int_arith()]),
  )
  // shifts and powers of 2
  let shl_mul_two_p = lemma(
    "integers_shl_mul_two_p",
    xy + "integers_shl(x, y) == integers_mul(x, integers_repr(two_p(integers_unsigned(y))))",
    rw([thm("integers_shl"), thm("integers_mul_word"), repr, unsigned, @words.thm("IWORD_INT_MUL"), iword_word, @words.thm("WORD_VAL")]),
  )
  let _ = lemma(
    "integers_shl_mul",
    xy + "integers_shl(x, y) == integers_mul(x, integers_shl(integers_one, y))",
    seq([rw([shl_mul_two_p, thm("integers_mul_word"), thm("integers_one_word")]), by_rule(@words.word_rule)]),
  )
  let _ = lemma(
    "integers_shru_div_two_p",
    xy + "integers_shru(x, y) == integers_repr(zdiv(integers_unsigned(x), two_p(integers_unsigned(y))))",
    rw([thm("integers_shru")]),
  )
  let _ = lemma(
    "integers_shr_div_two_p",
    xy + "integers_shr(x, y) == integers_repr(zdiv(integers_signed(x), two_p(integers_unsigned(y))))",
    rw([thm("integers_shr")]),
  )
  let _ = lemma(
    "integers_shrx_zero",
    x1 + "\{zwordsize} > int_of_num(1) → integers_shrx(x, integers_zero) == x",
    seq([strip(), asm_simp([thm("integers_shrx"), thm("integers_shl_zero"), thm("integers_divs_one")])]),
  )
  let signed_positive = thm("integers_signed_positive")
  let shr_shru_positive = lemma(
    "integers_shr_shru_positive",
    xy + "integers_signed(x) >= int_of_num(0) → integers_shr(x, y) == integers_shru(x, y)",
    seq([
      strip(),
      have(
        "integers_signed((x : \{w})) == \{ux}",
        meson([signed_positive, thm("integers_signed_eq_unsigned")]),
      ),
      asm_rw([thm("integers_shr"), thm("integers_shru")]),
    ]),
  )
  let and_positive = lemma(
    "integers_and_positive",
    xy + "integers_signed(y) >= int_of_num(0) → integers_signed(integers_and(x, y)) >= int_of_num(0)",
    seq([
      rw([signed_positive]),
      strip(),
      @tactics.mp_tac(@bool.ispec(tm("(x : \{w})"), @bool.ispec(tm("(y : \{w})"), thm("integers_and_le")))),
      rw([thm("integers_and_commut")]),
      asm_int_arith(),
    ]),
  )
  let _ = lemma(
    "integers_shr_and_is_shru_and",
    xy + "∀ z : \{w}, !integers_lt(y, integers_zero) → integers_shr(integers_and(x, y), z) == integers_shru(integers_and(x, y), z)",
    seq([
      strip(),
      @tactics.match_mp_tac(shr_shru_positive),
      @tactics.match_mp_tac(and_positive),
      pops,
      rw([thm("integers_lt"), thm("integers_signed_zero")]),
      int_arith(),
    ]),
  )
  // mulhu and mulhs
  let zero_def = thm("integers_zero")
  let times0 = int_arith_rule("∀ a : Int, a * int_of_num(0) == int_of_num(0)")
  let div0 = [thm("zdiv_pos"), @int.thm("INT_DIV_ZERO"), zero_def]
  let _ = lemma(
    "integers_mulhu_zero",
    x1 + "integers_mulhu(x, integers_zero) == integers_zero",
    seq([@tactics.gen_tac, mod_pos, asm_simp([thm("integers_mulhu"), thm("integers_unsigned_zero"), times0] + div0)]),
  )
  let _ = lemma(
    "integers_mulhu_one",
    x1 + "integers_mulhu(x, integers_one) == integers_zero",
    seq([
      @tactics.gen_tac,
      range_x,
      mod_pos,
      strip(),
      have(
        "div(\{ux}, \{modulus}) == int_of_num(0)",
        seq([@tactics.match_mp_tac(@int.thm("INT_DIV_UNIQ")), @tactics.exists_tac(tm(ux)), asm_int_arith()]),
      ),
      asm_simp([
        thm("integers_mulhu"),
        thm("integers_unsigned_one"),
        int_arith_rule("∀ a : Int, a * int_of_num(1) == a"),
        thm("zdiv_pos"),
        zero_def,
      ]),
    ]),
  )
  let commut = (name : String, f : String) => lemma(
    "integers_" + name + "_commut",
    xy + "integers_\{name}(x, y) == integers_\{name}(y, x)",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      have(
        "\{f}((x : \{w})) * \{f}((y : \{w})) == \{f}(y) * \{f}(x)",
        by_rule(@int.int_ring),
      ),
      asm_rw([thm("integers_" + name)]),
    ]),
  )
  let _ = commut("mulhu", "integers_unsigned")
  let _ = lemma(
    "integers_mulhs_zero",
    x1 + "integers_mulhs(x, integers_zero) == integers_zero",
    seq([@tactics.gen_tac, mod_pos, asm_simp([thm("integers_mulhs"), thm("integers_signed_zero"), times0] + div0)]),
  )
  let _ = commut("mulhs", "integers_signed")
  // zero and sign extension
  let zero_ext = thm("integers_zero_ext")
  let sign_ext = thm("integers_sign_ext")
  let unsigned_zero_ext = lemma(
    "integers_unsigned_zero_ext",
    nx + "int_of_num(0) <= n && n < \{zwordsize} → integers_unsigned(integers_zero_ext(n, x)) == zzero_ext(n, integers_unsigned(x))",
    seq([
      strip(),
      have(
        "int_of_num(0) <= zzero_ext(n, \{ux}) && zzero_ext(n, \{ux}) < two_p(n)",
        seq([@tactics.match_mp_tac(thm("Zzero_ext_range")), asm_int_arith()]),
      ),
      have("two_p(n) <= \{modulus}", seq([@tactics.match_mp_tac(tp_le), asm_int_arith()])),
      rw([zero_ext]),
      @tactics.match_mp_tac(thm("integers_unsigned_repr")),
      asm_int_arith(),
    ]),
  )
  let in_range = "int_of_num(0) <= n && n < \{zwordsize} → "
  let _ = lemma(
    "integers_zero_ext_mod",
    nx + in_range + "integers_unsigned(integers_zero_ext(n, x)) == zmod(integers_unsigned(x), two_p(n))",
    seq([strip(), asm_simp([unsigned_zero_ext, thm("Zzero_ext_mod")])]),
  )
  let _ = lemma(
    "integers_zero_ext_range",
    nx + in_range + "int_of_num(0) <= integers_unsigned(integers_zero_ext(n, x)) && integers_unsigned(integers_zero_ext(n, x)) < two_p(n)",
    seq([strip(), asm_simp([unsigned_zero_ext]), meson([thm("Zzero_ext_range")])]),
  )
  let _ = lemma(
    "integers_eqmod_zero_ext",
    nx + in_range + "eqmod(two_p(n), integers_unsigned(integers_zero_ext(n, x)), integers_unsigned(x))",
    seq([strip(), asm_simp([unsigned_zero_ext]), meson([thm("eqmod_Zzero_ext")])]),
  )
  let _ = lemma(
    "integers_zero_ext_above",
    nx + "n >= \{zwordsize} → integers_zero_ext(n, x) == x",
    seq([
      strip(),
      have("\{modulus} <= two_p(n)", seq([rw([tpn_tp]), @tactics.match_mp_tac(tp_mono), asm_int_arith()])),
      range_x,
      mod_pos,
      strip(),
      have("int_of_num(0) < two_p(n)", asm_int_arith()),
      have("!(n < int_of_num(0))", asm_int_arith()),
      asm_simp([zero_ext, thm("zzero_ext"), thm("zmod_pos")]),
      have(
        "rem(\{ux}, two_p(n)) == \{ux}",
        seq([@tactics.match_mp_tac(@int.thm("INT_REM_LT")), asm_int_arith()]),
      ),
      asm_rw([thm("integers_repr_unsigned")]),
    ]),
  )
  let _ = lemma(
    "integers_zero_ext_below",
    nx + "n <= int_of_num(0) → integers_zero_ext(n, x) == integers_zero",
    seq([
      strip(),
      rw([zero_ext, thm("zzero_ext"), zero_def]),
      @tactics.thenl(@class.asm_cases_tac(tm("(n : Int) < int_of_num(0)")), @list.List([
        asm_rw([]),
        seq([
          have("n == int_of_num(0)", asm_int_arith()),
          have("int_of_num(0) < int_of_num(1)", int_arith()),
          asm_simp([
            thm("two_p_num"),
            @arith.thm("EXP"),
            thm("zmod"),
            thm("zdiv_pos"),
            @int.thm("INT_DIV_1"),
            int_arith_rule("∀ a : Int, a - int_of_num(1) * a == int_of_num(0)"),
          ]),
        ]),
      ])),
    ]),
  )
  let _ = lemma(
    "integers_sign_ext_below",
    nx + "n <= int_of_num(0) → integers_sign_ext(n, x) == integers_zero",
    seq([strip(), asm_rw([sign_ext, thm("zsign_ext"), zero_def])]),
  )
  let signed_sign_ext = lemma(
    "integers_signed_sign_ext",
    nx + "int_of_num(0) < n && n < \{zwordsize} → integers_signed(integers_sign_ext(n, x)) == zsign_ext(n, integers_unsigned(x))",
    seq([
      strip(),
      have(
        "-two_p(n - int_of_num(1)) <= zsign_ext(n, \{ux}) && zsign_ext(n, \{ux}) < two_p(n - int_of_num(1))",
        seq([@tactics.match_mp_tac(thm("Zsign_ext_range")), asm_int_arith()]),
      ),
      have(
        "two_p(n - int_of_num(1)) <= \{half_modulus}",
        seq([rw([half_power]), @tactics.match_mp_tac(tp_mono), asm_int_arith()]),
      ),
      rw([sign_ext]),
      @tactics.match_mp_tac(thm("integers_signed_repr")),
      asm_int_arith(),
    ]),
  )
  let in_range1 = "int_of_num(0) < n && n < \{zwordsize} → "
  let _ = lemma(
    "integers_sign_ext_range",
    nx + in_range1 + "-two_p(n - int_of_num(1)) <= integers_signed(integers_sign_ext(n, x)) && integers_signed(integers_sign_ext(n, x)) < two_p(n - int_of_num(1))",
    seq([strip(), asm_simp([signed_sign_ext]), meson([thm("Zsign_ext_range")])]),
  )
  let eqmod_sign_ext = lemma(
    "integers_eqmod_sign_ext",
    nx + in_range1 + "eqmod(two_p(n), integers_signed(integers_sign_ext(n, x)), integers_unsigned(x))",
    seq([strip(), asm_simp([signed_sign_ext]),
      have("int_of_num(0) <= n", asm_int_arith()),
      meson([thm("eqmod_Zsign_ext")]),
    ]),
  )
  let _ = lemma(
    "integers_eqmod_sign_ext'",
    nx + in_range1 + "eqmod(two_p(n), integers_unsigned(integers_sign_ext(n, x)), integers_unsigned(x))",
    seq([
      strip(),
      nonneg("n"),
      have(
        "∃ c : Int, \{modulus} == c * two_p(int_of_num(num_of_int((n : Int))))",
        seq([
          @tactics.exists_tac(tm("int_of_num(EXP(2, \{dim} - num_of_int((n : Int))))")),
          have("num_of_int((n : Int)) <= \{dim}", seq([pops, rw([@int.thm("INT_OF_NUM_LT"), @int.thm("INT_OF_NUM_LE")]), arith()])),
          @tactics.first_x_assum(th => rw([
            thm("two_power_nat"),
            thm("two_p_num"),
            @int.thm("INT_OF_NUM_MUL"),
            @int.thm("INT_OF_NUM_EQ"),
            @equal.gsym(@arith.thm("EXP_ADD")),
            @drule.match_mp(arith_rule("∀ a : Num, ∀ b : Num, b <= a → a - b + b == a"))(th),
          ])),
        ]),
      ),
      @tactics.match_mp_tac(thm("eqmod_trans")),
      @tactics.exists_tac(tm("integers_signed(integers_sign_ext(int_of_num(num_of_int((n : Int))), (x : \{w})))")),
      @tactics.conj_tac,
      @tactics.first(@list.List([
        seq([@tactics.match_mp_tac(eqmod_sign_ext), asm_int_arith()]),
        seq([
          @tactics.match_mp_tac(thm("eqmod_divides")),
          @tactics.exists_tac(tm(modulus)),
          @tactics.conj_tac,
          @tactics.first(@list.List([
            seq([@tactics.match_mp_tac(thm("eqmod_sym")), @tactics.match_accept_tac(thm("integers_eqm_signed_unsigned"))]),
            @tactics.first_assum(th => @tactics.accept_tac(th)),
          ])),
        ]),
      ])),
    ]),
  )
  let ws = "int_of_num(\{dim})"
  let zzero_idem = lemma(
    "integers_zzero_ext_idem",
    "∀ n : Int, ∀ u : Int, int_of_num(0) <= n → zzero_ext(n, zzero_ext(n, u)) == zzero_ext(n, u)",
    seq([
      strip(),
      asm_simp([thm("Zzero_ext_mod")]),
      meson([thm("eqmod_mod_eq"), thm("eqmod_mod"), thm("eqmod_sym"), thm("two_p_gt_ZERO")]),
    ]),
  )
  let _ = lemma(
    "integers_zero_ext_idem",
    nx + "int_of_num(0) <= n → integers_zero_ext(n, integers_zero_ext(n, x)) == integers_zero_ext(n, x)",
    seq([
      strip(),
      @tactics.thenl(
        @class.asm_cases_tac(tm("(n : Int) < \{ws}")),
        @list.List([
          seq([
            @simp.once_rewrite_tac(ths([zero_ext])),
            asm_simp([thm("integers_unsigned_zero_ext"), zzero_idem]),
          ]),
          seq([have("(n : Int) >= \{ws}", asm_int_arith()), asm_simp([thm("integers_zero_ext_above")])]),
        ]),
      ),
    ]),
  )
  // sign_ext depends on its argument modulo two_p(n) only
  let zsign_eqmod = lemma(
    "integers_zsign_ext_eqmod",
    "∀ n : Int, ∀ a : Int, ∀ b : Int, int_of_num(0) < n && eqmod(two_p(n), a, b) → zsign_ext(n, a) == zsign_ext(n, b)",
    seq([
      strip(),
      have(
        "zmod((a : Int), two_p((n : Int))) == zmod((b : Int), two_p(n))",
        seq([
          @tactics.match_mp_tac(thm("eqmod_mod_eq")),
          asm_rw([]),
          @tactics.match_mp_tac(thm("two_p_gt_ZERO")),
          asm_int_arith(),
        ]),
      ),
      asm_rw([thm("zsign_ext")]),
    ]),
  )
  let _ = lemma(
    "integers_sign_ext_above",
    nx + "n >= \{ws} → integers_sign_ext(n, x) == x",
    seq([
      strip(),
      rw([sign_ext]),
      @tactics.match_mp_tac(thm("integers_eqm_repr_eq")),
      @tactics.match_mp_tac(thm("eqmod_divides")),
      @tactics.exists_tac(tm("two_p((n : Int))")),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([@tactics.match_mp_tac(thm("eqmod_Zsign_ext")), asm_int_arith()]),
          // two_p(n) is two_p(n - wordsize) * modulus
          seq([
            @tactics.exists_tac(tm("two_p((n : Int) - \{ws})")),
            rw([thm("two_power_nat_two_p")]),
            have("int_of_num(0) <= (n : Int) - \{ws}", asm_int_arith()),
            asm_simp([
              @equal.gsym(thm("two_p_is_exp")),
              int_arith_rule("∀ k : Num, int_of_num(0) <= int_of_num(k)"),
              int_arith_rule("∀ a : Int, ∀ b : Int, a - b + b == a"),
            ]),
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "integers_sign_ext_idem",
    nx + "int_of_num(0) < n → integers_sign_ext(n, integers_sign_ext(n, x)) == integers_sign_ext(n, x)",
    seq([
      strip(),
      @tactics.thenl(
        @class.asm_cases_tac(tm("(n : Int) < \{ws}")),
        @list.List([
          seq([
            @simp.once_rewrite_tac(ths([sign_ext])),
            @tactics.ap_term_tac,
            @tactics.match_mp_tac(zsign_eqmod),
            asm_rw([]),
            @tactics.match_mp_tac(thm("integers_eqmod_sign_ext'")),
            asm_rw([]),
          ]),
          seq([have("(n : Int) >= \{ws}", asm_int_arith()), asm_simp([thm("integers_sign_ext_above")])]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "integers_sign_ext_zero_ext",
    nx + "int_of_num(0) < n → integers_sign_ext(n, integers_zero_ext(n, x)) == integers_sign_ext(n, x)",
    seq([
      strip(),
      @tactics.thenl(
        @class.asm_cases_tac(tm("(n : Int) < \{ws}")),
        @list.List([
          seq([
            @simp.once_rewrite_tac(ths([sign_ext])),
            @tactics.ap_term_tac,
            @tactics.match_mp_tac(zsign_eqmod),
            asm_rw([]),
            @tactics.match_mp_tac(thm("integers_eqmod_zero_ext")),
            asm_int_arith(),
          ]),
          seq([have("(n : Int) >= \{ws}", asm_int_arith()), asm_simp([thm("integers_zero_ext_above")])]),
        ]),
      ),
    ]),
  )

}

///|
/// Integers.v: properties of comparisons (lines 3150-3270).
fn prove_integers_cmp() -> Unit raise {
  let unsigned = thm("integers_unsigned")
  let eq = thm("integers_eq")
  let lt = thm("integers_lt")
  let ltu = thm("integers_ltu")
  let cmp = thm("integers_cmp")
  let cmpu = thm("integers_cmpu")
  let cases = @ind_types.cases("comparison")
  let on_c = seq([
    @tactics.gen_tac,
    @tactics.struct_cases_tac(@bool.spec(tm("(c : Comparison)"), cases)),
  ])
  let cxy = "∀ c : Comparison, ∀ x : \{w}, ∀ y : \{w}, "
  let neg = thm("negate_comparison")
  let swap = thm("swap_comparison")
  let _ = lemma(
    "integers_negate_cmp",
    cxy + "integers_cmp(negate_comparison(c), x, y) == !integers_cmp(c, x, y)",
    seq([on_c, rw([neg, cmp])]),
  )
  let _ = lemma(
    "integers_negate_cmpu",
    cxy + "integers_cmpu(negate_comparison(c), x, y) == !integers_cmpu(c, x, y)",
    seq([on_c, rw([neg, cmpu])]),
  )
  let eq_sym = thm("integers_eq_sym")
  let _ = lemma(
    "integers_swap_cmp",
    cxy + "integers_cmp(swap_comparison(c), x, y) == integers_cmp(c, y, x)",
    seq([on_c, rw([swap, cmp, eq_sym])]),
  )
  let _ = lemma(
    "integers_swap_cmpu",
    cxy + "integers_cmpu(swap_comparison(c), x, y) == integers_cmpu(c, y, x)",
    seq([on_c, rw([swap, cmpu, eq_sym])]),
  )
  let add_word = thm("integers_add_word")
  let cancel = @words.word_rule(tm("∀ x : \{w}, ∀ d : \{w}, word_sub(word_add(x, d), d) == x"))
  let translate_eq = lemma(
    "integers_translate_eq",
    "∀ x : \{w}, ∀ y : \{w}, ∀ d : \{w}, integers_eq(integers_add(x, d), integers_add(y, d)) == integers_eq(x, y)",
    seq([rw([eq, unsigned, @int.thm("INT_OF_NUM_EQ"), @words.thm("VAL_EQ"), add_word]), meson([cancel])]),
  )
  let xyd = "∀ x : \{w}, ∀ y : \{w}, ∀ d : \{w}, "
  let u = (v : String) => "integers_unsigned((\{v} : \{w}))"
  let s = (v : String) => "integers_signed((\{v} : \{w}))"
  let r = (e : String) => "(integers_repr : (Int) -> \{w})(\{e})"
  let in_u = (v : String) => "int_of_num(0) <= \{u(v)} + \{u("d")} && \{u(v)} + \{u("d")} <= \{max_unsigned}"
  let in_s = (v : String) => "\{min_signed} <= \{s(v)} + \{s("d")} && \{s(v)} + \{s("d")} <= \{max_signed}"
  let translate_ltu = lemma(
    "integers_translate_ltu",
    xyd + in_u("x") + " && " + in_u("y") + " → integers_ltu(integers_add(x, d), integers_add(y, d)) == integers_ltu(x, y)",
    seq([
      strip(),
      have("integers_unsigned(\{r(u("x") + " + " + u("d"))}) == \{u("x")} + \{u("d")}", seq([@tactics.match_mp_tac(thm("integers_unsigned_repr")), asm_int_arith()])),
      have("integers_unsigned(\{r(u("y") + " + " + u("d"))}) == \{u("y")} + \{u("d")}", seq([@tactics.match_mp_tac(thm("integers_unsigned_repr")), asm_int_arith()])),
      asm_rw([ltu, thm("integers_add")]),
      int_arith(),
    ]),
  )
  let translate_lt = lemma(
    "integers_translate_lt",
    xyd + in_s("x") + " && " + in_s("y") + " → integers_lt(integers_add(x, d), integers_add(y, d)) == integers_lt(x, y)",
    seq([
      strip(),
      have("integers_signed(\{r(s("x") + " + " + s("d"))}) == \{s("x")} + \{s("d")}", seq([@tactics.match_mp_tac(thm("integers_signed_repr")), asm_int_arith()])),
      have("integers_signed(\{r(s("y") + " + " + s("d"))}) == \{s("y")} + \{s("d")}", seq([@tactics.match_mp_tac(thm("integers_signed_repr")), asm_int_arith()])),
      asm_rw([lt, thm("integers_add_signed")]),
      int_arith(),
    ]),
  )
  let cxyd = "∀ c : Comparison, " + xyd
  let _ = lemma(
    "integers_translate_cmpu",
    cxyd + in_u("x") + " && " + in_u("y") + " → integers_cmpu(c, integers_add(x, d), integers_add(y, d)) == integers_cmpu(c, x, y)",
    seq([on_c, strip(), asm_simp([cmpu, translate_eq, translate_ltu])]),
  )
  let _ = lemma(
    "integers_translate_cmp",
    cxyd + in_s("x") + " && " + in_s("y") + " → integers_cmp(c, integers_add(x, d), integers_add(y, d)) == integers_cmp(c, x, y)",
    seq([on_c, strip(), asm_simp([cmp, translate_eq, translate_lt])]),
  )
  let notbool = [
    thm("integers_is_false"),
    thm("integers_is_true"),
    thm("integers_notbool"),
  ]
  let _ = lemma(
    "integers_notbool_isfalse_istrue",
    "∀ x : \{w}, integers_is_false(x) → integers_is_true(integers_notbool(x))",
    seq([
      rw(notbool),
      @tactics.gen_tac,
      @tactics.disch_then(th => rw([th, thm("integers_eq_true"), thm("integers_one_not_zero")])),
    ]),
  )
  let _ = lemma(
    "integers_notbool_istrue_isfalse",
    "∀ x : \{w}, integers_is_true(x) → integers_is_false(integers_notbool(x))",
    seq([rw(notbool), strip(), asm_simp([thm("integers_eq_false")])]),
  )
  let _ = lemma(
    "integers_ltu_range_test",
    "∀ x : \{w}, ∀ y : \{w}, integers_ltu(x, y) && integers_unsigned(y) <= \{max_signed} → int_of_num(0) <= integers_signed(x) && integers_signed(x) < integers_unsigned(y)",
    seq([
      rw([ltu]),
      strip(),
      @tactics.mp_tac(@bool.ispec(tm("(x : \{w})"), thm("integers_unsigned_range"))),
      strip(),
      have("\{s("x")} == \{u("x")}", seq([@tactics.match_mp_tac(thm("integers_signed_eq_unsigned")), asm_int_arith()])),
      asm_int_arith(),
    ]),
  )
  let eq_signed = thm("integers_eq_signed")
  let _ = lemma(
    "integers_signed_eq",
    "∀ x : \{w}, ∀ y : \{w}, integers_eq(x, y) == (integers_signed(x) == integers_signed(y))",
    rw([eq_signed]),
  )
  let xy = "∀ x : \{w}, ∀ y : \{w}, "
  let _ = lemma(
    "integers_not_lt",
    xy + "!integers_lt(y, x) == (integers_lt(x, y) || integers_eq(x, y))",
    seq([rw([lt, eq_signed]), int_arith()]),
  )
  let _ = lemma(
    "integers_lt_not",
    xy + "integers_lt(y, x) == (!integers_lt(x, y) && !integers_eq(x, y))",
    seq([rw([lt, eq_signed]), int_arith()]),
  )
  let _ = lemma(
    "integers_not_ltu",
    xy + "!integers_ltu(y, x) == (integers_ltu(x, y) || integers_eq(x, y))",
    seq([rw([ltu, eq]), int_arith()]),
  )
  let _ = lemma(
    "integers_ltu_not",
    xy + "integers_ltu(y, x) == (!integers_ltu(x, y) && !integers_eq(x, y))",
    seq([rw([ltu, eq]), int_arith()]),
  )
}

///|
/// Integers.v: the Int64 additions (lines 3599-4708: shifts by a 32-bit
/// amount, and 64-bit integers as pairs of 32-bit words) and the Ptrofs
/// conversions with the section AGREE64 (lines 4726-4984). Ptrofs is
/// Word[64], as RISC-V with Archi.ptr64 true; the section AGREE32, whose
/// hypothesis is Archi.ptr64 = false, is not ported.
fn define_integers_int64() -> Unit raise {
  let w64 = "Word[64]"
  let w32 = "Word[32]"
  let u = (v : String) => "integers_unsigned(\{v})"
  let r64 = (e : String) => "(integers_repr : (Int) -> \{w64})(\{e})"
  let r32 = (e : String) => "(integers_repr : (Int) -> \{w32})(\{e})"
  let _ = def("int64_iwordsize'", "(int64_iwordsize' : \{w32}) == integers_repr(int_of_num(64))")
  let sh = (name : String, rhs : String) => def(
    "int64_" + name,
    "∀ x : \{w64}, ∀ y : \{w32}, (int64_\{name} : (\{w64}, \{w32}) -> \{w64})(x, y) == \{rhs}",
  )
  let _ = sh("shl'", r64("\{u("x")} * two_p(\{u("y")})"))
  let _ = sh("shru'", r64("zdiv(\{u("x")}, two_p(\{u("y")}))"))
  let _ = sh("shr'", r64("zdiv(integers_signed(x), two_p(\{u("y")}))"))
  let _ = sh("rol'", "integers_rol(x, \{r64(u("y"))})")
  let _ = sh("ror'", "integers_ror(x, \{r64(u("y"))})")
  let _ = sh("shrx'", "integers_divs(x, int64_shl'(integers_one, y))")
  let _ = sh(
    "shr_carry'",
    "(if integers_lt(x, integers_zero) && !integers_eq(integers_and(x, integers_sub(int64_shl'(integers_one, y), integers_one)), integers_zero) { integers_one } else { integers_zero })",
  )
  let _ = def("int64_loword", "∀ n : \{w64}, (int64_loword : (\{w64}) -> \{w32})(n) == integers_repr(\{u("n")})")
  let _ = def(
    "int64_hiword",
    "∀ n : \{w64}, (int64_hiword : (\{w64}) -> \{w32})(n) == integers_repr(\{u("integers_shru(n, " + r64("int_of_num(32)") + ")")})",
  )
  let _ = def(
    "int64_ofwords",
    "∀ hi : \{w32}, ∀ lo : \{w32}, (int64_ofwords : (\{w32}, \{w32}) -> \{w64})(hi, lo) == integers_or(integers_shl(\{r64(u("hi"))}, \{r64("int_of_num(32)")}), \{r64(u("lo"))})",
  )
  let _ = def(
    "int64_mul'",
    "∀ x : \{w32}, ∀ y : \{w32}, (int64_mul' : (\{w32}, \{w32}) -> \{w64})(x, y) == integers_repr(\{u("x")} * \{u("y")})",
  )
  // Ptrofs
  let conv = (name : String, from : String, to : String, rhs : String) => def(
    "ptrofs_" + name,
    "∀ x : \{from}, (ptrofs_\{name} : (\{from}) -> \{to})(x) == \{rhs}",
  )
  let _ = conv("to_int", w64, w32, r32(u("x")))
  let _ = conv("to_int64", w64, w64, r64(u("x")))
  let _ = conv("of_int", w32, w64, r64(u("x")))
  let _ = conv("of_intu", w32, w64, "ptrofs_of_int(x)")
  let _ = conv("of_ints", w32, w64, r64("integers_signed(x)"))
  let _ = conv("of_int64", w64, w64, r64(u("x")))
  let _ = conv("of_int64u", w64, w64, "ptrofs_of_int64(x)")
  let _ = conv("of_int64s", w64, w64, r64("integers_signed(x)"))
  let _ = def(
    "ptrofs_agree64",
    "∀ a : \{w64}, ∀ b : \{w64}, ptrofs_agree64(a, b) == (\{u("a")} == \{u("b")})",
  )
}

///|
fn prove_integers_int64() -> Unit raise {
  let w64 = "Word[64]"
  let w32 = "Word[32]"
  let unsigned = thm("integers_unsigned")
  let repr = thm("integers_repr")
  let iword_word = @equal.gsym(@words.thm("WORD_IWORD"))
  let dims = [@words.thm("DIMINDEX_64"), @words.thm("DIMINDEX_32")]
  let num = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let xy = "∀ x : \{w64}, ∀ y : \{w32}, "
  let x1 = "∀ x : \{w64}, "
  let shl_p = thm("int64_shl'")
  let shl_p_mul_two_p = lemma(
    "int64_shl'_mul_two_p",
    xy + "int64_shl'(x, y) == integers_mul(x, integers_repr(two_p(integers_unsigned(y))))",
    rw([shl_p, thm("integers_mul_word"), repr, unsigned, @words.thm("IWORD_INT_MUL"), iword_word, @words.thm("WORD_VAL")]),
  )
  let one_l = int_arith_rule("∀ a : Int, int_of_num(1) * a == a")
  let _ = lemma(
    "int64_shl'_one_two_p",
    "∀ y : \{w32}, int64_shl'(integers_one, y) == integers_repr(two_p(integers_unsigned(y)))",
    rw([shl_p, thm("integers_unsigned_one"), one_l]),
  )
  let _ = lemma(
    "int64_shl'_mul",
    xy + "int64_shl'(x, y) == integers_mul(x, int64_shl'(integers_one, y))",
    seq([rw([shl_p_mul_two_p, thm("integers_mul_word"), thm("integers_one_word")]), by_rule(@words.word_rule)]),
  )
  let zero32 = [
    thm("integers_unsigned_zero"),
    thm("two_p_num"),
    @arith.thm("EXP"),
    int_arith_rule("∀ a : Int, a * int_of_num(1) == a"),
  ]
  let one_pos = have("int_of_num(0) < int_of_num(1)", int_arith())
  let _ = lemma(
    "int64_shl'_zero",
    x1 + "int64_shl'(x, integers_zero) == x",
    rw([shl_p, thm("integers_repr_unsigned")] + zero32),
  )
  let _ = lemma(
    "int64_shru'_zero",
    x1 + "int64_shru'(x, integers_zero) == x",
    seq([@tactics.gen_tac, one_pos, asm_simp([thm("int64_shru'"), thm("zdiv_pos"), @int.thm("INT_DIV_1"), thm("integers_repr_unsigned")] + zero32)]),
  )
  let _ = lemma(
    "int64_shr'_zero",
    x1 + "int64_shr'(x, integers_zero) == x",
    seq([@tactics.gen_tac, one_pos, asm_simp([thm("int64_shr'"), thm("zdiv_pos"), @int.thm("INT_DIV_1"), thm("integers_repr_signed")] + zero32)]),
  )
  let _ = lemma(
    "int64_shrx'_zero",
    x1 + "int64_shrx'(x, integers_zero) == x",
    seq([
      @tactics.gen_tac,
      have("int_of_num(dimindex((UNIV : (64) -> Bool))) > int_of_num(1)", seq([rw(dims), int_arith()])),
      asm_simp([thm("int64_shrx'"), thm("int64_shl'_zero"), thm("integers_divs_one")]),
    ]),
  )
  // 64-bit integers as pairs of words: as word operations, and then by
  // bit-blasting
  let to_bits = rw([
    thm("int64_ofwords"),
    thm("int64_hiword"),
    thm("int64_loword"),
    thm("integers_or"),
    thm("integers_and"),
    thm("integers_xor"),
    thm("integers_not_word"),
    thm("integers_shl_word"),
    thm("integers_shru_word"),
    repr,
    unsigned,
    iword_word,
    @equal.gsym(@words.thm("word_zx")),
    @words.thm("VAL_WORD"),
  ] + dims)
  let blast = seq([to_bits, num, by_rule(@words.bitblast_rule)])
  let hl = "∀ hi : \{w32}, ∀ lo : \{w32}, "
  let ofwords_join = lemma(
    "int64_ofwords_join",
    hl + "int64_ofwords(hi, lo) == (word_join : (\{w32}, \{w32}) -> \{w64})(hi, lo)",
    blast,
  )
  let _ = lemma("int64_lo_ofwords", hl + "int64_loword(int64_ofwords(hi, lo)) == lo", blast)
  let _ = lemma("int64_hi_ofwords", hl + "int64_hiword(int64_ofwords(hi, lo)) == hi", blast)
  let _ = lemma("int64_ofwords_recompose", "∀ n : \{w64}, int64_ofwords(int64_hiword(n), int64_loword(n)) == n", blast)
  let quad = "∀ xh : \{w32}, ∀ xl : \{w32}, ∀ yh : \{w32}, ∀ yl : \{w32}, "
  for op in ["and", "or", "xor"] {
    let _ = lemma(
      "int64_decompose_" + op,
      quad + "integers_\{op}(int64_ofwords(xh, xl), int64_ofwords(yh, yl)) == int64_ofwords(integers_\{op}(xh, yh), integers_\{op}(xl, yl))",
      blast,
    )
  }
  let _ = lemma(
    "int64_decompose_not",
    "∀ xh : \{w32}, ∀ xl : \{w32}, integers_not(int64_ofwords(xh, xl)) == int64_ofwords(integers_not(xh), integers_not(xl))",
    blast,
  )
  let ofwords_add_p = lemma(
    "int64_ofwords_add'",
    hl + "integers_unsigned(int64_ofwords(hi, lo)) == integers_unsigned(hi) * two_p(int_of_num(32)) + integers_unsigned(lo)",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.mp_tac(@bool.ispec(tm("(hi : \{w32})"), @words.thm("VAL_BOUND"))),
      @tactics.mp_tac(@bool.ispec(tm("(lo : \{w32})"), @words.thm("VAL_BOUND"))),
      rw([ofwords_join, unsigned, @words.thm("VAL_WORD_JOIN"), thm("two_p_num")] + dims),
      num,
      strip(),
      have(
        "4294967296 * val((hi : \{w32})) + val((lo : \{w32})) < 18446744073709551616",
        seq([@tactics.repeat_tac(@tactics.first_x_assum(th => @tactics.mp_tac(th))), arith()]),
      ),
      asm_simp([@arith.thm("MOD_LT")]),
      rw([@equal.gsym(@int.thm("INT_OF_NUM_MUL")), @equal.gsym(@int.thm("INT_OF_NUM_ADD"))]),
      int_arith(),
    ]),
  )
  let _ = lemma(
    "int64_ofwords_add",
    hl + "int64_ofwords(hi, lo) == integers_repr(integers_unsigned(hi) * two_p(int_of_num(32)) + integers_unsigned(lo))",
    rw([@equal.gsym(ofwords_add_p), thm("integers_repr_unsigned")]),
  )
  // Ptrofs, in the section AGREE64 (Archi.ptr64 = true)
  let agree = lemma(
    "ptrofs_agree64_eq",
    "∀ a : \{w64}, ∀ b : \{w64}, ptrofs_agree64(a, b) == (a == b)",
    rw([thm("ptrofs_agree64"), unsigned, @int.thm("INT_OF_NUM_EQ"), @words.thm("VAL_EQ")]),
  )
  let conv = [
    agree,
    thm("ptrofs_to_int64"),
    thm("ptrofs_of_int64"),
    thm("integers_repr_unsigned"),
  ]
  let ab = "∀ a : \{w64}, ∀ b : \{w64}, "
  let by_conv = seq([rw(conv), strip(), asm_rw([])])
  let _ = lemma("ptrofs_agree64_repr", "∀ i : Int, ptrofs_agree64(integers_repr(i), integers_repr(i))", rw(conv))
  let _ = lemma(
    "ptrofs_agree64_signed",
    ab + "ptrofs_agree64(a, b) → integers_signed(a) == integers_signed(b)",
    by_conv,
  )
  let _ = lemma("ptrofs_agree64_of_int", "∀ b : \{w64}, ptrofs_agree64(ptrofs_of_int64(b), b)", rw(conv))
  let _ = lemma("ptrofs_agree64_of_int_eq", ab + "ptrofs_agree64(a, b) → ptrofs_of_int64(b) == a", by_conv)
  let _ = lemma("ptrofs_agree64_to_int", "∀ a : \{w64}, ptrofs_agree64(a, ptrofs_to_int64(a))", rw(conv))
  let _ = lemma("ptrofs_agree64_to_int_eq", ab + "ptrofs_agree64(a, b) → ptrofs_to_int64(a) == b", by_conv)
  let _ = lemma(
    "ptrofs_agree64_neg",
    "∀ a1 : \{w64}, ∀ b1 : \{w64}, ptrofs_agree64(a1, b1) → ptrofs_agree64(integers_neg(a1), integers_neg(b1))",
    by_conv,
  )
  let four = "∀ a1 : \{w64}, ∀ b1 : \{w64}, ∀ a2 : \{w64}, ∀ b2 : \{w64}, "
  for op in ["add", "sub", "mul", "divs"] {
    let _ = lemma(
      "ptrofs_agree64_" + op,
      four + "ptrofs_agree64(a1, b1) && ptrofs_agree64(a2, b2) → ptrofs_agree64(integers_\{op}(a1, a2), integers_\{op}(b1, b2))",
      by_conv,
    )
  }
  let _ = lemma("ptrofs_of_int64_to_int64", "∀ n : \{w64}, ptrofs_of_int64(ptrofs_to_int64(n)) == n", rw(conv))
  let _ = lemma("ptrofs_to_int64_of_int64", "∀ n : \{w64}, ptrofs_to_int64(ptrofs_of_int64(n)) == n", rw(conv))
}

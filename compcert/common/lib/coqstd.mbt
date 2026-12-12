// What CompCert takes from Coq's standard library and HOL Light does not
// have: binary positive numbers (`positive`, with the operations of Coq's
// PArith that CompCert uses) and the embeddings of `positive` into `Z`.
//
// Differences from Coq:
// - the constructors xH, xO, xI are XH, XO, XI (the term syntax, like
//   MoonBit, writes constructors with a capital);
// - Pos.succ, Pos.pred and Pos.pred_double are pos_succ, pos_pred and
//   pos_pred_double, with Coq's equations; Pos.to_nat is pos_to_num and
//   Pos.of_succ_nat is pos_of_succ_nat;
// - `Z` is HOL's `Int`: Z.pos p is zpos(p), Z.neg p is zneg(p), Z0 is
//   int_of_num(0). Z.of_nat is int_of_num and Z.to_nat is num_of_int.

///|
fn define_positive() -> Unit raise {
  let _ = datatype("positive", "enum Positive { XH; XO(Positive); XI(Positive) }")
  let _ = def(
    "pos_to_num",
    "(pos_to_num : (Positive) -> Num)(XH) == 1 && pos_to_num(XO(p)) == 2 * pos_to_num(p) && pos_to_num(XI(p)) == 2 * pos_to_num(p) + 1",
  )
  let _ = def(
    "pos_succ",
    "(pos_succ : (Positive) -> Positive)(XH) == XO(XH) && pos_succ(XO(p)) == XI(p) && pos_succ(XI(p)) == XO(pos_succ(p))",
  )
  let _ = def(
    "pos_pred_double",
    "(pos_pred_double : (Positive) -> Positive)(XH) == XH && pos_pred_double(XO(p)) == XI(pos_pred_double(p)) && pos_pred_double(XI(p)) == XI(XO(p))",
  )
  let _ = def(
    "pos_pred",
    "(pos_pred : (Positive) -> Positive)(XH) == XH && pos_pred(XO(p)) == pos_pred_double(p) && pos_pred(XI(p)) == XO(p)",
  )
  let _ = def(
    "pos_of_succ_nat",
    "(pos_of_succ_nat : (Num) -> Positive)(0) == XH && pos_of_succ_nat(SUC(n)) == pos_succ(pos_of_succ_nat(n))",
  )
  let _ = def("zpos", "∀ p : Positive, zpos(p) == int_of_num(pos_to_num(p))")
  let _ = def("zneg", "∀ p : Positive, zneg(p) == -int_of_num(pos_to_num(p))")
}

///|
/// Linear arithmetic with the assumptions.
fn asm_arith() -> @tactics.Tactic {
  @int.asm_arith_tac
}

///|
fn prove_positive() -> Unit raise {
  let induct_th = thm("positive_induct")
  let to_num = thm("pos_to_num")
  let cases_th = @ind_types.prove_cases_thm(induct_th)
  record("positive_cases", cases_th, listed=false)
  let distinct = @ind_types.distinctness("positive")
  let inj = @ind_types.injectivity("positive")
  record("positive_distinct", distinct, listed=false)
  record("positive_inj", inj, listed=false)
  let pos = lemma(
    "pos_to_num_pos",
    "∀ p : Positive, 0 < pos_to_num(p)",
    seq([induct(induct_th), asm_rw([to_num]), asm_arith()]),
  )
  // 2 * a is even and 2 * b + 1 is odd
  let parity = lemma(
    "double_ne_succ_double",
    "∀ a : Num, ∀ b : Num, !(2 * a == 2 * b + 1)",
    seq([
      strip(),
      @tactics.first_x_assum(th => @tactics.mp_tac(@equal.ap_term(tm("EVEN"), th))),
      rw([@arith.thm("EVEN_ADD"), @arith.thm("EVEN_DOUBLE")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
    ]),
  )
  let cases_of = (v : String) => @tactics.struct_cases_tac(
    @bool.spec(tm("(" + v + " : Positive)"), cases_th),
  )
  let odd_ne_even = lemma(
    "succ_double_ne_double",
    "∀ a : Num, ∀ b : Num, !(2 * a + 1 == 2 * b)",
    seq([strip(), @tactics.first_x_assum(th => @tactics.mp_tac(@equal.sym(th))), rw([parity])]),
  )
  let one_ne = lemma(
    "pos_to_num_one_ne",
    "∀ p : Positive, !(1 == 2 * pos_to_num(p)) && !(2 * pos_to_num(p) == 1) && !(1 == 2 * pos_to_num(p) + 1) && !(2 * pos_to_num(p) + 1 == 1)",
    seq([@tactics.gen_tac, @tactics.mp_tac(@bool.spec(tm("(p : Positive)"), pos)), arith()]),
  )
  let _ = lemma(
    "pos_to_num_inj",
    "∀ p : Positive, ∀ q : Positive, pos_to_num(p) == pos_to_num(q) → p == q",
    seq([
      @tactics.match_mp_tac(induct_th),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(seq([@tactics.gen_tac, @tactics.disch_tac, @tactics.gen_tac])),
      @tactics.try_tac(@tactics.gen_tac),
      cases_of("q"),
      rw([
        to_num,
        distinct,
        inj,
        parity,
        odd_ne_even,
        one_ne,
        arith_rule("∀ a : Num, ∀ b : Num, (2 * a == 2 * b) == (a == b)"),
        arith_rule("∀ a : Num, ∀ b : Num, (2 * a + 1 == 2 * b + 1) == (a == b)"),
      ]),
      @tactics.try_tac(@tactics.first_assum(th => @tactics.match_accept_tac(th))),
    ]),
  )
  let succ = thm("pos_succ")
  let _ = lemma(
    "pos_to_num_succ",
    "∀ p : Positive, pos_to_num(pos_succ(p)) == pos_to_num(p) + 1",
    seq([induct(induct_th), asm_rw([succ, to_num]), arith()]),
  )
  let _ = lemma(
    "pos_to_num_pred_double",
    "∀ p : Positive, pos_to_num(pos_pred_double(p)) + 1 == 2 * pos_to_num(p)",
    seq([
      induct(induct_th),
      @tactics.repeat_tac(@tactics.first_x_assum(th => @tactics.mp_tac(th))),
      rw([thm("pos_pred_double"), to_num]),
      arith(),
    ]),
  )
}

///|
/// Positive numbers as successors: every p is pos_of_succ_nat(n) for
/// n = pos_to_num(p) - 1, and the predecessor undoes the successor.
fn prove_positive_succ() -> Unit raise {
  let induct_th = thm("positive_induct")
  let to_num = thm("pos_to_num")
  let pos = thm("pos_to_num_pos")
  let inj = thm("pos_to_num_inj")
  let to_succ = thm("pos_to_num_succ")
  let of_succ = lemma(
    "pos_to_num_of_succ_nat",
    "∀ n : Num, pos_to_num(pos_of_succ_nat(n)) == n + 1",
    seq([@nums.induct_tac, asm_rw([thm("pos_of_succ_nat"), to_num, to_succ]), arith()]),
  )
  let _ = lemma(
    "pos_of_succ_nat_to_num",
    "∀ p : Positive, pos_of_succ_nat(pos_to_num(p) - 1) == p",
    seq([
      @tactics.gen_tac,
      @tactics.match_mp_tac(inj),
      rw([of_succ]),
      @tactics.mp_tac(@bool.spec(tm("(p : Positive)"), pos)),
      arith(),
    ]),
  )
  let cases_th = thm("positive_cases")
  let _ = lemma(
    "pos_to_num_pred",
    "∀ p : Positive, !(p == XH) → pos_to_num(pos_pred(p)) + 1 == pos_to_num(p)",
    seq([
      @tactics.gen_tac,
      @tactics.struct_cases_tac(@bool.spec(tm("(p : Positive)"), cases_th)),
      rw([thm("positive_distinct"), thm("pos_pred"), to_num, thm("pos_to_num_pred_double")]),
      arith(),
    ]),
  )
  ignore(induct_th)
}

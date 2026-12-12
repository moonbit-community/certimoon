// CompCert's lib/Coqlib.v: definitions and lemmas used throughout the
// development.
//
// Original: Xavier Leroy, INRIA Paris-Rocquencourt. Copyright Institut
// National de Recherche en Informatique et en Automatique. Distributed
// under the GNU Lesser General Public License, version 2.1 or later (and,
// by CompCert, under the INRIA Non-Commercial License Agreement).
//
// Differences from Coq:
// - Coq's decision procedures (peq, plt, zeq, zlt, zle, proj_sumbool,
//   dec_eq_*, pred_dec_*) are not ported: HOL's propositions are booleans,
//   so `if x == y { a } else { b }` is already the decision. Their lemmas
//   (peq_true, peq_false, zeq_true, ...) are instances of COND_CLAUSES.
// - Plt and Ple are the constants plt and ple, defined through pos_to_num
//   (Coq defines them as Pos.lt and Pos.le, through Pos.compare).
// - positive_rec is defined by recursion on pos_to_num(p) - 1 rather than
//   with Fix on Plt_wf, so unroll_positive_rec (about Fix) is not ported;
//   positive_rec_base and positive_rec_succ, which characterise it, are.
// - Ltac definitions and hints are not ported.

///|
fn define_coqlib_positive() -> Unit raise {
  let to_num = thm("pos_to_num")
  let to_succ = thm("pos_to_num_succ")
  let inj = thm("pos_to_num_inj")
  let plt = def("plt", "∀ x : Positive, ∀ y : Positive, plt(x, y) == (pos_to_num(x) < pos_to_num(y))")
  let ple = def("ple", "∀ x : Positive, ∀ y : Positive, ple(x, y) == (pos_to_num(x) <= pos_to_num(y))")
  let by_arith = () => seq([rw([plt, ple, to_succ]), arith()])
  let _ = lemma(
    "Plt_ne",
    "∀ x : Positive, ∀ y : Positive, plt(x, y) → !(x == y)",
    seq([rw([plt]), meson([arith_rule("∀ n : Num, !(n < n)")])]),
  )
  let _ = lemma("Plt_trans", "∀ x : Positive, ∀ y : Positive, ∀ z : Positive, plt(x, y) → plt(y, z) → plt(x, z)", by_arith())
  let _ = lemma("Plt_succ", "∀ x : Positive, plt(x, pos_succ(x))", by_arith())
  let _ = lemma("Plt_trans_succ", "∀ x : Positive, ∀ y : Positive, plt(x, y) → plt(x, pos_succ(y))", by_arith())
  let _ = lemma(
    "Plt_succ_inv",
    "∀ x : Positive, ∀ y : Positive, plt(x, pos_succ(y)) → plt(x, y) || x == y",
    seq([
      rw([plt, to_succ]),
      strip(),
      @class.asm_cases_tac(tm("pos_to_num((x : Positive)) == pos_to_num((y : Positive))")),
      @tactics.first(@list.List([
        seq([@tactics.disj2_tac, @tactics.first_x_assum(th => @tactics.accept_tac(@drule.match_mp(inj)(th)))]),
        seq([@tactics.disj1_tac, @tactics.pop_assum_list(l => @tactics.map_every(th => @tactics.mp_tac(th), l)), arith()]),
      ])),
    ]),
  )
  let _ = lemma("Ple_refl", "∀ p : Positive, ple(p, p)", by_arith())
  let _ = lemma("Ple_trans", "∀ p : Positive, ∀ q : Positive, ∀ r : Positive, ple(p, q) → ple(q, r) → ple(p, r)", by_arith())
  let _ = lemma("Plt_Ple", "∀ p : Positive, ∀ q : Positive, plt(p, q) → ple(p, q)", by_arith())
  let _ = lemma("Ple_succ", "∀ p : Positive, ple(p, pos_succ(p))", by_arith())
  let _ = lemma("Plt_Ple_trans", "∀ p : Positive, ∀ q : Positive, ∀ r : Positive, plt(p, q) → ple(q, r) → plt(p, r)", by_arith())
  let _ = lemma("Plt_strict", "∀ p : Positive, !plt(p, p)", by_arith())
  let measure = lemma(
    "plt_measure",
    "plt == MEASURE(pos_to_num)",
    rw([@class.thm("FUN_EQ_THM"), @wf.thm("MEASURE"), plt]),
  )
  let _ = lemma("Plt_wf", "WF(plt)", rw([measure, @wf.thm("WF_MEASURE")]))
  let _ = lemma(
    "Ppred_Plt",
    "∀ x : Positive, !(x == XH) → plt(pos_pred(x), x)",
    seq([
      rw([plt]),
      strip(),
      @tactics.first_x_assum(th => @tactics.mp_tac(@drule.match_mp(thm("pos_to_num_pred"))(th))),
      arith(),
    ]),
  )
  // Peano recursion over positive numbers
  let _ = def(
    "positive_rec_num",
    "(positive_rec_num : (A, (Positive, A) -> A, Num) -> A)(v1, f, 0) == v1 && positive_rec_num(v1, f, SUC(n)) == f(pos_of_succ_nat(n), positive_rec_num(v1, f, n))",
  )
  let rec_def = def(
    "positive_rec",
    "∀ v1 : A, ∀ f : (Positive, A) -> A, ∀ p : Positive, positive_rec(v1, f, p) == positive_rec_num(v1, f, pos_to_num(p) - 1)",
  )
  let _ = lemma(
    "positive_rec_base",
    "∀ v1 : A, ∀ f : (Positive, A) -> A, positive_rec(v1, f, XH) == v1",
    seq([rw([rec_def, to_num]), @tactics.conv_tac(@calc_num.num_reduce_conv), rw([thm("positive_rec_num")])]),
  )
  let _ = lemma(
    "positive_rec_succ",
    "∀ v1 : A, ∀ f : (Positive, A) -> A, ∀ x : Positive, positive_rec(v1, f, pos_succ(x)) == f(x, positive_rec(v1, f, x))",
    seq([
      strip(),
      rw([rec_def, to_succ, arith_rule("∀ n : Num, n + 1 - 1 == n")]),
      @tactics.mp_tac(
        @drule.match_mp(arith_rule("∀ n : Num, 0 < n → n == SUC(n - 1)"))(
          @bool.spec(tm("(x : Positive)"), thm("pos_to_num_pos")),
        ),
      ),
      @tactics.disch_then(th => @simp.once_rewrite_tac(ths([th]))),
      rw([thm("positive_rec_num"), arith_rule("∀ n : Num, SUC(n) - 1 == n"), thm("pos_of_succ_nat_to_num")]),
    ]),
  )
  let _ = lemma(
    "positive_Peano_ind",
    "∀ P : (Positive) -> Bool, P(XH) → (∀ x : Positive, P(x) → P(pos_succ(x))) → (∀ x : Positive, P(x))",
    seq([
      strip(),
      @simp.once_rewrite_tac(ths([@equal.sym(@bool.spec(tm("(x : Positive)"), thm("pos_of_succ_nat_to_num")))])),
      @tactics.spec_tac(tm("pos_to_num((x : Positive)) - 1"), tm("(n : Num)")),
      @nums.induct_tac,
      asm_rw([thm("pos_of_succ_nat")]),
      @tactics.first_x_assum(th => @tactics.match_mp_tac(th)),
      @tactics.first_assum(th => @tactics.accept_tac(th)),
    ]),
  )
  ignore(ple)
  ignore(to_num)
}

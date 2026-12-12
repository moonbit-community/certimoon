// CompCert's lib/Coqlib.v, continued: options, lists, lexicographic
// orders and nonempty lists.
//
// Differences from Coq:
// - Coq's In, ++, List.map, length and rev are HOL's MEM, APPEND, MAP,
//   LENGTH and REVERSE; app_ass and in_app are HOL's APPEND_ASSOC and
//   MEM_APPEND, restated under CompCert's names. Coq's `<->` is `==`.
//   Coq's List.fold_left, which HOL Light does not have, is fold_left,
//   with List.fold_left_app. list_fold_right uses fold_left both to reverse
//   the list and to fold it, as in Coq.
// - Relations parameterised in Coq by a section variable or an implicit
//   argument (option_rel R, list_forall2 P, lex_ord ordA ordB,
//   nlist_forall2 R) take it as their first arguments.
// - The helpers list_forall2_nil_l and list_forall2_cons_l stand for
//   Coq's inversion of list_forall2 on its left list, and
//   list_forall2_induct_at for Coq's `induction 1` on it: the induction
//   at a given P (list_forall2_induct quantifies over P).
// - Only what the slice uses is ported (see compcert/PLAN.md). Not yet
//   ported: option_eq, sum_left_map, nth_error_in, nth_error_nil,
//   list_length_z's lemmas, list_nth_z_range, the incl lemmas beyond incl_cons_inv,
//   list_map_exten, list_map_compose, list_map_identity, list_map_nth,
//   list_length_map, list_append_map, list_append_map_inv,
//   list_append_injective_l/r, list_fold_left and list_fold_right_spec,
//   in_cns, list_in_insert, the list_disjoint lemmas, list_equiv,
//   list_norepet_dec, list_map_norepet, list_norepet_app,
//   list_norepet_append_commut, list_norepet_append_right/left, is_tail_trans, list_forall2_in_left/right, list_drop and its lemmas,
//   transitive_lex_ord, nlist_forall2_imply.

///|
fn define_coqlib_lists() -> Unit raise {
  let option_distinct = @ind_types.distinctness("option")
  let option_inj = @ind_types.injectivity("option")
  let mem = @lists.thm("MEM")
  let option_map = def(
    "option_map",
    "(option_map : ((A) -> B, Option[A]) -> Option[B])(f, NONE) == NONE && option_map(f, SOME(y)) == SOME(f(y))",
  )
  let _ = def(
    "fold_left",
    "(fold_left : ((B, A) -> B, List[A], B) -> B)(f, NIL, a) == a && fold_left(f, CONS(x, l), a) == fold_left(f, l, f(a, x))",
  )
  let _ = lemma(
    "fold_left_app",
    "∀ f : (B, A) -> B, ∀ l1 : List[A], ∀ l2 : List[A], ∀ a : B, fold_left(f, APPEND(l1, l2), a) == fold_left(f, l2, fold_left(f, l1, a))",
    seq([@tactics.gen_tac, @lists.list_induct_tac, asm_rw([thm("fold_left"), @lists.thm("APPEND")])]),
  )
  let reverse_step = "((acc : List[A]) => (x : A) => CONS(x, acc))"
  let right = def(
    "list_fold_right",
    "∀ f : (A, B) -> B, ∀ l : List[A], ∀ base : B, list_fold_right(f, l, base) == fold_left((acc : B) => (x : A) => f(x, acc), fold_left(\{reverse_step}, l, NIL), base)",
  )
  let _ = lemma(
    "list_fold_right_eq",
    (
      #|(∀ f : (A, B) -> B, ∀ base : B, list_fold_right(f, NIL, base) == base) &&
      #|(∀ f : (A, B) -> B, ∀ x : A, ∀ l : List[A], ∀ base : B,
      #|  list_fold_right(f, CONS(x, l), base) == f(x, list_fold_right(f, l, base)))
    ),
    g => {
      let reverse = @tactics.prove(
        tm("∀ l : List[A], ∀ acc : List[A], fold_left(\{reverse_step}, l, acc) == APPEND(REVERSE(l), acc)"),
        seq([
          @lists.list_induct_tac,
          asm_rw([thm("fold_left"), @lists.thm("REVERSE"), @lists.thm("APPEND"),
            @equal.gsym(@lists.thm("APPEND_ASSOC"))]),
        ]),
      )
      rw([right, reverse, @lists.thm("APPEND_NIL"), @lists.thm("REVERSE"),
        thm("fold_left_app"), thm("fold_left")])(g)
    },
  )
  let _ = inductive("option_rel", [("option_rel", "((A, B) -> Bool, Option[A], Option[B]) -> Bool")], [
    "option_rel(R, NONE, NONE)",
    "R(x, y) → option_rel(R, SOME(x), SOME(y))",
  ])
  let _ = def(
    "list_length_z_aux",
    "(list_length_z_aux : (List[A], Int) -> Int)(NIL, acc) == acc && list_length_z_aux(CONS(h, t), acc) == list_length_z_aux(t, acc + int_of_num(1))",
  )
  let _ = def("list_length_z", "∀ l : List[A], list_length_z(l) == list_length_z_aux(l, \{z0})")
  let nth_z = def(
    "list_nth_z",
    "(list_nth_z : (List[A], Int) -> Option[A])(NIL, n) == NONE && list_nth_z(CONS(h, t), n) == (if n == \{z0} { SOME(h) } else { list_nth_z(t, n - int_of_num(1)) })",
  )
  let _ = lemma(
    "list_nth_z_in",
    "∀ l : List[A], ∀ n : Int, ∀ x : A, list_nth_z(l, n) == SOME(x) → MEM(x, l)",
    seq([
      @lists.list_induct_tac,
      rw([nth_z, mem, option_distinct]),
      @tactics.repeat_tac(@tactics.gen_tac),
      @class.cond_cases_tac,
      rw([option_inj]),
      meson([]),
    ]),
  )
  let _ = lemma(
    "list_nth_z_map",
    "∀ f : (A) -> B, ∀ l : List[A], ∀ n : Int, list_nth_z(MAP(f, l), n) == option_map(f, list_nth_z(l, n))",
    seq([
      @tactics.gen_tac,
      @lists.list_induct_tac,
      rw([nth_z, @lists.thm("MAP"), option_map]),
      @tactics.gen_tac,
      @class.cond_cases_tac,
      asm_rw([option_map]),
    ]),
  )
  let incl = def(
    "incl",
    "∀ l : List[A], ∀ m : List[A], incl(l, m) == (∀ x : A, MEM(x, l) → MEM(x, m))",
  )
  let _ = lemma(
    "incl_cons_inv",
    "∀ a : A, ∀ b : List[A], ∀ c : List[A], incl(CONS(a, b), c) → incl(b, c)",
    seq([rw([incl, mem]), meson([])]),
  )
  let _ = lemma(
    "list_in_map_inv",
    "∀ f : (A) -> B, ∀ l : List[A], ∀ y : B, MEM(y, MAP(f, l)) → (∃ x : A, y == f(x) && MEM(x, l))",
    seq([rw([@lists.thm("MEM_MAP")]), meson([])]),
  )
  let _ = lemma(
    "app_ass",
    "∀ l1 : List[A], ∀ l2 : List[A], ∀ l3 : List[A], APPEND(APPEND(l1, l2), l3) == APPEND(l1, APPEND(l2, l3))",
    rw([@lists.thm("APPEND_ASSOC")]),
  )
  let _ = lemma(
    "in_app",
    "∀ x : A, ∀ l1 : List[A], ∀ l2 : List[A], MEM(x, APPEND(l1, l2)) == (MEM(x, l1) || MEM(x, l2))",
    rw([@lists.thm("MEM_APPEND")]),
  )
  let disjoint = def(
    "list_disjoint",
    "∀ l1 : List[A], ∀ l2 : List[A], list_disjoint(l1, l2) == (∀ x : A, ∀ y : A, MEM(x, l1) → MEM(y, l2) → !(x == y))",
  )
  let (norepet_rules, _, norepet_cases) = inductive("list_norepet", [("list_norepet", "(List[A]) -> Bool")], [
    "list_norepet(NIL)",
    "!MEM(h, t) && list_norepet(t) → list_norepet(CONS(h, t))",
  ])
  let list_distinct = @ind_types.distinctness("list")
  let list_inj = @ind_types.injectivity("list")
  let norepet_nil = lemma(
    "list_norepet_nil_iff",
    "list_norepet((NIL : List[A])) == true",
    meson([norepet_rules]),
  )
  let norepet_cons = lemma(
    "list_norepet_cons_iff",
    "∀ h : A, ∀ t : List[A], list_norepet(CONS(h, t)) == (!MEM(h, t) && list_norepet(t))",
    seq([
      strip(),
      @tactics.eq_tac,
      @tactics.disch_then(th => @tactics.mp_tac(@simp.once_rewrite_rule(ths([norepet_cases]))(th))),
      rw([list_distinct, list_inj]),
      meson([norepet_rules]),
    ]),
  )
  let _ = lemma(
    "list_norepet_append",
    "∀ l1 : List[A], ∀ l2 : List[A], list_norepet(l1) → list_norepet(l2) → list_disjoint(l1, l2) → list_norepet(APPEND(l1, l2))",
    seq([
      rw([disjoint]),
      @lists.list_induct_tac,
      rw([@lists.thm("APPEND"), norepet_cons, norepet_nil, @lists.thm("MEM_APPEND"), mem]),
      meson([]),
    ]),
  )
  let norepet_append_conj = lemma(
    "list_norepet_append_conj",
    "∀ l1 : List[A], ∀ l2 : List[A], list_norepet(l1) && list_norepet(l2) && list_disjoint(l1, l2) → list_norepet(APPEND(l1, l2))",
    meson([thm("list_norepet_append")]),
  )
  let mem_rev = lemma(
    "mem_reverse",
    "∀ x : A, ∀ l : List[A], MEM(x, REVERSE(l)) == MEM(x, l)",
    seq([@tactics.gen_tac, @lists.list_induct_tac, asm_rw([@lists.thm("REVERSE"), @lists.thm("MEM_APPEND"), mem]), meson([])]),
  )
  let _ = lemma(
    "list_norepet_rev",
    "∀ l : List[A], list_norepet(l) → list_norepet(REVERSE(l))",
    seq([
      @lists.list_induct_tac,
      rw([@lists.thm("REVERSE"), norepet_cons, norepet_nil]),
      strip(),
      @tactics.match_mp_tac(norepet_append_conj),
      rw([norepet_cons, norepet_nil, disjoint, mem, mem_rev]),
      meson([]),
    ]),
  )
  let (f2_rules, f2_induct, _) = inductive("list_forall2", [("list_forall2", "((A, B) -> Bool, List[A], List[B]) -> Bool")], [
    "list_forall2(P, NIL, NIL)",
    "P(a1, b1) && list_forall2(P, al, bl) → list_forall2(P, CONS(a1, al), CONS(b1, bl))",
  ])
  let f2_app = lemma(
    "list_forall2_app_aux",
    "∀ P : (A, B) -> Bool, ∀ a1 : List[A], ∀ b1 : List[B], list_forall2(P, a1, b1) → (∀ a2 : List[A], ∀ b2 : List[B], list_forall2(P, a2, b2) → list_forall2(P, APPEND(a1, a2), APPEND(b1, b2)))",
    seq([@tactics.match_mp_tac(f2_induct), asm_rw([@lists.thm("APPEND")]), meson([f2_rules])]),
  )
  let _ = lemma(
    "list_forall2_app",
    "∀ P : (A, B) -> Bool, ∀ a2 : List[A], ∀ b2 : List[B], ∀ a1 : List[A], ∀ b1 : List[B], list_forall2(P, a1, b1) → list_forall2(P, a2, b2) → list_forall2(P, APPEND(a1, a2), APPEND(b1, b2))",
    meson([f2_app]),
  )
  let _ = lemma(
    "list_forall2_length",
    "∀ P : (A, B) -> Bool, ∀ l1 : List[A], ∀ l2 : List[B], list_forall2(P, l1, l2) → LENGTH(l1) == LENGTH(l2)",
    seq([@tactics.match_mp_tac(f2_induct), strip(), asm_rw([@lists.thm("LENGTH")])]),
  )
  let _ = lemma(
    "list_forall2_imply",
    "∀ P1 : (A, B) -> Bool, ∀ l1 : List[A], ∀ l2 : List[B], list_forall2(P1, l1, l2) → (∀ P2 : (A, B) -> Bool, (∀ v1 : A, ∀ v2 : B, MEM(v1, l1) → MEM(v2, l2) → P1(v1, v2) → P2(v1, v2)) → list_forall2(P2, l1, l2))",
    seq([@tactics.match_mp_tac(f2_induct), rw([mem]), meson([f2_rules])]),
  )
  // Coq inverts list_forall2 on its left list
  let f2_cases = thm("list_forall2_cases")
  let nil_l = lemma(
    "list_forall2_nil_l",
    "∀ P : (A, B) -> Bool, ∀ l2 : List[B], list_forall2(P, NIL, l2) == (l2 == NIL)",
    seq([strip(), @simp.once_rewrite_tac(ths([f2_cases])), rw([list_distinct]), meson([])]),
  )
  let cons_l = lemma(
    "list_forall2_cons_l",
    "∀ P : (A, B) -> Bool, ∀ a : A, ∀ al : List[A], ∀ l2 : List[B], list_forall2(P, CONS(a, al), l2) == (∃ b : B, ∃ bl : List[B], l2 == CONS(b, bl) && P(a, b) && list_forall2(P, al, bl))",
    seq([
      strip(),
      @tactics.conv_tac(@equal.land_conv(@simp.once_rewrite_conv(ths([f2_cases])))),
      rw([list_distinct, list_inj]),
      meson([]),
    ]),
  )
  let _ = lemma(
    "list_forall2_induct_at",
    "∀ P : (A, B) -> Bool, ∀ R : (List[A], List[B]) -> Bool, R(NIL, NIL) && (∀ x : A, ∀ y : B, ∀ xs : List[A], ∀ ys : List[B], P(x, y) && list_forall2(P, xs, ys) && R(xs, ys) → R(CONS(x, xs), CONS(y, ys))) → (∀ l1 : List[A], ∀ l2 : List[B], list_forall2(P, l1, l2) → R(l1, l2))",
    seq([
      @tactics.gen_tac,
      @tactics.gen_tac,
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @lists.list_induct_tac,
      rw([nil_l, cons_l]),
      strip(),
      subst_vars(),
      meson([]),
    ]),
  )
  let (lex_rules, _, lex_cases) = inductive("lex_ord", [("lex_ord", "((A, A) -> Bool, (B, B) -> Bool, (A, B), (A, B)) -> Bool")], [
    "ordA(a1, a2) → lex_ord(ordA, ordB, (a1, b1), (a2, b2))",
    "ordB(b1, b2) → lex_ord(ordA, ordB, (a, b1), (a, b2))",
  ])
  let lex_eq = lemma(
    "lex_ord_lex",
    "∀ ordA : (A, A) -> Bool, ∀ ordB : (B, B) -> Bool, lex_ord(ordA, ordB) == (fn { (r1, s1) => fn { (r2, s2) => ordA(r1, r2) || r1 == r2 && ordB(s1, s2) } })",
    seq([
      strip(),
      rw([@class.thm("FUN_EQ_THM"), @pair.thm("FORALL_PAIR_THM")]),
      strip(),
      @tactics.eq_tac,
      @tactics.disch_then(th => @tactics.mp_tac(@simp.once_rewrite_rule(ths([lex_cases]))(th))),
      rw([@pair.thm("PAIR_EQ")]),
      meson([lex_rules]),
    ]),
  )
  let _ = lemma(
    "wf_lex_ord",
    "∀ ordA : (A, A) -> Bool, ∀ ordB : (B, B) -> Bool, WF(ordA) → WF(ordB) → WF(lex_ord(ordA, ordB))",
    seq([rw([lex_eq]), strip(), @tactics.match_mp_tac(@wf.thm("WF_LEX")), asm_rw([])]),
  )
  // nonempty lists
  let _ = datatype("nlist", "enum Nlist { Nbase(A); Ncons(A, Nlist) }")
  let _ = def("nfirst", "(nfirst : (Nlist[A]) -> A)(Nbase(a)) == a && nfirst(Ncons(a, l)) == a")
  let _ = def("nlast", "(nlast : (Nlist[A]) -> A)(Nbase(a)) == a && nlast(Ncons(a, l)) == nlast(l)")
  let _ = def("nIn", "(nIn : (A, Nlist[A]) -> Bool)(x, Nbase(a)) == (a == x) && nIn(x, Ncons(a, l)) == (a == x || nIn(x, l))")
  let _ = inductive("nlist_forall2", [("nlist_forall2", "((A, B) -> Bool, Nlist[A], Nlist[B]) -> Bool")], [
    "R(a, b) → nlist_forall2(R, Nbase(a), Nbase(b))",
    "R(a, b) && nlist_forall2(R, l, m) → nlist_forall2(R, Ncons(a, l), Ncons(b, m))",
  ])
  ignore(norepet_nil)
}

// Coqlib's is_tail and the suffix facts used in Linearizeproof.
///|
fn define_coqlib_is_tail() -> Unit raise {
  let (rules, induction, _) = inductive("is_tail", [
    ("is_tail", "(List[A], List[A]) -> Bool"),
  ], [
    "is_tail(c, c)",
    "is_tail(c1, c2) → is_tail(c1, CONS(i, c2))",
  ])
  let _ = lemma("is_tail_incl",
    "∀ l1 : List[A], ∀ l2 : List[A], is_tail(l1, l2) → incl(l1, l2)",
    seq([@tactics.match_mp_tac(induction), rw([thm("incl"), @lists.thm("MEM")]), meson([])]))
  let _ = lemma("is_tail_in",
    "∀ i : A, ∀ c1 : List[A], ∀ c2 : List[A], is_tail(CONS(i, c1), c2) → MEM(i, c2)",
    seq([rw([]), meson([thm("is_tail_incl"), thm("incl"), @lists.thm("MEM")])]))
  let _ = lemma("is_tail_cons_left",
    "∀ i : A, ∀ c1 : List[A], ∀ c2 : List[A], is_tail(CONS(i, c1), c2) → is_tail(c1, c2)",
    g => {
      let peel = @tactics.prove(
        tm("∀ l1 : List[A], ∀ l2 : List[A], is_tail(l1, l2) → (∀ i : A, ∀ c1 : List[A], l1 == CONS(i, c1) → is_tail(c1, l2))"),
        seq([@tactics.match_mp_tac(induction), meson([rules])]),
      )
      meson([peel])(g)
    })
}

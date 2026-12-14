// The examples: CompCert's `forever` (Smallstep.v) without traces, and a
// mutual definition with two parameters; each property is proved by
// coinduction, giving the post-fixpoint `S` to the coinduction rule.

///|
let rel_ty : String = "(A, A) -> Bool"

///|
/// The coinduction rule `co` for the relations `S`, its post-fixpoint
/// hypothesis beta-reduced, as an assumption of the goal, for MESON.
fn coinduct_with(
  co : @kernel.Thm,
  args : Array[String],
) -> @tactics.Tactic raise {
  let th = @bool.ispecl(@list.List(args.map(tm)), co)
  seq([@tactics.mp_tac(th), @tactics.beta_tac])
}

///|
fn prove_forever() -> Unit raise {
  let (_, coinduct, cases) = coinductive_def(
    "forever",
    [("forever", "((A, A) -> Bool, A) -> Bool")],
    ["R(x, y) && forever(R, y) → forever(R, x)"],
    params=[("R", rel_ty)],
    doc="CompCert's `forever` (Smallstep.v), without traces: from `a0` there is an infinite sequence of steps of the relation `R`.",
  )
  let r = "(R : \{rel_ty})"
  let intro = seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.disch_tac,
  ])
  let _ = lemma(
    "forever_cycle",
    "∀ R : \{rel_ty}, ∀ x : A, R(x, x) → forever(R, x)",
    seq([
      intro,
      coinduct_with(coinduct, [r, "(y : A) => y == (x : A)"]),
      @meson.asm_meson_tac(ths([])),
    ]),
    doc="A step from a state to itself repeats forever: coinduction with the states equal to `x`.",
  )
  let _ = lemma(
    "forever_mono",
    "∀ R : \{rel_ty}, ∀ Q : \{rel_ty}, (∀ x : A, ∀ y : A, R(x, y) → Q(x, y)) → (∀ x : A, forever(R, x) → forever(Q, x))",
    seq([
      intro,
      coinduct_with(coinduct, [
        "(Q : \{rel_ty})", "(y : A) => forever(\{r}, y)",
      ]),
      @meson.asm_meson_tac(ths([cases])),
    ]),
  )
  // streams are indexed by num (package nums defines it when it loads)
  let _ = @nums.thm("num_INDUCTION")
  let _ = lemma(
    "forever_stream",
    "∀ R : \{rel_ty}, ∀ s : (Num) -> A, (∀ n : Num, R(s(n), s(SUC(n)))) → forever(R, s(0))",
    seq([
      intro,
      coinduct_with(coinduct, [
        r, "(y : A) => ∃ n : Num, y == (s : (Num) -> A)(n)",
      ]),
      @meson.asm_meson_tac(ths([])),
    ]),
    doc="An infinite sequence of states `s`, each a step from the one before, is a run that goes on forever.",
  )
}

///|
fn prove_alternating() -> Unit raise {
  let ty = "(\{rel_ty}, \{rel_ty}, A) -> Bool"
  let (_, coinduct, cases) = coinductive_def(
    "alternating",
    [("even_inf", ty), ("odd_inf", ty)],
    [
      "R(x, y) && odd_inf(R, Q, y) → even_inf(R, Q, x)", "Q(x, y) && even_inf(R, Q, y) → odd_inf(R, Q, x)",
    ],
    params=[("R", rel_ty), ("Q", rel_ty)],
    doc="Two relations defined together: infinite runs that alternate steps of `R` (from `even_inf`) and `Q` (from `odd_inf`).",
  )
  let r = "(R : \{rel_ty})"
  let intro = seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.disch_tac,
  ])
  let _ = lemma(
    "alternating_of_forever",
    "∀ R : \{rel_ty}, ∀ x : A, forever(R, x) → even_inf(R, R, x) && odd_inf(R, R, x)",
    seq([
      intro,
      coinduct_with(coinduct, [
        r, r, "(y : A) => forever(\{r}, y)", "(y : A) => forever(\{r}, y)",
      ]),
      @meson.asm_meson_tac(ths([thm_now("forever_cases")])),
    ]),
    doc="By mutual coinduction, with `forever(R)` for both relations.",
  )
  let _ = lemma(
    "forever_of_alternating",
    "∀ R : \{rel_ty}, ∀ x : A, even_inf(R, R, x) || odd_inf(R, R, x) → forever(R, x)",
    seq([
      intro,
      coinduct_with(thm_now("forever_coinduct"), [
        r, "(y : A) => even_inf(\{r}, \{r}, y) || odd_inf(\{r}, \{r}, y)",
      ]),
      @meson.asm_meson_tac(ths([cases])),
    ]),
  )
}

///|
/// A theorem recorded earlier in load() (`thm` would load again).
fn thm_now(name : String) -> @kernel.Thm {
  match store.get_opt(name) {
    Some(th) => th
    None => abort("certimoon/coind: no theorem " + name)
  }
}

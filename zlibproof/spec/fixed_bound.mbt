// The hash table and the particular choice of tokens are irrelevant
// for this bound. Each block may offer any fixed bit count at all.

///|
fn fixed_bound_rules() -> Unit raise {
  let a = @arith.thm
  let div8 = (t : @quote.Quote) => mp_at(a("DIVISION"), [t, q("8")])
  let pair = [@pair.thm("FST"), @pair.thm("SND")]
  lift_fast_stored_size()
  lift_fast_use_fixed()
  lift_fast_cost()
  let _ = lemma_q(
    "fast_cost_bound",
    q(
      (
        #|∀ last : Bool, ∀ r : Num, ∀ q : Num, ∀ m : Num, ∀ n : Num, ∀ b : Num,
        #|  r < 8 && 8 * q + r <= 8 * m →
        #|  SND(fast_cost(last, r, n, b)) < 8 &&
        #|    8 * (q + FST(fast_cost(last, r, n, b))) + SND(fast_cost(last, r, n, b)) <= 8 *
        #|    (m + n + 5) && (last →
        #|  SND(fast_cost(last, r, n, b)) == 0)
      ),
    ),
    seq([
      gz_gen,
      @tactics.disch_tac,
      have_q(q("5 < r → q + 1 <= m"), @int.asm_arith_tac),
      div8(q("r + b")),
      div8(q("r + b + 7")),
      rw([thm("fast_cost"), thm("fast_use_fixed"), thm("fast_stored_size")]),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw(pair)])),
      rw([
        a("ADD_CLAUSES"),
        arith_q(q("∀ x : Num, ∀ y : Num, (8 * x <= 8 * y) == (x <= y)")),
      ]),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
    doc="A carry of six or seven bits can cost a sixth stored header byte. Any nonzero carry has already saved at least one whole byte.",
  )
  prim_q(
    "fast_budget",
    q(
      (
        #|fast_budget(0, n, (f : (Num) -> Num), q, r) ==
        #|  q + FST(fast_cost(true, r, n, f(0))) &&
        #|  fast_budget(SUC(k), n, f, q, r) ==
        #|  fast_budget(k, n - 32768, f, q + FST(fast_cost(false, r, 32768, f(SUC(k)))),
        #|  SND(fast_cost(false, r, 32768, f(SUC(k)))))
      ),
    ),
  )
  let _ = lemma_q(
    "fast_budget_bound",
    q(
      (
        #|∀ k : Num, ∀ n : Num,
        #|  ∀ f : (Num) -> Num, ∀ q : Num, ∀ r : Num, ∀ m : Num, 32768 * k <= n && r < 8 &&
        #|    8 * q + r <= 8 * m → fast_budget(k, n, f, q, r) <= m + n + 5 * (k + 1)
      ),
    ),
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([
          gz_strip,
          fixed_fact(
            "fast_cost_bound",
            [
              q("true"),
              q("r"),
              q("q"),
              q("m"),
              q("n"),
              q("(f : (Num) -> Num)(0)"),
            ],
            arw([]),
          ),
          rw([thm("fast_budget")]),
          @int.asm_arith_tac,
        ]),
        seq([
          gz_strip,
          fixed_fact(
            "fast_cost_bound",
            [
              q("false"),
              q("r"),
              q("q"),
              q("m"),
              q("32768"),
              q("(f : (Num) -> Num)(SUC(k))"),
            ],
            arw([]),
          ),
          @tactics.first_x_assum(t => {
            mp_at(t, [
              q("n - 32768"),
              q("(f : (Num) -> Num)"),
              q(
                "q + FST(fast_cost(false, r, 32768, (f : (Num) -> Num)(SUC(k))))",
              ),
              q("SND(fast_cost(false, r, 32768, (f : (Num) -> Num)(SUC(k))))"),
              q("m + 32768 + 5"),
            ])
          }),
          rw([thm("fast_budget")]),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
  )
  let _ = lemma_q(
    "fast_deflate_bound",
    q(
      (
        #|∀ n : Num,
        #|  ∀ f : (Num) -> Num, ∀ h : Num, ∀ t : Num,
        #|    fast_budget(store_extra(n), n, f, h, 0) + t <= deflate_bound(n, h + t)
      ),
    ),
    seq([
      gz_gen,
      mp_at(thm("fast_budget_bound"), [
        q("store_extra(n)"),
        q("n"),
        q("(f : (Num) -> Num)"),
        q("h"),
        q("0"),
        q("h"),
      ]),
      rw([
        thm("store_bound_extra"),
        thm("store_extra_range"),
        a("ADD_CLAUSES"),
        arith_q(q("0 < 8")),
      ]),
      @int.arith_tac,
    ]),
    kind="theorem",
  )
}

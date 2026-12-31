///|
fn fixed_tree_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let _ = lemma_q(
    "fixed_filter",
    q(
      (
        #|∀ n : Num, ∀ x : Num, ∀ d : Num,
        #|  LENGTH(FILTER((j : Num) => j == d, REPLICATE(n, x))) ==
        #|    (if x == d { n } else { 0 })
      ),
    ),
    seq([
      @nums.induct_tac,
      gz_gen,
      cases_q(q("x == d")),
      arw([l("REPLICATE"), l("FILTER"), l("LENGTH")]),
    ]),
  )
  let _ = lemma_q(
    "fixed_ranks",
    q(
      (
        #|∀ n : Num, ∀ x : Num, ∀ l : List[Num], ∀ d : Num, ∀ r : Num, ∀ i : Num,
        #|  symbol_at(APPEND(REPLICATE(n, x), l), d, r, i) ==
        #|    (if x ==
        #|    d { if r < n { i + r } else { symbol_at(l, d, r - n,
        #|    i + n) } } else { symbol_at(l, d, r, i + n) })
      ),
    ),
    seq([
      @nums.induct_tac,
      rw([
        l("REPLICATE"),
        l("APPEND"),
        thm("symbol_at"),
        a("ADD_CLAUSES"),
        a("SUB_0"),
        arith_q(q("∀ r : Num, !(r < 0)")),
      ]),
      gz_gen,
      cases_q(q("x == d")),
      arw([]),
      gz_split([]),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      rw([
        arith_q(
          q(
            "∀ r : Num, ∀ n : Num, r - 1 - n == r - SUC(n) && r + 1 + n == SUC(r + n)",
          ),
        ),
      ]),
    ]),
  )
  let sym = thm("fixed_ranks")
  let last = @simp.rewrite_rule(ths([l("APPEND_NIL")]))(
    inst_q(sym, [q("n"), q("x"), q("(NIL : List[Num])")]),
  )
  for
    (lens, slot_name, symbol_name, slots, depth, symbol) in [
      (
        "fixed_litlen_lengths",
        "fixed_slots_7",
        "fixed_symbol_7",
        q(
          "first(fixed_litlen_lengths, 7) == 0 && count(fixed_litlen_lengths, 7) == 24",
        ),
        q("7 == SUC(SUC(SUC(SUC(SUC(SUC(SUC(0)))))))"),
        q(
          "∀ r : Num, r < 24 → symbol_at(fixed_litlen_lengths, 7, r, 0) == (256 + r)",
        ),
      ),
      (
        "fixed_litlen_lengths",
        "fixed_slots_8",
        "fixed_symbol_8",
        q(
          "first(fixed_litlen_lengths, 8) == 48 && count(fixed_litlen_lengths, 8) == 152",
        ),
        q("8 == SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(0))))))))"),
        q(
          (
            #|∀ r : Num,
            #|  r < 152 →
            #|  symbol_at(fixed_litlen_lengths, 8, r, 0) == (if r < 144 { r } else { r + 136 })
          ),
        ),
      ),
      (
        "fixed_litlen_lengths",
        "fixed_slots_9",
        "fixed_symbol_9",
        q(
          "first(fixed_litlen_lengths, 9) == 400 && count(fixed_litlen_lengths, 9) == 112",
        ),
        q("9 == SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(0)))))))))"),
        q(
          "∀ r : Num, r < 112 → symbol_at(fixed_litlen_lengths, 9, r, 0) == (144 + r)",
        ),
      ),
      (
        "fixed_dist_lengths",
        "fixed_slots_5",
        "fixed_symbol_5",
        q(
          "first(fixed_dist_lengths, 5) == 0 && count(fixed_dist_lengths, 5) == 32",
        ),
        q("5 == SUC(SUC(SUC(SUC(SUC(0)))))"),
        q(
          "∀ r : Num, r < 32 → symbol_at(fixed_dist_lengths, 5, r, 0) == (r)",
        ),
      ),
    ] {
    let _ = lemma_q(
      slot_name,
      slots,
      seq([
        rw([
          arith_q(depth),
          thm("first"),
          thm("count"),
          thm(lens),
          l("FILTER_APPEND"),
          l("LENGTH_APPEND"),
          thm("fixed_filter"),
        ]),
        store_calc,
        rw([]),
        store_calc,
        rw([]),
      ]),
    )
    let _ = lemma_q(
      symbol_name,
      symbol,
      seq([
        gz_strip,
        rw([thm(lens), sym, @bool.gen_all(last)]),
        store_calc,
        rw([]),
        gz_split([]),
        @int.asm_arith_tac,
      ]),
    )
  }
  fixed_search_rules()
}

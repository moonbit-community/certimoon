// Rank within one length class is the frequency of that length in the
// preceding symbols. This makes the incrementing next-code table explicit.

///|
fn dynamic_tree_rules() -> Unit raise {
  let a = @arith.thm
  let l = @lists.thm
  let _ = lemma_q(
    "dynamic_symbol_rank",
    q(
      (
        #|∀ ls : List[Num], ∀ i : Num, ∀ w : Num, ∀ b : Num,
        #|  i < LENGTH(ls) && EL(i, ls) == w && !(w == 0) →
        #|  count(widths_take(i, ls), w) < count(ls, w) &&
        #|    symbol_at(ls, w, count(widths_take(i, ls), w), b) == b + i
      ),
    ),
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        rw([l("LENGTH"), arith_q(q("∀ i : Num, !(i < 0)"))]),
        seq([
          gz_gen,
          @quote.with_inst(@nums.thm("num_CASES"), [q("i")], t0 => {
            @tactics.struct_cases_tac(t0)
          }),
          rw([
            l("LENGTH"),
            l("EL"),
            l("TL"),
            l("HD"),
            thm("widths_take"),
            a("LT_SUC"),
          ]),
          @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
          @tactics.try_tac(
            @tactics.first_x_assum(t => mp_at(t, [q("n"), q("w"), q("b + 1")])),
          ),
          arw([thm("count"), l("FILTER"), l("LENGTH"), thm("symbol_at")]),
          cases_q(q("h == w")),
          arw([
            l("LENGTH"),
            @nums.thm("NOT_SUC"),
            arith_q(q("∀ j : Num, SUC(j) - 1 == j")),
            arith_q(q("∀ j : Num, ∀ b : Num, b + SUC(j) == b + 1 + j")),
          ]),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
  )
  let _ = lemma_q(
    "dynamic_kraft_prefix",
    q(
      (
        #|∀ k : Num, ∀ ls : List[Num], ∀ w : Num,
        #|  code_space(ls, w + k) <= EXP(2, w + k) →
        #|  code_space(ls, w) <= EXP(2, w)
      ),
    ),
    seq([
      @nums.induct_tac,
      rw([a("ADD_CLAUSES")]),
      gz_gen,
      @tactics.disch_tac,
      @tactics.first_x_assum(t => @tactics.match_mp_tac(t)),
      @tactics.pop_assum(t => @tactics.mp_tac(t)),
      rw([thm("code_space"), thm("first"), a("EXP")]),
      @int.arith_tac,
    ]),
  )
  let all = @equal.gsym(l("ALL_EL"))
  let _ = lemma_q(
    "dynamic_tree_space",
    q(
      (
        #|∀ ls : List[Num], ∀ i : Num, ∀ w : Num, ∀ d : Num,
        #|  (tree_complete(ls, d) || tree_singleton(ls)) && 1 <= d && i < LENGTH(ls) &&
        #|    EL(i, ls) == w && !(w == 0) →
        #|  w <= d && code_space(ls, w) <= EXP(2, w)
      ),
    ),
    seq([
      rw([thm("tree_complete"), thm("tree_singleton"), all]),
      gz_strip,
      with_prop_q(q("i < LENGTH(ls)"), cond => {
        @tactics.find_assum(
          bound => {
            @tactics.first_assum(t => {
              @quote.with_inst(t, [q("i")], at_i => {
                @tactics.assume_tac(@bool.mp(at_i, bound))
              })
            })
          },
          cond,
        )
      }),
      with_prop_q(q("EL(i, ls) == w"), eq => {
        @tactics.find_assum(
          t => @tactics.rule_assum_tac(@simp.rewrite_rule(ths([t]))),
          eq,
        )
      }),
      @tactics.first(
        @list.List([
          @logic.solve(@int.asm_arith_tac),
          @logic.solve(
            seq([
              mp_at(thm("dynamic_kraft_prefix"), [q("d - w"), q("ls"), q("w")]),
              have_q(q("w + (d - w) == d"), @int.asm_arith_tac),
              arw([a("LE_REFL")]),
            ]),
          ),
          seq([
            have_q(q("w == SUC(0)"), @int.asm_arith_tac),
            @tactics.pop_assum(t => {
              rw([
                t,
                thm("code_space"),
                thm("first"),
                a("EXP"),
                arith_q(q("SUC(0) == 1")),
              ])
            }),
            store_calc,
            arw([arith_q(q("1 == SUC(0)")), thm("first")]),
            arw([thm("count")]),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma_q(
    "dynamic_code_inverse",
    q(
      (
        #|∀ ls : List[Num], ∀ i : Num, ∀ w : Num, ∀ d : Num, ∀ input : List[Word[8]],
        #|∀ p : Num,
        #|  (tree_complete(ls, d) || tree_singleton(ls)) && 1 <= d && i < LENGTH(ls) &&
        #|    EL(i, ls) == w && !(w == 0) &&
        #|    fixed_field(input, p, w,
        #|    reverse_bits(w, first(ls, w) + count(widths_take(i, ls), w))) →
        #|  decode_symbol(input, p, ls, d) == (i, p + w)
      ),
    ),
    seq([
      gz_gen,
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      fixed_fact(
        "dynamic_tree_space",
        [q("ls"), q("i"), q("w"), q("d")],
        arw([]),
      ),
      fixed_fact(
        "dynamic_symbol_rank",
        [q("ls"), q("i"), q("w"), q("0")],
        arw([]),
      ),
      @tactics.rule_assum_tac(
        @simp.rewrite_rule(
          ths([thm("code_space"), thm("fixed_field"), a("ADD_CLAUSES")]),
        ),
      ),
      @logic.split_conjs(),
      mp_at(thm("canonical_code_inverse"), [
        q("w - 1"),
        q("input"),
        q("p"),
        q("ls"),
        q("d - w"),
        q("first(ls, w) + count(widths_take(i, ls), w)"),
      ]),
      have_q(
        q(
          (
            #|SUC(w - 1) == w && w + (d - w) == d &&
            #|  (first(ls, w) + count(widths_take(i, ls), w)) - first(ls, w) ==
            #|  count(widths_take(i, ls), w)
          ),
        ),
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      arw([]),
      @tactics.ants_tac,
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
  def_q(
    "dynamic_code",
    q(
      (
        #|dynamic_code((ls : List[Num]), (i : Num)) ==
        #|  reverse_bits(EL((i : Num), (ls : List[Num])),
        #|  first(ls, EL((i : Num), (ls : List[Num]))) +
        #|  count(widths_take(i, ls), EL((i : Num), (ls : List[Num]))))
      ),
    ),
  )
  def_q(
    "dynamic_symbol",
    q(
      (
        #|dynamic_symbol(input, p, (ls : List[Num]), i) ==
        #|  (i < LENGTH(ls) && !(EL(i, ls) == 0) &&
        #|  fixed_field(input, p, EL(i, ls), dynamic_code(ls, i)))
      ),
    ),
  )
  let _ = lemma_q(
    "dynamic_symbol_inverse",
    q(
      (
        #|∀ ls : List[Num], ∀ i : Num, ∀ d : Num, ∀ input : List[Word[8]], ∀ p : Num,
        #|  (tree_complete(ls, d) || tree_singleton(ls)) && 1 <= d &&
        #|    dynamic_symbol(input, p, ls, i) →
        #|  decode_symbol(input, p, ls, d) == (i, p + EL(i, ls)) && !(p + EL(i, ls) == 0)
      ),
    ),
    seq([
      rw([thm("dynamic_symbol"), thm("dynamic_code")]),
      gz_strip,
      @tactics.first(
        @list.List([
          @logic.solve(@int.asm_arith_tac),
          seq([@tactics.match_mp_tac(thm("dynamic_code_inverse")), arw([])]),
        ]),
      ),
    ]),
    kind="theorem",
    doc="For any complete or singleton tree of positive depth, the symbol's reversed canonical field suffices. No condition constrains bits beyond that field.",
  )
}

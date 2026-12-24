// For an empty tree or a singleton, the machine stops before the
// specification's nominal depth. All skipped rows must be unoccupied.

///|
fn sd_depth_rules() -> Unit raise {
  let l = @lists.thm
  let ar = @arith.thm
  let xs = "(xs : \{sd_ns})"
  let d = "(d : Num)"
  let limit = "(limit : Num)"
  let vars = "∀ xs : \{sd_ns}, ∀ d : Num, "
  let cons = [l("LENGTH"), l("FILTER"), l("ALL"), ar("ADD_CLAUSES")]
  let step = arith("∀ d : Num, SUC(d) == d+1")
  let _ = lemma(
    "sd_rank_step",
    vars + "sd_rank_start(xs,d+1) == sd_rank_start(xs,d)+count(xs,d)",
    seq([
      rw([thm("count"), thm("sd_rank_start")]),
      @lists.list_induct_tac,
      gen,
      @tactics.try_tac(
        @tactics.first_x_assum(t => @tactics.mp_tac(@bool.spec(tm(d), t))),
      ),
      rw(cons),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw(cons)])),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_rank_order",
    vars +
    "∀ e : Num, d < e → sd_rank_start(xs,d)+count(xs,d) <= sd_rank_start(xs,e)",
    seq([
      rw([thm("count"), thm("sd_rank_start")]),
      @lists.list_induct_tac,
      gen,
      @tactics.try_tac(
        @tactics.first_x_assum(t => {
          @tactics.mp_tac(@bool.ispecl(@list.List([d, "(e : Num)"].map(tm)), t))
        }),
      ),
      rw(cons),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw(cons)])),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_sparse",
    "∀ d : Num, ∀ xs : \{sd_ns}, sd_rank_start(xs,d+1) <= 1 → first(xs,d)+count(xs,d) < EXP(2,d)",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([rw([thm("first"), thm("count"), ar("EXP")]), @int.arith_tac]),
        seq([
          gen,
          @tactics.first_assum(t => @tactics.mp_tac(@bool.spec(tm(xs), t))),
          @tactics.mp_tac(at("sd_rank_step", [xs, "SUC(\{d})"])),
          rw([thm("first"), ar("EXP")]),
          rw([step]),
          @int.arith_tac,
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "sd_count_absent",
    vars +
    "∀ limit : Num, ALL((x : Num) => x <= limit,xs) && limit < d → count(xs,d) == 0",
    seq([
      rw([thm("count")]),
      @lists.list_induct_tac,
      gen,
      @tactics.try_tac(
        @tactics.first_x_assum(t => {
          @tactics.mp_tac(@bool.ispecl(@list.List([d, limit].map(tm)), t))
        }),
      ),
      rw(cons),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw(cons)])),
      @tactics.first(
        @list.List([@logic.solve(@int.asm_arith_tac), @meson.meson_tac(ths([]))]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_all_weaken",
    vars +
    "∀ limit : Num, ALL((x : Num) => x <= d,xs) && d <= limit → ALL((x : Num) => x <= limit,xs)",
    seq([
      @lists.list_induct_tac,
      gen,
      @tactics.try_tac(
        @tactics.first_x_assum(t => {
          @tactics.mp_tac(@bool.ispecl(@list.List([d, limit].map(tm)), t))
        }),
      ),
      rw(cons),
      @meson.meson_tac(ths([ar("LE_TRANS")])),
    ]),
  )
  let width = "sd_search_limit(\{xs},\{d})"
  let _ = lemma(
    "sd_no_skipped_codes",
    vars +
    "1 <= d && (tree_complete(xs,d) || tree_singleton(xs) || ALL((x : Num) => x == 0,xs)) → " +
    "ALL((x : Num) => x <= \{width},xs)",
    seq([
      rw([
        thm("tree_complete"),
        thm("tree_singleton"),
        thm("code_space"),
        arith("∀ x : Num, (x == 0) == (x <= 0)"),
      ]),
      @tactics.thenl(
        strip,
        @list.List([
          seq([
            @logic.have(
              "!(sd_rank_start(\{xs},\{d}+1) <= 1)",
              seq([
                @tactics.mp_tac(at("sd_sparse", [d, xs])),
                @int.asm_arith_tac,
              ]),
            ),
            arw([thm("sd_search_limit")]),
          ]),
          seq([
            @tactics.match_mp_tac(at("sd_all_weaken", [xs, "1", width])),
            @tactics.mp_tac(at("sd_rank_order", [xs, "1", "\{d}+1"])),
            arw([thm("sd_search_limit")]),
            @class.cond_cases_tac,
            @int.asm_arith_tac,
          ]),
          seq([
            @tactics.match_mp_tac(at("sd_all_weaken", [xs, "0", width])),
            arw([ar("LE_0")]),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  let input = "(input : \{bs})"
  let p = "(p : Num)"
  let c = "(c : Num)"
  let _ = lemma(
    "sd_empty_rows",
    "∀ k : Num, ∀ input : \{bs}, ∀ p : Num, " +
    vars +
    "∀ c : Num, ∀ limit : Num, " +
    "ALL((x : Num) => x <= limit,xs) && limit < d → huff_search(k,input,p,xs,d,c) == (0,0)",
    seq([
      @nums.induct_tac,
      gen,
      rw([thm("huff_search")]),
      strip,
      sd_fact("sd_count_absent", [xs, d, limit], arw([])),
      arw([
        ar("ADD_CLAUSES"),
        arith("∀ a : Num, ∀ b : Num, !(a <= b && b < a)"),
      ]),
      @class.cond_cases_tac,
      rw([]),
      @tactics.first_assum(t => {
        @tactics.match_mp_tac(
          @bool.ispecl(
            @list.List(
              [
                input,
                "\{p}+1",
                xs,
                "\{d}+1",
                "2*\{c}+stream_bit(\{input},\{p})",
                limit,
              ].map(tm),
            ),
            t,
          ),
        )
      }),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
}

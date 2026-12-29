// Canonical ranks are independent of the representation of the tables.
// The builder counts a prefix twice, first for bucket sizes and then for
// the rank at which each symbol must be scattered.

///|
fn tree_math() -> Unit raise {
  let list = @lists.thm
  let xs = "(xs : \{ns})"
  let d = "(d : Num)"
  let all = "∀ xs : \{ns}, "
  let vars = all + "∀ d : Num, "
  let cons = [
    list("LENGTH"),
    list("FILTER"),
    list("ALL"),
    @arith.thm("ADD_CLAUSES"),
  ]
  def(
    "zfreq",
    "zfreq((xs : \{ns}),d) == LENGTH(FILTER((x : Num) => x == d,xs))",
  )
  def(
    "zoff",
    "zoff((xs : \{ns}),d) == LENGTH(FILTER((x : Num) => 0 < x && x < d,xs))",
  )
  let _ = lemma(
    "zfreq_pos",
    vars + "0 < d → zfreq(xs,d) == count(xs,d)",
    seq([
      strip(),
      have("!(\{d} == 0)", @int.asm_arith_tac),
      arw([thm("zfreq"), thm("count")]),
    ]),
  )
  let _ = lemma(
    "zfreq_bound",
    vars +
    "zfreq(xs,d) <= LENGTH(xs) && count(xs,d) <= LENGTH(xs) && zoff(xs,d) <= LENGTH(xs)",
    seq([
      rw([
        thm("zfreq"),
        thm("count"),
        thm("zoff"),
        list("LENGTH_FILTER"),
        @arith.thm("LE_0"),
      ]),
      gen(),
      @class.cond_cases_tac,
      rw([list("LENGTH_FILTER"), @arith.thm("LE_0")]),
    ]),
  )
  let _ = lemma(
    "zfreq_snoc",
    vars +
    "∀ x : Num, zfreq(APPEND(xs,[x]),d) == (if x == d { zfreq(xs,d)+1 } else { zfreq(xs,d) })",
    seq([
      gen(),
      rw([thm("zfreq"), list("FILTER_APPEND"), list("LENGTH_APPEND")] + cons),
      @class.cond_cases_tac,
      arw(cons + [@arith.thm("ADD1")]),
    ]),
  )
  let _ = lemma(
    "zoff_step",
    vars + "0 < d → zoff(xs,d+1) == zoff(xs,d)+count(xs,d)",
    seq([
      @lists.list_induct_tac,
      gen(),
      @tactics.disch_tac,
      have("!(\{d} == 0)", @int.asm_arith_tac),
      both([thm("count"), thm("zoff")] + cons),
      arw([]),
      @tactics.try_tac(
        @tactics.first_x_assum(t => @tactics.mp_tac(specialize(t, [d]))),
      ),
      arw([]),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw(cons)])),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "zoff_start",
    all + "zoff(xs,1) == 0 && first(xs,1) == 0",
    seq([
      @lists.list_induct_tac,
      rw(
        cons +
        [
          thm("zoff"),
          thm("zsearch_start"),
          arith("∀ x : Num, !(0 < x && x < 1)"),
        ],
      ),
      both([thm("zoff"), arith("∀ x : Num, !(0 < x && x < 1)")]),
      @logic.split_conjs(),
      arw([]),
    ]),
  )
  let _ = lemma(
    "zoff_order",
    vars + "∀ e : Num, d < e → zoff(xs,d)+count(xs,d) <= zoff(xs,e)",
    seq([
      @lists.list_induct_tac,
      gen(),
      @tactics.disch_tac,
      both([thm("count"), thm("zoff")] + cons),
      @tactics.try_tac(
        solve(seq([@class.cond_cases_tac, arw(cons), @int.asm_arith_tac])),
      ),
      @tactics.first_x_assum(t => {
        @tactics.mp_tac(specialize(t, [d, "(e : Num)"]))
      }),
      arw([]),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw(cons)])),
      @int.asm_arith_tac,
    ]),
  )
  let cases = seq([
    @class.asm_cases_tac(tm("(h : Num) == 0")),
    @class.asm_cases_tac(tm("(h : Num) == 1")),
    @tactics.try_tac(solve(@int.asm_arith_tac)),
    @tactics.first_x_assum(t => @tactics.mp_tac(specialize(t, [d]))),
    arw([]),
    @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
    @tactics.first(
      @list.List([
        have("0 < (h : Num) && h < (d : Num)+1", @int.asm_arith_tac),
        have("!(0 < (h : Num) && h < (d : Num)+1)", @int.asm_arith_tac),
      ]),
    ),
    @tactics.first(
      @list.List([
        have("(h : Num) <= 1", @int.asm_arith_tac),
        have("!((h : Num) <= 1)", @int.asm_arith_tac),
      ]),
    ),
    have("1 < (d : Num)+1", @int.asm_arith_tac),
    @logic.split_conjs(),
    arw(
      cons + [@nums.thm("NOT_SUC"), @nums.thm("SUC_INJ"), @arith.thm("LE_SUC")],
    ),
    calc(),
    arw(
      cons + [@nums.thm("NOT_SUC"), @nums.thm("SUC_INJ"), @arith.thm("LE_SUC")],
    ),
    @int.asm_arith_tac,
  ])
  for
    (name, rhs) in [
      ("full", "((zoff(xs,d+1) == 0) == ALL((x : Num) => x == 0,xs))"),
      (
        "single", "count(xs,1) <= zoff(xs,d+1) && ((zoff(xs,d+1) == count(xs,1)) == ALL((x : Num) => x <= 1,xs))",
      ),
    ] {
    let _ = lemma(
      "zoff_" + name,
      vars + "0 < d && ALL((x : Num) => x <= d,xs) → " + rhs,
      seq([
        @lists.list_induct_tac,
        gen(),
        both(cons + [thm("zoff"), thm("count"), arith("!(1 == 0)")]),
        @tactics.try_tac(solve(@int.arith_tac)),
        @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
        cases,
      ]),
    )
  }
  let _ = lemma(
    "zfirst_bound",
    "∀ d : Num, " +
    all +
    "LENGTH(xs) <= 318 → first(xs,d)+636 <= 636*EXP(2,d)",
    seq([
      @nums.induct_tac,
      gen(),
      rw([thm("first"), @arith.thm("EXP")]),
      @tactics.try_tac(solve(@int.arith_tac)),
      @tactics.first_assum(t => @tactics.mp_tac(specialize(t, [xs]))),
      @tactics.mp_tac(at("zfreq_bound", [xs, d])),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "zcode_bound",
    vars +
    "d <= 16 && LENGTH(xs) <= 318 → first(xs,d)+count(xs,d) < 4294967296",
    seq([
      strip(),
      have(
        "EXP(2,\{d}) <= EXP(2,16)",
        seq([rw([@arith.thm("LE_EXP")]), @int.asm_arith_tac]),
      ),
      @tactics.pop_assum(t => @tactics.mp_tac(t)),
      calc(),
      @tactics.mp_tac(at("zfirst_bound", [d, xs])),
      @tactics.mp_tac(at("zfreq_bound", [xs, d])),
      @int.asm_arith_tac,
    ]),
  )
}

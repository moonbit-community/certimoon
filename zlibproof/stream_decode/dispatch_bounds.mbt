// Recover the size of the unmodified physical allocation from the
// phase overlay. Even on a short list, take and drop partition the list.

///|
fn sd_dispatch_bounds() -> Unit raise {
  let xs = sd_xs
  let s = sd_state
  let ph = word("r10")
  let view = "sd_write(\{xs},12,\{ph})"
  let _ = lemma(
    "sd_dispatch_room",
    "∀ state : \{bs}, ∀ xs : \{bs}, ∀ p : Word[32], ∀ r10 : Word[32], " +
    "40960 <= LENGTH(state) && val(p)+LENGTH(state) <= 4294967296 && LENGTH(\{view}) == LENGTH(state) → " +
    "40960 <= LENGTH(xs) && sd_room(p,xs) && LENGTH(xs) == LENGTH(state) && sd_at(\{view},12) == val(r10)",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @logic.have(
        "40960 <= LENGTH(\{xs})",
        seq([
          @tactics.mp_tac(
            @equal.ap_term(
              tm("(LENGTH : (\{bs}) -> Num)"),
              at("bulk_join", [xs, "12"]),
            ),
          ),
          @tactics.undisch_tac(tm("LENGTH(\{view}) == LENGTH(\{s})")),
          rw([
            thm("sd_write"),
            @lists.thm("LENGTH_APPEND"),
            thm("length_drop"),
            thm("serialise_i32_length"),
          ]),
          @int.asm_arith_tac,
        ]),
      ),
      sd_fact("sd_write_view", [xs, "12", ph], @int.asm_arith_tac),
      rw([thm("sd_room")]),
      @int.asm_arith_tac,
    ]),
  )
  let input = "(input : \{bs})"
  let i = word("i")
  let n = word("n")
  let _ = lemma(
    "sd_dispatch_slice",
    "∀ input : \{bs}, ∀ i : Word[32], ∀ n : Word[32], ∀ chunk : \{bs}, ∀ eof : Word[32], ∀ last : Bool, " +
    "val(i)+val(n) <= LENGTH(input) && chunk == take(val(n),drop(val(i),input)) && val(eof) <= 1 && (last == (val(eof) == 1)) → " +
    "val(n) == LENGTH(chunk) && val(eof) == (if last { 1 } else { 0 })",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @logic.have(
        "val(\{n}) <= LENGTH(drop(val(\{i}),\{input}))",
        seq([rw([thm("length_drop")]), @int.asm_arith_tac]),
      ),
      @simp.asm_simp_tac(ths([thm("length_take")])),
      @class.cond_cases_tac,
      @int.asm_arith_tac,
    ]),
  )
}

///|
/// The nonterminal cases are partitioned in the same order as Wasm.
/// A full output buffer does not stop header or token parsing.
fn sd_dispatch_modes() -> Unit raise {
  let ph = "val(\{word("r10")})"
  let xs = sd_xs
  let sub = "sd_at(\{xs},108)"
  let n = "val(\{word("n")})"
  let cap = "val(\{word("cap")})"
  let x = "LENGTH((x : \{bs}))"
  let y = "LENGTH((y : \{bs}))"
  let pending = "(\{ph} == 9 || (\{ph} == 8 && \{sub} == 1))"
  let modes = [
    "\{ph} == 10",
    "\{ph} == 11",
    "\{y} == \{cap} && \{pending}",
    "\{y} == \{cap} && \{ph} == 4 && \{x} < \{n}",
    "\{ph} == 4 && \{x} == \{n}",
    "\{ph} == 4 && \{x} < \{n} && \{y} < \{cap}",
    "\{ph} == 9 && \{y} < \{cap}",
    "\{ph} == 8 && \{sub} == 1 && \{y} < \{cap}",
    "\{ph} == 8 && !(\{sub} == 1)",
    "\{ph} == 2 || \{ph} == 3 || \{ph} == 5 || \{ph} == 6 || \{ph} == 7",
  ]
  let view = "sd_write(\{xs},12,\{word("r10")})"
  let point = "sd_point(\{sd_state},(v : StreamDecState),\{view},(chunk : \{bs}),\{word("n")},\{word("cap")},\{word("eof")},(x : \{bs}),(y : \{bs}),(t : StreamDecState),(rank : Num))"
  let vars = "∀ state : \{bs}, ∀ v : StreamDecState, ∀ xs : \{bs}, ∀ r10 : Word[32], ∀ chunk : \{bs}, " +
    "∀ n : Word[32], ∀ cap : Word[32], ∀ eof : Word[32], ∀ x : \{bs}, ∀ y : \{bs}, ∀ t : StreamDecState, ∀ rank : Num, "
  let _ = lemma(
    "sd_dispatch_mode_bounds",
    vars +
    point +
    " && 40960 <= LENGTH(xs) → 2 <= \{ph} && \{ph} <= 11 && \{x} <= \{n} && \{y} <= \{cap}",
    seq([
      rw([thm("sd_point"), thm("sd_running")]),
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact("sd_write_view", [xs, "12", word("r10")], @int.asm_arith_tac),
      @int.asm_arith_tac,
    ]),
  )
  let select = (index : Int32) => {
    seq([
      seq(Array::makei(index, _ => @tactics.disj2_tac)),
      if index < 9 {
        @tactics.disj1_tac
      } else {
        @tactics.all_tac
      },
      @int.asm_arith_tac,
    ])
  }
  let split = (condition : String, yes : @tactics.Tactic, no : @tactics.Tactic) => {
    @tactics.thenl(@class.asm_cases_tac(tm(condition)), @list.List([yes, no]))
  }
  let full = (out : Int32, more : Int32) => {
    split("\{y} == \{cap}", select(out), select(more))
  }
  let stored = split("\{x} == \{n}", select(4), full(3, 5))
  let token = split("\{sub} == 1", full(2, 7), select(8))
  let parser = split("\{ph} == 8", token, select(9))
  let other = split("\{ph} == 9", full(2, 6), parser)
  let active = split("\{ph} == 4", stored, other)
  let _ = lemma(
    "sd_dispatch_modes",
    vars +
    point +
    " && 40960 <= LENGTH(xs) → " +
    modes.map(item => "(" + item + ")").join(" || "),
    seq([
      gen,
      @tactics.disch_tac,
      @tactics.pop_assum(hyp => {
        @tactics.mp_tac(@drule.match_mp(thm("sd_dispatch_mode_bounds"))(hyp))
      }),
      @tactics.disch_tac,
      @logic.split_conjs(),
      split("\{ph} == 10", select(0), split("\{ph} == 11", select(1), active)),
    ]),
    kind="theorem",
  )
}

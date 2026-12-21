// A hit selects the same symbol as the reference search by numeric
// rank. The bounds also justify every workspace index used on a hit.

///|
fn lookup_rules() -> Unit raise {
  let vars = "∀ input : \{bs}, ∀ p : Num, ∀ lens : \{ns}, ∀ d : Num, ∀ c : Num, "
  let next = "2*c+stream_bit(input,p)"
  def(
    "zsearch7", "zsearch7(input,p,lens,d,c) == huff_search(7-d,input,p,lens,d+1,c)",
  )
  let _ = lemma(
    "zsearch7_start",
    "∀ input : \{bs}, ∀ p : Num, ∀ lens : \{ns}, decode_symbol(input,p,lens,7) == zsearch7(input,p,lens,0,0)",
    rw([
      thm("decode_symbol"),
      thm("zsearch7"),
      @arith.thm("SUB_0"),
      @arith.thm("ADD_CLAUSES"),
    ]),
  )
  let _ = lemma(
    "zsearch7_step",
    vars +
    "d < 7 → zsearch7(input,p,lens,d,c) == (if !(p+1 <= 8*LENGTH(input)) { (0,0) } else { if first(lens,d+1) <= \{next} && \{next} < first(lens,d+1)+count(lens,d+1) { (symbol_at(lens,d+1,\{next}-first(lens,d+1),0),p+1) } else { zsearch7(input,p+1,lens,d+1,\{next}) } })",
    seq([
      strip(),
      have("7-(d : Num) == SUC(7-(d+1))", @int.asm_arith_tac),
      arw([thm("zsearch7"), thm("huff_search"), thm("in_bits")]),
    ]),
  )
  for (depth, op) in [(7, "zsearch7"), (15, "zsearch")] {
    let _ = lemma(
      op + "_stop",
      vars + "\{depth} <= d → \{op}(input,p,lens,d,c) == (0,0)",
      seq([
        strip(),
        have("\{depth}-(d : Num) == 0", @int.asm_arith_tac),
        arw([thm(op), thm("huff_search")]),
      ]),
    )
  }
  let _ = lemma(
    "zlookup_range",
    vars +
    "d < 15 && c < EXP(2,d) && first(lens,d+1) <= 2*c → \{next} < EXP(2,d+1) && \{next} < 32768 && first(lens,d+1) <= \{next}",
    seq([
      strip(),
      have(
        "EXP(2,(d : Num)) <= EXP(2,14)",
        seq([rw([@arith.thm("LE_EXP")]), @int.asm_arith_tac]),
      ),
      @tactics.pop_assum(t => @tactics.mp_tac(t)),
      calc(),
      @tactics.mp_tac(at("stream_bit_bound", [source, "(p : Num)"])),
      rw([@equal.gsym(@arith.thm("ADD1")), @arith.thm("EXP")]),
      @int.asm_arith_tac,
    ]),
  )
  let l = @lists.thm
  let _ = lemma(
    "zsymbol_bound",
    "∀ xs : \{ns}, ∀ d : Num, ∀ j : Num, ∀ i : Num, 0 < d && j < count(xs,d) → symbol_at(xs,d,j,i) < i+LENGTH(xs)",
    seq([
      @lists.list_induct_tac,
      gen(),
      rw([
        thm("count"),
        l("FILTER"),
        l("LENGTH"),
        arith("∀ j : Num, !(j < 0)"),
      ]),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      have("!((d : Num) == 0)", @int.asm_arith_tac),
      both([thm("symbol_at"), thm("count")]),
      @class.asm_cases_tac(tm("(h : Num) == (d : Num)")),
      @class.asm_cases_tac(tm("(j : Num) == 0")),
      @tactics.try_tac(solve(seq([arw([]), @int.asm_arith_tac]))),
      @tactics.first_x_assum(t => {
        @tactics.mp_tac(
          specialize(t, [
            "(d : Num)", "(if (h : Num) == d { (j : Num)-1 } else { j })", "(i : Num)+1",
          ]),
        )
      }),
      @tactics.repeat_tac(
        @tactics.first_x_assum(t => {
          if @logic.head_name(@kernel.concl(t)) == "<" {
            @tactics.mp_tac(t)
          } else {
            @tactics.no_tac
          }
        }),
      ),
      arw([l("LENGTH")]),
      @int.asm_arith_tac,
    ]),
  )
  let all = "∀ ws : \{ws_ty}, ∀ a : Num, ∀ xs : \{ns}, ∀ m : Num, ∀ d : Num, "
  let ok = "ztable(ws,a,xs,m) && 0 < d && d <= m"
  let _ = lemma(
    "zlookup_row",
    all +
    "\{ok} → EL(a+d,ws) == word(count(xs,d)) && EL(a+16+d,ws) == word(first(xs,d)) && EL(a+32+d,ws) == word(zoff(xs,d))",
    seq([rw([thm("ztable")]), strip(), asimp([])]),
  )
  let _ = lemma(
    "zlookup_slot",
    all +
    "∀ j : Num, \{ok} && j < count(xs,d) → EL(a+48+(zoff(xs,d)+j),ws) == word(symbol_at(xs,d,j,0)) && symbol_at(xs,d,j,0) < LENGTH(xs)",
    seq([
      rw([thm("ztable")]),
      strip(),
      specialize_index("(d : Num)"),
      asimp([]),
      @tactics.mp_tac(
        at("zsymbol_bound", ["(xs : \{ns})", "(d : Num)", "(j : Num)", "0"]),
      ),
      arw([@arith.thm("ADD_CLAUSES")]),
    ]),
  )
}

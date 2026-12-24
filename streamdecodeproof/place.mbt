// One scatter operation decrements a row cursor and stores a symbol in
// the resulting slot. The 16-bit store cannot overwrite the 32-bit rows.

///|
fn sd_place_rules() -> Unit raise {
  let rows = sd_rows
  let d = "(d : Num)"
  let r = "(r : Num)"
  let x = word("x")
  let q = "(q : Num)"
  let i = "(i : Num)"
  let address = "4*\{d}+128"
  let slot = "2*\{r}+192"
  let old = "sd_write(\{rows},\{address},word(\{r}))"
  let placed = "sd_place(\{rows},\{d},\{r},\{x})"
  let args = [rows, d, r, x]
  let vars = "∀ rows : \{bs}, ∀ d : Num, ∀ r : Num, ∀ x : Word[32], "
  let fits = "1 <= d && d <= 15 && r < 288 && 192+2*r+2 <= LENGTH(rows) && val(x) <= 288"
  def("sd_place", "\{placed} == sd_write16(\{old},\{slot},\{x})")
  let _ = lemma(
    "sd_place_view",
    vars +
    "\{fits} → LENGTH(\{placed}) == LENGTH(rows) && sd_at(\{placed},\{address}) == r && le_bits(\{placed},8*(192+2*r),16) == val(x)",
    seq([
      gen,
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      sd_fact("sd_val_word", [r], @int.asm_arith_tac),
      sd_fact(
        "sd_write_view",
        [rows, address, word("word(\{r})")],
        @int.asm_arith_tac,
      ),
      sd_fact("sd_write16_view", [old, slot, x], @int.asm_arith_tac),
      sd_fact("sd_write16_other32", [old, slot, x, address], @int.asm_arith_tac),
      arw([thm("sd_place"), arith("∀ r : Num, 192+2*r == 2*r+192")]),
    ]),
  )
  let _ = lemma(
    "sd_place_other",
    vars +
    "∀ i : Num, \{fits} && i+4 <= 192 && (i+4 <= 4*d+128 || 4*d+128+4 <= i) → sd_at(\{placed},i) == sd_at(rows,i)",
    seq([
      strip,
      sd_fact(
        "sd_write_view",
        [rows, address, word("word(\{r})")],
        @int.asm_arith_tac,
      ),
      sd_fact(
        "sd_write_other32",
        [rows, address, word("word(\{r})"), i],
        @int.asm_arith_tac,
      ),
      sd_fact("sd_write16_other32", [old, slot, x, i], @int.asm_arith_tac),
      arw([thm("sd_place")]),
    ]),
  )
  let _ = lemma(
    "sd_place_slot",
    vars +
    "∀ q : Num, \{fits} && 192+2*q+2 <= LENGTH(rows) → " +
    "le_bits(\{placed},8*(192+2*q),16) == (if q == r { val(x) } else { le_bits(rows,8*(192+2*q),16) })",
    seq([
      strip,
      @tactics.thenl(
        @class.cond_cases_tac,
        @list.List([
          seq([sd_fact("sd_place_view", args, arw([])), arw([])]),
          seq([
            sd_fact(
              "sd_write_view",
              [rows, address, word("word(\{r})")],
              @int.asm_arith_tac,
            ),
            sd_fact(
              "sd_write_other16",
              [rows, address, word("word(\{r})"), "192+2*\{q}"],
              @int.asm_arith_tac,
            ),
            sd_fact(
              "sd_write16_other16",
              [old, slot, x, "192+2*\{q}"],
              @int.asm_arith_tac,
            ),
            arw([thm("sd_place")]),
          ]),
        ]),
      ),
    ]),
  )
  let j = "(j : Num)"
  let _ = lemma(
    "sd_place_row",
    vars +
    "∀ j : Num, \{fits} && 1 <= j && j <= 15 → " +
    "sd_at(\{placed},0) == sd_at(rows,0) && sd_at(\{placed},4*j) == sd_at(rows,4*j) && " +
    "sd_at(\{placed},4*j+64) == sd_at(rows,4*j+64) && sd_at(\{placed},4*j+128) == (if d == j { r } else { sd_at(rows,4*j+128) })",
    seq([
      strip,
      @tactics.try_tac(
        @logic.solve(
          seq([@tactics.match_mp_tac(thm("sd_place_other")), @int.asm_arith_tac]),
        ),
      ),
      @class.cond_cases_tac,
      @tactics.try_tac(
        @logic.solve(
          seq([@tactics.match_mp_tac(thm("sd_place_other")), @int.asm_arith_tac]),
        ),
      ),
      @logic.have("\{j} == \{d}", @int.asm_arith_tac),
      @logic.subst_only("j"),
      sd_fact("sd_place_view", args, arw([])),
      arw([]),
    ]),
  )
}

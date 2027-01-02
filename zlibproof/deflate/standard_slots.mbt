// After level i, each positive depth through i has its initial canonical
// code. Later the symbol loop advances exactly one of these cursors.

///|
fn slot_rules() -> Unit raise {
  let l = @lists.thm
  let ls = width_ls
  let s = fast_slots
  let i = width_i
  let d = width_d
  let j = "(j : Num)"
  let vars = "∀ ls : List[Num], ∀ i : Num, ∀ slots : \{word_list}, "
  def("enc_initial_codes","enc_initial_codes(\{ls},\{i},\{s}) == (LENGTH(slots) == 16 && "+
    "(∀ j : Num, 1 <= j && j <= i → EL(j,slots) == word(first(ls,j))))")
  def("enc_code_cursors","enc_code_cursors(\{ls},\{i},\{d},\{s}) == (LENGTH(slots) == 16 && "+
    "(∀ j : Num, 1 <= j && j <= d → EL(j,slots) == word(enc_next_code(ls,i,j))))")
  let _ = lemma("enc_initial_start","∀ ls : List[Num], ∀ slots : \{word_list}, "+
    "LENGTH(slots) == 16 → enc_initial_codes(ls,0,slots)",
    seq([rw([thm("enc_initial_codes")]),strip(),arw([]),@int.asm_arith_tac]))
  let _ = lemma("enc_initial_step",vars+"enc_initial_codes(ls,i,slots) && i < 15 → "+
    "enc_initial_codes(ls,SUC(i),list_update(slots,SUC(i),word(first(ls,SUC(i)))))",
    seq([rw([thm("enc_initial_codes"),thm("enc_update_length")]),strip(),arw([]),
      have("SUC(\{i}) < LENGTH(\{s})",@int.asm_arith_tac),@class.asm_cases_tac(tm("\{j} == SUC(\{i})")),
      asimp([thm("el_list_update"),thm("el_list_update_other")]),
      @tactics.first_assum(@tactics.match_mp_tac),@int.asm_arith_tac]))
  let _ = lemma("enc_cursor_start","∀ ls : List[Num], ∀ d : Num, ∀ slots : \{word_list}, "+
    "enc_initial_codes(ls,d,slots) → enc_code_cursors(ls,0,d,slots)",
    seq([rw([thm("enc_initial_codes"),thm("enc_code_cursors"),thm("enc_next_code"),thm("count"),thm("widths_take"),
      l("FILTER"),l("LENGTH"),@arith.thm("ADD_CLAUSES")]),strip(),arw([]),@class.cond_cases_tac,arw([@arith.thm("ADD_CLAUSES")]),
      @tactics.first_assum(@tactics.match_mp_tac),arw([]),@int.asm_arith_tac]))
}

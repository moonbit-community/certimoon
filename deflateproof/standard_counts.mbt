// Even an oversubscribed alphabet must be safe to price. Bound slot
// arithmetic before applying the Kraft test, for arbitrary proposed widths.

///|
fn std_count_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let ls = "(ls : List[Num])"
  let d = "(d : Num)"
  let i = "(i : Num)"
  let _ = lemma("enc_hist_limit","∀ ls : List[Num], ∀ d : Num, count(ls,d) <= LENGTH(ls)",
    seq([@lists.list_induct_tac,rw([thm("count"),l("LENGTH"),l("FILTER")]),gen(),
      @tactics.try_tac(@tactics.first_x_assum(t=>@tactics.mp_tac(@bool.spec(tm(d),t)))),
      @class.asm_cases_tac(tm("\{d} == 0")),arw([thm("count"),l("LENGTH")]),
      @class.asm_cases_tac(tm("(h : Num) == \{d}")),arw([l("LENGTH")]),@int.asm_arith_tac]))
  let _ = lemma("enc_space_step","∀ ls : List[Num], ∀ i : Num, first(ls,SUC(i)) == 2*code_space(ls,i) && "+
    "code_space(ls,SUC(i)) == 2*code_space(ls,i)+count(ls,SUC(i))",
    rw([thm("code_space"),thm("first")]))
  let _ = lemma("enc_space_limit","∀ i : Num, ∀ ls : List[Num], LENGTH(ls) <= 286 → "+
    "code_space(ls,i)+286 <= 286*EXP(2,i)",
    @tactics.thenl(@nums.induct_tac,@list.List([
      seq([rw([thm("code_space"),thm("first"),thm("count"),a("EXP")]),calc(),rw([])]),
      seq([gen(),@tactics.disch_tac,@tactics.first_x_assum(t=>@tactics.mp_tac(@bool.spec(tm(ls),t))),
        @tactics.mp_tac(at("enc_hist_limit",[ls,"SUC((i : Num))"])),
        rw([thm("enc_space_step"),a("EXP")]),@int.asm_arith_tac]),
    ])))
  let _ = lemma("enc_space_i32","∀ ls : List[Num], ∀ i : Num, LENGTH(ls) <= 286 && i <= 15 → "+
    "code_space(ls,i) < 4294967296 && first(ls,i) < 4294967296",
    seq([strip(),get_fact("enc_space_limit",[i,ls]),have("EXP(2,\{i}) <= EXP(2,15)",seq([
      rw([a("LE_EXP")]),@int.asm_arith_tac])),@tactics.pop_assum(t=>@tactics.mp_tac(t)),calc(),
      both([thm("code_space")]),@int.asm_arith_tac]))
  let _ = lemma("enc_hist_snoc","∀ ls : List[Num], ∀ d : Num, ∀ w : Num, "+
    "count(APPEND(ls,[w]),d) == count(ls,d)+(if !(d == 0) && w == d {1} else {0})",
    seq([gen(),@class.asm_cases_tac(tm("\{d} == 0")),@class.asm_cases_tac(tm("(w : Num) == \{d}")),
      arw([thm("count"),l("FILTER_APPEND"),l("LENGTH_APPEND"),l("FILTER"),l("LENGTH"),a("ADD_CLAUSES"),arith("SUC(0) == 1")])]))
  let _ = lemma("enc_width_prefix","∀ i : Num, ∀ ls : List[Num], i < LENGTH(ls) → "+
    "widths_take(SUC(i),ls) == APPEND(widths_take(i,ls),[EL(i,ls)])",
    seq([@nums.induct_tac,@lists.list_induct_tac,rw([l("LENGTH"),arith("∀ x : Num, !(x < 0)"),l("APPEND"),
        thm("widths_take"),l("HD"),l("TL"),l("EL"),a("LT_SUC")]),@tactics.disch_tac,
      @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.spec(tm("(t : List[Num])"),t))),
      arw([thm("widths_take")]),@tactics.disch_then(t=>rw([t]))]))
  def("enc_next_code","enc_next_code(\{ls},\{i},\{d}) == first(ls,d)+count(widths_take(i,ls),d)")
  let _ = lemma("enc_next_step","∀ ls : List[Num], ∀ i : Num, ∀ d : Num, i < LENGTH(ls) → "+
    "enc_next_code(ls,SUC(i),d) == enc_next_code(ls,i,d)+(if !(d == 0) && EL(i,ls) == d {1} else {0})",
    seq([gen(),@tactics.disch_tac,asimp([thm("enc_next_code"),thm("enc_width_prefix"),thm("enc_hist_snoc"),a("ADD_ASSOC")])]))
}

///|
fn std_slot() -> Unit raise {
  let w = @words.thm
  let lc = Array::makei(13,i=>"v\{i}")
  lc[4] = "counts"
  lc[5] = "word(SUC(i))"
  lc[9] = "word(code_space(ls,i))"
  let args = "∀ counts : Word[32], ∀ ls : List[Num], ∀ i : Num, ∀ old : Word[32], ∀ rp : \{sassn}, "+fast_regs(lc)
  let ptr = "word_add((counts : Word[32]),word_jshl(word(SUC(i)),word(2)))"
  let mem = (v : String)=>stars([cell(ptr,0,"word(count(ls,SUC(i)))"),cell(ptr,64,v)],frame)
  let before = join_state(lc,"LENGTH(ls) <= 286 && i < 15",mem("old"))
  lc[7] = ptr
  lc[9] = "word(code_space(ls,SUC(i)))"
  let after = join_state(lc,"code_space(ls,SUC(i)) < 4294967296",mem("word(first(ls,SUC(i)))"))
  let body = @basics.dest_list(@kernel.rand(std_ops("validate_and_assign_codes")[7])).to_array()
  let shift = lemma("enc_slot_double","∀ n : Num, word_jshl((word(n) : Word[32]),word(1)) == word(2*n)",
    seq([rw([w("word_jshl"),w("DIMINDEX_32"),w("VAL_WORD")]),calc(),rw([w("WORD_SHL_WORD")]),calc(),rw([])]))
  let step = seq([get_fact("enc_space_i32",["(ls : List[Num])","SUC((i : Num))"]),take_star(),
    arw([]),rw([shift,@equal.gsym(w("WORD_ADD")),thm("enc_space_step")]+star_rules())])
  let proof = fragment("std_slot",args,"rp",before,body[:16].to_owned(),after,"labs",[step])
  std_record_bound("std_slot",proof)
}

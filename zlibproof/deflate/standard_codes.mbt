// Packed fields use the low byte for width and the remaining bits for
// the reversed canonical code. An unassigned suffix still contains the
// proposal's original words.

///|
let code_words = "(weights : \{word_list})"

///|
let code_ok = "enc_shape(\{width_ls},\{width_d},(allow : Bool))"

///|
fn code_prefix(i : String,ws : String) -> String {
  "enc_coded(\{width_ls},\{i},\{ws})"
}

///|
fn code_cursor(i : String,s : String) -> String {
  "enc_code_cursors(\{width_ls},\{i},\{width_d},\{s})"
}

///|
fn code_rules() -> Unit raise {
  let l = @lists.thm
  let ls = width_ls
  let i = width_i
  let j = "(j : Num)"
  let s = fast_slots
  let ws = code_words
  let w = width_w
  let vars = "∀ ls : List[Num], ∀ i : Num, ∀ d : Num, ∀ slots : \{word_list}, "
  def("enc_field_word","enc_field_word(\{ls},\{i}) == (word(EL(i,ls)+256*dynamic_code(ls,i)) : Word[32])")
  def("enc_coded","enc_coded(\{ls},\{i},\{ws}) == (LENGTH(weights) == LENGTH(ls) && "+
    "(∀ j : Num, j < LENGTH(ls) → EL(j,weights) == (if j < i {enc_field_word(ls,j)} else {word(EL(j,ls))})))")
  let _ = lemma("enc_field_zero","∀ ls : List[Num], ∀ i : Num, EL(i,ls) == 0 → enc_field_word(ls,i) == word(0)",
    seq([strip(),arw([thm("enc_field_word"),thm("dynamic_code"),thm("reverse_bits")]),calc(),rw([])]))
  let _ = lemma("enc_code_initial","∀ ls : List[Num], enc_coded(ls,0,\{width_words})",
    seq([rw([thm("enc_coded"),l("LENGTH_MAP"),arith("∀ i : Num, !(i < 0)")]),strip(),asimp([l("EL_MAP")])]))
  let _ = lemma("enc_code_empty","∀ ls : List[Num], enc_used(ls) == 0 → enc_coded(ls,LENGTH(ls),\{width_words})",
    seq([strip(),@tactics.mp_tac(at("enc_used_cases",[ls])),arw([@equal.gsym(l("ALL_EL")),thm("enc_coded"),l("LENGTH_MAP")]),
      strip(),asimp([l("EL_MAP"),thm("enc_field_zero")])]))
  let packed = "enc_field_word(\{ls},\{i})"
  let ok = "enc_coded(ls,i,weights) && i < LENGTH(ls)"
  let _ = lemma("enc_code_update","∀ ls : List[Num], ∀ i : Num, ∀ weights : \{word_list}, "+ok+" → "+
    "enc_coded(ls,SUC(i),list_update(weights,i,\{packed}))",
    seq([rw([thm("enc_coded"),thm("enc_update_length")]),strip(),arw([]),have("\{i} < LENGTH(\{ws})",@int.asm_arith_tac),
      @class.asm_cases_tac(tm("\{j} == \{i}")),asimp([thm("el_list_update"),thm("el_list_update_other"),@arith.thm("LT")]),
      @tactics.repeat_tac(@class.cond_cases_tac),arw([]),@int.asm_arith_tac]))
  let _ = lemma("enc_code_skip","∀ ls : List[Num], ∀ i : Num, ∀ weights : \{word_list}, "+ok+" && EL(i,ls) == 0 → "+
    "enc_coded(ls,SUC(i),weights)",
    seq([rw([thm("enc_coded")]),strip(),arw([]),@class.asm_cases_tac(tm("\{j} == \{i}")),
      asimp([thm("enc_field_zero")]),@tactics.repeat_tac(@class.cond_cases_tac),arw([]),@int.asm_arith_tac]))
  let cursor = "enc_code_cursors(ls,i,d,slots) && i < LENGTH(ls) && d <= 15"
  let _ = lemma("enc_cursor_skip",vars+cursor+" && EL(i,ls) == 0 → enc_code_cursors(ls,SUC(i),d,slots)",
    seq([rw([thm("enc_code_cursors")]),strip(),arw([]),have("!(\{j} == 0) && !(0 == j)",@int.asm_arith_tac),
      @logic.split_conjs(),asimp([thm("enc_next_step"),@arith.thm("ADD_CLAUSES")])]))
  let _ = lemma("enc_cursor_update",vars+cursor+" && 1 <= EL(i,ls) && EL(i,ls) <= d → "+
    "enc_code_cursors(ls,SUC(i),d,list_update(slots,\{w},word(enc_next_code(ls,SUC(i),\{w}))))",
    seq([rw([thm("enc_code_cursors"),thm("enc_update_length")]),strip(),arw([]),
      have("\{w} < LENGTH(\{s})",@int.asm_arith_tac),@class.asm_cases_tac(tm("\{j} == \{w}")),
      asimp([thm("el_list_update"),thm("el_list_update_other")]),
      have("!(\{w} == \{j})",@int.asm_arith_tac),asimp([thm("enc_next_step"),@arith.thm("ADD_CLAUSES")])]))
}

///|
fn code_access() -> Unit raise {
  let l = @lists.thm
  let i = width_i
  let b = "(a : Num)"
  let s = fast_slots
  let x = as_word("x")
  let y = "EL(\{i},\{s})"
  let a = @arith.thm
  let _ = lemma("enc_code_split","∀ i : Num, ∀ slots : \{word_list}, i < LENGTH(slots) → "+
    "slots == APPEND(take(i,slots),CONS(EL(i,slots),drop(SUC(i),slots)))",
    seq([@nums.induct_tac,@lists.list_induct_tac,rw([l("LENGTH"),l("APPEND"),l("EL"),l("HD"),l("TL"),@wasm.thm("take"),
      @wasm.thm("drop"),a("LT_SUC"),arith("∀ n : Num, !(n < 0)"),l("CONS_11")]),strip(),
      @tactics.first_assum(@tactics.match_mp_tac),arw([])]))
  let part = "enc_code_rest(\{b},\{s},\{i})"
  def("enc_code_rest",part+" == star(arr(a,take(i,slots)),arr(a+4*i+4,drop(SUC(i),slots)))")
  let split = (data : String)=>"star(pts(a+4*i,serialise_i32(\{data})),\{part})"
  let args = (data : String)=>[b,"take(\{i},\{s})",data,"drop(SUC(\{i}),\{s})"]
  let _ = lemma("enc_code_focus","∀ a : Num, ∀ slots : \{word_list}, ∀ i : Num, ∀ x : Word[32], i < LENGTH(slots) → "+
    "arr(a,slots) == \{split(y)} && arr(a,list_update(slots,i,x)) == \{split(x)}",
    seq([strip(),have("LENGTH(take(\{i},\{s})) == i",seq([@tactics.match_mp_tac(thm("length_take")),@int.asm_arith_tac])),
      @tactics.mp_tac(at("arr_focus",args(y))),@tactics.mp_tac(at("arr_focus",args(x))),
      @tactics.mp_tac(at("update_at",[s]+args(y)[1:].to_owned()+[i,x])),
      get_fact("enc_code_split",[i,s]),@tactics.undisch_then(tm("\{s} == APPEND(take(\{i},\{s}),CONS(\{y},drop(SUC(\{i}),\{s})))"),
        t=>arw([@equal.sym(t),thm("enc_code_rest")])),strip(),arw([])]))
  let _ = lemma("enc_code_index","∀ ls : List[Num], ∀ i : Num, ∀ weights : \{word_list}, "+
    "enc_coded(ls,i,weights) && i < LENGTH(ls) → LENGTH(weights) == LENGTH(ls) && EL(i,weights) == word(EL(i,ls))",
    seq([rw([thm("enc_coded")]),strip(),asimp([a("LT_REFL")])]))
  let _ = lemma("enc_code_slot","∀ ls : List[Num], ∀ i : Num, ∀ d : Num, ∀ slots : \{word_list}, "+
    "enc_code_cursors(ls,i,d,slots) && 1 <= EL(i,ls) && EL(i,ls) <= d → LENGTH(slots) == 16 && "+
    "EL(EL(i,ls),slots) == word(enc_next_code(ls,i,EL(i,ls)))",
    seq([rw([thm("enc_code_cursors")]),strip(),arw([]),@tactics.first_assum(@tactics.match_mp_tac),arw([])]))
  let _ = lemma("enc_code_depth","∀ ls : List[Num], ∀ i : Num, ∀ d : Num, ∀ allow : Bool, "+
    "enc_shape(ls,d,allow) && i < LENGTH(ls) → EL(i,ls) <= d",
    seq([rw([thm("enc_shape"),@equal.gsym(l("ALL_EL"))]),strip(),@tactics.first_assum(@tactics.match_mp_tac),arw([])]))
}

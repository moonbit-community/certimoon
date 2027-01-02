// A symbol is one canonical code followed, when necessary, by a raw
// extra value. Zero-width extras occupy no writer iteration.

///|
let letter_list = "(ls : List[Num])"
///|
let letter_at = "(i : Num)"
///|
let letter_args : Array[String] = [letter_list,letter_at,supply_extra,supply_y]
///|
let letter_tag = "enc_letter(\{letter_args.join(",")})"
///|
let letter_more = "enc_extra_fields(\{supply_extra},\{supply_y})"
///|
let letter_size = "EL(\{letter_at},\{letter_list})"
///|
let letter_code = "dynamic_code(\{letter_list},\{letter_at})"
///|
let letter_req = "enc_shape(\{letter_list},15,(allow : Bool)) && enc_in_tree(\{letter_list},\{letter_at}) && \{supply_extra} <= 15 && \{supply_y} < EXP(2,ew)"
///|
fn letter_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let pair = [@pair.thm("FST"),@pair.thm("SND")]
  let vs = "∀ ls : List[Num], ∀ i : Num, ∀ ew : Num, ∀ ey : Num, ∀ allow : Bool, "
  let ls = letter_list
  let i = letter_at
  let ew = supply_extra
  let ey = supply_y
  let allow = "(allow : Bool)"
  let k = letter_size
  let y = letter_code
  def("enc_extra_fields","\{letter_more} == (if ew == 0 { (NIL : \{fast_fields_ty}) } else {[(ew,ey)]})")
  def("enc_letter","\{letter_tag} == CONS((\{k},\{y}),\{letter_more})")
  let _ = lemma("enc_letter_ok",vs+"\{letter_req} → "+
    "EL(i,ls) <= 15 && \{y} < EXP(2,\{k}) && EL(i,enc_book(ls)) == word(\{k}+256*\{y}) && "+
    "LENGTH(\{letter_tag}) <= 2 && packet_legal(\{letter_tag}) && (∀ p : Num, field_end(\{letter_tag},p) == p+EL(i,ls)+ew)",
    seq([rw([thm("enc_in_tree")]),strip(),
      get_fact("enc_field_access",[ls,"15",allow,"enc_book(\{ls})",i],tac=arw([thm("enc_book_size"),a("LE_REFL")])),
      arw([thm("enc_field_word"),thm("enc_letter"),thm("enc_extra_fields")]),@class.asm_cases_tac(tm("\{ew} == 0")),
      arw([l("LENGTH"),thm("field_end"),thm("packet_legal"),a("ADD_CLAUSES")]+pair),calc(),arw([]),@int.asm_arith_tac]))
  let read = "write_fields(\{letter_tag},\{fast_ip},\{fast_cursor})"
  let _ = lemma("enc_letter_read",vs+"∀ ip : \{bs}, ∀ p : Num, \{letter_req} && \{read} → "+
    "dynamic_symbol(ip,p,ls,i) && fixed_field(ip,p+EL(i,ls),ew,ey)",
    seq([gen(),rw(["enc_letter","enc_extra_fields","enc_in_tree","dynamic_symbol","write_fields"].map(thm)+pair),
      @class.asm_cases_tac(tm("\{ew} == 0")),arw([thm("write_fields")]+pair),strip(),arw([]),
      both([thm("fixed_field"),thm("le_bits"),thm("in_bits"),a("ADD_CLAUSES"),a("EXP")]),arw([]),@int.asm_arith_tac]))
  let empty = supply_args.copy()
  empty[10]="0"
  empty[11]="0"
  let pending = supply_args.copy()
  pending[0]="APPEND(\{letter_more},\{backlog_fs})"
  let _ = lemma("enc_supply_extra_start",supply_vars+
    "\{ew} <= 15 && \{ey} < EXP(2,ew) && enc_supply(\{empty.join(",")}) → enc_supply(\{pending.join(",")})",
    seq([strip(),get_fact("enc_supply_cursor",empty,tac=arw([])),@class.asm_cases_tac(tm("\{ew} == 0")),
      arw([thm("enc_extra_fields"),l("APPEND"),thm("enc_supply")]+pair),
      have("\{ey} == 0",seq([@tactics.undisch_tac(tm("\{ey} < EXP(2,\{ew})")),arw([]),calc(),@int.arith_tac])),arw([])]))
}
///|
let body_tables = "∀ headerw : \{word_list}, ∀ numhdr : Num, ∀ cmds : \{word_list}, ∀ ll : List[Num], ∀ dl : List[Num], "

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

///|
let body_nums : Array[String] = ["(a : Num)","(b : Num)","(c : Num)","(d : Num)"]

///|
fn body_supply(fields : String,j : String,second : String,prev : String) -> String {
  "enc_supply("+([fields]+supply_globals+[supply_limit,j,second,prev,"0","0"]).join(",")+")"
}

///|
fn letter_supply() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let j = feed_index
  let p = feed_prev
  let top = supply_limit
  let args = body_tables+"∀ j : Num, ∀ prev : Word[32], ∀ tail : \{fast_fields_ty}, "+feed_vars
  let tag = feed_packed
  let pair = [@pair.thm("FST"),@pair.thm("SND")]
  for dist in [true,false] {
    let ls = if dist {alpha_dl} else {alpha_ll}
    let allow = if dist {"true"} else {"false"}
    let i = if dist {body_nums[2]} else {body_nums[0]}
    let ew = if dist {"enc_dbits(\{i})"} else {"enc_lbits(\{i})"}
    let ey = if dist {body_nums[3]} else {body_nums[1]}
    let next = if dist {j} else {"\{j}+1"}
    let second = if dist {"false"} else {"(a : Num) > 256"}
    let word = if dist {p} else {tag}
    let ready = body_supply(feed_tail,next,second,word)
    let hv = [ls,i,ew,ey,"(\{allow} : Bool)"]
    let code = "enc_letter(\{ls},\{i},\{ew},\{ey})"
    let start = body_supply("APPEND(\{code},\{feed_tail})",j,allow,p)
    let cursor = [feed_tail]+supply_globals+[top,next,second,word,ew,ey]
    let tests = if dist {"\{p} == \{tag}"} else {"\{supply_top} == \{tag}"}
    let _ = lemma(if dist {"enc_send_distance"} else {"enc_send_symbol"},args+
      "\{feed_limits} && \{j} <= LENGTH(\{supply_cmds}) && \{tests} && "+
      "enc_shape(\{ls},15,\{allow}) && enc_in_tree(\{ls},\{i}) && \{ey} < EXP(2,\{ew}) && \{ready} → \{start}",
      seq([strip(),get_fact("enc_extra_limit",[body_nums[0],body_nums[2]]),
        get_fact("enc_letter_ok",hv,tac=seq([arw([]),@int.asm_arith_tac])),
        get_fact("enc_supply_extra_start",cursor,tac=seq([arw([]),@int.asm_arith_tac])),
        have("\{j} <= LENGTH(\{supply_cmds})+1",@int.asm_arith_tac),
        rw([thm("enc_letter"),l("APPEND"),thm("enc_supply"),a("LE_REFL"),a("LT_REFL")]+pair),
        if dist {@logic.subst_only("prev")} else {@tactics.all_tac},arw([]),exs(body_nums),both([thm("enc_in_tree")]),arw([])]))
  }
}

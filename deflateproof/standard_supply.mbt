// A description of the remaining field stream. Each recursive call
// consumes exactly one field. The pending extra, header, distance and
// token cases occur in the priority order used by the binary.

///|
let supply_h = "(idx : Num)"

///|
let supply_limit = "(numhdr : Num)"

///|
let supply_extra = "(ew : Num)"

///|
let supply_y = "(ey : Num)"

///|
let supply_cmds = "(cmds : \{word_list})"

///|
let supply_header = "(headerw : \{word_list})"

///|
let supply_globals : Array[String] = [supply_header,supply_limit,supply_cmds,alpha_ll,alpha_dl]

///|
let supply_cursor : Array[String] = [supply_h,feed_index,feed_second,feed_prev,supply_extra,supply_y]

///|
let supply_args : Array[String] = [backlog_fs]+supply_globals+supply_cursor

///|
let supply_state = "enc_supply(\{supply_args.join(",")})"

///|
let supply_top = "(if \{feed_index} == LENGTH(\{supply_cmds}) {word(256)} else {EL(j,cmds)})"

///|
let supply_vars : String = "∀ fields : \{fast_fields_ty}, ∀ headerw : \{word_list}, ∀ numhdr : Num, ∀ cmds : \{word_list}, ∀ ll : List[Num], ∀ dl : List[Num], "+
  "∀ idx : Num, ∀ j : Num, ∀ second : Bool, ∀ prev : Word[32], ∀ ew : Num, ∀ ey : Num, "

///|
fn supply_rest(case_ : Int,tail : String) -> String {
  let regs = match case_ {
    0 => [supply_h,feed_index,feed_second,feed_prev,"0","0"]
    1 => ["\{supply_h}+1",feed_index,feed_second,feed_prev,"0","0"]
    2 => [supply_h,feed_index,"false",feed_prev,"enc_dbits((c : Num))","(d : Num)"]
    _ => [supply_h,"\{feed_index}+1","(a : Num) > 256",feed_packed,"enc_lbits(a)","(b : Num)"]
  }
  "enc_supply("+([tail]+supply_globals+regs).join(",")+")"
}

///|
fn supply_head(case_ : Int,h : String,tail : String) -> String {
  let rest = supply_rest(case_,tail)
  let cell_ = (v : String)=>"\{v} == word(FST(\{h})+256*SND(\{h}))"
  match case_ {
    0 => "\{h} == (\{supply_extra},\{supply_y}) && \{rest}"
    1 => cell_("EL(\{supply_h},\{supply_header})")+" && "+rest
    2 => feed_vars.replace_all(old="∀",new="∃")+feed_limits+" && \{feed_prev} == \{feed_packed} && c < LENGTH(\{alpha_dl}) && "+
      cell_("EL(c,\{tariff_dl})")+" && "+rest
    _ => feed_vars.replace_all(old="∀",new="∃")+feed_limits+" && \{feed_index} <= LENGTH(\{supply_cmds}) && "+
      "\{supply_top} == \{feed_packed} && a < LENGTH(\{alpha_ll}) && "+cell_("EL(a,\{tariff_ll})")+" && "+rest
  }
}

///|
fn supply_rules() -> Unit raise {
  let fs = backlog_fs
  let h = "(h : (Num,Num))"
  let idx = supply_h
  let j = feed_index
  let count = "LENGTH(\{supply_cmds})"
  let top = supply_limit
  let ew = supply_extra
  let bounds = "\{idx} <= \{top} && \{j} <= \{count}+1"
  let done = "\{idx} == \{top} && \{j} == \{count}+1 && !\{feed_second} && \{ew} == 0"
  let split = Array::makei(4,i=>supply_head(i,h,fs))
  let common = "\{bounds} && FST(\{h}) <= 15 && SND(\{h}) < EXP(2,FST(\{h}))"
  let args = (supply_globals+supply_cursor).join(",")
  prim("enc_supply","enc_supply((NIL : \{fast_fields_ty}),\{args}) == (\{done}) && "+
    "enc_supply(CONS(\{h},\{fs}),\{args}) == (\{common} && "+
    "(if !(\{ew} == 0) {\{split[0]}} else {if \{idx} < \{top} {\{split[1]}} else {if \{feed_second} {\{split[2]}} else {\{split[3]}}}}))",on="list")
  let rule = thm("enc_supply")
  let pair = [@pair.thm("FST"),@pair.thm("SND")]
  let _ = lemma("enc_supply_cursor",supply_vars+"\{supply_state} → \{bounds} && ew <= 15 && (!(ew == 0) → ey < EXP(2,ew))",
    @tactics.thenl(@lists.list_induct_tac,@list.List([
      seq([rw([rule]),strip(),arw([]),@int.asm_arith_tac]),
      seq([gen(),@class.asm_cases_tac(tm("\{ew} == 0")),arw([rule]),strip(),arw(pair),
        @tactics.try_tac(@logic.subst_only("h")),both(pair),arw([]),@int.asm_arith_tac]),
    ])))
  let _ = lemma("enc_supply_nil",supply_vars+"\{supply_state} && ew == 0 && !(idx < numhdr) && !second && LENGTH(cmds) < j → fields == NIL",
    seq([@lists.list_induct_tac,gen(),rw([rule]),@tactics.disch_then(@tactics.strip_assume_tac),
      @tactics.first_x_assum(t=>{
        if @logic.head_name(@kernel.concl(t))=="COND" {@tactics.mp_tac(t)} else {@tactics.no_tac}
      }),arw([]),strip(),@int.asm_arith_tac]))
  let cond = ["!(ew == 0)","ew == 0 && idx < numhdr",
    "ew == 0 && !(idx < numhdr) && second","ew == 0 && !(idx < numhdr) && !second && j <= LENGTH(cmds)"]
  let width = "(width : Num)"
  let y = "(y : Num)"
  let tag = ["extra","header","distance","symbol"]
  for k=0;k<4;k=k+1 {
    let body = supply_head(k,"(\{width},\{y})",feed_tail)
    let claim = "(∃ width : Num, ∃ y : Num, ∃ tail : \{fast_fields_ty}, fields == CONS((width,y),tail) && "+
      "width <= 15 && y < EXP(2,width) && (\{body}))"
    let _ = lemma("enc_supply_"+tag[k],supply_vars+"\{supply_state} && \{cond[k]} → \{claim}",
      @tactics.thenl(@lists.list_induct_tac,@list.List([
        seq([rw([rule]),strip(),@tactics.first(@list.List([solve(@int.asm_arith_tac),@meson.asm_meson_tac(ths([]))]))]),
        seq([gen(),rw([rule]),@tactics.disch_then(@tactics.strip_assume_tac),
          exs(["FST(\{h})","SND(\{h})","(t : \{fast_fields_ty})"]),rw([@pair.thm("PAIR")]),
          @tactics.first_x_assum(t=>{
            if @logic.head_name(@kernel.concl(t))=="COND" {@tactics.mp_tac(t)} else {@tactics.no_tac}
          }),arw([])]),
      ])))
  }
}

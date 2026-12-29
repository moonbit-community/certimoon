///|
fn sizes() -> @tactics.Tactic raise {
  seq([get_fact("gsize",[as_word("nw"),table_data],tac=arw([])),
    have("crc_table_ok(take(8192,\{table_data}))",
      seq([@tactics.first_assum(t=>@tactics.match_mp_tac(t)),arw([])]))])
}

///|
fn range_vcs() -> Array[@tactics.Tactic] raise {
  let err = [thm("zdata"),thm("zrest"),@lists.thm("APPEND"),@lists.thm("LENGTH")]+star_rules()
  let exit = seq([exs(["(NIL : List[Value])"]),rw([@lists.thm("APPEND")])])
  let gate = seq([get_fact("ggate_sign",[as_word("nw"),table_data]),
    @tactics.pop_assum(t=>both([t])),val_words_tac(),
    both([thm("ggate"),thm("gcap")]),val_words_tac(),both([@equal.gsym(thm("gshort"))])])
  let short_case = seq([exit,gate,take_star(),arw(err),strip(),arw([])])
  let active = seq([gate,arw([])])
  let stages = [fixed,name_end,comment]
  let normalize = [@equal.gsym(thm("gzip_name")),@equal.gsym(thm("gzip_comment"))]
  let detect = (k : Int) => {
    let x = stages[k]
    let name = ["gzip_fixed_bounds","gname_bounds","gzip_comment_bounds"][k]
    seq([both(normalize),@tactics.assume_tac(at(name,[source,start])),
      get_fact("gindex_sign",[x]),@tactics.pop_assum(t=>both([t]))])
  }
  let stop = (k : Int) => {
    let defs = ["gzip_comment","gzip_name"][:2-k].to_owned()
    seq([detect(k),exit,
      have("\{head} == Invalid",arw(["gzip_parse_header","gzip_checked","gzip_string"].map(thm)+defs.map(thm))),
      have("!\{valid}",seq([arw([thm("gvalid"),thm("gheader")]),@tactics.conv_tac(@words.word_reduce_conv),rw([])])),
      take_star(),arw(err+["gindex","gret","gzip_member_at","gzip_body"].map(thm))])
  }
  let next = (k : Int) => seq([detect(k),arw([thm("gindex")]),@int.asm_arith_tac])
  let count = seq([sizes(),arw([thm("gzip_count")]),@class.cond_cases_tac,arw([]),@int.asm_arith_tac])
  let check = both([@equal.gsym(thm("gzip_parse_header"))])
  let fail = seq([check,have("!\{valid}",arw([thm("gvalid")])),exit,
    get_fact("gheader_failure",[source,start,remaining],tac=arw([])),
    take_star(),arw(err)])
  let go = seq([check,arw([thm("gvalid"),thm("gstart"),@words.thm("WORD_VAL")])])
  [short_case,active,stop(0),next(0),stop(1),next(1),stop(2),next(2),count,count,fail,go]
}

///|
fn raw_conditions() -> Array[@tactics.Tactic] raise {
  let dst = as_word("dst")
  let next = "zdata(\{remaining},\{produced})"
  let raw_limits = seq([both([thm("zraw_fits")]),@logic.split_conjs(),
    have("LENGTH(\{produced}) <= \{cap}",arw([])),
    get_fact("gdata_size",[remaining,produced]),both([@lists.thm("LENGTH_APPEND")])])
  let fit = seq([raw_limits,get_fact("zmember_sign",[raw]),
    @tactics.pop_assum(t=>both([t])),
    get_fact("gsplit",[dst,prefix_bytes,next],tac=seq([arw([@lists.thm("LENGTH_APPEND")])]))])
  let before = seq([sizes(),get_fact("gsplit",[dst,prefix_bytes,remaining],tac=arw([])),
    @tactics.mp_tac(at("gheader_view",[source,start])),arw([]),
    @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
    take_star(),arw(star_rules()),strip(),arw(star_rules()),
    both([@lists.thm("LENGTH_APPEND")]),@int.asm_arith_tac])
  let view = get_fact("gmember_raw",[source,start,remaining,as_word("nw")],tac=seq([arw([]),@int.asm_arith_tac]))
  let failed = seq([fit,sizes(),view,have("!(zkind(\{raw}) == 4)",@int.asm_arith_tac),
    exs(["(NIL : List[Value])"]),take_star(),
    arw([@lists.thm("APPEND"),thm("zraw_meta"),thm("raw_observe"),thm("zmember_ret")]+star_rules()),
    @class.cond_cases_tac,arw([thm("gzip_finish"),thm("gret")])])
  let ok = seq([fit,take_star(),arw([thm("zmember_ret")]+star_rules())])
  let crc = seq([sizes(),raw_limits,arw([@lists.thm("LENGTH_APPEND")]),@int.asm_arith_tac])
  let other = [src_mem,dst_mem(raw_dest),table_mem,cell("work",0,"m0"),cell("work",4,"m1")]+hdrs(full)
  let opened = at("gfront_open",[as_word("work"),
    stars([cell("work",4092,"word(\{cursor})")]+other,frame),"(h : \{heap})"])
  let trailer = seq([
    have("\{cursor} <= \{source_len}",seq([both([thm("zraw_fits")]),@logic.split_conjs(),@int.asm_arith_tac])),
    @tactics.mp_tac(opened),take_star(),arw([thm("zraw_meta"),thm("zslice"),thm("zdata")]+star_rules()),
    @tactics.disch_tac,@tactics.disch_then(t=>rw([@equal.gsym(t)])),arw([])])
  let finish = seq([sizes(),view,
    @class.asm_cases_tac(tm("\{consumed} <= \{source_len}")),
    @tactics.first_x_assum(t=>if @logic.head_name(@kernel.concl(t))=="COND" { @tactics.mp_tac(t) } else { @tactics.no_tac }),
    arw([thm("raw_observe"),thm("gzip_finish"),thm("zmeta")]+star_rules()),
    strip(),
    @tactics.mp_tac(at("zfront_put",[as_word("work"),stars(other,frame),"(h : \{heap})",as_word("word(\{cursor})")])),
    @tactics.thenl(@tactics.ants_tac,@list.List([
      seq([@tactics.conv_tac(@equal.rator_conv(@logic.focus_region(1))),rw([thm("gfront_open")]),exs([as_word("u"),as_word("v")]),take_star(),arw(star_rules())]),
      arw(star_rules()),
    ]))])
  [before,failed,ok,crc,trailer,finish]
}

///|
fn load_length(k : Int,fact : String) -> Array[String] {
  let rest = stars(base_cells+(if k==3 {[]} else {[headers[1]]}),frame)
  let cells = (if k==3 {hcells} else {hcells[:3].to_owned()}).join(",")
  [ptrs[k],as_word("word(\{lengths[k]})"),fact,region("enc_borrow\{k}(\{cells},\{rest})")]
}

///|
fn join_state(lc : Array[String],fact : String,mem : String) -> String {
  state_lambda+"vs == NIL && lc == \{values(lc)} && (\{fact}) && \{mem}(h)"
}

///|
fn Format::checked(f : Format) -> String {
  f.valid+" && !(\{short_work})"+(if f.gzip {" && !(\{short_tab})"} else {""})
}

///|
fn Format::active(f : Format) -> String {
  f.checked()+" && \{mode} == word(0)"
}

///|
fn Format::opened(f : Format) -> String {
  f.active()+" && !(\{cap} < \{f.hsize})"
}

///|
fn Format::blocks(f : Format) -> String {
  "APPEND(\{f.head},spec_store_blocks(\{source}))"
}

///|
fn Format::complete(f : Format) -> String {
  f.opened()+" && LENGTH(\{f.blocks()}) <= \{cap} && store_add(0,\{f.head},store_prefix(\{source},\{cap}-LENGTH(\{f.head}))) == (\{source_len},\{f.blocks()})"
}

///|
fn Format::open_mem(f : Format) -> String {
  stars([output(f.head)]+controls(committed("0",f.hsize))+unchanged,frame)
}

///|
fn Format::done_mem(f : Format) -> String {
  stars([output(f.blocks())]+controls(committed(source_len,"LENGTH(\{f.blocks()})"))+unchanged,frame)
}

///|
fn Format::trail_frame(_f : Format) -> String {
  region(stars([cell("work",0,"word(\{source_len})")]+controls(committed("0","0"))[2:].to_owned()+unchanged,frame))
}

///|
fn Format::dispatch(f : Format,funcs : Array[FunctionSpec],specs : Array[@kernel.Thm]) -> BoundBody raise {
  let entry = pick(funcs,f.name+"_entry")
  let calls = []
  let locals = []
  let below = []
  let joins : Map[Int,Array[String]] = Map([])
  let vcs = []
  let lc = f.args+Array::make(f.locals,zero)
  let base = f.args.length()
  let push = (name : String,args : Array[String],stack : Array[String],after : Array[String],proof : Array[@tactics.Tactic]) => {
    let index = funcs.iter().map(x=>x.name).collect().search_by(x=>x==name).unwrap()
    if !after.is_empty() { joins[calls.length()] = after }
    calls.push((index,[inst]+args))
    locals.push(lc.copy())
    below.push(stack)
    vcs.push(proof)
  }
  push("length",load_length(2,f.valid),[],[],[])
  lc[if f.raw {6} else if f.gzip {7} else {8}] = "word(\{nw})"
  let work_ok = f.valid+" && !(\{short_work})"
  let first = join_state(lc,work_ok,base_mem)
  let modes = join_state(lc,f.checked()+" && enc_mode(\{mode})",base_mem)
  let passed = join_state(lc,f.checked()+" && enc_after_fast(\{mode})",base_mem)
  let enabled = join_state(lc,f.active(),base_mem)
  if f.gzip {
    push("length",load_length(3,work_ok),[],[first],gate_vcs(f,64))
    push("length",load_length(1,f.active()),[],[join_state(lc,f.checked(),base_mem),modes,passed,enabled],gate_vcs(f,8192)+mode_vcs(f))
  } else {
    push("length",load_length(1,f.active()),[],[first,modes,passed,enabled],gate_vcs(f,64)+mode_vcs(f))
  }
  lc[if f.raw {7} else {base}] = "word(\{cap})"
  push("length",load_length(0,f.active()),[],[],[])
  lc[if f.gzip {6} else if f.raw {8} else {9}] = "word(\{source_len})"
  let hdr = [dst,as_word("word(\{cap})"),as_word("word(\{f.hsize})")]
  let one = as_word("word(1)")
  let off = as_word(zero)
  if !f.gzip {
    push("length",load_length(3,f.active()),[],[],[])
    lc[if f.raw {9} else {10}] = "word(\{table_len})"
    if !f.raw {
      let fp = region(stars([source_mem,output(nil),workspace(dirty)]+headers,frame))
      push("update",[one,tptr,off,tptr,table_data,table_len,f.active(),fp],hdr,[],
        [seq([arw([thm("enc_zsize")]),@tactics.conv_tac(@words.word_reduce_conv),@class.cond_cases_tac,rw([]),@int.arith_tac])])
    }
  }
  let prefix_ = [src,as_word("word(\{source_len})"),dst,as_word("word(\{cap})")]
  push("header",[dst,buf,f.hsize,f.id,wp]+dirty.map(as_word)+[f.active(),region(stars(unchanged,frame))],
    if f.raw {prefix_} else {[]},[],[write_header(f)])
  if !f.raw { lc[2] = zero; lc[if f.gzip {8} else {11}] = "word(\{f.hsize})" }
  let reserved = controls(committed("0","0"))[2:].to_owned()
  let remain = region(stars(reserved+[table_mem]+headers,frame))
  push("blocks",[src,source,dst,buf,f.head,f.hist,f.hlen,wp,f.opened(),remain],[],
    if f.raw {[]} else {[join_state(lc,f.opened().replace_all(old=mode,new=as_word(zero)),f.open_mem())]},header_gate(f))
  if !f.raw {
    let p = "LENGTH(\{f.blocks()})"
    lc[if f.gzip {9} else {12}] = "word(\{p})"
    let stack = [dst,as_word("word(\{p})"),as_word("word(\{cap})")]
    let other = [output(f.blocks())]+controls(committed(source_len,p))+headers
    let done = [join_state(lc,f.complete().replace_all(old=mode,new=as_word(zero)),f.done_mem())]
    if f.gzip {
      push("crc",[src,source,tptr,table_data,f.complete(),region(stars(other,frame))],stack,done,end_blocks(f))
      push("gtail",[dst,buf,f.blocks(),wp,as_word("crc32(\{source})"),as_word("word(\{source_len})"),f.complete(),f.trail_frame()],[],[],if f.gzip {[]} else {[rw([thm("enc_seed"),thm("adler32_seed_one"),thm("store_adler_bound")])]})
    } else {
      push("update",[one,src,off,src,source,source_len,f.complete(),region(stars(other+[table_mem],frame))],stack,done,end_blocks(f))
      push("ztail",[dst,buf,f.blocks(),wp,"adler32(\{source})",f.complete(),f.trail_frame()],[],[],if f.gzip {[]} else {[rw([thm("enc_seed"),thm("adler32_seed_one"),thm("store_adler_bound")])]})
    }
  }
  vcs.push(if f.raw {[raw_end()]} else {[tail_return(f)]})
  let template = tm(entry.body())
  let ops = @basics.dest_list(@wasm.code_of_wat(role(entry.name).wat)).to_array()
  let steps = cuts(funcs,specs,template,f.name,ops,calls,i=>locals[i],i=>below[i],vcs,joins)
  let safe = link_body(entry,chain(template,steps))
  {safe,bound:(table,ok)=>price(funcs,specs,template,steps,table,ok)}
}

///|
fn gate_vcs(_f : Format,k : Int) -> Array[@tactics.Tactic] raise {
  let n = if k==64 {nw} else {table_len}
  let test_ = seq([get_fact("enc_lt_\{k}",[n]),@tactics.pop_assum(t=>both([t]))])
  [seq([test_,return_value(),take_star(),arw([thm("enc_status")]+star_rules()),calc(),rw([])]),seq([test_,arw([])])]
}

///|
fn mode_vcs(f : Format) -> Array[@tactics.Tactic] raise {
  let switch_ = [thm("enc_mode_test"),thm("enc_mode"),thm("enc_after_fast"),thm("zand_bool")]
  let invalid = seq([return_value(),both(switch_),@logic.split_conjs(),
    have("!(\{mode} == word(0)) && !(\{mode} == word(1)) && !(\{mode} == word(2))",@meson.asm_meson_tac(ths([]))),
    @logic.split_conjs(),take_star(),arw([thm("enc_status")]+star_rules())])
  let accepted = seq([both(switch_),arw([])])
  let check = (k : Int)=>seq([get_fact("enc_lt_\{k}",[nw]),@tactics.pop_assum(t=>both([t]+switch_))])
  let no_room = (k : Int)=>seq([check(k),return_value(),@logic.split_conjs(),take_star(),arw([thm("enc_status")]+star_rules()),
    @tactics.conv_tac(@words.word_reduce_conv),rw(star_rules())])
  let advance = (i : Int,k : Int,other : String,goal : String) => {
    let hit = "(\{mode} == word(\{i}))"
    let small = "\{nw} < \{k}"
    let reject = if f.gzip { "(\{small} || \{short_tab})" } else {small}
    let condition = if f.gzip { " && !(\{short_tab})" } else {""}
    let rule = @class.taut(tm("(\{other}) && !(\{hit} && \{small}) && (\{hit} → \{reject})\{condition} → (\{goal})"))
    seq([@tactics.match_mp_tac(rule),@tactics.repeat_tac(@tactics.conj_tac),@tactics.first_assum(t=>@tactics.accept_tac(t))])
  }
  let either = "\{mode} == word(0) || mode == word(2)"
  let passed = seq([check(196672),arw([]),
    advance(1,196672,"\{mode} == word(0) || mode == word(1) || mode == word(2)",either)])
  let store = seq([check(360512),have("\{mode} == word(0)",advance(2,360512,either,"\{mode} == word(0)")),
    arw([]),@tactics.conv_tac(@words.word_reduce_conv),rw(star_rules())])
  [invalid,accepted,no_room(196672),passed,no_room(360512),store]
}

///|
fn write_header(f : Format) -> @tactics.Tactic raise {
  let lemmas = if f.gzip || f.raw {[thm("enc_size")]} else {
    [thm("enc_zsize_ok"),thm("store_adler_bound"),thm("enc_seed"),thm("adler32_seed_one")]
  }
  seq([take_star(),arw(lemmas+[thm("enc_work"),thm("enc_star_emp"),thm("star_emp_l")]+star_rules()),
    calc(),rw(star_rules())])
}

///|
fn block_entry(f : Format) -> @tactics.Tactic raise {
  let begin = if f.gzip { [] } else {
    [@tactics.assume_tac(at("enc_hlen_ok",[has,table_len])),
      have("\{f.hlen} < 2147483648 && val(\{tptr})+\{f.hlen} <= 4294967296",@int.asm_arith_tac),
      @logic.split_conjs()]
  }
  let basic = [@words.thm("WORD_ADD_0"),thm("zempty_address"),thm("enc_seed")]+star_rules()
  let fix = if f.raw { [thm("enc_head"),@lists.thm("LENGTH"),arith("!(0 == 10)"),arith("∀ n : Num, !(n < 0)"),arith("∀ n : Num, 0 <= n")] } else { [] }
  seq(begin+[get_fact("enc_header_length",[f.hsize,f.id],tac=if f.raw || f.gzip {rw([thm("enc_size")])} else {rw([thm("enc_zsize_ok")])}),
    have("\{f.hsize} <= \{cap}",@int.asm_arith_tac),take_star(),arw(fix+basic),rw([thm("enc_hlen")]),@tactics.try_tac(@class.cond_cases_tac),
    arw(basic),calc(),rw(basic),@int.asm_arith_tac])
}

///|
fn raw_end() -> @tactics.Tactic raise {
  let basics = [thm("enc_status"),thm("enc_wire"),thm("store_commit"),thm("enc_work"),thm("enc_star_emp"),
    @lists.thm("APPEND_NIL"),@lists.thm("LENGTH"),@lists.thm("LENGTH_APPEND"),@arith.thm("ADD_CLAUSES"),
    @pair.thm("FST"),@pair.thm("SND")]+star_rules()
  let fit = format("raw").blocks()
  seq([@class.asm_cases_tac(tm("LENGTH(\{fit}) <= \{cap}")),
    take_star(),both(basics+[thm("enc_head"),arith("!(0 == 10)"),@lists.thm("APPEND"),arith("∀ n : Num, !(0 > n)")]),
    asimp(star_rules()),arw(star_rules())])
}

///|
fn header_gate(f : Format) -> Array[@tactics.Tactic] raise {
  if f.raw { return [block_entry(f)] }
  let size_ok = if f.gzip { rw([thm("enc_size")]) } else { rw([thm("enc_zsize_ok")]) }
  let sign = seq([get_fact("enc_short_sign",[f.hsize,cap],tac=size_ok),@tactics.pop_assum(t=>both([t]))])
  let rules = [thm("enc_hsize"),thm("enc_gsize"),thm("enc_work"),thm("enc_star_emp"),
    @pair.thm("FST"),@pair.thm("SND"),@lists.thm("LENGTH"),@lists.thm("LENGTH_APPEND")]+star_rules()
  let short = seq([sign,return_value(),
    have("\{f.hsize} > \{cap}",@int.asm_arith_tac),
    have("!(\{f.hsize}+(LENGTH(spec_store_blocks(\{source}))+LENGTH(\{f.tail})) <= \{cap})",@int.asm_arith_tac),
    take_star(),arw([thm("enc_status"),thm("enc_wire"),thm("store_commit")]+rules),calc(),rw(star_rules())])
  let open_ = seq([sign,take_star(),arw(rules),calc(),rw(star_rules())])
  [short,open_,block_entry(f)]
}

///|
fn open_commit(f : Format) -> @tactics.Tactic raise {
  seq([get_fact("enc_commit",[f.head,source,f.tail,cap],
    tac=seq([rw([thm("enc_hsize"),thm("enc_gsize")]),@int.asm_arith_tac])),
    @tactics.pop_assum(t=>rw([t,thm("enc_active")]))])
}

///|
fn end_blocks(f : Format) -> Array[@tactics.Tactic] raise {
  let n = "LENGTH(\{f.blocks()})"
  let sign = seq([get_fact("enc_sign",["\{n} <= \{cap}",n]),@tactics.pop_assum(t=>both([t]))])
  let err = seq([sign,return_value(),open_commit(f),have("!(\{n}+LENGTH(\{f.tail}) <= \{cap})",@int.asm_arith_tac),
    take_star(),arw([thm("enc_work"),thm("enc_star_emp")]+star_rules()),calc(),rw(star_rules())])
  let ok = seq([sign,take_star(),asimp([@pair.thm("FST"),@pair.thm("SND")]+star_rules()),arw(star_rules())])
  [err,ok,seq([asimp([]),@tactics.conv_tac(@words.word_reduce_conv),rw([]),@int.asm_arith_tac])]
}

///|
fn tail_return(f : Format) -> @tactics.Tactic raise {
  let lens = [thm("store_be32_length"),thm("store_gtail_length")]
  let rules = [@lists.thm("APPEND_ASSOC"),@arith.thm("ADD_ASSOC"),thm("enc_work"),thm("enc_star_emp"),@pair.thm("FST"),@pair.thm("SND"),
    @lists.thm("LENGTH_APPEND"),thm("serialise_i32_length"),thm("store_gtail"),thm("store_be32_length")]+star_rules()
  seq([open_commit(f),rw(lens),@class.cond_cases_tac,take_star(),arw([thm("enc_work"),thm("enc_star_emp")]+star_rules()),
    rw(rules),calc(),rw(star_rules())])
}

// The three calls share the histogram and cursor space. The frame of
// each call retains the already assigned alphabets, their original widths,
// and the part of each array beyond the checked size.

///|
let alpha_names : Array[String] = [
  "prefixw","litw","litgap","distw","distgap","clw","runsw","headerw","paddingw","histw","nextw","suffixw",
]

///|
let alpha_words : Array[String] = alpha_names.map(v=>"(\{v} : \{word_list})")

///|
let alpha_types : Array[String] = alpha_names.map(v=>"\{v} : \{word_list}")

///|
let alpha_widths : Array[String] = ["cl","ll","dl"]

///|
let alpha_n : Array[String] = ["19","(nl : Num)","(nd : Num)"]

///|
let alpha_at : Array[Int] = [5,1,3]

///|
let alpha_pos : Array[Int] = [2816,1536,2688]

///|
let alpha_bound : Array[String] = ["7","15","15"]

///|
let alpha_allow : Array[String] = ["false","false","true"]

///|
let alpha_counts = "word_add(\{std_tree_ptr},word(6144))"

///|
fn alpha_sizes(ws : Array[String]) -> String {
  let sizes = ["384","(nl : Num)","288-(nl : Num)","(nd : Num)","32-(nd : Num)","19","429","20","364","16","16","6624"]
  ws.mapi((i,v)=>"LENGTH(\{v}) == \{sizes[i]}").join(" && ")
}

///|
fn alpha_concat(ws : Array[String]) -> String {
  let mut acc = ws[ws.length()-1]
  for i=ws.length()-2;i>=0;i=i-1 {acc="APPEND(\{ws[i]},\{acc})"}
  acc
}

///|
fn alpha_arrays(ws : Array[String],base : String) -> Array[String] {
  let offsets = ["","1536","1536+4*(nl : Num)","2688","2688+4*(nd : Num)","2816","2892","4608","4688","6144","6208","6272"]
  ws.mapi((i,v)=>{
    let p = if i==0 {base} else {"\{base}+\{offsets[i]}"}
    "arr(\{p},\{v})"
  })
}

///|
fn alpha_layout() -> Unit raise {
  let a = "(a : Num)"
  let l = @lists.thm
  let ws = alpha_words
  let arrs = alpha_arrays(ws,a)
  let g = "∀ nl : Num, ∀ nd : Num, ∀ a : Num, "+alpha_types.map(v=>"∀ \{v}, ").join("")
  let first = "APPEND(\{ws[1]},\{ws[2]})"
  let second = "APPEND(\{ws[3]},\{ws[4]})"
  let grouped = [ws[0],first,second]+ws[5:].to_owned()
  let whole = alpha_concat(grouped)
  let prefix = alpha_concat(grouped[:5].to_owned())
  let addr = [thm("arr_split"),l("LENGTH_APPEND"),@equal.gsym(@arith.thm("ADD_ASSOC"))]
  let _ = lemma("enc_alpha_head","∀ prefixw : \{word_list}, ∀ suffixw : \{word_list}, LENGTH(prefixw) == 384 → "+
    "HD(APPEND(prefixw,suffixw)) == HD(prefixw)",
    seq([@lists.list_induct_tac,rw([l("LENGTH"),l("APPEND"),l("HD"),arith("!(0 == 384)")])]))
  let _ = lemma("enc_alpha_order","∀ prefixw : \{word_list}, ∀ suffixw : \{word_list}, LENGTH(prefixw) == 384 → "+
    "enc_cl_ordered(APPEND(prefixw,suffixw)) == enc_cl_ordered(prefixw)",
    seq([rw([thm("enc_cl_ordered"),thm("words_bytes_append"),l("EL_APPEND"),thm("length_words_bytes")]),
      gen(),@tactics.disch_tac,arw([]),calc(),@tactics.eq_tac,strip(),
      @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.spec(tm("(i : Num)"),t))),
      have("(i : Num)+16 < 1536",@int.asm_arith_tac),arw([])]))
  let lengths = [arith("∀ n : Num, n <= 288 → n+(288-n) == 288"),arith("∀ n : Num, n <= 32 → n+(32-n) == 32")]
  let layout = (hi : Int)=>stars(arrs[:hi-1].to_owned(),arrs[hi-1])
  let _ = lemma("enc_alpha_layout",g+"(nl : Num) <= 286 && (nd : Num) <= 30 && "+alpha_sizes(ws)+" → "+
    "LENGTH(\{whole}) == 8192 && HD(\{whole}) == HD(\{ws[0]}) && arr(\{a},\{whole}) == \{layout(12)} && "+
    "LENGTH(\{prefix}) == 1152 && arr(a,\{prefix}) == \{layout(7)} && (enc_cl_ordered(\{prefix}) == enc_cl_ordered(\{ws[0]}))",
    seq([strip(),have("(nl : Num) <= 288 && (nd : Num) <= 32",@int.asm_arith_tac),@logic.split_conjs(),
      asimp(addr+lengths+[thm("enc_alpha_head"),thm("enc_alpha_order")]),calc(),rw([arith("∀ x : Num, 1536+(1152+x) == 2688+x")]+star_rules())]))
}

///|
let alpha_address = "val(\{std_tree_ptr})"

///|
fn alpha_group(ws : Array[String]) -> Array[String] {
  [ws[0],"APPEND(\{ws[1]},\{ws[2]})","APPEND(\{ws[3]},\{ws[4]})"]+ws[5:].to_owned()
}

///|
fn alpha_front(ws : Array[String]) -> String {
  alpha_concat(alpha_group(ws)[:5].to_owned())
}

///|
fn alpha_regs(k : Int) -> Array[String] {
  let regs = offer_regs(8)
  if k>0 {regs[15]=alpha_counts}
  regs
}

///|
fn alpha_names_at(k : Int) -> Array[String] {
  alpha_types+alpha_widths[:k.min(3)].to_owned().map(v=>"\{v} : List[Num]")
}

///|
fn alpha_facts(k : Int) -> String {
  let ws = alpha_words
  let facts = [offer_room,alpha_sizes(ws),"HD(\{ws[0]}) == (saved : Word[32])","enc_cl_ordered(\{ws[0]})"]+
    offer_size.map(b=>b.3)
  for j=0;j<k.min(3);j=j+1 {
    let ls = "(\{alpha_widths[j]} : List[Num])"
    facts.push("LENGTH(\{ls}) == \{alpha_n[j]} && enc_shape(\{ls},\{alpha_bound[j]},\{alpha_allow[j]}) && "+
      "enc_coded(\{ls},\{alpha_n[j]},\{ws[alpha_at[j]]})")
  }
  if k>=4 {
    let front = alpha_front(ws)
    facts.push(prep_eob.replace_all(old=freq_front,new=front))
    facts.push(prep_prefix("19",ws[7]).replace_all(old=freq_front,new=front))
  }
  facts.join(" && ")
}

///|
fn alpha_state(k : Int,hidden : Bool) -> String {
  let mem = stars(alpha_arrays(alpha_words,alpha_address)+[offer_tape],frame)
  let before = join_state(alpha_regs(k),alpha_facts(k),mem)
  if !hidden {return before}
  before.replace_all(old=state_lambda,new=state_lambda+alpha_names_at(k).map(v=>"∃ \{v}, ").join(""))
}

///|
fn alpha_template(k : Int, scope : String) -> @kernel.Term raise {
  let vars = ["work","size","v2","v3","v4","v5","tape","saved"].map(typed)+offer_names(8)[1:].to_owned()+
    alpha_names_at(k)+["fp : \{rty}","labs : List[\{sassn}]"]
  tm(module_vars+vars.map(v=>"∀ \{v}, ").join("")+
    "sl_triple_g(\{scope}_spec(inst),fs,tabs,inst,\{offer_rejected},\{alpha_state(k,false)},NIL,\{alpha_state(k+1,true)},labs)")
}

///|
fn alpha_parts(k : Int) -> (Array[String],Array[String],Array[String]) {
  let ws = alpha_words
  let mem = alpha_arrays(ws,alpha_address)
  let keep = (skip : Array[Int])=>{
    let parts = [offer_tape]
    for i,part in mem {if !skip.contains(i) {parts.push(part)}}
    build_framed(alpha_facts(k),parts)
  }
  let out = ws.copy()
  let widths = alpha_widths[:k.min(3)].to_owned().map(v=>"(\{v} : List[Num])")
  if k==3 {
    out[7] = fast_slots
    return ([inst,std_tree_ptr,"(nl : Num)","(nd : Num)","(nc : Num)",alpha_front(ws),ws[7],
      keep([0,1,2,3,4,5,6,7])],out,widths)
  }
  let ix = alpha_at[k]
  let ls = "MAP(val,\{ws[ix]})"
  widths.push(ls)
  let args = [inst,offer_ptr(alpha_pos[k]),ls,alpha_bound[k],alpha_allow[k],alpha_counts,
    ws[9],ws[10],keep([ix,9,10])]
  out[ix] = code_words
  out[9] = width_bins
  out[10] = fast_slots
  (args,out,widths)
}

///|
fn alpha_layout_fact(ws : Array[String]) -> @tactics.Tactic raise {
  get_fact("enc_alpha_layout",["(nl : Num)","(nd : Num)",alpha_address]+ws,
    tac=seq([arw([@lists.thm("LENGTH_MAP")]),@int.asm_arith_tac]))
}

///|
fn alpha_part(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm],k : Int) -> BoundBody raise {
  let name = if k==3 {"prepare_header"} else {"validate_and_assign_codes"}
  let target = pick(funcs,name)
  let bounds = [86,97,105,113,120]
  let code = std_ops("try_dynamic")[bounds[k]:bounds[k+1]].to_owned()
  let (args,out,widths) = alpha_parts(k)
  let body = alpha_template(k,funcs[0].scope)
  let base = get_fact("enc_dest",[wp,"327744"])
  let flat = @equal.gsym(@lists.thm("APPEND_ASSOC"))
  let regions = if k==3 {
    let split = at("arr_split",[alpha_address,alpha_front(alpha_words),alpha_words[7]])
    seq([alpha_layout_fact(alpha_words),@tactics.assume_tac(split),both([flat])])
  } else {
    seq([get_fact("enc_dest",[std_tree_ptr,alpha_pos[k].to_string()]),get_fact("enc_dest",[std_tree_ptr,"6144"]),
      @tactics.strip_assume_tac(@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(at("enc_width_image",[alpha_words[alpha_at[k]]])))])
  }
  let norms = [flat,@class.thm("ETA_AX"),@lists.thm("LENGTH_MAP"),thm("enc_depth"),@wasm.thm("wasm_bool"),
    arith("!(15 == 7)"),arith("64+6144 == 6208"),@equal.gsym(@arith.thm("ADD_ASSOC"))]+star_rules()
  let close = if k==3 {
    seq([have("val(\{wp})+332432 <= 4294967296",@int.asm_arith_tac),base,regions,take_star(),arw(norms),calc(),arw(star_rules())])
  } else {
    seq([base,regions,take_star(),arw(norms),calc(),arw(star_rules()),strip(),arw([]),@int.asm_arith_tac])
  }
  let reject = seq([return_value(),exs([alpha_concat(alpha_group(out))]),alpha_layout_fact(out),close])
  let sizes = if k==3 {@tactics.all_tac} else {
    seq([both([@lists.thm("LENGTH_MAP")]),
      @tactics.undisch_then(tm("LENGTH(\{alpha_words[alpha_at[k]]}) == \{alpha_n[k]}"),t=>seq([both([t]),@tactics.assume_tac(t)]))])
  }
  let pass = seq([exs(out+widths),both([thm("wasm_bool_zero")]),@tactics.try_tac(@logic.split_conjs()),
    @tactics.try_tac(@tactics.first_x_assum(t=>{
      let (p,_) = @basics.dest_imp(@kernel.concl(t))
      if @basics.aconv(p,tm("!(\{as_word("rc")} == word(0))")) {
        seq([@tactics.mp_tac(t),@tactics.thenl(@tactics.ants_tac,@list.List([arw([]),@tactics.disch_then(@tactics.strip_assume_tac)]))])
      } else {@tactics.no_tac}
    })),sizes,close])
  let parts = cuts(funcs,specs,body,"alpha_\{k}",code,[(target.ordinal,args)],_=>alpha_regs(k+1),_=>[],
    [[close],[reject,pass]],{},rules=build_call_rules())
  let proof : ArmPart = {body,steps:parts,hidden:[]}
  proof.priced(funcs,specs).hide(alpha_names_at(k))
}

///|
fn alpha_begin() -> @tactics.Tactic raise {
  let layout = tree_layout("alphabets",[384,672,704,723,1152,1172,1536,1552,1568])
  layout.rule()
  let raw = layout.arrays
  let ws = [raw[0],"take((nl : Num),\{raw[1]})","drop((nl : Num),\{raw[1]})",
    "take((nd : Num),\{raw[2]})","drop((nd : Num),\{raw[2]})"]+raw[3:].to_owned()
  let splits = [thm("enc_build_join"),thm("length_drop")]
  let left = seq([get_fact("enc_scratch_alphabets",[alpha_address,std_scratch0],tac=arw([])),
    @tactics.first_x_assum(t=>{
      if @logic.head_name(@equal.lhs(@kernel.concl(t))) == "arr" {@tactics.all_tac} else {@tactics.no_tac}
    }),
    have("(nl : Num) <= LENGTH(\{raw[1]}) && (nd : Num) <= LENGTH(\{raw[2]})",@int.asm_arith_tac),
    @logic.split_conjs(),have(alpha_sizes(ws),asimp([thm("length_take"),thm("length_drop")]))])
  let eq = @simp.pure_rewrite_rule(ths(splits))(at("enc_alpha_layout",["(nl : Num)","(nd : Num)",alpha_address]+ws))
  let order = at("enc_alpha_order",[ws[0],"drop(384,\{std_scratch0})"])
  seq([strip(),exs(ws),left,@logic.split_conjs(),
    @tactics.mp_tac(order),rw([thm("enc_build_join")]),arw([]),@tactics.disch_tac,
    @tactics.mp_tac(eq),@tactics.thenl(@tactics.ants_tac,@list.List([arw(splits),@tactics.disch_then(@tactics.strip_assume_tac)])),
    take_star(),arw(star_rules()),calc(),rw(star_rules())])
}

///|
fn alpha_link(funcs : Array[FunctionSpec],specs : Array[@kernel.Thm],module_th : @kernel.Thm) -> Unit raise {
  alpha_layout()
  let entry = alpha_begin()
  let mut body = alpha_part(funcs,specs,0)
  for k=1;k<=3;k=k+1 {
    body = body.then_(alpha_part(funcs,specs,k))
  }
  let ops = std_ops("try_dynamic")
  let code = @logic.triple_l_terms(@kernel.concl(body.safe)).1
  let slice = @lists.mk_list(@list.List(ops[86:120].to_owned()),@kernel.type_of(ops[0]))
  assert_true(@basics.aconv(code,slice))
  let ok = @bool.spec_all(module_th)
  let table = @kernel.assume_rule(@basics.dest_imp(@kernel.concl(ok)).0)
  let term = (body.bound)(table,@bool.mp(ok,table))
  let raw : Fragment = {safe:body.safe,term}
  let names = offer_names(8)[1:].to_owned()
  let end_ = alpha_state(4,true).replace_all(old=state_lambda,new=state_lambda+names.map(v=>"∃ \{v}, ").join(""))
  let close = seq([gen(),@tactics.disch_tac,exs(names.map(v=>"(\{v})")),@tactics.first_assum(t=>@tactics.accept_tac(t))])
  let proof = raw.pre(tm(offer_state(8,false)),entry).post(end_,close).hide(offer_names(8))
  @logic.record("enc_try_alphabets",@bool.gen_all(proof.safe),kind="theorem")
  @logic.record("enc_try_alphabets_bound",@bool.gen_all(@bool.disch(@kernel.concl(table),proof.term)),kind="theorem")
}

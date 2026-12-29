// State shared by the final three calls of try_dynamic. All table
// lengths now come from the accepted alphabets. The two gaps contain
// the unused tails of the literal and distance tables.

///|
let quote_gap : Array[String] = [alpha_words[2],alpha_words[4]]

///|
let quote_front = "(frontws : \{word_list})"

///|
let quote_end = "(endws : \{word_list})"

///|
let quote_bits = "(3*\{check_nc}+17+\{stream_total})"

///|
let quote_count = "LENGTH(\{fast_ts})"

///|
let quote_rate = "(\{quote_bits}+EL(256,\{alpha_ll})+enc_dynamic_cost(\{quote_count},\{candidate_tape},\{alpha_ll},\{alpha_dl}))"

///|
let quote_bill : String = std_bill.replace_all(old=std_rate,new=quote_rate)

///|
let quote_room : String = std_room.replace_all(old=std_rate,new=quote_rate)

///|
let quote_price = "FST(\{quote_bill})"

///|
let quote_ok : String = "enc_covered(\{quote_count},\{candidate_tape},\{alpha_ll},\{alpha_dl}) && 29 <= \{quote_rate} && "+
  "\{quote_rate} <= 2097152 && standard_type(true,\{wire_bits},\{chunk},enc_price(\{fast_ts}),\{quote_rate}) == 2 && "+
  "0 < \{quote_price} && \{quote_price} < 2147483648"

///|
let quote_types : Array[String] = candidate_vars+["ll","dl","cl","nc","nr","frontws"].map(typed)+
  [alpha_types[2],alpha_types[4],typed("runsw"),typed("endws")]

///|
fn quote_names(k : Int) -> Array[String] {
  if k==0 {quote_types+[typed("fields0")]} else {quote_types+["ws : \{word_list}","total : Num","fields : \{fast_fields_ty}"]}
}

///|
fn quote_hdr(ws : String) -> String {
  alpha_header(ws).replace_all(old="(nl : Num)",new="LENGTH(\{alpha_ll})").replace_all(old="(nd : Num)",new="LENGTH(\{alpha_dl})")
}

///|
fn quote_shape(ws : String) -> String {
  "LENGTH(\{quote_front}) == 383 && LENGTH(\{quote_gap[0]}) == 288-LENGTH(\{alpha_ll}) && "+
    "LENGTH(\{quote_gap[1]}) == 32-LENGTH(\{alpha_dl}) && LENGTH(\{check_proposed}) == 429 && LENGTH(\{ws}) == 384 && LENGTH(\{quote_end}) == 6656"
}

///|
fn quote_req(ws : String) -> String {
  [std_ready,candidate_scan,alpha_valid,tariff_trees(),record_cl,quote_shape(ws),
    "4 <= \{check_nc} && nc <= 19 && 1 <= \{check_nr} && nr <= \{repeat_size}",quote_hdr(ws)].join(" && ")
}

///|
fn quote_facts(k : Int) -> String {
  let facts = [quote_req(if k==0 {check_initial} else {check_ws})]
  if k>=1 {facts.push("\{stream_total} <= 14*\{check_nr} && \{check_output}")}
  if k>=2 {facts.push(quote_ok)}
  if k>=3 {facts.push(quote_room)}
  facts.join(" && ")
}

///|
fn quote_scratch(ws : String) -> String {
  "CONS(\{candidate_price},"+alpha_concat([quote_front,"APPEND(\{tariff_ll},\{quote_gap[0]})",
    "APPEND(\{tariff_dl},\{quote_gap[1]})",check_cl,check_proposed,ws,quote_end])+")"
}

///|
fn quote_arrays(ws : String) -> Array[String] {
  let a = "val(\{wp})"
  let offsets = ["327748","329280","329280+4*LENGTH(\{alpha_ll})","330432","330432+4*LENGTH(\{alpha_dl})","330560","330636","332352","333888"]
  let words = [quote_front,tariff_ll,quote_gap[0],tariff_dl,quote_gap[1],check_cl,check_proposed,ws,quote_end]
  [cell("work",327744,candidate_price)]+words.mapi((i,v)=>"arr(\{a}+\{offsets[i]},\{v})")
}

///|
fn quote_keep() -> Array[String] {
  controls(block_old)+fast_spans+[output(wire_bytes),"arr(val(\{wp})+64,\{candidate_tape})","arr(val(\{block_heads_ptr}),\{fast_slots})"]
}

///|
fn quote_regs(k : Int) -> Array[String] {
  let regs = alpha_regs(4)
  for i,p in std_try_spec().params {regs[i]=p}
  regs[7]="word(LENGTH(\{alpha_ll}))"
  regs[8]="word(LENGTH(\{alpha_dl}))"
  if k>=1 {regs[17]="word(\{stream_total})"}
  if k>=2 {regs[16]="word(\{quote_price})"}
  regs
}

///|
fn quote_state(k : Int,hidden : Bool) -> String {
  let parts = quote_keep()+quote_arrays(if k==0 {check_initial} else {check_ws})
  let open_ = join_state(quote_regs(k),quote_facts(k),stars(parts,frame))
  if hidden {check_hide(open_,quote_names(k))} else {open_}
}

///|
fn quote_layout() -> Unit raise {
  let a = @arith.thm
  let l = @lists.thm
  let args = (["work","ll","dl","cl","frontws","runsw","endws"].map(typed)+["ts : \{token_list}",alpha_types[2],alpha_types[4],"ws : \{word_list}"]).map(v=>"∀ \{v}, ").join("")
  let parts = quote_arrays(check_ws)
  let s = quote_scratch(check_ws)
  let prefix = alpha_words[0]
  let _ = lemma("enc_quote_head","∀ work : Word[32], ∀ prefixw : \{word_list}, LENGTH(prefixw) == 384 → "+
    "LENGTH(TL(prefixw)) == 383 && arr(val(work)+327744,prefixw) == star(pts(val(work)+327744,serialise_i32(HD(prefixw))),arr(val(work)+327748,TL(prefixw)))",
    seq([gen(),@tactics.struct_cases_tac(@bool.ispec(tm(prefix),l("list_CASES"))),rw([l("LENGTH"),l("TL"),l("HD"),thm("arr_cons"),
      arith("∀ i : Num, i+327744+4 == i+327748")]),@int.arith_tac]))
  let lengths = [arith("∀ n : Num, n <= 286 → n+(288-n) == 288"),arith("∀ n : Num, n <= 30 → n+(32-n) == 32")]
  let _ = lemma("enc_quote_layout",args+"LENGTH(\{alpha_ll}) <= 286 && LENGTH(\{alpha_dl}) <= 30 && LENGTH(\{alpha_cl}) == 19 && "+
    quote_shape(check_ws)+" → LENGTH(\{s}) == 8192 && arr(val(\{wp})+327744,\{s}) == \{stars(parts[:9].to_owned(),parts[9])}",
    seq([strip(),asimp([thm("arr_cons"),thm("arr_split"),thm("enc_book_size"),l("LENGTH"),l("LENGTH_APPEND"),
      @equal.gsym(a("ADD_ASSOC"))]+lengths),calc(),arw(star_rules()+[arith("∀ x : Num, 327744+(4+x) == 327748+x"),arith("∀ x : Num, 327748+(1532+x) == 329280+x"),
        arith("∀ x : Num, 327748+(1532+(1152+x)) == 330432+x"),arith("∀ x : Num, 329280+(1152+x) == 330432+x")])]))
  let _ = lemma("enc_quote_preserved","∀ ll : List[Num], ∀ dl : List[Num], ∀ cl : List[Num], ∀ nc : Num, ∀ ws : \{word_list}, ∀ fields0 : \{word_list}, "+
    "(\{check_keep}) && \{quote_hdr(check_initial)} → \{quote_hdr(check_ws)}",
    seq([strip(),have("0 <= \{check_nc}",@int.arith_tac),asimp([]),strip(),
      @tactics.first_x_assum(h=>@tactics.mp_tac(@bool.spec(tm(width_i),h))),
      @class.asm_cases_tac(tm("\{width_i} < \{check_nc}")),
      arw([]),@tactics.try_tac(have("\{width_i}+1 <= \{check_nc}",solve(@int.asm_arith_tac))),asimp([])]))
  let _ = lemma("enc_quote_size","∀ stop : Bool, ∀ rembits : Num, ∀ inputsize : Num, ∀ rate : Num, ∀ fixedbits : Num, "+
    "rembits < 8 && 29 <= rate && rate <= 2097152 && standard_type(true,rembits,inputsize,(fixedbits : Num),rate) == 2 → "+
    "0 < FST(fast_cost(stop,rembits,inputsize,rate)) && FST(fast_cost(stop,rembits,inputsize,rate)) < 2147483648",
    seq([rw([thm("standard_dynamic_choice")]),strip(),@class.bool_cases_tac(tm(fast_stop)),arw([thm("fast_cost"),thm("fast_use_fixed"),@pair.thm("FST")]),@int.asm_arith_tac]))
}

///|
fn quote_begin() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let ws = alpha_words
  let v = "∀ vs : List[Value], ∀ lc : List[Value], ∀ gs : List[Value], ∀ ms : Num, ∀ h : \{heap}, "
  let qs = [fast_ts,fast_pool,fast_slots,alpha_ll,alpha_dl,alpha_cl,check_nc,check_nr,"TL(\{ws[0]})",
    ws[2],ws[4],ws[6],alpha_concat(ws[9:].to_owned()),"APPEND(\{ws[7]},\{ws[8]})"]
  let vars = std_try_spec().binders().map(t=>"∀ \{t}, ").join("")
  let facts = [alpha_ll,alpha_dl,alpha_cl].mapi((k,ls)=>{
    let region_ = ws[[1,3,5][k]]
    seq([get_fact("enc_book_unique",[ls,region_],tac=arw([])),
      @tactics.pop_assum(t=>@tactics.assume_tac(@equal.gsym(t)))])
  })
  let _ = lemma("enc_quote_eob","∀ ll : List[Num], valid_litlen_tree(ll) → !(EL(256,ll) == 0)",
    seq([rw([thm("valid_litlen_tree")]),strip(),arw([])]))
  let hdr = "APPEND(\{ws[7]},\{ws[8]})"
  let _ = lemma("enc_quote_header","∀ nl : Num, ∀ nd : Num, ∀ nc : Num, ∀ cl : List[Num], ∀ headerw : \{word_list}, ∀ paddingw : \{word_list}, "+
    "LENGTH(\{ws[7]}) == 20 && \{alpha_header(ws[7])} → \{alpha_header(hdr)}",
    seq([gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),arw([l("EL_APPEND"),arith("0 < 20")]),
      gen(),@tactics.disch_tac,have("\{width_i}+1 < 20",@int.asm_arith_tac),asimp([])]))
  let norm = [thm("arr_split"),l("LENGTH_APPEND"),l("LENGTH_MAP"),@equal.gsym(a("ADD_ASSOC")),
    arith("∀ x : Num, 327744+(1536+x) == 329280+x"),arith("∀ x : Num, 327744+(2688+x) == 330432+x")]+star_rules()
  let _ = lemma("enc_quote_start",vars+v+"(\{candidate_state()})(vs,lc,gs,ms,h) → (\{quote_state(0,true)})(vs,lc,gs,ms,h)",
    seq([@logic.beta_goal(),strip(),exs(qs),get_fact("enc_quote_eob",[alpha_ll],tac=arw([])),
      get_fact("enc_quote_header",["(nl : Num)","(nd : Num)",check_nc,alpha_cl,ws[7],ws[8]],tac=arw([])),
      get_fact("enc_dest",[wp,"327744"]),get_fact("enc_dest",[wp,"64"]),
      get_fact("enc_quote_head",[wp,ws[0]],tac=arw([])),seq(facts),take_star(),arw(norm),calc(),arw(star_rules()),strip(),arw([]),@int.asm_arith_tac]))
}

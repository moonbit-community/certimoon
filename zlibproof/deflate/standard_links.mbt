// During the scan the link table is just a byte array. A probe makes
// no assumption about the halfword it reads, even after seeding.

///|
let chain_ptr = "(prev : Word[32])"

///|
let chain_data = "(data : \{bs})"

///|
let chain_mem = "pts(val(\{chain_ptr}),\{chain_data})"

///|
let chain_bounds = "val(\{chain_ptr})+131072 <= 4294967296 && LENGTH(\{chain_data}) == 131072"

///|
fn chain_access() -> Unit raise {
  let v = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let x = "(x : Word[32])"
  let j = "(j : Word[32])"
  let i = "val(\{j})"
  let piece = "take(2,drop(\{i},\{chain_data}))"
  let addr = "word_add(\{chain_ptr},\{j})"
  let bytes = "APPEND(take(\{i},\{chain_data}),APPEND(store_le16(val(\{x})),drop(2,drop(\{i},data))))"
  def("enc_set_link","enc_set_link(\{chain_data},\{j},\{x}) == \{bytes}")
  let view = (ds : String)=>region(stars(["pts(val(\{chain_ptr}),\{ds})"],frame))
  let _ = lemma("enc_set_link_size","∀ data : \{bs}, ∀ j : Word[32], ∀ x : Word[32], "+
    "val(j)+2 <= LENGTH(data) → LENGTH(enc_set_link(data,j,x)) == LENGTH(data)",
    seq([strip(),have("\{i} <= LENGTH(\{chain_data})",@int.asm_arith_tac),
      asimp([thm("enc_set_link"),thm("length_take"),thm("length_drop"),@lists.thm("LENGTH_APPEND"),thm("enc_le16_length")]),
      @int.asm_arith_tac]))
  let _ = lemma("enc_set_link_store","∀ v : List[Value], ∀ l : List[Value], ∀ prev : Word[32], ∀ data : \{bs}, "+
    "∀ fp : \{rty}, ∀ j : Word[32], ∀ x : Word[32], "+
    "val(prev)+LENGTH(data) <= 4294967296 && val(j)+2 <= LENGTH(data) → "+
    "sl_triple(st(APPEND(v,\{values([addr,x])}),l,\{view(chain_data)}),[Store(T_i32,SOME(Tp_i16),0,0)],"+
    "st(v,l,\{view("enc_set_link(data,j,x)")}))",
    seq([strip(),@tactics.mp_tac(at("enc_store16_split",[v,lc,"val(\{chain_ptr})","take(\{i},\{chain_data})",piece,
      "drop(2,drop(\{i},\{chain_data}))","(fp : \{rty})",addr,"0","0",x])),
      have("\{i} <= LENGTH(\{chain_data}) && val(\{chain_ptr})+\{i} < 4294967296",@int.asm_arith_tac),@logic.split_conjs(),
      asimp([thm("enc_set_link"),thm("val_add_nowrap"),thm("bulk_join"),thm("length_take"),thm("bulk_slice_length"),@arith.thm("ADD_CLAUSES")])]))
  for write in [false,true] {
    let keep = if write {fast_spans+[heads_view(fast_slots)]} else {fast_spans}
    let args = [v,lc,chain_ptr,chain_data,region(stars(keep,frame)),j]
    let base = @equal.beta_rule(if write {at("enc_set_link_store",args+[x])} else {at("enc_load16",args+["0"])})
    let focus = @equal.once_depth_conv(@logic.focus_region(keep.length()))
    let mut rotated = base
    for _ in keep { rotated = @equal.conv_rule(@equal.rand_conv(@equal.thenc(@equal.rator_conv(focus),@equal.rand_conv(focus))),rotated) }
    @logic.record(if write {"enc_chain_store"} else {"enc_chain_load"},@bool.gen_all(@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(rotated)))
  }
  let swap = (name : String,rule : String,eq : String)=>{
    let sym = @words.word_rule(tm(eq))
    @logic.record(name,@bool.gen_all(@equal.subs(ths([sym]),@bool.spec_all(thm(rule)))))
  }
  swap("enc_chain_first","enc_window_load","word_add(\{j},\{hp}) == word_add(hp,j)")
  swap("enc_chain_filter","enc_src_load","word_add(word_add(\{src},(i : Word[32])),(k : Word[32])) == word_add(k,word_add(src,i))")
  let _ = lemma("enc_chain_index","∀ i : Num, i < 65536 → val(word_jshl((word(i) : Word[32]),word(1)))+2 <= 131072",
    seq([strip(),rw([@bool.mp(at("enc_shl",["1","(i : Num)"]),arith("1 < 32"))]),calc(),val_words_tac(),@int.asm_arith_tac]))
}

///|
fn chain_ops() -> Array[@kernel.Term] raise {
  std_ops("standard_scan")
}

///|
fn chain_body(op : @kernel.Term) -> Array[@kernel.Term] raise {
  @basics.dest_list(@basics.strip_comb(op).1.to_array()[1]).to_array()
}

///|
fn chain_cursor() -> Array[@kernel.Term] raise {
  chain_body(@basics.dest_list(@kernel.rand(chain_ops()[20])).to_array()[4])
}

///|
fn chain_probes() -> Array[@kernel.Term] raise {
  let (_,body,_) = split_loop(@kernel.rand(chain_body(chain_cursor()[2])[0]))
  chain_body(@basics.dest_list(body).to_array()[0])
}

///|
fn chain_registers() -> Array[String] {
  let lc = Array::makei(30,j=>"v\{j}")
  lc[0] = "hp"
  lc[1] = "word(LENGTH(hist))"
  lc[2] = "src"
  lc[3] = "word(LENGTH(xs))"
  lc
}

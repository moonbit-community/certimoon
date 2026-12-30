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
  // 32-bit unaligned loads from hist and src for fast trigram seeding and 4-byte match extension.
  let old = "(old : \{bs})"
  let base = "(a : Num)"
  let ys = "(ys : \{bs})"
  let zs = "(zs : \{bs})"
  let k = "(k : Word[32])"
  let al = "(al : Num)"
  let state32 = "(vs0 : List[Value]) => (ls : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "+
    "vs0 == \{v} && ls == \{lc} && star(star(pts(\{base},\{ys}),pts(a+LENGTH(ys)+4,\{zs})),\{frame},h)"
  let before32 = region(stars(["pts(a,APPEND(ys,APPEND(old,zs)))"],frame))
  let focus32 = lemma("enc_word32_focus","∀ a : Num, ∀ ys : \{bs}, ∀ old : \{bs}, ∀ zs : \{bs}, LENGTH(old) == 4 → "+
    "pts(a,APPEND(ys,APPEND(old,zs))) == star(pts(a+LENGTH(ys),old),star(pts(a,ys),pts(a+LENGTH(ys)+4,zs)))",
    seq([strip(),arw([thm("pts_split"),thm("star_left_comm")])]))
  let rule32 = at("sl_load_i32",[state32,k,al,"0",old])
  let part32 = @basics.strip_comb(@basics.dest_imp(@kernel.concl(rule32)).1).1.to_array()
  let entail32 = seq([gen(),rw([thm("st"),thm("star_pure_r"),@class.thm("ETA_AX")]),strip(),subst_vars(),
    @tactics.try_tac(exs([v])),@tactics.mp_tac(specialize(focus32,[base,ys,old,zs])),arw([]),@tactics.disch_tac,
    take_star(),arw([@arith.thm("ADD_CLAUSES"),thm("star_assoc"),thm("star_pure_r"),@class.thm("ETA_AX")])])
  let _ = lemma("enc_load32_split","∀ v : List[Value], ∀ l : List[Value], ∀ a : Num, ∀ ys : \{bs}, ∀ old : \{bs}, ∀ zs : \{bs}, "+
    "∀ fp : \{rty}, ∀ k : Word[32], ∀ al : Num, LENGTH(old) == 4 && val(k) == a+LENGTH(ys) → "+
    "sl_triple(st(APPEND(v,\{values(["k"])}),l,\{before32}),[Load(T_i32,NONE,al,0)],"+
    "st(APPEND(v,\{values(["deserialise_i32(old)"])}),l,\{before32}))",
    seq([strip(),@tactics.match_mp_tac(thm("sl_conseq")),@tactics.exists_tac(part32[0]),@tactics.exists_tac(part32[2]),
      @tactics.repeat_tac(@tactics.conj_tac),@tactics.first(@list.List([solve(seq([@tactics.match_mp_tac(rule32),arw([@arith.thm("ADD_CLAUSES")])])),entail32]))]))
  let piece4 = "take(4,drop(\{i},\{xs}))"
  let sview = region(stars(["pts(val(\{src}),\{xs})"],frame))
  let _ = lemma("enc_load32","∀ v : List[Value], ∀ l : List[Value], ∀ src : Word[32], ∀ xs : \{bs}, "+
    "∀ fp : \{rty}, ∀ j : Word[32], ∀ al : Num, val(src)+LENGTH(xs) <= 4294967296 && val(j)+4 <= LENGTH(xs) → "+
    "sl_triple(st(APPEND(v,\{values(["word_add(src,j)"])}),l,\{sview}),[Load(T_i32,NONE,al,0)],"+
    "st(APPEND(v,\{values(["deserialise_i32(\{piece4})"])}),l,\{sview}))",
    seq([strip(),@tactics.mp_tac(at("enc_load32_split",[v,lc,"val(\{src})","take(\{i},\{xs})",piece4,
      "drop(4,drop(\{i},\{xs}))","(fp : \{rty})","word_add(\{src},\{j})",al])),
      have("\{i} <= \{chunk} && val(\{src})+\{i} < 4294967296",@int.asm_arith_tac),@logic.split_conjs(),
      asimp([thm("val_add_nowrap"),thm("bulk_join"),thm("length_take"),thm("bulk_slice_length")])]))
  let w = @words.thm
  let hload = @equal.beta_rule(at("enc_load32",[v,lc,hp,fast_hist,region(stars(["pts(val(\{src}),\{xs})"],frame)),j,al]))
  @logic.record("enc_hist_load32",@bool.gen_all(@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(hload)))
  let sload_raw = @equal.beta_rule(at("enc_load32",[v,lc,src,xs,region(stars(["pts(val(\{hp}),\{fast_hist})"],frame)),j,al]))
  let focus1 = @equal.once_depth_conv(@logic.focus_region(1))
  let sload = @equal.conv_rule(@equal.rand_conv(@equal.thenc(@equal.rator_conv(focus1),@equal.rand_conv(focus1))),sload_raw)
  @logic.record("enc_src_load32",@bool.gen_all(@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(sload)))
  let sload_k_raw = @equal.beta_rule(at("enc_load32",[v,lc,src,xs,region(stars(["pts(val(\{hp}),\{fast_hist})"],frame)),"word_add((i : Word[32]),(k : Word[32]))",al]))
  let sload_k = @equal.conv_rule(@equal.rand_conv(@equal.thenc(@equal.rator_conv(focus1),@equal.rand_conv(focus1))),sload_k_raw)
  let comm_k = @words.word_rule(tm("word_add(\{src},word_add((i : Word[32]),(k : Word[32]))) == word_add(k,word_add(src,i))"))
  @logic.record("enc_src_load32_k",@bool.gen_all(@equal.subs(ths([comm_k]),@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(sload_k))))
  let win_view = region(stars(fast_spans,frame))
  let q_ptr = "if (from : Num) < LENGTH(hist) { word_add(hp,word(from)) } else { word_add(src,word_sub(word(from),word(LENGTH(hist)))) }"
  let w_comm_h = @words.word_rule(tm("word_add((k : Word[32]),word_add(\{hp},(word((from : Num)) : Word[32]))) == word_add(hp,word_add(word(from),k))"))
  let w_comm_s = @words.word_rule(tm("word_add((k : Word[32]),word_add(\{src},word_sub((word((from : Num)) : Word[32]),word(LENGTH(\{fast_hist}))))) == word_add(src,word_add(word_sub(word(from),word(LENGTH(hist))),k))"))
  let _ = lemma("enc_window_load32","∀ v : List[Value], ∀ l : List[Value], "+fast_span_vars+
    "∀ fp : \{rty}, ∀ from : Num, ∀ k : Word[32], ∀ al : Num, "+
    "\{fast_bounds} && (LENGTH(hist) <= from || from+val(k)+4 <= LENGTH(hist)) && from+val(k)+4 <= LENGTH(hist)+LENGTH(xs) → "+
    "sl_triple(st(APPEND(v,\{values(["word_add(k,\{q_ptr})"])}),l,\{win_view}),[Load(T_i32,NONE,al,0)],"+
    "st(APPEND(v,\{values(["deserialise_i32(take(4,drop(val(k)+from,APPEND(hist,xs))))"])}),l,\{win_view}))",
    seq([strip(),@tactics.thenl(@class.asm_cases_tac(tm("(from : Num) < LENGTH(\{fast_hist})")),@list.List([
      seq([
        arw([]),
        @tactics.subst1_tac(w_comm_h),
        have("val(word_add((word((from : Num)) : Word[32]),(k : Word[32]))) == from+val(k)",
          seq([@tactics.mp_tac(at("val_add_nowrap",["(word((from : Num)) : Word[32])","(k : Word[32])"])),
            val_words_tac(),arw([]),@int.asm_arith_tac])),
        have("take(4,drop(val((k : Word[32]))+(from : Num),APPEND(\{fast_hist},\{xs}))) == take(4,drop(from+val(k),hist))",
          seq([have("(val((k : Word[32]))+(from : Num))+4 <= LENGTH(APPEND(\{fast_hist},\{xs})) && (from+val(k))+4 <= LENGTH(hist)",
              seq([rw([@lists.thm("LENGTH_APPEND")]),@int.asm_arith_tac])),
            @logic.split_conjs(),
            @simp.pure_once_rewrite_tac(ths([@lists.thm("LIST_EQ")])),
            @tactics.thenl(@tactics.conj_tac,@list.List([
              asimp([thm("bulk_slice_length")]),
              seq([@tactics.x_gen_tac(tm("(x : Num)")),asimp([thm("bulk_slice_length")]),strip(),
                have("val((k : Word[32]))+(from : Num) <= LENGTH(APPEND(\{fast_hist},\{xs})) && from+val(k) <= LENGTH(hist)",
                  seq([rw([@lists.thm("LENGTH_APPEND")]),@int.asm_arith_tac])),
                @logic.split_conjs(),
                have("4 <= LENGTH(drop(val((k : Word[32]))+(from : Num),APPEND(\{fast_hist},\{xs}))) && 4 <= LENGTH(drop(from+val(k),hist)) && (val(k)+from)+(x : Num) < LENGTH(APPEND(hist,xs)) && (from+val(k))+x < LENGTH(hist)",
                  seq([asimp([thm("length_drop"),@lists.thm("LENGTH_APPEND")]),@int.asm_arith_tac])),
                @logic.split_conjs(),
                asimp([thm("el_take"),thm("el_drop"),@lists.thm("EL_APPEND")]),
                have("(val((k : Word[32]))+(from : Num))+(x : Num) == (from+val(k))+x && (val(k)+from)+x < LENGTH(\{fast_hist})",@int.asm_arith_tac),
                arw([])]),
            ]))])),
        @tactics.pop_assum(teq=>@tactics.pop_assum(veq=>seq([
          rw([teq]),
          @tactics.subst1_tac(@equal.sym(veq)),
          @tactics.assume_tac(veq),
          @tactics.match_mp_tac(thm("enc_hist_load32")),
          arw([]),@int.asm_arith_tac,
        ]))),
      ]),
      seq([
        arw([]),
        @tactics.subst1_tac(w_comm_s),
        have("val(word_sub((word((from : Num)) : Word[32]),word(LENGTH(\{fast_hist})))) == from-LENGTH(hist)",
          seq([@tactics.mp_tac(at("enc_sub",["(from : Num)","LENGTH(\{fast_hist})"])),
            @tactics.thenl(@tactics.ants_tac,@list.List([@int.asm_arith_tac,seq([@tactics.disch_tac,arw([]),val_words_tac()])]))])),
        have("val(word_add(word_sub((word((from : Num)) : Word[32]),word(LENGTH(\{fast_hist}))),(k : Word[32]))) == from-LENGTH(hist)+val(k)",
          seq([@tactics.mp_tac(at("val_add_nowrap",["word_sub((word((from : Num)) : Word[32]),word(LENGTH(\{fast_hist})))","(k : Word[32])"])),
            arw([]),@int.asm_arith_tac])),
        have("take(4,drop(val((k : Word[32]))+(from : Num),APPEND(\{fast_hist},\{xs}))) == take(4,drop(from-LENGTH(hist)+val(k),xs))",
          seq([have("(val((k : Word[32]))+(from : Num))+4 <= LENGTH(APPEND(\{fast_hist},\{xs})) && (from-LENGTH(hist)+val(k))+4 <= LENGTH(xs)",
              seq([rw([@lists.thm("LENGTH_APPEND")]),@int.asm_arith_tac])),
            @logic.split_conjs(),
            @simp.pure_once_rewrite_tac(ths([@lists.thm("LIST_EQ")])),
            @tactics.thenl(@tactics.conj_tac,@list.List([
              asimp([thm("bulk_slice_length")]),
              seq([@tactics.x_gen_tac(tm("(x : Num)")),asimp([thm("bulk_slice_length")]),strip(),
                have("val((k : Word[32]))+(from : Num) <= LENGTH(APPEND(\{fast_hist},\{xs})) && from-LENGTH(hist)+val(k) <= LENGTH(xs)",
                  seq([rw([@lists.thm("LENGTH_APPEND")]),@int.asm_arith_tac])),
                @logic.split_conjs(),
                have("4 <= LENGTH(drop(val((k : Word[32]))+(from : Num),APPEND(\{fast_hist},\{xs}))) && 4 <= LENGTH(drop(from-LENGTH(hist)+val(k),xs)) && (val(k)+from)+(x : Num) < LENGTH(APPEND(hist,xs)) && (from-LENGTH(hist)+val(k))+x < LENGTH(xs)",
                  seq([asimp([thm("length_drop"),@lists.thm("LENGTH_APPEND")]),@int.asm_arith_tac])),
                @logic.split_conjs(),
                asimp([thm("el_take"),thm("el_drop"),@lists.thm("EL_APPEND")]),
                have("!((val((k : Word[32]))+(from : Num))+(x : Num) < LENGTH(\{fast_hist})) && ((val(k)+from)+x)-LENGTH(hist) == (from-LENGTH(hist)+val(k))+x",@int.asm_arith_tac),
                arw([])]),
            ]))])),
        @tactics.pop_assum(teq=>@tactics.pop_assum(veq=>seq([
          rw([teq]),
          @tactics.subst1_tac(@equal.sym(veq)),
          @tactics.assume_tac(veq),
          @tactics.match_mp_tac(thm("enc_src_load32")),
          arw([]),@int.asm_arith_tac,
        ]))),
      ]),
    ]))]))
  let _ = lemma("enc_deserialise_i32_inj","∀ a : \{bs}, ∀ b : \{bs}, "+
    "LENGTH(a) == 4 && LENGTH(b) == 4 && deserialise_i32(a) == deserialise_i32(b) → a == b",
    seq([strip(),
      have("num_of_bytes((a : \{bs})) < 4294967296",
        seq([@tactics.mp_tac(at("num_of_bytes_length_bound",["(a : \{bs})"])),arw([]),calc(),strip(),arw([])])),
      have("num_of_bytes((b : \{bs})) < 4294967296",
        seq([@tactics.mp_tac(at("num_of_bytes_length_bound",["(b : \{bs})"])),arw([]),calc(),strip(),arw([])])),
      have("num_of_bytes((a : \{bs})) == num_of_bytes((b : \{bs}))",
        seq([@tactics.undisch_tac(tm("deserialise_i32((a : \{bs})) == deserialise_i32((b : \{bs}))")),
          rw([@wasm.thm("deserialise_i32"),@equal.gsym(w("VAL_EQ")),w("VAL_WORD"),w("DIMINDEX_32")]),
          calc(),asimp([@arith.thm("MOD_LT")]),strip(),arw([])])),
      @tactics.mp_tac(at("le_bytes_num_of_bytes",["(a : \{bs})"])),
      @tactics.mp_tac(at("le_bytes_num_of_bytes",["(b : \{bs})"])),
      @tactics.disch_then(hb=>@tactics.disch_then(ha=>seq([
        @tactics.subst1_tac(@equal.sym(ha)),
        @tactics.subst1_tac(@equal.sym(hb)),
        arw([]),
      ])))]))
  let _ = lemma("enc_matched_next4","∀ hist : \{bs}, ∀ xs : \{bs}, ∀ i : Num, ∀ from : Num, ∀ k : Num, "+
    "enc_matched(hist,xs,i,from,k) && k+from+4 <= LENGTH(hist)+LENGTH(xs) && i+k+4 <= LENGTH(xs) && "+
    "deserialise_i32(take(4,drop(k+from,APPEND(hist,xs)))) == deserialise_i32(take(4,drop(i+k,xs))) → "+
    "enc_matched(hist,xs,i,from,k+4)",
    seq([strip(),
      have("take(4,drop((k : Num)+(from : Num),APPEND(\{fast_hist},\{xs}))) == take(4,drop((i : Num)+k,xs))",
        seq([@tactics.match_mp_tac(thm("enc_deserialise_i32_inj")),
          have("((k : Num)+(from : Num))+4 <= LENGTH(APPEND(\{fast_hist},\{xs})) && ((i : Num)+k)+4 <= LENGTH(xs)",
            seq([rw([@lists.thm("LENGTH_APPEND")]),@int.asm_arith_tac])),
          @logic.split_conjs(),
          asimp([thm("bulk_slice_length")])])),
      @tactics.pop_assum(teq=>seq([
        rw([thm("enc_matched")]),strip(),
        @tactics.thenl(@class.asm_cases_tac(tm("(j : Num) < (k : Num)")),@list.List([
          seq([@tactics.undisch_tac(tm("enc_matched(\{fast_hist},\{xs},\{scan_i},(from : Num),(k : Num))")),
            rw([thm("enc_matched")]),@tactics.disch_then(u=>@tactics.match_mp_tac(u)),arw([])]),
          seq([
            have("(k : Num)+(from : Num) <= LENGTH(APPEND(\{fast_hist},\{xs})) && (i : Num)+k <= LENGTH(xs)",
              seq([rw([@lists.thm("LENGTH_APPEND")]),@int.asm_arith_tac])),
            @logic.split_conjs(),
            have("(j : Num)-(k : Num) < 4 && 4 <= LENGTH(drop(k+(from : Num),APPEND(\{fast_hist},\{xs}))) && 4 <= LENGTH(drop((i : Num)+k,xs)) && (k+from)+(j-k) < LENGTH(APPEND(hist,xs)) && (i+k)+(j-k) < LENGTH(xs) && (k+from)+(j-k) == j+from && (i+k)+(j-k) == i+j",
              seq([asimp([thm("length_drop"),@lists.thm("LENGTH_APPEND")]),@int.asm_arith_tac])),
            @logic.split_conjs(),
            have("EL((j : Num)-(k : Num),take(4,drop(k+(from : Num),APPEND(\{fast_hist},\{xs})))) == EL(j-k,take(4,drop((i : Num)+k,xs)))",
              rw([teq])),
            @tactics.pop_assum(u=>seq([@tactics.mp_tac(u),asimp([thm("el_take"),thm("el_drop")]),strip(),arw([])])),
          ]),
        ])),
      ]))]))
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

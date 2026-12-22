// Hash entries are arbitrary words. A window access needs a checked
// position and a bounded comparison length, with no collision invariant.

///|
fn fast_reads() -> Unit raise {
  let w = @words.thm
  let a = @arith.thm
  let hist = "(hist : \{bs})"
  let nh = "LENGTH(\{hist})"
  let j = "(j : Word[32])"
  let v = "(v : List[Value])"
  let l = "(l : List[Value])"
  let al = "(al : Num)"
  let view = region(stars(["pts(val(\{hp}),\{hist})","pts(val(\{src}),\{xs})"],frame))
  let read = (base : String,data : String,fr : String,index : String) => {
    @equal.beta_rule(at("st_load_byte_offset",[v,l,base,data,fr,index,al,"0"]))
  }
  let primary = read(hp,hist,region(stars(["pts(val(\{src}),\{xs})"],frame)),j)
  let secondary = (index : String)=>{
    let load = read(src,xs,region(stars(["pts(val(\{hp}),\{hist})"],frame)),index)
    let focus = @equal.once_depth_conv(@logic.focus_region(1))
    @equal.conv_rule(@equal.rand_conv(@equal.thenc(@equal.rator_conv(focus),@equal.rand_conv(focus))),load)
  }
  let simple = [a("ADD_CLAUSES"),@class.thm("ETA_AX")]
  let nested = secondary("word_add((i : Word[32]),(k : Word[32]))")
  @logic.record("enc_src_load",@bool.gen_all(@simp.rewrite_rule(ths(simple+[w("WORD_ADD_ASSOC")]))(nested)))
  let span = "LENGTH(hist) <= 32768 && LENGTH(xs) <= 32768 && val(hp)+LENGTH(hist) <= 4294967296 && val(src)+LENGTH(xs) <= 4294967296"
  let ptr = "if wasm_bool(word_ugt(word(LENGTH(hist)),j)) == word(0) { word_add(src,word_sub(j,word(LENGTH(hist)))) } else { word_add(j,hp) }"
  let byte = "word_zx(EL(val(j),APPEND(hist,xs)))"
  let _ = lemma("enc_window_load","∀ v : List[Value], ∀ l : List[Value], ∀ hp : Word[32], ∀ hist : \{bs}, "+
    "∀ src : Word[32], ∀ xs : \{bs}, ∀ fp : \{rty}, ∀ j : Word[32], ∀ al : Num, "+
    "\{span} && val(j) < LENGTH(hist)+LENGTH(xs) → "+
    "sl_triple(st(APPEND(v,\{values([ptr])}),l,\{view}),[Load(T_i32,SOME((Tp_i8,U)),al,0)],"+
    "st(APPEND(v,\{values([byte])}),l,\{view}))",
    seq([strip(),rw([thm("wasm_bool_zero"),thm("val_ugt"),@lists.thm("EL_APPEND"),
      arith("∀ a : Num, ∀ b : Num, (a > b) == (b < a)")]),val_words_tac(),
      @class.asm_cases_tac(tm("val(\{j}) < \{nh}")),arw([]),
      @tactics.first(@list.List([
        solve(seq([@tactics.mp_tac(primary),arw(simple+[w("WORD_ADD_SYM")])])),
        seq([have("val(word_sub(\{j},word(\{nh}))) == val(j)-LENGTH(hist)",seq([
          @tactics.mp_tac(at("enc_sub",["val(\{j})",nh])),
          @tactics.thenl(@tactics.ants_tac,@list.List([@int.asm_arith_tac,seq([
            rw([w("WORD_VAL")]),@tactics.disch_tac,arw([]),val_words_tac()])]))])),
          @tactics.mp_tac(secondary("word_sub(\{j},word(\{nh}))")),
          have("val(\{j})-\{nh} < \{chunk}",@int.asm_arith_tac),arw(simple)]),
      ]))]))
}

///|
fn fast_compare() -> Unit raise {
  let w = @words.thm
  let hist = "(hist : \{bs})"
  let nh = "LENGTH(\{hist})"
  let j = "(k : Num)+(from : Num)"
  let i = "(i : Num)+(k : Num)"
  let lc = Array::makei(37,j=>"v\{j}")
  lc[0] = "hp"
  lc[1] = "word(\{nh})"
  lc[2] = "src"
  lc[10] = "word_add(src,word(i))"
  lc[15] = "word(k)"
  lc[22] = "word(from)"
  let args = "∀ hp : Word[32], ∀ hist : \{bs}, ∀ src : Word[32], ∀ xs : \{bs}, "+
    "∀ i : Num, ∀ from : Num, ∀ k : Num, ∀ rp : \{sassn}, "+fast_regs(lc)
  let span = "\{nh} <= 32768 && \{chunk} <= 32768 && val(hp)+\{nh} <= 4294967296 && val(src)+\{chunk} <= 4294967296"
  let req = "\{span} && from < \{nh}+i && i+k < \{chunk}"
  let mem = stars(["pts(val(\{hp}),\{hist})","pts(val(\{src}),\{xs})"],frame)
  let before = join_state(lc,req,mem)
  lc[18] = "word(\{j})"
  lc[12] = "if \{j} < \{nh} { word_add(word(\{j}),hp) } else { word_add(src,word_sub(word(\{j}),word(\{nh}))) }"
  let test_ = "wasm_bool(!(EL(\{j},APPEND(\{hist},\{xs})) == EL(\{i},\{xs})))"
  let after = join_state(lc,req,mem).replace_all(old="vs == NIL",new="vs == \{values([test_])}")
  let eq = lemma("enc_zx_eq","∀ x : Word[8], ∀ y : Word[8], "+
    "(((word_zx(x) : Word[32]) == word_zx(y)) == (x == y))",
    seq([rw([@equal.gsym(w("VAL_EQ"))]),asimp([w("VAL_WORD_ZX"),w("DIMINDEX_8"),w("DIMINDEX_32"),arith("8 <= 32")])]))
  let basic = [@equal.gsym(w("WORD_ADD")),thm("val_ugt"),thm("wasm_bool_zero"),eq,
    arith("∀ x : Num, ∀ y : Num, (x > y) == (y < x)")]
  let addr = seq([rw(basic),val_words_tac(),arw([]),@int.asm_arith_tac])
  let done = seq([arw(basic),val_words_tac(),rw(basic),@class.cond_cases_tac,arw([])])
  let cmp = fragment("fast_compare",args,"rp",before,
    field_ops("local.get 15\nlocal.get 22\ni32.add\nlocal.tee 18",22),after,"labs",[addr,addr,done],
    rules=["enc_window_load","enc_src_load"]+store_rules)
  @logic.record("enc_fast_compare_bound",@bool.gen_all(@bool.disch_all(cmp.term)),kind="lemma")
}

///|
fn fast_span() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let lists = "∀ past : \{bs}, ∀ window : \{bs}, ∀ xs : \{bs}, ∀ tail : \{bs}, "
  let window = "(window : \{bs})"
  let past = "(past : \{bs})"
  let f = "(from : Num)"
  let j = "(j : Num)"
  let dist = "LENGTH(window)-from"
  let eq = "∀ j : Num, j < LENGTH(xs) → EL(j+from,APPEND(APPEND(window,xs),tail)) == EL(j,xs)"
  let _ = lemma("enc_slide_span",lists+"∀ from : Num, from < LENGTH(window) && \{dist} <= 32768 && (\{eq}) → "+
    "match_span(APPEND(past,window),xs,\{dist})",
    seq([rw([thm("match_span"),l("LENGTH_APPEND")]),strip(),
      @tactics.first(@list.List([solve(@int.asm_arith_tac),seq([
        @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.spec(tm(j),t))),
        have("\{j}+\{f} < LENGTH(APPEND(\{window},\{xs}))",seq([rw([l("LENGTH_APPEND")]),@int.asm_arith_tac])),
        have("!(LENGTH(\{past})+LENGTH(\{window})+\{j}-(LENGTH(window)-\{f}) < LENGTH(past)) && "+
          "LENGTH(past)+LENGTH(window)+j-(LENGTH(window)-from)-LENGTH(past) == j+from",@int.asm_arith_tac),
        @logic.split_conjs(),
        have("EL(\{j}+\{f},APPEND(APPEND(\{window},\{xs}),(tail : \{bs}))) == EL(j+from,APPEND(window,xs))",
          seq([@simp.once_rewrite_tac(ths([l("EL_APPEND")])),arw([l("EL_APPEND")])])),
        arw([]),rw([@equal.gsym(l("APPEND_ASSOC"))]),arw([l("EL_APPEND")]),@meson.meson_tac(ths([]))])]))]))
  let _ = lemma("enc_compare_span","∀ hist : \{bs}, ∀ lead : \{bs}, ∀ xs : \{bs}, ∀ tail : \{bs}, ∀ past : \{bs}, ∀ from : Num, "+
    "from < LENGTH(hist)+LENGTH(lead) && LENGTH(hist)+LENGTH(lead)-from <= 32768 && "+
    "(∀ j : Num, j < LENGTH(xs) → EL(j+from,APPEND(hist,APPEND(lead,APPEND(xs,tail)))) == EL(LENGTH(lead)+j,APPEND(lead,APPEND(xs,tail)))) → "+
    "match_span(APPEND(past,APPEND(hist,lead)),xs,LENGTH(hist)+LENGTH(lead)-from)",
    seq([strip(),@tactics.mp_tac(at("enc_slide_span",[past,"APPEND((hist : \{bs}),(lead : \{bs}))",xs,"(tail : \{bs})",f])),
      arw([l("LENGTH_APPEND"),@equal.gsym(l("APPEND_ASSOC"))]),
      @tactics.thenl(@tactics.ants_tac,@list.List([
        seq([strip(),@tactics.first_x_assum(t=>@tactics.mp_tac(@bool.spec(tm(j),t))),
          arw([l("EL_APPEND"),arith("∀ a : Num, ∀ b : Num, !(a+b < a) && a+b-a == b"),a("ADD_CLAUSES")])]),
        rw([]),
      ]))]),kind="theorem",
    doc="Every accepted byte comparison refers to the original input. Older history outside the current two spans cannot affect a valid distance, including during overlap.")
}

///|
fn fast_extend() -> Unit raise {
  let hist = "(hist : \{bs})"
  let nh = "LENGTH(\{hist})"
  let k = "(k : Num)"
  let limit = "(limit : Num)"
  let lc = Array::makei(37,j=>"v\{j}")
  lc[0] = "hp"
  lc[1] = "word(\{nh})"
  lc[2] = "src"
  lc[10] = "word_add(src,word(i))"
  lc[12] = "temp"
  lc[15] = "word(k)"
  lc[18] = "index"
  lc[22] = "word(from)"
  lc[26] = "word(limit)"
  let args = "∀ hp : Word[32], ∀ hist : \{bs}, ∀ src : Word[32], ∀ xs : \{bs}, "+
    "∀ i : Num, ∀ from : Num, ∀ limit : Num, ∀ r : Num, ∀ rp : \{sassn}, "+fast_regs(lc)
  let mem = stars(["pts(val(\{hp}),\{hist})","pts(val(\{src}),\{xs})"],frame)
  let span = "\{nh} <= 32768 && \{chunk} <= 32768 && val(hp)+\{nh} <= 4294967296 && val(src)+\{chunk} <= 4294967296"
  let req = "\{span} && from < \{nh}+i && 1 <= limit && limit <= 258 && i+limit <= \{chunk}"
  let matched = "enc_matched(hist,xs,i,from,k)"
  def("enc_matched","\{matched} == (∀ j : Num, j < k → EL(j+from,APPEND(\{hist},\{xs})) == EL(i+j,xs))")
  let _ = lemma("enc_matched_next","∀ hist : \{bs}, ∀ xs : \{bs}, ∀ i : Num, ∀ from : Num, ∀ k : Num, "+
    "\{matched} && EL(k+from,APPEND(hist,xs)) == EL(i+k,xs) → enc_matched(hist,xs,i,from,k+1)",
    seq([rw([thm("enc_matched")]),strip(),@class.asm_cases_tac(tm("(j : Num) == \{k}")),arw([]),
      @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.spec(tm("(j : Num)"),t))),
      @tactics.thenl(@tactics.ants_tac,@list.List([@int.asm_arith_tac,rw([])]))]))
  let state = (extra : String)=>state_lambda+
    "vs == NIL && (∃ k : Num, ∃ temp : Word[32], ∃ index : Word[32], \{req} && \{matched} && (\{extra}) && lc == \{values(lc)} && \{mem}(h))"
  let pre = state("k < limit && limit-k == r")
  let dec = state("k < limit && limit-k < r")
  let exit = state("k <= limit")
  let rules = [@equal.gsym(@words.thm("WORD_ADD")),thm("val_ugt"),thm("wasm_bool_zero"),thm("enc_zx_eq"),
    arith("∀ x : Num, ∀ y : Num, (x > y) == (y < x)")]
  let addr = seq([rw(rules),val_words_tac(),arw([]),@int.asm_arith_tac])
  let next = (ok : Bool)=>seq([both(rules),val_words_tac(),both(rules)]+(if ok {[
    get_fact("enc_matched_next",[hist,xs,"(i : Num)","(from : Num)",k],tac=arw([])),
  ]} else {[]})+[
    exs([if ok {"\{k}+1"} else {k}]),arw(rules),val_words_tac(),rw(rules),
    arw([]),@int.asm_arith_tac,
  ])
  let ops = field_ops("local.get 15\nlocal.get 22\ni32.add\nlocal.tee 18",30)
  let body = fragment("fast_extend_body",args,"rp",pre,ops,exit,"CONS(\{dec},CONS(\{exit},labs))",
    [addr,addr,@int.arith_tac,next(false),@int.arith_tac,next(true),next(true)],rules=["enc_window_load","enc_src_load"]+store_rules)
  let project = seq([strip(),arw([]),exs(["\{limit}-\{k}"]),@tactics.conj_tac,
    @tactics.first(@list.List([solve(@int.asm_arith_tac),seq([exs([k,"(temp : Word[32])","(index : Word[32])"]),arw([]),@int.asm_arith_tac])]))])
  let ranked_match = body.ranked("fast_extend","r","258",state("k < limit"),project,project)
  @logic.record("enc_fast_extend_bound",@bool.gen_all(@bool.disch_all(ranked_match.term)),kind="lemma")
}

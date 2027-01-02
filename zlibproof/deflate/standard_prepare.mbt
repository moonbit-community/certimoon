// The first 1152 words contain the permutation and the three validated
// alphabets. Only the next twenty words are writable here. An early
// return is allowed to leave a partially constructed header in them.

///|
let prep_room = "val(\{order_base})+4688 <= 4294967296 && LENGTH(\{freq_front}) == 1152"
///|
fn prep_mem(slots : String) -> String {
  order_mem("APPEND(\{freq_front},\{slots})")
}
///|
fn prep_select(i : String) -> String {
  "(word_zx(EL(\{i}+16,words_bytes(\{freq_front}))) : Word[32])"
}
///|
fn prep_width(i : String) -> String {
  let sym = prep_select(i)
  "(word_zx(EL(val(word_jshl(\{sym},word(2)))+2816,words_bytes(\{freq_front}))) : Word[32])"
}
///|
fn prep_field(i : String) -> String {
  "word_or(word_jshl(\{prep_width(i)},word(8)),word(3))"
}
///|
fn prep_prefix_rules() -> Unit raise {
  let i = "(i : Num)"
  let k = "(k : Num)"
  let j = "(nc : Num)"
  let count = "(countw : Word[32])"
  let l = @lists.thm
  let add = @arith.thm("ADD_CLAUSES")
  let other = thm("el_list_update_other")
  let hit = thm("el_list_update")
  let entry = prep_field(i)
  let data = "list_update(\{fast_slots},\{i}+1,\{entry})"
  let prefix = (n : String,ws : String)=>"enc_cl_prefix(\{freq_front},\{j},\{count},\{n},\{ws})"
  def("enc_cl_prefix",prefix(i,fast_slots)+" == (EL(0,slots) == countw && "+
    "(∀ k : Num, k < i → (if k < nc {EL(k+1,slots) == \{prep_field(k)}} else {\{prep_width(k)} == word(0)})))",
    doc="The header starts with the packed alphabet counts. Each advertised width has a three-bit field, and omitted widths must vanish.")
  let unfold = thm("enc_cl_prefix")
  let vars = "∀ frontws : \{word_list}, ∀ nc : Num, ∀ countw : Word[32], ∀ i : Num, ∀ slots : \{word_list}, "
  let step = prefix(i,fast_slots)+" && LENGTH(slots) == 20 && i < 19 && "
  let _ = lemma("enc_cl_start",vars+"LENGTH(slots) == 20 → "+prefix("0","list_update(slots,0,countw)"),
    seq([strip(),asimp([unfold,hit,arith("0 < 20"),arith("∀ n : Num, !(n < 0)")])]))
  let previous = seq([have("\{k} < \{i}",@int.asm_arith_tac),
    @tactics.first_assum(t=>@tactics.match_mp_tac(t)),arw([])])
  let _ = lemma("enc_cl_write",vars+step+"i < nc → "+prefix("i+1",data),
    seq([rw([unfold]),strip(),asimp([other,arith("∀ n : Num, !(0 == n+1)")]),
      @class.asm_cases_tac(tm("\{k} == \{i}")),arw([]),
      @tactics.first(@list.List([
        solve(seq([have("\{i}+1 < 20",@int.asm_arith_tac),asimp([hit])])),
        seq([have("!(\{k}+1 == \{i}+1)",@int.asm_arith_tac),asimp([other]),previous])]))]))
  let _ = lemma("enc_cl_omit",vars+step+"!(i < nc) && \{prep_width(i)} == word(0) → "+prefix("i+1",fast_slots),
    seq([rw([unfold]),strip(),arw([]),@class.asm_cases_tac(tm("\{k} == \{i}")),arw([]),previous]))
  let _ = lemma("enc_cl_update","∀ frontws : \{word_list}, ∀ slots : \{word_list}, ∀ i : Num, ∀ x : Word[32], "+
    "list_update(APPEND(frontws,slots),i+LENGTH(frontws),x) == APPEND(frontws,list_update(slots,i,x))",
    seq([@lists.list_induct_tac,arw([l("APPEND"),l("LENGTH"),add,@wasm.thm("list_update")])]))
}
///|
fn prep_access() -> Unit raise {
  let w = @words.thm
  let l = @lists.thm
  let p = "(fp : \{rty})"
  let vs = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let j = "(j : Word[32])"
  let x = "(x : Word[32])"
  let i = "(i : Num)"
  let whole = "APPEND(\{freq_front},\{fast_slots})"
  let args = [vs,lc,order_base]
  let vars = "∀ v : List[Value], ∀ l : List[Value], ∀ base : Word[32], ∀ frontws : \{word_list}, ∀ slots : \{word_list}, ∀ fp : \{rty}, "
  let fact = prep_room+" && LENGTH(slots) == 20"
  let own = region(prep_mem(fast_slots))
  let limbs = [l("LENGTH_APPEND"),thm("length_words_bytes"),@class.thm("ETA_AX")]
  let read = at("st_load_byte_offset",args+["words_bytes(\{whole})",p,j,"0","(off : Num)"])
  let load = lemma("enc_prepare_load",vars+"∀ j : Word[32], ∀ off : Num, "+fact+" && val(j)+off < 4608 → "+
    "sl_triple(st(APPEND(v,\{values(["word_add(base,j)"])}),l,\{own}),[Load(T_i32,SOME((Tp_i8,U)),0,off)],"+
    "st(APPEND(v,\{values(["word_zx(EL(val(j)+off,words_bytes(frontws)))"])}),l,\{own}))",
    seq([strip(),@tactics.mp_tac(read),rw([@equal.gsym(thm("arr"))]),arw(limbs),calc(),
      have("val(\{j})+(off : Num) < 4688",@int.asm_arith_tac),
      arw([thm("words_bytes_append"),l("EL_APPEND"),thm("length_words_bytes")]),calc(),arw([])]))
  let fixed = @bool.ispecl(@list.List((args+[freq_front,fast_slots,p,as_word(zero),"2560"]).map(tm)),load)
  @logic.record("enc_prepare_eob",@bool.gen_all(@equal.conv_rule(@calc_num.num_reduce_conv,
    @simp.rewrite_rule(ths([w("WORD_ADD_0"),w("VAL_WORD_0"),@arith.thm("ADD_CLAUSES")]))(fixed))))
  for first in [false,true] {
    let idx = if first {"0"} else {i}
    let off = if first {"4608"} else {"4612"}
    let index = if first {"0"} else {"i+1"}
    let addr = if first {"base"} else {"word_add(base,word_jshl(word(i),word(2)))"}
    let out = region(prep_mem("list_update(slots,\{index},x)"))
    let write = at("st_arr_store_offset",args+[whole,p,as_word("word(\{idx})"),"0",off,x])
    let update = at("enc_cl_update",[freq_front,fast_slots,if first {"0"} else {"\{i}+1"},x])
    let small = if first {[]} else {[have("\{i} < 4294967296 && i+1153 < 1172",@int.asm_arith_tac),@logic.split_conjs()]}
    let _ = lemma(if first {"enc_prepare_sizes"} else {"enc_prepare_field"},vars+(if first {""} else {"∀ i : Num, "})+
      "∀ x : Word[32], "+fact+(if first {""} else {" && i < 19"})+" → "+
      "sl_triple(st(APPEND(v,\{values([addr,"x"])}),l,\{own}),[Store(T_i32,NONE,0,\{off})],st(v,l,\{out}))",
      seq([strip()]+small+[@tactics.mp_tac(write),@tactics.mp_tac(update),arw(limbs+[w("VAL_WORD"),w("DIMINDEX_32")]),calc(),
        @tactics.conv_tac(@words.word_reduce_conv),asimp([@arith.thm("MOD_LT"),w("WORD_ADD_0"),@arith.thm("ADD_ASSOC") |> @equal.gsym]),calc(),
        @tactics.disch_tac,arw([])]))
  }
  let _ = lemma("enc_cl_byte_addr","∀ x : Word[32], val(x) < 256 → val(word_jshl(x,word(2)))+2816 < 4608",
    seq([strip(),@tactics.mp_tac(@bool.ispec(tm(x),w("WORD_VAL"))),@tactics.disch_then(t=>@simp.once_rewrite_tac(ths([@equal.gsym(t)]))),
      rw([w("word_jshl"),w("VAL_WORD"),w("DIMINDEX_32")]),calc(),rw([w("WORD_SHL_WORD")]),calc(),val_words_tac(),@int.asm_arith_tac]))
}
///|
/// Substitute the actual serialized permutation into the byte loads of
/// prepare_header. The field tape uses byte 0 of each packed CL entry.
fn prep_rfc_rules() -> Unit raise {
  let w = @words.thm
  let i = "(i : Num)"
  let j = "(j : Num)"
  let code = "EL(\{i},cl_order)"
  let all = lemma("enc_cl_order_range","ALL((x : Num) => x < 19,cl_order)",
    seq([rw([thm("cl_order"),@lists.thm("ALL")]),calc(),rw([])]))
  let _ = lemma("enc_cl_symbol","∀ i : Num, i < 19 → EL(i,cl_order) < 19",
    seq([@tactics.mp_tac(all),rw([@equal.gsym(@lists.thm("ALL_EL")),thm("rfc_table_sizes")]),strip(),
      @tactics.first_assum(t=>@tactics.match_mp_tac(t)),arw([])]))
  let _ = lemma("enc_cl_widen","∀ j : Num, j < 19 → (word_zx((word(j) : Word[8])) : Word[32]) == word(j)",
    seq([strip(),rw([@equal.gsym(w("VAL_EQ"))]),asimp([w("VAL_WORD_ZX"),w("DIMINDEX_8"),w("DIMINDEX_32"),arith("8 <= 32")]),
      rw([w("VAL_WORD"),w("DIMINDEX_8"),w("DIMINDEX_32")]),calc(),
      have("\{j} < 256 && j < 4294967296",@int.asm_arith_tac),@logic.split_conjs(),asimp([@arith.thm("MOD_LT")])]))
  let ws = "words_bytes(\{freq_front})"
  let width = "(word_zx(EL(4*\{code}+2816,\{ws})) : Word[32])"
  let _ = lemma("enc_cl_width_at","∀ frontws : \{word_list}, ∀ i : Num, enc_cl_ordered(frontws) && i < 19 → "+
    "\{prep_width(i)} == \{width}",
    seq([rw([thm("enc_cl_ordered")]),strip(),get_fact("enc_cl_symbol",[i]),get_fact("enc_cl_widen",[code]),
      asimp([thm("enc_shl"),arith("2 < 32")]),calc(),val_words_tac(),arw([])]))
  let _ = lemma("enc_prepare_rfc","∀ frontws : \{word_list}, ∀ slots : \{word_list}, ∀ nc : Num, ∀ countw : Word[32], "+
    "enc_cl_ordered(frontws) && enc_cl_prefix(frontws,nc,countw,19,slots) → EL(0,slots) == countw && "+
    "(∀ i : Num, i < 19 → (if i < nc { EL(i+1,slots) == word_or(word_jshl(\{width},word(8)),word(3)) } else { \{width} == word(0) }))",
    seq([rw([thm("enc_cl_prefix")]),strip(),arw([]),
      @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.spec(tm(i),t))),asimp([thm("enc_cl_width_at")])]),kind="theorem")
}

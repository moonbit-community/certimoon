// The allocation cursor is indexed by width. Isolating one cursor cell
// and one width cell lets the checked reverse loop write a packed entry
// without changing the rest of either array.

///|
let pack_at = "word_add(\{merge_lens},word(4*\{width_i}))"
///|
fn pack_mem(ws : String,s : String) -> String {
  stars(["arr(val(\{merge_lens}),\{ws})","arr(val(\{width_c})+64,\{s})"],frame)
}
///|
let pack_area : String = pack_mem(code_words,fast_slots)
///|
fn pack_bounds() -> Unit raise {
  let c = width_c
  let i = width_i
  let w = @words.thm
  let _ = lemma("enc_pack_address","∀ counts : Word[32], ∀ i : Num, val(counts)+128 <= 4294967296 && i < 16 → "+
    "val(word_add(counts,word_jshl(word(i),word(2))))+64 == val(counts)+64+4*i",
    seq([strip(),get_fact("enc_shl",["2",i]),get_fact("enc_dest",[c,"4*\{i}"]),@tactics.pop_assum(t=>@tactics.mp_tac(t)),
      arw([]),calc(),@int.asm_arith_tac]))
  let v = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let rest = region(stars(["arr(val(\{c})+64,\{fast_slots})"],frame))
  let load = @equal.beta_rule(at("st_arr_load_offset",[v,lc,merge_lens,code_words,rest,as_word("word(\{i})"),"0","0"]))
  let mem = region(pack_area)
  let _ = lemma("enc_pack_read","∀ v : List[Value], ∀ l : List[Value], ∀ counts : Word[32], ∀ slots : \{word_list}, "+
    "∀ lens : Word[32], ∀ weights : \{word_list}, ∀ fp : \{rty}, ∀ i : Num, "+
    "val(lens)+4*LENGTH(weights) <= 4294967296 && i < LENGTH(weights) → "+
    "sl_triple(st(APPEND(v,\{values([pack_at])}),l,\{mem}),[Load(T_i32,NONE,0,0)],st(APPEND(v,\{values(["EL(i,weights)"])}),l,\{mem}))",
    seq([strip(),@tactics.mp_tac(load),arw([@class.thm("ETA_AX"),w("word_jshl"),w("VAL_WORD"),w("DIMINDEX_32")]),calc(),
      have("\{i} < 4294967296",@int.asm_arith_tac),asimp([w("WORD_SHL_WORD"),@arith.thm("MOD_LT"),@arith.thm("ADD_CLAUSES")]),calc(),arw([])]))
}

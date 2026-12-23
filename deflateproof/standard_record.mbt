// The low byte stores the combined bit width. A run's extra bits are
// placed immediately above the reversed CL code in the same word.

///|
let record_s = "(sym : Num)"

///|
let record_e = "(extra : Num)"

///|
let record_v = "(value : Num)"

///|
let record_w = "EL(\{record_s},\{alpha_cl})"

///|
let record_c = "dynamic_code(\{alpha_cl},\{record_s})"

///|
let record_y = "(\{record_c}+EXP(2,\{record_w})*\{record_e})"

///|
let record_u = "(\{record_w}+\{repeat_k})"

///|
let record_case = "enc_run_case(\{record_s},\{record_e},\{repeat_k},\{repeat_len},\{record_v},\{repeat_j},\{repeat_x})"

///|
let record_scope = "∀ sym : Num, ∀ extra : Num, ∀ k : Num, ∀ span : Num, ∀ value : Num, ∀ j : Num, ∀ prev : Num, "

///|
let record_cl = "LENGTH(\{alpha_cl}) == 19 && enc_shape(cl,7,false)"

///|
let record_ok = "\{record_cl} && \{record_s} <= 18 && !(\{record_w} == 0) && \{record_case} && \{record_e} < EXP(2,\{repeat_k}) && \{repeat_x} <= 15"

///|
let record_word = "word_or(word_add(word(\{repeat_k}),enc_field_word(\{alpha_cl},\{record_s})),word_jshl(word(\{record_e}),word_add(word(\{record_w}),word(8))))"

///|
fn record_rules() -> Unit raise {
  let a = @arith.thm
  let w = @words.thm
  let k = repeat_k
  let d = "(d : Num)"
  let c = "(c : Num)"
  let e = record_e
  let v = record_v
  let j = repeat_j
  let x = repeat_x
  let r = repeat_len
  let width = record_w
  let lo = as_word("lo")
  let hi = as_word("hi")
  let ext = as_word("ext")
  def("enc_run_case","\{record_case} == ((sym < 16 && k == 0 && span == 1 && value == sym) || "+
    "(sym == 16 && !(j == 0) && k == 2 && span == extra+3 && value == prev) || "+
    "(sym == 17 && k == 3 && span == extra+3 && value == 0) || "+
    "(sym == 18 && k == 7 && span == extra+11 && value == 0))")
  let _ = lemma("enc_run_limits",record_scope+"\{record_case} && prev <= 15 && extra < 16777216 → "+
    "k <= 7 && 1 <= span && span <= 16777227 && value <= 15",
    seq([rw([thm("enc_run_case")]),strip(),@int.asm_arith_tac]))
  let join = @words.bitblast_rule(tm(
    "word_or(word_or(\{lo},word_shl(\{hi},8)),word_shl(\{ext},8)) == word_or(lo,word_shl(word_or(hi,ext),8))"))
  let join8 = @simp.rewrite_rule(ths([w("word_jshl"),w("VAL_WORD"),w("DIMINDEX_32")]))(thm("enc_join_8"))
  let shift = @equal.conv_rule(@calc_num.num_reduce_conv,join8)
  let y = "\{c}+EXP(2,\{d})*\{e}"
  let low = "\{d}+\{k}"
  let _ = lemma("enc_run_pack","∀ d : Num, ∀ c : Num, ∀ k : Num, ∀ extra : Num, "+
    "d <= 7 && k <= 7 && c < EXP(2,d) && extra < EXP(2,k) → "+
    "word_or(word_add(word(k),word(d+256*c)),word_jshl(word(extra),word_add(word(d),word(8)))) == "+
    "(word(d+k+256*(c+EXP(2,d)*extra)) : Word[32])",
    seq([strip(),get_fact("enc_append_i32",[d,k,c,e],tac=seq([arw([]),@int.asm_arith_tac])),
      have("word_jshl(word(\{e}),word(\{d}+8)) == word_shl(word_jshl((word(\{e}) : Word[32]),word(d)),8)",
        seq([get_fact("enc_shl",["\{d}+8",e]),get_fact("enc_shl",[d,e]),arw([w("WORD_SHL_WORD"),a("EXP_ADD")]),
          calc(),rw([a("MULT_AC")])])),
      have("\{low} < 256",@int.asm_arith_tac),
      @tactics.mp_tac(specialize(shift,[low,c])),@tactics.mp_tac(specialize(shift,[low,y])),
      arw([arith("∀ k : Num, ∀ d : Num, ∀ z : Num, k+(d+256*z) == d+k+256*z"),@equal.gsym(w("WORD_ADD"))]),
      @tactics.disch_tac,@tactics.disch_then(t=>rw([@equal.gsym(t),join])),
      arw([thm("append_bits"),@pair.thm("FST")])]))
  let _ = lemma("enc_run_word","∀ cl : List[Num], "+record_scope+record_ok+" → "+
    "\{record_word} == word(\{record_u}+256*\{record_y}) && \{record_y} < EXP(2,\{record_u}) && "+
    "1 <= \{record_u} && \{record_u} <= 14 && 1 <= \{r} && \{v} <= 15",
    seq([strip(),get_fact("enc_code_depth",[alpha_cl,record_s,"7","(false : Bool)"],tac=seq([arw([]),@int.asm_arith_tac])),
      have("\{record_c} < EXP(2,\{width})",rw([thm("dynamic_code"),thm("reverse_bits_bound")])),
      have("\{k} <= 7 && 1 <= \{r} && \{v} <= 15",
        seq([@tactics.undisch_tac(tm(record_case)),rw([thm("enc_run_case")]),strip(),@int.asm_arith_tac])),
      @logic.split_conjs(),get_fact("enc_run_pack",[width,record_c,k,e],tac=arw([])),
      get_fact("append_bits_bound",[width,k,record_c,e],tac=arw([])),arw([thm("enc_field_word")]),@int.asm_arith_tac]))
  let _ = lemma("enc_fixed_split","∀ ip : \{bs}, ∀ p : Num, ∀ d : Num, ∀ k : Num, ∀ c : Num, ∀ extra : Num, "+
    "c < EXP(2,d) && fixed_field(ip,p,d+k,c+EXP(2,d)*extra) → fixed_field(ip,p,d,c) && fixed_field(ip,p+d,k,extra)",
    seq([rw([thm("fixed_field"),thm("in_bits")]),strip(),get_fact("append_bits_inverse",[fast_ip,fast_cursor,d,k,c,e],tac=arw([])),
      @tactics.pop_assum(t=>@tactics.mp_tac(t)),arw([thm("append_bits"),@pair.thm("FST")]),strip(),arw([]),@int.asm_arith_tac]))
  let prefix = "widths_take(\{j},\{width_ls})"
  let _ = lemma("enc_run_decode","∀ cl : List[Num], ∀ ls : List[Num], "+record_scope+"∀ ip : \{bs}, ∀ p : Num, "+
    "\{record_ok} && LENGTH(\{prefix}) == j && (!(j == 0) → LAST(\{prefix}) == \{x}) && "+
    "fixed_field(ip,p,\{record_u},\{record_y}) → run_fields(ip,p,cl,\{prefix},p+\{record_u},span,value)",
    seq([strip(),have("\{record_c} < EXP(2,\{width})",rw([thm("dynamic_code"),thm("reverse_bits_bound")])),
      get_fact("enc_fixed_split",[fast_ip,fast_cursor,width,k,record_c,e],tac=arw([])),
      rw([thm("run_fields")]),exs([record_s]),rw([thm("dynamic_symbol")]),
      @tactics.thenl(@tactics.conj_tac,@list.List([seq([arw([]),@int.asm_arith_tac]),
        seq([@tactics.undisch_tac(tm(record_case)),rw([thm("enc_run_case")]),strip(),
          @tactics.try_tac(have("LAST(\{prefix}) == \{x}",solve(seq([@tactics.first_assum(@tactics.match_mp_tac),arw([])])))),
          subst_vars(),both([a("ADD_ASSOC")]),@tactics.rule_assum_tac(t=>@equal.conv_rule(@calc_num.num_reduce_conv,t)),arw([a("ADD_CLAUSES"),arith("∀ i : Num, ∀ j : Num, i+j-j == i")]),calc(),arw([]),@int.asm_arith_tac])]))]))
}

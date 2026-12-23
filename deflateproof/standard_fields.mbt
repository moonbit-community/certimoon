// A canonical table cell is read in three different ways. Header preparation
// and pricing read the low byte. Run verification and emission mask and
// shift the whole word. Both views must recover the same width.

///|
fn std_field_access() -> Unit raise {
  let l = @lists.thm
  let w = @words.thm
  let a = @arith.thm
  let i = width_i
  let ws = code_words
  let ls = width_ls
  let x = "(x : Num)"
  let y = "(y : Num)"
  let v = as_word("word(\{x}+256*\{y})")
  let _ = lemma("enc_cell_byte","∀ i : Num, ∀ weights : \{word_list}, i < LENGTH(weights) → "+
    "EL(4*i,words_bytes(weights)) == word(val(EL(i,weights)))",
    seq([@nums.induct_tac,@lists.list_induct_tac,
      rw([l("LENGTH"),l("EL"),l("HD"),l("TL"),l("APPEND"),thm("words_bytes"),thm("enc_serial"),a("MULT_CLAUSES"),
        a("LT_SUC"),arith("∀ n : Num, !(n < 0)"),arith("∀ n : Num, n+4 == SUC(SUC(SUC(SUC(n))))"),
        arith("∀ n : Num, 4+n == SUC(SUC(SUC(SUC(n))))")]),strip(),@tactics.first_assum(@tactics.match_mp_tac),arw([])]))
  let mask = @equal.conv_rule(@calc_num.num_reduce_conv,
    @bool.ispecl(@list.List([tm(v),tm("8")]),@bool.conjunct1(w("WORD_AND_MASK_WORD"))))
  let _ = lemma("enc_cell_unpack","∀ x : Num, ∀ y : Num, x <= 15 && y < EXP(2,x) → "+
    "(word(val(\{v})) : Word[8]) == word(x) && word_and(\{v},word(255)) == word(x) && word_jushr(\{v},word(8)) == word(y)",
    seq([strip(),have("EXP(2,\{x}) <= EXP(2,15)",seq([rw([a("LE_EXP")]),@int.asm_arith_tac])),
      @tactics.pop_assum(t=>@tactics.mp_tac(t)),calc(),@tactics.disch_tac,
      have("\{x} < 256",@int.asm_arith_tac),rw([mask,w("word_jushr"),w("word_ushr"),w("DIMINDEX_32")]),
      val_words_tac(),calc(),asimp([thm("enc_backlog_byte"),a("MOD_MULT_ADD"),a("MOD_LT"),a("DIV_LT"),
        arith("!(256 == 0)"),a("ADD_CLAUSES")]),rw([])]))
  let k = "EL(\{i},\{ls})"
  let c = "dynamic_code(\{ls},\{i})"
  let _ = lemma("enc_field_access","∀ ls : List[Num], ∀ d : Num, ∀ allow : Bool, ∀ weights : \{word_list}, ∀ i : Num, "+
    "enc_shape(ls,d,allow) && d <= 15 && enc_coded(ls,LENGTH(ls),weights) && i < LENGTH(ls) → "+
    "\{k} <= d && \{c} < EXP(2,\{k}) && EL(i,weights) == enc_field_word(ls,i) && "+
    "word_and(EL(i,weights),word(255)) == word(\{k}) && word_jushr(EL(i,weights),word(8)) == word(\{c}) && "+
    "(word_zx(EL(4*i,words_bytes(weights))) : Word[32]) == word(\{k})",
    seq([rw([thm("enc_coded")]),strip(),get_fact("enc_code_depth",[ls,i,width_d,"(allow : Bool)"],tac=arw([])),
      have("\{c} < EXP(2,\{k})",rw([thm("dynamic_code"),thm("reverse_bits_bound")])),
      get_fact("enc_cell_unpack",[k,c]),get_fact("enc_cell_byte",[i,ws]),have("\{k} < 19",@int.asm_arith_tac),
      asimp([thm("enc_field_word"),thm("enc_cl_widen")])]),kind="theorem")
}

///|
let alpha_ll = "(ll : List[Num])"

///|
let alpha_dl = "(dl : List[Num])"

///|
let alpha_cl = "(cl : List[Num])"

///|
fn std_width_reads() -> Unit raise {
  let l = @lists.thm
  let i = width_i
  let x = "(n : Num)"
  let w = alpha_words
  let front = alpha_front(w)
  let grouped = alpha_group(w)
  let ll = alpha_ll
  let cl = alpha_cl
  let vs = alpha_types[:7].to_owned().map(v=>"∀ \{v}, ").join("")
  let sizes = alpha_sizes(w[:7].to_owned())
  let _ = lemma("enc_width_slice","∀ prefixw : \{word_list}, ∀ weights : \{word_list}, ∀ suffixw : \{word_list}, "+
    "∀ n : Num, ∀ i : Num, LENGTH(prefixw) == n && i < LENGTH(weights) → "+
    "EL(4*i+4*n,words_bytes(APPEND(prefixw,APPEND(weights,suffixw)))) == EL(4*i,words_bytes(weights))",
    seq([strip(),have("!(4*\{i}+4*\{x} < 4*n) && 4*i+4*n-4*n == 4*i && 4*i < 4*LENGTH(\{code_words})",@int.asm_arith_tac),
      @logic.split_conjs(),arw([thm("words_bytes_append"),l("EL_APPEND"),thm("length_words_bytes")])]))
  let lbase = w[0]
  let cbase = alpha_concat(grouped[:3].to_owned())
  let suffix = alpha_concat(w[2:7].to_owned())
  let flat = @equal.gsym(l("APPEND_ASSOC"))
  let prefix = "∀ nl : Num, ∀ nd : Num, "+vs
  let lengths = "(nl : Num) <= 286 && (nd : Num) <= 30 && "+sizes
  let _ = lemma("enc_eob_byte",prefix+"∀ ll : List[Num], "+lengths+" && 257 <= nl && "+
    "LENGTH(ll) == nl && enc_shape(ll,15,false) && enc_coded(ll,nl,litw) → "+
    "(word_zx(EL(2560,words_bytes(\{front}))) : Word[32]) == word(EL(256,ll))",
    seq([strip(),get_fact("enc_width_slice",[lbase,w[1],suffix,"384","256"]),
      get_fact("enc_field_access",[ll,"15","(false : Bool)",w[1],"256"],tac=seq([arw([]),@int.asm_arith_tac])),
      @tactics.rule_assum_tac(t=>@equal.conv_rule(@calc_num.num_reduce_conv,t)),arw([flat])]))
  let _ = lemma("enc_order_byte_value",prefix+"∀ cl : List[Num], ∀ i : Num, "+lengths+" && "+
    "LENGTH(cl) == 19 && enc_shape(cl,7,false) && enc_coded(cl,19,clw) && i < 19 → "+
    "(word_zx(EL(4*i+2816,words_bytes(\{front}))) : Word[32]) == word(EL(i,cl))",
    seq([strip(),get_fact("enc_width_slice",[cbase,w[5],w[6],"704",i],tac=seq([arw([l("LENGTH_APPEND")]),@int.asm_arith_tac])),
      get_fact("enc_field_access",[cl,"7","(false : Bool)",w[5],i],tac=seq([arw([]),@int.asm_arith_tac])),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([flat,arith("4*704 == 2816")]))),arw([flat])]))
}

///|
let alpha_valid = "valid_code_tree(\{alpha_cl}) && valid_litlen_tree(\{alpha_ll}) && valid_distance_tree(\{alpha_dl})"

///|
fn alpha_header(ws : String) -> String {
  "EL(0,\{ws}) == \{prep_sizes} && (∀ i : Num, i < 19 → (if i < (nc : Num) { "+
    "EL(i+1,\{ws}) == word(3+256*EL(EL(i,cl_order),\{alpha_cl})) } else {EL(EL(i,cl_order),\{alpha_cl}) == 0}))"
}

///|
fn std_tree_accept() -> Unit raise {
  let w = @words.thm
  let ws = alpha_words
  let inputs = ["(nl : Num)","(nd : Num)"]+ws[:7].to_owned()
  let i = width_i
  let ll = alpha_ll
  let dl = alpha_dl
  let cl = alpha_cl
  let nc = "(nc : Num)"
  let order = "EL(\{i},cl_order)"
  let front = alpha_front(ws)
  let vars = ["work","size","tape","saved"].map(typed)+offer_names(8)[1:].to_owned()+alpha_names_at(4)
  let fit = seq([arw([]),@int.asm_arith_tac])
  let common = seq([alpha_layout_fact(ws),get_fact("enc_eob_byte",inputs+[ll],tac=fit),
    have("!(EL(256,\{ll}) == 0)",seq([@tactics.disch_tac,@tactics.undisch_tac(tm(prep_eob.replace_all(old=freq_front,new=front))),arw([])])),
    get_fact("enc_cl_shape",[cl],tac=arw([])),get_fact("enc_ll_shape",[ll],tac=fit),
    get_fact("enc_dist_shape",[dl],tac=arw([])),get_fact("enc_prepare_rfc",[front,ws[7],nc,as_word(prep_sizes)],tac=arw([]))])
  let width = seq([get_fact("enc_cl_symbol",[i]),get_fact("enc_order_byte_value",inputs+[cl,order],tac=fit),
    get_fact("enc_code_depth",[cl,order,"7","(false : Bool)"],tac=fit),
    @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.spec(tm(i),t))),
    @class.asm_cases_tac(tm("\{i} < \{nc}")),arw([]),@simp.once_rewrite_tac(ths([w("WORD_OR_SYM")])),
    asimp([thm("enc_join_8"),arith("3 < 256")]),rw([@equal.gsym(w("VAL_EQ"))]),val_words_tac(),@int.asm_arith_tac])
  let _ = lemma("enc_alphabets_accepted",vars.map(v=>"∀ \{v}, ").join("")+
    alpha_facts(4)+" → "+alpha_valid+" && "+alpha_header(ws[7]),seq([gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),common,arw([]),gen(),@tactics.disch_tac,width]),kind="theorem")
}

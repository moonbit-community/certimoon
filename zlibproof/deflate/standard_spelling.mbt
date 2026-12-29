// Relate each token to the same packed word that was priced. The
// continuation is arbitrary, so the distance of a match can use the
// latched word without placing another token on the tape.

///|
let spell_byte = "(b : Word[8])"

///|
let spell_d = "(d : Num)"

///|
let spell_li = "fixed_length_index(\{chunk})"

///|
let spell_di = "fixed_distance_index(\{spell_d})"

///|
let spell_match : Array[String] = ["(\{spell_li}+257)","(\{chunk}-FST(length_formula(\{spell_li})))",
  spell_di,"(\{spell_d}-FST(distance_formula(\{spell_di})))"]

///|
let spell_l = "enc_letter(\{alpha_ll},\{spell_match[0]},enc_lbits(\{spell_match[0]}),\{spell_match[1]})"

///|
let spell_r = "enc_letter(\{alpha_dl},\{spell_match[2]},enc_dbits(\{spell_match[2]}),\{spell_match[3]})"

///|
let spell_single = "enc_letter(\{alpha_ll},val(\{spell_byte}),0,0)"

///|
let spell_eob = "enc_letter(\{alpha_ll},256,0,0)"

///|
let spell_tag = "enc_codes(\{fast_u},\{alpha_ll},\{alpha_dl})"

///|
let spell_trees = "enc_shape(\{alpha_ll},15,false) && enc_shape(\{alpha_dl},15,true)"

///|
let spell_word = "enc_token_word(\{fast_u})"

///|
let spell_cost = "enc_dynamic_charge(\{alpha_ll},\{alpha_dl},\{spell_word})"

///|
let spell_vars = "∀ u : FixedToken, ∀ ll : List[Num], ∀ dl : List[Num], ∀ seed : \{bs}, ∀ prior : \{bs}, "

///|
let spell_ok = "\{spell_trees} && token_ok(\{fast_u},\{fast_seed_bytes},\{fast_prior}) && enc_covers(ll,dl,\{spell_word})"

///|
let spell_cont = "∀ headerw : \{word_list}, ∀ numhdr : Num, ∀ cmds : \{word_list}, ∀ j : Num, ∀ prev : Word[32], ∀ tail : \{fast_fields_ty}, "

///|
let spell_init : String = "\{feed_index} < LENGTH(\{supply_cmds}) && EL(j,cmds) == \{spell_word} && "+
  body_supply(feed_tail,"\{feed_index}+1","false",spell_word)

///|
let spell_supply : String = body_supply("APPEND(\{spell_tag},\{feed_tail})",feed_index,"false",feed_prev)

///|
let spell_case : String = "LENGTH(\{spell_tag}) <= 4 && packet_legal(\{spell_tag}) && "+
  "(∀ p : Num, field_end(\{spell_tag},p) == p+\{spell_cost}) && "+
  "(∀ ip : \{bs}, ∀ p : Num, write_fields(\{spell_tag},ip,p) → dynamic_token(\{fast_u},ip,p,ll,dl,p+\{spell_cost})) && "+
  "(\{spell_cont}\{spell_init} → \{spell_supply})"

///|
fn spelling_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let w = @words.thm
  let ll = alpha_ll
  let dl = alpha_dl
  let j = feed_index
  let p = fast_cursor
  let b = spell_byte
  let v = "val(\{b})"
  let tail = feed_tail
  let ar = seq([arw([]),@int.asm_arith_tac])
  let base = supply_globals+[j,feed_prev,tail]
  let plain = [v,"0","0","0"]
  let lit = [ll,v,"0","0","(false : Bool)"]
  let tag = "enc_pack_token(\{plain.join(",")})"
  let packed = "enc_pack_token(\{spell_match.join(",")})"
  prim("enc_codes","enc_codes(EmitByte(\{b}),\{ll},\{dl}) == \{spell_single} && "+
    "enc_codes(EmitMatch(\{xs},\{spell_d}),ll,dl) == APPEND(\{spell_l},\{spell_r})",on="fixedToken")
  let _ = lemma("enc_spell_byte","∀ b : Word[8], ∀ ll : List[Num], ∀ dl : List[Num], "+
    "\{spell_trees} && enc_covers(ll,dl,enc_token_word(EmitByte(b))) → "+spell_case.replace_all(old=fast_u,new="EmitByte(\{b})"),
    seq([gen(),@tactics.assume_tac(at("val_byte_bound",[b])),get_fact("enc_unpack_token",plain),
      have("enc_token_word(EmitByte(\{b})) == \{tag}",rw([thm("enc_token_word"),thm("enc_plain_pack"),w("word_zx")])),
      have("!(\{v} > 256) && enc_lbits(\{v}) == 0",seq([rw([thm("enc_lbits")]),@class.cond_cases_tac,@int.asm_arith_tac])),
      arw(["enc_covers","enc_codes","enc_dynamic_charge","enc_ushr_const_14"].map(thm)),val_words_tac(),arw([]),@tactics.disch_then(@tactics.strip_assume_tac),
      get_fact("enc_letter_ok",lit,tac=seq([arw([]),calc(),rw([])])),
      arw([a("ADD_CLAUSES")]),@tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(@list.List([
        solve(@int.asm_arith_tac),
        solve(seq([strip(),get_fact("enc_letter_read",lit+[fast_ip,p],tac=seq([arw([]),calc(),rw([])])),arw([thm("dynamic_token")])])),
        seq([strip(),have("!(\{j} == LENGTH(\{supply_cmds}))",@int.asm_arith_tac),
          @tactics.mp_tac(at("enc_send_symbol",base+plain)),arw([]),calc(),arw([]),@tactics.ants_tac,ar]),
      ]))]))
  let li = spell_li
  let di = spell_di
  let sym = spell_match[0]
  let left = [ll,sym,"enc_lbits(\{sym})",spell_match[1],"(false : Bool)"]
  let right = [dl,di,"enc_dbits(\{di})",spell_match[3],"(true : Bool)"]
  let q = "\{p}+EL(\{sym},\{ll})+enc_lbits(\{sym})"
  let bounds = "3 <= \{chunk} && \{chunk} <= 258 && 1 <= \{spell_d} && d <= 32768"
  let valid = "\{spell_trees} && \{bounds} && enc_covers(ll,dl,\{packed})"
  let _ = lemma("enc_spell_limits","∀ xs : \{bs}, ∀ d : Num, \{bounds} → "+
    "\{sym} <= 285 && \{sym} > 256 && \{spell_match[1]} < 32 && \{di} < 30 && \{spell_match[3]} < 8192 && "+
    "\{spell_match[1]} < EXP(2,enc_lbits(\{sym})) && \{spell_match[3]} < EXP(2,enc_dbits(\{di}))",
    seq([strip(),get_fact("enc_match_slices",[chunk,spell_d,"(NIL : \{fast_fields_ty})"],tac=arw([])),
      both([thm("enc_slice")]),arw([])]))
  let prep = seq([get_fact("enc_spell_limits",[xs,spell_d],tac=arw([])),get_fact("enc_extra_limit",[sym,di]),
    get_fact("enc_unpack_token",spell_match),
    both([thm("enc_covers"),thm("enc_ushr_const_14"),thm("enc_dynamic_charge"),thm("enc_token_word"),thm("enc_codes")]),
    @logic.use_eqs(t=>@basics.is_eq(t) && (@logic.head_name(@equal.lhs(t)) catch { _ => "" }) == "word_and"),
    val_words_tac(),@logic.split_conjs(),arw([]),
    have("enc_in_tree(\{dl},\{di})",seq([@tactics.first_assum(@tactics.match_mp_tac),arw([])])),
    get_fact("enc_letter_ok",left,tac=ar),get_fact("enc_letter_ok",right,tac=ar)])
  let read = seq([strip(),get_fact("enc_letter_read",left+[fast_ip,p],tac=ar),
    get_fact("enc_letter_read",right+[fast_ip,q],tac=ar),
    get_fact("fixed_length_index_range",[chunk]),get_fact("fixed_distance_index_range",[spell_d]),
    get_fact("enc_length_width",[li]),get_fact("enc_distance_width",[di]),
    get_fact("length_formula_correct",[li]),get_fact("distance_formula_correct",[di]),
    @tactics.pop_assum(t=>@tactics.pop_assum(u=>both([t,u,@pair.thm("FST"),@pair.thm("SND")]))),
    rw([thm("dynamic_token"),thm("dynamic_match_fields"),thm("dynamic_match_end"),arith("∀ j : Num, 257+j == j+257")]),
    @logic.use_eqs(t=>@basics.is_eq(t) && ["enc_dbits","enc_lbits"].contains(@logic.head_name(@equal.lhs(t)) catch { _ => "" })),
    arw([a("ADD_ASSOC")])])
  let send = seq([strip(),have("!(\{j} == LENGTH(\{supply_cmds}))",@int.asm_arith_tac),
    get_fact("enc_send_distance",supply_globals+["\{j}+1",packed,tail]+spell_match,tac=ar),
    @tactics.mp_tac(at("enc_send_symbol",supply_globals+[j,feed_prev,"APPEND(\{spell_r},\{tail})"]+spell_match)),
    arw([]),@tactics.ants_tac,ar])
  let _ = lemma("enc_spell_match","∀ xs : \{bs}, ∀ d : Num, ∀ ll : List[Num], ∀ dl : List[Num], \{valid} → "+
    spell_case.replace_all(old=fast_u,new="EmitMatch(\{xs},\{spell_d})"),
    seq([gen(),@tactics.disch_then(@tactics.strip_assume_tac),prep,
      arw([thm("packet_append"),l("LENGTH_APPEND"),thm("field_end_append"),thm("write_fields_append"),
        @equal.gsym(l("APPEND_ASSOC")),a("ADD_ASSOC")]),
      @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac),@list.List([@int.asm_arith_tac,read,send]))]))
  let _ = lemma("enc_spell_token",spell_vars+"\{spell_ok} → \{spell_case}",
    seq([gen(),@tactics.struct_cases_tac(@bool.spec(tm(fast_u),@ind_types.cases("fixedToken"))),
      rw([thm("token_ok"),thm("match_span")]),@tactics.disch_then(@tactics.strip_assume_tac),
      @tactics.first(@list.List([seq([@tactics.match_mp_tac(thm("enc_spell_byte")),arw([])]),
        seq([@tactics.match_mp_tac(thm("enc_spell_match")),both([thm("enc_token_word")]),arw([])])]))]))
}

// A record is read once. A match then uses the latched record for a
// second pass, without advancing the cursor. The final record is the
// synthesized EOB and is never fetched from memory.

///|
let feed_vars = "∀ a : Num, ∀ b : Num, ∀ c : Num, ∀ d : Num, "

///|
let feed_limits = "a <= 285 && b < 32 && c < 30 && d < 8192"

///|
let feed_packed = "enc_pack_token(a,b,c,d)"

///|
let feed_prev = "(prev : Word[32])"

///|
let feed_words = "(ws : \{word_list})"

///|
let feed_head = "(front : \{word_list})"

///|
let feed_tail = "(tail : \{fast_fields_ty})"

///|
let feed_end = "[(7,0)]"

///|
fn feed_rules() -> Unit raise {
  let a = @arith.thm
  let w = @words.thm
  let fields = fast_fields_ty
  let rem = "fields,tail"
  let pair = [@pair.thm("FST"),@pair.thm("SND")]
  def("enc_slice","enc_slice(c,n,k,y,(fields : \{fields}),(tail : \{fields})) == "+
    "(enc_code_width(n) && n <= 9 && n+k <= 18 && c < EXP(2,n) && y < EXP(2,k) && "+
    "(fields == CONS((n,reverse_bits(n,c)),CONS((k,y),tail)) || "+
    "k == 0 && y == 0 && fields == CONS((n,reverse_bits(n,c)),tail)))")
  let slice = "enc_slice(c,width,k,y,\{rem})"
  let _ = lemma("enc_backlog_slice",backlog_vars+"∀ c : Num, ∀ width : Num, ∀ k : Num, ∀ y : Num, ∀ tail : \{fields}, "+
    "\{backlog} && \{slice} → enc_backlog(prefix,n+(width+k),x+EXP(2,n)*(reverse_bits(width,c)+EXP(2,width)*y),tail,wire,carry,rembits)",
    seq([rw([thm("enc_slice")]),strip(),
      @tactics.undisch_tac(tm(backlog)),arw([thm("enc_backlog_push"),a("MULT_CLAUSES"),a("ADD_CLAUSES"),a("EXP_ADD"),
        a("ADD_ASSOC"),arith("∀ u : Num, ∀ v : Num, ∀ z : Num, ∀ b : Num, ∀ c : Num, u+v*(z+b*c) == (u+v*z)+v*b*c")])]))
  let sym = "(s : Num)"
  let _ = lemma("enc_symbol_fits","∀ s : Num, s <= 285 → enc_code_width(fixed_width(s)) && "+
    "fixed_code(s) < EXP(2,fixed_width(s)) && fixed_width(s) <= 9",
    seq([rw([thm("fixed_width"),thm("fixed_code"),thm("enc_code_width")]),strip(),
      @tactics.repeat_tac(@class.cond_cases_tac),calc(),rw([]),@int.asm_arith_tac]))
  let _ = lemma("enc_plain_pack","∀ s : Num, enc_pack_token(s,0,0,0) == word(s)",
    seq([gen(),rw([thm("enc_pack_token")]),@tactics.conv_tac(@words.word_reduce_conv),rw([w("WORD_OR_0")])]))
  let _ = lemma("enc_plain_slice","∀ s : Num, ∀ tail : \{fields}, s <= 256 → "+
    "enc_slice(fixed_code(s),fixed_width(s),enc_lbits(s),0,CONS((fixed_width(s),fixed_litlen(s)),tail),tail)",
    seq([strip(),get_fact("enc_symbol_fits",[sym]),have("!(\{sym} >= 265)",@int.asm_arith_tac),
      arw([thm("enc_slice"),thm("enc_lbits"),thm("fixed_litlen")]),calc(),arw([]),@int.asm_arith_tac]))
  let _ = lemma("enc_eob_slice","enc_slice(fixed_code(256),fixed_width(256),enc_lbits(256),0,\{feed_end},NIL)",
    seq([@tactics.mp_tac(at("enc_plain_slice",["256","(NIL : \{fields})"])),
      rw(["fixed_litlen","fixed_code","fixed_width"].map(thm)),calc(),rw([arith("7 == SUC(SUC(SUC(SUC(SUC(SUC(SUC(0)))))))"),thm("reverse_bits")]),calc(),rw([])]))
  let n = packet_n
  let d = "(d : Num)"
  let li = "fixed_length_index(\{n})"
  let di = "fixed_distance_index(\{d})"
  let sc = "(\{li}+257)"
  let b = "(\{n}-FST(length_formula(\{li})))"
  let e = "(\{d}-FST(distance_formula(\{di})))"
  let lk = "SND(length_formula(\{li}))"
  let dk = "SND(distance_formula(\{di}))"
  let pair_fields = "CONS((5,fixed_dist(\{di})),CONS((\{dk},\{e}),\{feed_tail}))"
  let _ = lemma("enc_match_slices","∀ n : Num, ∀ d : Num, ∀ tail : \{fields}, "+
    "3 <= n && n <= 258 && 1 <= d && d <= 32768 → "+
    "\{sc} <= 285 && \{sc} > 256 && \{b} < 32 && \{di} < 30 && \{e} < 8192 && "+
    "enc_slice(fixed_code(\{sc}),fixed_width(\{sc}),enc_lbits(\{sc}),\{b},"+
    "CONS((fixed_width(\{sc}),fixed_litlen(\{sc})),CONS((\{lk},\{b}),\{pair_fields})),\{pair_fields}) && "+
    "enc_slice(\{di},5,enc_dbits(\{di}),\{e},\{pair_fields},tail)",
    seq([strip(),get_fact("fixed_length_index_range",[n]),get_fact("fixed_distance_index_range",[d]),
      get_fact("enc_length_max",[li]),get_fact("enc_distance_max",[di]),get_fact("enc_symbol_fits",[sc]),
      get_fact("enc_length_width",[li]),get_fact("enc_distance_width",[di]),
      have("EXP(2,\{lk}) <= EXP(2,5) && EXP(2,\{dk}) <= EXP(2,13)",seq([rw([a("LE_EXP")]),@int.asm_arith_tac])),
      @logic.split_conjs(),@tactics.rule_assum_tac(t=>@equal.conv_rule(@calc_num.num_reduce_conv,t)),
      arw(["enc_slice","fixed_litlen","fixed_dist"].map(thm)+pair),rw([thm("enc_code_width")]),calc(),arw([]),@int.asm_arith_tac]))
  let args = "ws,(j : Num),(second : Bool),\{feed_prev},(fields : \{fields})"
  let exist = "(∃ a : Num, ∃ b : Num, ∃ c : Num, ∃ d : Num, ∃ tail : \{fields}, \{feed_limits} && "
  let loaded = "(if j == LENGTH(ws) { word(256) } else { EL(j,ws) })"
  prim("enc_feed","enc_feed(0,(ws : \{word_list}),(j : Num),(second : Bool),\{feed_prev},(fields : \{fields})) == "+
    "(!second && j == LENGTH(ws)+1 && fields == NIL) && "+
    "enc_feed(SUC(k),\{args}) == (j <= LENGTH(ws) && \{exist}"+
    "(if second { prev == \{feed_packed} && enc_slice(c,5,enc_dbits(c),d,\{rem}) && enc_feed(k,ws,j,false,prev,tail) } "+
    "else { \{loaded} == \{feed_packed} && enc_slice(fixed_code(a),fixed_width(a),enc_lbits(a),b,\{rem}) && "+
    "enc_feed(k,ws,j+1,a > 256,\{feed_packed},tail) })))")
  let _ = lemma("enc_feed_end","∀ ws : \{word_list}, ∀ prev : Word[32], enc_feed(SUC(0),ws,LENGTH(ws),false,prev,\{feed_end})",
    seq([gen(),rw([thm("enc_feed"),a("LE_REFL")]),exs(["256","0","0","0","(NIL : \{fields})"]),
      rw([thm("enc_eob_slice"),thm("enc_plain_pack")]),calc(),rw([])]))
}

///|
let feed_index = "(j : Num)"

///|
let feed_second = "(second : Bool)"

///|
let feed_args : Array[String] = ["(k : Num)",feed_words,feed_index,feed_second,feed_prev,backlog_fs]

///|
let feed_state = "enc_feed(\{feed_args.join(",")})"

///|
let feed_loaded = "(if j == LENGTH(ws) { word(256) } else { EL(j,ws) })"

///|
fn feed_cases() -> Unit raise {
  let vars = "∀ k : Num, ∀ ws : \{word_list}, ∀ j : Num, ∀ second : Bool, ∀ prev : Word[32], ∀ fields : \{fast_fields_ty}, "
  let _ = lemma("enc_feed_position",vars+"\{feed_state} → j <= LENGTH(ws)+1 && "+
    "(LENGTH(ws) < j → k == 0 && !second && fields == NIL)",
    seq([@nums.induct_tac,rw([thm("enc_feed")]),strip(),arw([]),@tactics.first(@list.List([@int.asm_arith_tac,@meson.asm_meson_tac(ths([]))]))]))
  let cases = feed_vars.replace_all(old="∀",new="∃")+"∃ tail : \{fast_fields_ty}, ∃ m : Num, \{feed_limits} && k == SUC(m) && "
  for dist in [true,false] {
    let cond = if dist {"second"} else {"!second && j <= LENGTH(ws)"}
    let goal = if dist {
      "prev == \{feed_packed} && enc_slice(c,5,enc_dbits(c),d,fields,tail) && enc_feed(m,ws,j,false,prev,tail)"
    } else {
      "\{feed_loaded} == \{feed_packed} && enc_slice(fixed_code(a),fixed_width(a),enc_lbits(a),b,fields,tail) && "+
      "enc_feed(m,ws,j+1,a > 256,\{feed_packed},tail)"
    }
    let name = if dist {"enc_feed_distance"} else {"enc_feed_symbol"}
    let _ = lemma(name,vars+"\{feed_state} && \{cond} → (\{cases}\{goal})",
      @tactics.thenl(@nums.induct_tac,@list.List([
        seq([rw([thm("enc_feed")]),strip(),@tactics.first(@list.List([@int.asm_arith_tac,@meson.asm_meson_tac(ths([]))]))]),
        seq([gen(),@class.asm_cases_tac(tm(feed_second)),arw([thm("enc_feed")]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
          exs(["(a : Num)","(b : Num)","(c : Num)","(d : Num)",feed_tail,"(k : Num)"]),arw([])]),
      ])))
  }
}

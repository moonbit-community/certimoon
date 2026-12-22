// The token buffer has an initialized prefix and an arbitrary suffix.
// Keep the source bytes of a match in the logical token only. The machine
// word and the price both use its length and distance.

///|
let token_list = "List[FixedToken]"

///|
let fast_ts = "(ts : \{token_list})"

///|
let fast_u = "(u : FixedToken)"

///|
let fast_seed_bytes = "(seed : \{bs})"

///|
let fast_prior = "(prior : \{bs})"

///|
let fast_fields_ty = "List[(Num,Num)]"

///|
fn token_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let pair = [@pair.thm("FST"),@pair.thm("SND")]
  let li = "fixed_length_index(LENGTH(xs))"
  let di = "fixed_distance_index(d)"
  let sym = "\{li}+257"
  let lx = "LENGTH(xs)-FST(length_formula(\{li}))"
  let dx = "d-FST(distance_formula(\{di}))"
  let lw = "SND(length_formula(\{li}))"
  let dw = "SND(distance_formula(\{di}))"
  let price = "\{lw}+\{dw}+(fixed_width(\{sym})+5)"
  prim("enc_token_word","enc_token_word(EmitByte(b)) == (word_zx(b) : Word[32]) && "+
    "enc_token_word(EmitMatch(xs,d)) == enc_pack_token(\{sym},\{lx},\{di},\{dx})",on="fixedToken")
  def("enc_price","enc_price(\{fast_ts}) == 10+SND(pack_fields(token_stream(ts)))")
  def("enc_token_cost","enc_token_cost(\{fast_u}) == SND(pack_fields(token_fields(u)))")
  let fields = ["enc_token_cost","token_fields","pack_fields","append_bits"].map(thm)+pair+[a("ADD_CLAUSES")]
  let _ = lemma("enc_literal_cost","∀ b : Word[8], enc_token_cost(EmitByte(b)) == fixed_width(val(b))",rw(fields))
  let d = "(d : Num)"
  let n = "LENGTH(\{xs})"
  let hyp = "3 <= LENGTH(xs) && LENGTH(xs) <= 258 && 1 <= d && d <= 32768"
  let _ = lemma("enc_match_cost","∀ xs : \{bs}, ∀ d : Num, \{hyp} → enc_token_cost(EmitMatch(xs,d)) == \{price}",
    seq([strip(),get_fact("fixed_length_index_range",[n]),get_fact("fixed_distance_index_range",[d]),
      have("257+fixed_length_index(\{n}) == fixed_length_index(\{n})+257",@int.arith_tac),
      asimp(fields+[thm("length_formula_correct"),thm("distance_formula_correct")]),@int.arith_tac]))
  for (name,num,bits) in [("length",29,5),("distance",30,13)] {
    let _ = lemma("enc_"+name+"_max","∀ i : Num, i < \{num} → SND(\{name}_formula(i)) <= \{bits}",
      seq([@tactics.conv_tac(@calc_num.expand_cases_conv),rw([thm(name+"_formula")]),calc(),rw(pair),calc(),rw([])]))
  }
  let lit = seq([rw([thm("enc_literal_cost")]),@tactics.mp_tac(at("fixed_width_range",["val((b : Word[8]))"])),@int.arith_tac])
  let _ = lemma("enc_literal_max","∀ b : Word[8], enc_token_cost(EmitByte(b)) <= 32",seq([gen(),lit]))
  let _ = lemma("enc_match_max","∀ xs : \{bs}, ∀ d : Num, \{hyp} → enc_token_cost(EmitMatch(xs,d)) <= 32",
    seq([strip(),get_fact("fixed_length_index_range",[n]),get_fact("fixed_distance_index_range",[d]),
      get_fact("enc_length_max",["fixed_length_index(\{n})"]),get_fact("enc_distance_max",["fixed_distance_index(\{d})"]),
      get_fact("enc_match_cost",[xs,d]),@tactics.mp_tac(at("fixed_width_range",["fixed_length_index(\{n})+257"])),
      @int.asm_arith_tac]))
  let _ = lemma("enc_token_max","∀ u : FixedToken, ∀ seed : \{bs}, ∀ prior : \{bs}, "+
    "token_ok(u,seed,prior) → enc_token_cost(u) <= 32 && LENGTH(prior) < LENGTH(token_push(u,prior))",
    seq([gen(),@tactics.struct_cases_tac(@bool.spec(tm(fast_u),@ind_types.cases("fixedToken"))),
      rw(["token_ok","token_push","match_span"].map(thm)+[l("LENGTH"),l("LENGTH_APPEND"),l("LENGTH_REVERSE")]),
      strip(),asimp([thm("enc_literal_max"),thm("enc_match_max")]),@int.asm_arith_tac]))
  let snoc = "APPEND(ts,[u])"
  let uvars = "∀ ts : \{token_list}, ∀ u : FixedToken, "
  let vars = uvars+"∀ seed : \{bs}, ∀ prior : \{bs}, "
  let _ = lemma("enc_token_snoc",vars+
    "(tokens_ok(\{snoc},seed,prior) == (tokens_ok(ts,seed,prior) && token_ok(u,seed,token_replay(ts,prior)))) && "+
    "token_replay(\{snoc},prior) == token_push(u,token_replay(ts,prior)) && "+
    "token_stream(\{snoc}) == APPEND(token_stream(ts),token_fields(u))",
    seq([@lists.list_induct_tac,arw(["tokens_ok","token_replay","token_stream"].map(thm)+
      [l("APPEND"),l("APPEND_NIL"),l("APPEND_ASSOC"),@class.taut(tm("(a && (b && c)) == ((a && b) && c)"))])]))
  let streams = @bool.conjuncts_rule(at("enc_token_snoc",[fast_ts,fast_u,fast_seed_bytes,fast_prior])).to_array()
  let _ = lemma("enc_price_snoc",uvars+"enc_price(\{snoc}) == enc_price(ts)+enc_token_cost(u)",
    seq([gen(),@tactics.mp_tac(at("field_end_append",["token_stream(\{fast_ts})","token_fields(\{fast_u})","0"])),
      rw([thm("enc_price"),thm("enc_token_cost"),streams[2],thm("field_end_width")]),@int.arith_tac]))
  let _ = lemma("enc_price_nil","enc_price(NIL) == 10",
    rw([thm("enc_price"),thm("token_stream"),thm("pack_fields"),@pair.thm("SND"),a("ADD_CLAUSES")]))
  let _ = lemma("enc_price_width","∀ last : Bool, ∀ ts : \{token_list}, "+
    "enc_price(ts) == SND(encode_fixed_block(last,ts))",
    seq([rw([thm("enc_price"),thm("fixed_block_width")]),@int.arith_tac]))
}

///|
let fixed_phase = "Tokens(last,fixed_litlen_lengths,fixed_dist_lengths)"

///|
let fixed_env : String = gz_vars+"∀ seed : \{bs}, ∀ h : \{bs}, ∀ last : Bool, "

///|
let fixed_cmd : String = "phase_command(\{fixed_phase},seed,32768,input,p,h)"

///|
fn fixed_fact(name : String,args : Array[String],tac : @tactics.Tactic) -> @tactics.Tactic raise {
  seq([@tactics.mp_tac(at(name,args)),@tactics.thenl(@tactics.ants_tac,@list.List([
    tac,@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
  ]))])
}

///|
fn fixed_command_rules() -> Unit raise {
  let ip = "(input : \{bs})"
  let p = "(p : Num)"
  let n = "(n : Num)"
  let d = "(d : Num)"
  let b = "(b : Word[8])"
  let rules = ["phase_command","token_command"].map(thm)+[@pair.thm("FST"),@pair.thm("SND")]
  let _ = lemma("fixed_width_range","∀ s : Num, 7 <= fixed_width(s) && fixed_width(s) <= 9",
    seq([rw([thm("fixed_width")]),gz_gen,gz_split([]),@int.asm_arith_tac]))
  def("fixed_field","fixed_field(input,p,w,v) == (in_bits(input,p,w) && le_bits(input,p,w) == v)")
  def("fixed_symbol_field","fixed_symbol_field(input,p,s) == fixed_field(input,p,fixed_width(s),fixed_litlen(s))")
  let _ = lemma("fixed_read_symbol",gz_vars+"∀ s : Num, s < 288 && fixed_symbol_field(input,p,s) → "+
    "decode_symbol(input,p,fixed_litlen_lengths,15) == (s,p+fixed_width(s)) && !(p+fixed_width(s) == 0)",
    seq([rw([thm("fixed_symbol_field"),thm("fixed_field")]),gz_strip,
      @tactics.first(@list.List([@logic.solve(store_simp([thm("fixed_litlen_inverse_15")])),
        seq([@tactics.mp_tac(at("fixed_width_range",["(s : Num)"])),@int.asm_arith_tac])]))]))
  let _ = lemma("fixed_literal_inverse",fixed_env+"∀ b : Word[8], fixed_symbol_field(input,p,val(b)) → "+
    "\{fixed_cmd} == (false,ZState(p+fixed_width(val(b)),CONS(b,h),\{fixed_phase}))",
    seq([gz_strip,@tactics.assume_tac(at("val_byte_bound",[b])),
      fixed_fact("fixed_read_symbol",[ip,p,"val(\{b})"],seq([arw([]),@int.asm_arith_tac])),
      have("!(285 < val(\{b}))",@int.asm_arith_tac),arw(rules+[@words.thm("WORD_VAL")])]),kind="theorem")
  let _ = lemma("fixed_eob_inverse",fixed_env+"fixed_symbol_field(input,p,256) → "+
    "\{fixed_cmd} == (last,ZState(p+7,h,Header))",
    seq([gz_strip,fixed_fact("fixed_read_symbol",[ip,p,"256"],arw([arith("256 < 288")])),
      arw(rules+[arith("!(285 < 256) && !(256 < 256)")]),rw([thm("fixed_width")]),store_calc,rw([])]),kind="theorem")
  let li = "fixed_length_index(\{n})"
  let di = "fixed_distance_index(\{d})"
  let sym = "257+\{li}"
  let q = "\{p}+fixed_width(\{sym})"
  let k = "EL(\{li},len_extra)"
  let r = "\{q}+\{k}"
  let m = "EL(\{di},dist_extra)"
  let endpos = "\{r}+5+\{m}"
  def("fixed_match_end","fixed_match_end(p,n,d) == \{endpos}")
  def("fixed_match_fields","fixed_match_fields(input,p,n,d) == ("+
    "fixed_symbol_field(input,p,\{sym}) && fixed_field(input,\{q},\{k},n-EL(\{li},len_base)) && "+
    "fixed_field(input,\{r},5,fixed_dist(\{di})) && fixed_field(input,\{r}+5,\{m},d-EL(\{di},dist_base)))")
  let _ = lemma("fixed_match_inverse",fixed_env+"∀ n : Num, ∀ d : Num, "+
    "3 <= n && n <= 258 && 1 <= d && d <= 32768 && d <= LENGTH(h)+LENGTH(seed) && "+
    "fixed_match_fields(input,p,n,d) → "+
    "\{fixed_cmd} == (false,ZState(fixed_match_end(p,n,d),seed_copy(n,d,h,seed),\{fixed_phase}))",
    seq([rw([thm("fixed_match_fields"),thm("fixed_field")]),gz_strip,
      fixed_fact("fixed_length_index_correct",[n],arw([])),fixed_fact("fixed_distance_index_correct",[d],arw([])),
      fixed_fact("fixed_read_symbol",[ip,p,sym],seq([arw([]),@int.asm_arith_tac])),
      fixed_fact("fixed_dist_inverse_15",[ip,r,di],arw([])),
      have("!(285 < \{sym}) && !(\{sym} < 256) && !(\{sym} == 256) && "+
        "(\{sym})-257 == \{li} && !(\{r}+5 == 0) && !(30 <= \{di})",@int.asm_arith_tac),
      @logic.split_conjs(),arw(rules+["length_command","distance_command","match_command","fixed_match_end"].map(thm))]),
    kind="theorem",doc="The extra fields invert the RFC tables. The full match reads the evolving seeded history, including overlaps.")
}

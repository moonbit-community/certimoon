// Dynamic fields use the same length and distance partitions as Fast.
// The distance alphabet may be empty until an actual match needs a code.

///|
let dynamic_phase = "Tokens(last,ll,dl)"

///|
let dynamic_env : String = fixed_env+"∀ ll : \{ns}, ∀ dl : \{ns}, "

///|
let dynamic_cmd : String = "phase_command(\{dynamic_phase},seed,32768,input,p,h)"

///|
let dynamic_trees_ok = "valid_litlen_tree(ll) && valid_distance_tree(dl) && "

///|
fn dynamic_token_rules() -> Unit raise {
  let ip = "(input : \{bs})"
  let p = "(p : Num)"
  let n = "(n : Num)"
  let d = "(d : Num)"
  let b = "(b : Word[8])"
  let ll = "(ll : \{ns})"
  let dl = "(dl : \{ns})"
  let j = "(j : Num)"
  let rules = ["phase_command","token_command"].map(thm)+[@pair.thm("FST"),@pair.thm("SND")]
  let _ = lemma("dynamic_read_symbol",gz_vars+"∀ ls : \{ns}, ∀ j : Num, "+
    "(valid_litlen_tree(ls) || valid_distance_tree(ls)) && dynamic_symbol(input,p,ls,j) → "+
    "decode_symbol(input,p,ls,15) == (j,p+EL(j,ls)) && !(p+EL(j,ls) == 0)",
    seq([gz_gen,@tactics.disch_tac,@tactics.match_mp_tac(thm("dynamic_symbol_inverse")),
      @tactics.pop_assum(t=>@tactics.mp_tac(t)),
      rw([thm("valid_litlen_tree"),thm("valid_distance_tree"),thm("dynamic_symbol"),
        @equal.gsym(@lists.thm("ALL_EL")),arith("1 <= 15")]),
      gz_strip,arw([]),@tactics.try_tac(@tactics.first_x_assum(t=>@tactics.mp_tac(@bool.spec(tm(j),t)))),arw([]),@int.asm_arith_tac]))
  let _ = lemma("dynamic_literal_inverse",dynamic_env+"valid_litlen_tree(ll) && "+
    "dynamic_symbol(input,p,ll,val((b : Word[8]))) → "+
    "\{dynamic_cmd} == (false,ZState(p+EL(val(b),ll),CONS(b,h),\{dynamic_phase}))",
    seq([gz_strip,@tactics.assume_tac(at("val_byte_bound",[b])),
      fixed_fact("dynamic_read_symbol",[ip,p,ll,"val(\{b})"],arw([])),
      have("!(285 < val(\{b}))",@int.asm_arith_tac),arw(rules+[@words.thm("WORD_VAL")])]),kind="theorem")
  let _ = lemma("dynamic_eob_inverse",dynamic_env+"valid_litlen_tree(ll) && dynamic_symbol(input,p,ll,256) → "+
    "\{dynamic_cmd} == (last,ZState(p+EL(256,ll),h,Header))",
    seq([gz_strip,fixed_fact("dynamic_read_symbol",[ip,p,ll,"256"],arw([])),
      arw(rules+[arith("!(285 < 256) && !(256 < 256)")])]),kind="theorem")
  let li = "fixed_length_index(\{n})"
  let di = "fixed_distance_index(\{d})"
  let sym = "257+\{li}"
  let q = "\{p}+EL(\{sym},\{ll})"
  let k = "EL(\{li},len_extra)"
  let r = "\{q}+\{k}"
  let s = "\{r}+EL(\{di},\{dl})"
  let m = "EL(\{di},dist_extra)"
  def("dynamic_match_end","dynamic_match_end(p,n,d,ll,dl) == \{s}+\{m}")
  def("dynamic_match_fields","dynamic_match_fields(input,p,n,d,ll,dl) == ("+
    "dynamic_symbol(input,p,ll,\{sym}) && fixed_field(input,\{q},\{k},n-EL(\{li},len_base)) && "+
    "dynamic_symbol(input,\{r},dl,\{di}) && fixed_field(input,\{s},\{m},d-EL(\{di},dist_base)))")
  let _ = lemma("dynamic_match_inverse",dynamic_env+"∀ n : Num, ∀ d : Num, "+dynamic_trees_ok+
    "3 <= n && n <= 258 && 1 <= d && d <= 32768 && d <= LENGTH(h)+LENGTH(seed) && "+
    "dynamic_match_fields(input,p,n,d,ll,dl) → "+
    "\{dynamic_cmd} == (false,ZState(dynamic_match_end(p,n,d,ll,dl),seed_copy(n,d,h,seed),\{dynamic_phase}))",
    seq([rw([thm("dynamic_match_fields"),thm("fixed_field")]),gz_strip,
      fixed_fact("fixed_length_index_correct",[n],arw([])),fixed_fact("fixed_distance_index_correct",[d],arw([])),
      fixed_fact("dynamic_read_symbol",[ip,p,ll,sym],arw([])),fixed_fact("dynamic_read_symbol",[ip,r,dl,di],arw([])),
      have("!(285 < \{sym}) && !(\{sym} < 256) && !(\{sym} == 256) && "+
        "(\{sym})-257 == \{li} && !(30 <= \{di})",@int.asm_arith_tac),
      @logic.split_conjs(),arw(rules+["length_command","distance_command","match_command","dynamic_match_end"].map(thm))]),
    kind="theorem")
}

///|
fn standard_rules() -> Unit raise {
  dynamic_token_rules()
  dynamic_emit_rules()
  standard_walk_rules()
  dynamic_block_rules()
  standard_inflate_rules()
  standard_framing_rules()
  standard_cost_rules()
}

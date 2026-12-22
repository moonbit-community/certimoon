///|
fn fixed_symbols() -> Unit raise {
  def("fixed_width","fixed_width(s) == (if s < 144 { 8 } else if s < 256 { 9 } else if s < 280 { 7 } else { 8 })")
  def("fixed_code","fixed_code(s) == (if s < 144 { s+48 } else if s < 256 { s+256 } else if s < 280 { s-256 } else { s-88 })")
  def("fixed_litlen","fixed_litlen(s) == reverse_bits(fixed_width(s),fixed_code(s))")
  def("fixed_dist","fixed_dist(s) == reverse_bits(5,s)")
  let ip = "(input : \{bs})"
  let p = "(p : Num)"
  let s = "(s : Num)"
  for (lens,maxdepth) in [("fixed_litlen_lengths",9),("fixed_dist_lengths",5)] {
    let dist = maxdepth == 5
    let width = if dist { "5" } else { "fixed_width(s)" }
    let enc = if dist { "fixed_dist" } else { "fixed_litlen" }
    let lim = if dist { 30 } else { 288 }
    for depth in [maxdepth,15] {
      let path = (w : Int,c : String) => {
        let slots = thm("fixed_slots_\{w}")
        let sym = thm("fixed_symbol_\{w}")
        let rule = @equal.conv_rule(@calc_num.num_reduce_conv,at("canonical_code_inverse",
          [(w-1).to_string(),ip,p,lens,(depth-w).to_string(),c]))
        let first = [slots,thm(enc),thm("fixed_code"),thm("fixed_width")]
        let specialize_code = if dist { @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm(enc)]))) } else {
          seq([have("fixed_width(\{s}) == \{w} && fixed_code(s) == (\{c})",arw(first)),
            @tactics.pop_assum(t=>seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm(enc),t]))),rw([t])]))])
        }
        seq([specialize_code,@tactics.mp_tac(rule),
          @tactics.thenl(@tactics.ants_tac,@list.List([
            seq([arw(first),gz_split([]),@int.asm_arith_tac]),
            seq([@tactics.disch_then(t=>rw([t,slots])),
              have("(\{c})-first(\{lens},\{w}) < count(\{lens},\{w})",seq([rw([slots]),@int.asm_arith_tac])),
              @tactics.rule_assum_tac(@simp.rewrite_rule(ths([slots]))),
              store_simp([sym,thm("fixed_width"),@pair.thm("PAIR_EQ")]),gz_split([]),@int.asm_arith_tac]),
          ]))])
      }
      let lit = if dist { path(5,s) } else { @tactics.thenl(@class.asm_cases_tac(tm("\{s} < 144")),@list.List([
        path(8,"\{s}+48"),
        @tactics.thenl(@class.asm_cases_tac(tm("\{s} < 256")),@list.List([
          path(9,"\{s}+256"),
          @tactics.thenl(@class.asm_cases_tac(tm("\{s} < 280")),@list.List([path(7,"\{s}-256"),path(8,"\{s}-88")])),
        ])),
      ])) }
      let _ = lemma("\{enc}_inverse_\{depth}",gz_vars+"∀ s : Num, "+
        "s < \{lim} && in_bits(input,p,\{width}) && le_bits(input,p,\{width}) == \{enc}(s) → "+
        "decode_symbol(input,p,\{lens},\{depth}) == (s,p+\{width})",
        seq([gz_strip,lit]),kind="theorem")
    }
  }
}

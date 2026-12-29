// Starting at the first code at depth d excludes every earlier leaf.
// This avoids enumerating any bit strings or unfolding a 288-entry list.

///|
fn fixed_search_rules() -> Unit raise {
  let a = @arith.thm
  let vars = gz_vars+"∀ lens : \{ns}, ∀ k : Num, "
  let c = "fixed_prefix((n : Num),(input : \{bs}),(p : Num))"
  let admissible = "first((lens : \{ns}),n)+count(lens,n) <= \{c}"
  let step = "huff_search(SUC((k : Num)),(input : \{bs}),(p : Num)+(n : Num),(lens : \{ns}),n+1,\{c})"
  let value = "fixed_prefix(SUC(n),input,p)"
  let _ = lemma("fixed_probe","∀ n : Num, "+vars+
    "in_bits(input,p,SUC(n)) → \{step} == "+
    "(if first(lens,SUC(n)) <= \{value} && \{value} < first(lens,SUC(n))+count(lens,SUC(n)) { "+
    "(symbol_at(lens,SUC(n),\{value}-first(lens,SUC(n)),0),p+SUC(n)) } "+
    "else { huff_search(k,input,p+SUC(n),lens,SUC(n)+1,\{value}) })",
    seq([rw([thm("huff_search"),thm("fixed_prefix"),thm("in_bits"),
      arith("∀ n : Num, n+1 == SUC(n)"),a("ADD_CLAUSES")]),gz_strip,arw([])]))
  let facts = [thm("first"),thm("fixed_prefix"),thm("in_bits")]
  let weaken = seq([
    @tactics.mp_tac(at("stream_bit_bound",["(input : \{bs})","(p : Num)+(n : Num)"])),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths(facts))),rw(facts),@int.asm_arith_tac])
  let _ = lemma("fixed_prior","∀ n : Num, "+gz_vars+"∀ lens : \{ns}, "+
    "in_bits(input,p,SUC(n)) && first(lens,SUC(n)) <= \{value} → "+
    "in_bits(input,p,n) && \{admissible}",seq([gz_strip,weaken]))
  let add = arith("∀ n : Num, ∀ k : Num, SUC(n)+k == n+SUC(k)")
  let args = ["(n : Num)","(input : \{bs})","(p : Num)","(lens : \{ns})"]
  let k = "(k : Num)"
  let prior = @tactics.mp_tac(at("fixed_prior",args))
  let take = @tactics.disch_then(t=>@tactics.strip_assume_tac(t))
  let before = "first((lens : \{ns}),SUC((n : Num))) <= fixed_prefix(SUC(n),(input : \{bs}),(p : Num))"
  let after = "fixed_prefix(SUC((n : Num)),(input : \{bs}),(p : Num)) < "+
    "first((lens : \{ns}),SUC(n))+count(lens,SUC(n))"
  let probe = at("fixed_probe",args+[k])
  let _ = lemma("fixed_skip","∀ n : Num, "+vars+
    "in_bits(input,p,n) && \{admissible} → "+
    "decode_symbol(input,p,lens,n+k) == huff_search(k,input,p+n,lens,n+1,fixed_prefix(n,input,p))",
    @tactics.thenl(@nums.induct_tac,@list.List([
      rw([thm("decode_symbol"),a("ADD_CLAUSES"),thm("fixed_prefix")]),
      seq([gz_strip,have(before,@int.asm_arith_tac),have("!(\{after})",@int.asm_arith_tac),
        prior,arw([]),take,
        @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.ispecl(@list.List([
          "(input : \{bs})","(p : Num)","(lens : \{ns})","SUC(\{k})"].map(tm)),t))),
        @tactics.thenl(@tactics.ants_tac,@list.List([arw([]),@tactics.disch_tac])),
        @tactics.mp_tac(probe),arw([add])]),
    ])))
  let _ = lemma("canonical_code_inverse","∀ n : Num, "+vars+"∀ c : Num, "+
    "in_bits(input,p,SUC(n)) && c < EXP(2,SUC(n)) && "+
    "le_bits(input,p,SUC(n)) == reverse_bits(SUC(n),c) && "+
    "first(lens,SUC(n)) <= c && c < first(lens,SUC(n))+count(lens,SUC(n)) → "+
    "decode_symbol(input,p,lens,SUC(n)+k) == (symbol_at(lens,SUC(n),c-first(lens,SUC(n)),0),p+SUC(n))",
    seq([gz_strip,@tactics.mp_tac(at("reverse_bits_inverse",["SUC((n : Num))","(input : \{bs})","(p : Num)","(c : Num)"])),
      arw([]),@tactics.disch_tac,prior,arw([]),take,
      @tactics.mp_tac(at("fixed_skip",args+["SUC(\{k})"])),arw([]),
      @tactics.disch_tac,@tactics.mp_tac(probe),arw([add])]),kind="theorem")
}

// Choose the last base no larger than the value. In particular the
// length-258 bucket takes precedence over the last extra bit of 284.

///|
fn fixed_buckets() -> Unit raise {
  for (kind,table,bases,limit) in [
    ("length","len",[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,
      59,67,83,99,115,131,163,195,227,258],258),
    ("distance","dist",[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,
      513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577],32768),
  ] {
    let last = bases.length()-1
    let index = "fixed_"+kind+"_index"
    let mut body = last.to_string()
    for j=last;j>0;j=j-1 {
      body = "(if n < \{bases[j]} { \{j-1} } else { \{body} })"
    }
    def(index,"\{index}((n : Num)) == \{body}")
    let i = "\{index}((n : Num))"
    let formula = "\{kind}_formula(\{i})"
    let base = "EL(\{i},\{table}_base)"
    let k = "EL(\{i},\{table}_extra)"
    let valid = "\{bases[0]} <= n && n <= \{limit}"
    let strict = if kind=="length" { " && ((n == 258) == (\{i} == 28))" } else { "" }
    let _ = lemma(index+"_range","∀ n : Num, \{valid} → \{i} < \{bases.length()} && "+
      "FST(\{formula}) <= n && n-FST(\{formula}) < EXP(2,SND(\{formula}))\{strict}",
      seq([gz_strip,rw([thm(index)]),@tactics.repeat_tac(@class.cond_cases_tac),
        rw([thm(kind+"_formula")]),store_calc,rw([@pair.thm("FST"),@pair.thm("SND")]),
        store_calc,rw([@pair.thm("FST"),@pair.thm("SND")]),store_calc,@int.asm_arith_tac]))
    let _ = lemma(index+"_correct","∀ n : Num, \{valid} → \{i} < \{bases.length()} && "+
      "\{base}+(n-\{base}) == n && n-\{base} < EXP(2,\{k})\{strict}",
      seq([gz_strip,@tactics.mp_tac(at(index+"_range",["(n : Num)"])),arw([]),
        @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
        @tactics.mp_tac(at(kind+"_formula_correct",[i])),arw([]),
        @tactics.disch_then(t=>@tactics.rule_assum_tac(@simp.rewrite_rule(ths([t,@pair.thm("FST"),@pair.thm("SND")])))),
        arw([]),@int.asm_arith_tac]),kind="theorem")
  }
}

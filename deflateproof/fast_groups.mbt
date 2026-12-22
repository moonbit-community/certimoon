// The high set bit determines the bucket width. Forcing bit two
// (lengths) or one (distances) folds the initial singleton buckets
// into the same calculation. Length 258 is handled separately.

///|
fn fast_groups() -> Unit raise {
  let w = @words.thm
  let a = @arith.thm
  let x = "(x : Num)"
  let m = "(m : Num)"
  let k = "(k : Num)"
  let v = "word_or((word(\{x}) : Word[32]),word(\{m}))"
  let clz = "word_clz(\{v})"
  let any = lemma("enc_clz_or","∀ x : Word[32], ∀ y : Word[32], ∀ n : Num, "+
    "(n <= word_clz(word_or(x,y))) == (n <= word_clz(x) && n <= word_clz(y))",
    seq([rw([w("WORD_LE_CLZ"),w("BIT_WORD_OR_ALT")]),@meson.meson_tac(ths([]))]))
  let _ = lemma("enc_clz_band","∀ x : Num, ∀ m : Num, ∀ k : Num, "+
    "x < 4294967296 && m < 4294967296 && k < 32 && "+
    "(x < EXP(2,32-k) && m < EXP(2,32-k)) && !(x < EXP(2,32-(k+1)) && m < EXP(2,32-(k+1))) → "+
    "\{clz} == k",
    seq([strip(),have("\{k} <= \{clz} && !(\{k}+1 <= \{clz})",seq([
      rw([any,w("WORD_LE_CLZ_VAL"),w("DIMINDEX_32")]),val_words_tac(),@int.asm_arith_tac])),
      @int.asm_arith_tac]))
  let _ = lemma("enc_rfc_divmod","∀ m : Num, ∀ n : Num, ∀ q : Num, ∀ r : Num, "+
    "m == q*n+r && r < n → DIV(m,n) == q && MOD(m,n) == r",
    seq([strip(),@meson.asm_meson_tac(ths([a("DIV_UNIQ"),a("MOD_UNIQ")]))]))
  for (kind,base,high,g,c) in [("length",3,257,4,29),("distance",1,32768,2,30)] {
    let i = "fixed_\{kind}_index((n : Num))"
    let f = "\{kind}_formula(\{i})"
    let b = "FST(\{f})"
    let width = "SND(\{f})"
    let input = "((n : Num)-\{base})"
    let z = "word_clz(word_or((word(\{input}) : Word[32]),word(\{g})))"
    let div = "EXP(2,\{width})"
    let _ = lemma("enc_\{kind}_group","∀ n : Num, \{base} <= n && n <= \{high} → "+
      "\{z} == \{c}-\{width} && \{width} <= \{c} && \{g}*\{width} <= \{i} && "+
      "(DIV(\{input},\{div}) == \{i}-\{g}*\{width} && MOD(\{input},\{div}) == n-\{b})",
      seq([gen(),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),rw([thm("fixed_\{kind}_index")]),@tactics.repeat_tac(@class.cond_cases_tac),
        rw([thm(kind+"_formula")]),calc(),rw([@pair.thm("FST"),@pair.thm("SND")]),calc(),
        rw([]),@tactics.try_tac(@tactics.conj_tac),@tactics.first(@list.List([
          solve(seq([@tactics.match_mp_tac(thm("enc_clz_band")),calc(),@int.asm_arith_tac])),
          solve(seq([@tactics.match_mp_tac(thm("enc_rfc_divmod")),calc(),@int.asm_arith_tac])),
          @int.asm_arith_tac,
        ]))]),kind="theorem")
  }
  let i = "(i : Num)"
  let j = "(j : Num)"
  let c = "(c : Num)"
  let z = "(z : Num)"
  let g = "EXP(2,\{j})"
  let wk = "(word(\{k}) : Word[32])"
  let wx = "(word(\{x}) : Word[32])"
  let mask = "word_sub(word_jshl((word(1) : Word[32]),\{wk}),word(1))"
  let _ = lemma("enc_group_words","∀ x : Num, ∀ i : Num, ∀ j : Num, ∀ k : Num, ∀ z : Num, ∀ c : Num, ∀ r : Num, "+
    "x < 4294967296 && j < 32 && k < 32 && k <= c && z == c-k && \{g}*k <= i && "+
    "DIV(x,EXP(2,k)) == i-\{g}*k && MOD(x,EXP(2,k)) == r → "+
    "word_sub((word(\{c}) : Word[32]),word(\{z})) == word(k) && "+
    "word_add(word_jshl(\{wk},word(j)),word_jushr(\{wx},word(k))) == word(\{i}) && "+
    "word_and(\{wx},\{mask}) == word(r)",
    seq([strip(),get_fact("enc_sub",[c,z]),get_fact("enc_shl",[j,k]),get_fact("enc_shl",[k,"1"]),
      get_fact("enc_sub",["EXP(2,\{k})","1"],tac=seq([rw([arith("∀ j : Num, (1 <= j) == (0 < j)"),a("EXP_LT_0")]),@int.arith_tac])),
      have("\{c}-\{z} == \{k} && \{g}*\{k}+(\{i}-\{g}*\{k}) == \{i}",@int.asm_arith_tac),
      arw([a("MULT_CLAUSES"),@bool.conjunct1(w("WORD_AND_MASK_WORD")),w("word_jushr"),w("word_ushr"),w("DIMINDEX_32")]),
      val_words_tac(),asimp([a("MOD_LT"),@equal.gsym(w("WORD_ADD"))]),@int.asm_arith_tac]))
}

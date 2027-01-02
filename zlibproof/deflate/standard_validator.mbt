// The validator only trusts the histogram it builds itself. The incomplete
// cases are decided by the number of active symbols and the count at one.
// A zero distance alphabet returns early, without assigning any codes.

///|
fn std_shape() -> Unit raise {
  let l = @lists.thm
  let ls = "(ls : List[Num])"
  def("enc_used", "enc_used(\{ls}) == LENGTH(FILTER((x : Num) => !(x == 0),ls))")
  let all = "ALL((x : Num) => x <= 1,ls)"
  let empty = "ALL((x : Num) => x == 0,ls)"
  let hist = lemma(
    "enc_used_cases",
    "∀ ls : List[Num], count(ls,1) <= enc_used(ls) && " +
    "((enc_used(ls) == count(ls,1)) == \{all}) && ((enc_used(ls) == 0) == \{empty})",
    seq([
      rw([thm("enc_used"), thm("count"), arith("!(1 == 0)")]),
      @lists.list_induct_tac,
      rw([l("LENGTH"), l("FILTER"), l("ALL"), @arith.thm("LE_REFL")]),
      @logic.split_conjs(),
      @class.asm_cases_tac(tm("(h : Num) == 0")),
      @class.asm_cases_tac(tm("(h : Num) == 1")),
      arw([
        l("LENGTH"),
        arith("!(0 == 1)"),
        arith("!(1 == 0)"),
        arith("1 <= 1"),
        arith("0 <= 1"),
        arith("∀ i : Num, ∀ j : Num, (SUC(i) == SUC(j)) == (i == j)"),
        arith("∀ i : Num, ∀ j : Num, (SUC(i) <= SUC(j)) == (i <= j)"),
        @nums.thm("NOT_SUC"),
      ]),
      @int.asm_arith_tac,
    ]),
  )
  def(
    "enc_kraft",
    "enc_kraft((d : Num),used,ones,space,(allow : Bool)) == " +
    "(space == EXP(2,d) || (d == 15 && ((used == 1 && ones == 1) || (used == 0 && allow))))",
  )
  def(
    "enc_shape",
    "enc_shape(\{ls},(d : Num),allow) == (ALL((x : Num) => x <= d,ls) && " +
    "enc_kraft(d,enc_used(ls),count(ls,1),code_space(ls,d),allow))",
  )
  let rules = [
    thm("enc_shape"),
    thm("enc_kraft"),
    thm("tree_complete"),
    thm("tree_singleton"),
    arith("!(7 == 15)"),
  ]
  let _ = lemma(
    "enc_cl_shape",
    "∀ ls : List[Num], LENGTH(ls) == 19 && enc_shape(ls,7,false) → valid_code_tree(ls)",
    seq([rw([thm("valid_code_tree")] + rules)]),
  )
  let _ = lemma(
    "enc_ll_shape",
    "∀ ls : List[Num], 257 <= LENGTH(ls) && !(EL(256,ls) == 0) && enc_shape(ls,15,false) → valid_litlen_tree(ls)",
    seq([
      rw([
        thm("valid_litlen_tree"),
        arith("∀ n : Num, (256 < n) == (257 <= n)"),
      ] + rules),
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      @tactics.mp_tac(@bool.spec(tm(ls), hist)),
      arw([]),
      strip(),
      arw([]),
    ]),
  )
  let _ = lemma(
    "enc_dist_shape",
    "∀ ls : List[Num], enc_shape(ls,15,true) → valid_distance_tree(ls)",
    seq([
      rw([thm("valid_distance_tree")] + rules),
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      @tactics.mp_tac(@bool.spec(tm(ls), hist)),
      arw([]),
      strip(),
      arw([]),
    ]),
  )
}

///|
fn std_kraft() -> Unit raise {
  let _ = lemma(
    "enc_or_zero",
    "∀ p : Bool, ∀ q : Bool, (word_or(wasm_bool(p),wasm_bool(q)) == word(0)) == !(p || q)",
    seq([
      gen(),
      @class.bool_cases_tac(tm("(p : Bool)")),
      @class.bool_cases_tac(tm("(q : Bool)")),
      rw([@wasm.thm("wasm_bool")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
    ]),
  )
  def("enc_depth", "enc_depth((d : Num)) == (d == 7 || d == 15)")
  def("enc_deep", "enc_deep((d : Num)) == (d == 15)")
}

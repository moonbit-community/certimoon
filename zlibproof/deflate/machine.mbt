// Bridges for the unsigned arithmetic produced by the release compiler.

///|
fn machine_rules() -> Unit raise {
  let w = @words.thm
  let num = [w("VAL_WORD"), w("DIMINDEX_32")]
  let _ = lemma(
    "zempty_address",
    "∀ p : Word[32], val(p)+0 <= 4294967296",
    seq([gen(),@tactics.mp_tac(@bool.ispec(tm(as_word("p")),w("VAL_BOUND"))),
      rw([w("DIMINDEX_32")]),calc(),@int.asm_arith_tac]),
  )
  let small = lemma(
    "zval",
    "∀ m : Num, m < 4294967296 → val((word(m) : Word[32])) == m",
    seq([strip(), rw(num), calc(), asimp([@arith.thm("MOD_LT")])]),
  )
  let _ = lemma(
    "zmod",
    "∀ a : Num, a < 4294967296 → word_umod((word(a) : Word[32]),word(65521)) == word(MOD(a,65521))",
    seq([
      strip(),
      rw([w("word_umod"), w("modular")]),
      asimp([small, arith("65521 < 4294967296")]),
    ]),
  )
  let _ = lemma(
    "zand_bool",
    "∀ p : Bool, ∀ q : Bool, (word_and(wasm_bool(p),wasm_bool(q)) == word(0)) == !(p && q)",
    seq([
      gen(),
      @class.bool_cases_tac(tm("(p : Bool)")),
      @class.bool_cases_tac(tm("(q : Bool)")),
      rw([@wasm.thm("wasm_bool")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
    ]),
  )
  for (k, m) in [(16, 65535)] {
    @logic.record(
      "zmask_\{m}",
      @equal.conv_rule(
        @calc_num.num_reduce_conv,
        @bool.gen(
          tm("(x : Word[32])"),
          at("val_low_mask", ["(x : Word[32])", k.to_string()]),
        ),
      ),
    )
  }
}

///|
fn select_rule() -> Unit raise {
  let push = lemma(
    "zpush",
    "∀ v : List[Value], ∀ l : List[Value], ∀ R : \{rty}, ∀ ys : List[Value], \{state_all}(∃ xs : List[Value], vs == APPEND(xs,ys) && st(v,l,R,xs,lc,gs,ms,h)) == st(APPEND(v,ys),l,R,vs,lc,gs,ms,h)",
    seq([rw([thm("st")]), @meson.meson_tac(ths([]))]),
  )
  let pick = at("sl_select", [
    "st((v : List[Value]),(l : List[Value]),(R : \{rty}))",
    "(NONE : Option[Valtype])",
    "(x : Value)",
    "(y : Value)",
    "(c : Word[32])",
  ])
  @logic.record("zselect", @bool.gen_all(@simp.rewrite_rule(ths([push]))(pick)))
}

///|
fn get_fact(
  name : String,
  args : Array[String],
  tac~ : @tactics.Tactic = @int.asm_arith_tac,
) -> @tactics.Tactic raise {
  seq([
    @tactics.mp_tac(at(name, args)),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([tac, @tactics.disch_then(t => @tactics.strip_assume_tac(t))]),
    ),
  ])
}

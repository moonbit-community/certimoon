// Bridges for the unsigned arithmetic produced by the release compiler.

///|
pub fn gen() -> @tactics.Tactic {
  @tactics.repeat_tac(@tactics.gen_tac)
}

///|
pub fn strip() -> @tactics.Tactic {
  @tactics.repeat_tac(@tactics.strip_tac)
}

///|
pub fn calc() -> @tactics.Tactic {
  @tactics.conv_tac(@calc_num.num_reduce_conv)
}

///|
pub fn asimp(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.asm_simp_tac(ths(ts))
}

///|
pub fn both(ts : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths(ts))), rw(ts)])
}

///|
pub fn exs(xs : Array[String]) -> @tactics.Tactic raise {
  seq(xs.map(x => @tactics.exists_tac(tm(x))))
}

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
  for (k, m) in [(1, 1), (2, 3), (4, 15), (16, 65535)] {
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
  let xor = @equal.conv_rule(
    @calc_num.num_reduce_conv,
    @bool.ispecl(
      @list.List([tm("16"), tm("(y : Word[32])")]),
      w("WORD_XOR_MASK_WORD"),
    ),
  )
  let _ = lemma(
    "znlen",
    "∀ x : Word[32], ∀ y : Word[32], val(y) < 65536 → ((word_xor(x,y) == word(65535)) == (val(x) + val(y) == 65535))",
    seq([
      strip(),
      have(
        "word_xor(word(65535), (y : Word[32])) == word_sub(word(65535),y)",
        seq([@tactics.match_mp_tac(xor), arw([])]),
      ),
      have(
        "∀ a : Word[32], ∀ b : Word[32], ∀ c : Word[32], (word_xor(a,b) == c) == (a == word_xor(c,b))",
        seq([
          gen(),
          @tactics.thenl(
            @tactics.eq_tac,
            @list.List([
              @tactics.disch_then(t => {
                rw([
                  @equal.gsym(t),
                  @equal.gsym(w("WORD_XOR_ASSOC")),
                  w("WORD_XOR_REFL"),
                  w("WORD_XOR_0"),
                ])
              }),
              @tactics.disch_then(t => {
                rw([
                  t,
                  @equal.gsym(w("WORD_XOR_ASSOC")),
                  w("WORD_XOR_REFL"),
                  w("WORD_XOR_0"),
                ])
              }),
            ]),
          ),
        ]),
      ),
      @tactics.pop_assum(t => @simp.once_rewrite_tac(ths([t]))),
      arw([@equal.gsym(w("VAL_EQ")), w("VAL_WORD_SUB_CASES")] + num),
      calc(),
      @class.cond_cases_tac,
      @int.asm_arith_tac,
    ]),
  )
}

///|
/// `t` proved by `proof`, as an assumption.
pub fn have_tm(t : @kernel.Term, proof : @tactics.Tactic) -> @tactics.Tactic {
  @tactics.thenl(
    @tactics.subgoal_then(t, th => @tactics.assume_tac(th)),
    @list.List([proof, @tactics.all_tac]),
  )
}

///|
/// The terms val(word(m)) in t, outside binders.
fn val_words(t : @kernel.Term, acc : Array[@kernel.Term]) -> Unit {
  match t {
    Comb(Const("val", _), Comb(Const("word", _), _)) =>
      if !acc.iter().any(a => @basics.aconv(a, t)) {
        acc.push(t)
      }
    Comb(f, x) => {
      val_words(f, acc)
      val_words(x, acc)
    }
    _ => ()
  }
}

///|
/// Each val(word(m)) of the goal and the assumptions is m, m below 2^32 by
/// arithmetic from the assumptions: rewrites them so.
pub fn val_words_tac() -> @tactics.Tactic {
  g => {
    let found = []
    for a in g.0 {
      val_words(@kernel.concl(a.1), found)
    }
    val_words(g.1, found)
    let haves = found.map(vw => {
      let m = @kernel.rand(@kernel.rand(vw))
      @tactics.try_tac(
        have_tm(
          @basics.mk_eq(vw, m),
          seq([@tactics.match_mp_tac(@logic.thm("zval")), @int.asm_arith_tac]),
        ),
      )
    })
    let is_val_word = (t : @kernel.Term) => {
      @basics.is_eq(t) &&
      (Some(@equal.lhs(t)) catch { _ => None }) is Some(l) &&
      found.iter().any(vw => @basics.aconv(vw, l))
    }
    seq(haves + [@logic.use_eqs(is_val_word)])(g)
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
  let mask = @equal.conv_rule(
    @calc_num.num_reduce_conv,
    @bool.ispec(
      tm("16"),
      @bool.ispec(
        tm("(x : Word[32])"),
        @bool.conjunct1(@words.thm("WORD_AND_MASK_WORD")),
      ),
    ),
  )
  let disjoint = @words.bitblast_rule(
    tm(
      "word_and(word_shl((y : Word[32]),16),word_and((x : Word[32]),word(65535))) == word(0)",
    ),
  )
  let _ = lemma(
    "adler_pack",
    "∀ a : Num, ∀ b : Num, a < 65521 → word_or(word_jshl((word(b) : Word[32]),word(16)),word(a)) == word(65536*b+a)",
    seq([
      strip(),
      have(
        "word_and((word((a : Num)) : Word[32]),word(65535)) == word(a)",
        seq([
          rw([@bool.gen_all(mask)]),
          have("(a : Num) < 4294967296 && a < 65536", @int.asm_arith_tac),
          @logic.split_conjs(),
          asimp([thm("zval"), @arith.thm("MOD_LT")]),
        ]),
      ),
      rw([
        @words.thm("word_jshl"),
        @words.thm("VAL_WORD"),
        @words.thm("DIMINDEX_32"),
      ]),
      calc(),
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List([
            tm("word_shl((word((b : Num)) : Word[32]),16)"),
            tm("(word((a : Num)) : Word[32])"),
          ]),
          @words.thm("WORD_ADD_OR"),
        ),
      ),
      @tactics.undisch_then(
        tm("word_and((word((a : Num)) : Word[32]),word(65535)) == word(a)"),
        t => {
          let d = @simp.rewrite_rule(ths([t]))(
            @bool.ispecl(
              @list.List([
                tm("(word((b : Num)) : Word[32])"),
                tm("(word((a : Num)) : Word[32])"),
              ]),
              @bool.genl(
                @list.List([tm("(y : Word[32])"), tm("(x : Word[32])")]),
                disjoint,
              ),
            ),
          )
          rw([d])
        },
      ),
      @tactics.disch_then(t => {
        seq([
          rw([@equal.gsym(t)]),
          rw([@equal.gsym(@words.thm("WORD_ADD")), @words.thm("WORD_SHL_WORD")]),
        ])
      }),
      calc(),
      rw([]),
    ]),
  )
}

///|
pub fn take_star() -> @tactics.Tactic {
  @tactics.first_x_assum(t => {
    if @logic.head_name(@kernel.concl(t)) == "star" {
      @tactics.mp_tac(t)
    } else {
      @tactics.no_tac
    }
  })
}

///|
fn cursor_rules() -> Unit raise {
  let half = "word_add((word_zx((x : Word[8])) : Word[32]),word_jshl(word_zx((y : Word[8])),word(8)))"
  let w = @words.thm
  let pack = [
    w("word_jshl"),
    w("word_zx"),
    @equal.gsym(w("WORD_ADD")),
    w("WORD_SHL_WORD"),
    w("VAL_WORD"),
    w("DIMINDEX_32"),
  ]
  let _ = lemma(
    "zhalf",
    "∀ x : Word[8], ∀ y : Word[8], \{half} == word(val(x)+256*val(y))",
    seq([rw(pack), calc(), rw([])]),
  )
  let _ = lemma(
    "zsub_lt",
    "∀ x : Num, ∀ y : Num, ∀ z : Num, y <= x && x < 4294967296 && z < 4294967296 → (word_ult((word_sub(word(x),word(y)) : Word[32]),word(z)) == (x < y+z))",
    seq([
      strip(),
      have("(y : Num) < 4294967296", @int.asm_arith_tac),
      rw([thm("val_ult"), w("VAL_WORD_SUB_CASES")]),
      asimp([thm("zval")]),
      @int.asm_arith_tac,
    ]),
  )
  for k in [1, 4, 5] {
    let rule = at("val_jushr", ["(x : Word[32])", "(word(\{k}) : Word[32])"])
    @logic.record(
      "zshr_\{k}",
      @bool.gen_all(
        @simp.rewrite_rule(ths([]))(
          @equal.conv_rule(
            @calc_num.num_reduce_conv,
            @simp.rewrite_rule(ths([w("VAL_WORD"), w("DIMINDEX_32")]))(rule),
          ),
        ),
      ),
    )
  }
  let _ = lemma(
    "zlow",
    "∀ x : Num, (!(MOD(x,2) == 0) == (MOD(x,2) == 1))",
    seq([
      gen(),
      rw([@arith.thm("MOD_2_CASES")]),
      @class.cond_cases_tac,
      calc(),
      rw([]),
    ]),
  )
  let _ = lemma(
    "zlen_test",
    input_vars +
    "(word_xor((word(zlen(input,i)) : Word[32]),word(zcompl(input,i))) == word(65535)) == (zlen(input,i)+zcompl(input,i) == 65535)",
    seq([
      gen(),
      @tactics.mp_tac(at("zlen_bounds", ["(input : \{bs})", "(i : Num)"])),
      strip(),
      @tactics.mp_tac(
        at("znlen", [
          "(word(zlen((input : \{bs}),(i : Num))) : Word[32])",
          "(word(zcompl((input : \{bs}),(i : Num))) : Word[32])",
        ]),
      ),
      val_words_tac(),
      arw([]),
    ]),
  )
}

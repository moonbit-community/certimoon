// What the compiled loop's conditions need: word and list facts, the table
// entries the code reads, and tactics that put a condition in the form
// those facts apply to.

///|
fn prove_crc_vc_facts() -> Unit raise {
  let w = w32
  let lb = "List[\{w8}]"
  let val_word = [@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]
  let _ = lemma(
    "val_word_small",
    "∀ m : Num, m < 4294967296 → val((word(m) : \{w})) == m",
    () => seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.rewrite_tac(ths(val_word)),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.match_mp_tac(@arith.thm("MOD_LT")),
      @tactics.first_assum(th => @tactics.accept_tac(th)),
    ]),
  )
  let el_append = [
    @lists.thm("EL_APPEND"),
    @int.arith_rule(tm("∀ m : Num, ∀ n : Num, !(m + n < m)")),
    @int.arith_rule(tm("∀ m : Num, !(m < m)")),
    @arith.thm("ADD_SUB2"),
    @arith.thm("SUB_REFL"),
  ]
  let _ = lemma(
    "el_len0",
    "∀ ys : \{lb}, ∀ zs : \{lb}, EL(LENGTH(ys), APPEND(ys, zs)) == EL(0, zs)",
    () => @simp.rewrite_tac(ths(el_append)),
  )
  let _ = lemma(
    "el_len_add",
    "∀ ys : \{lb}, ∀ zs : \{lb}, ∀ k : Num, EL(LENGTH(ys) + k, APPEND(ys, zs)) == EL(k, zs)",
    () => @simp.rewrite_tac(ths(el_append)),
  )
  let _ = lemma(
    "length4",
    "∀ zs : \{lb}, 4 <= LENGTH(zs) → (∃ b0 : \{w8}, ∃ b1 : \{w8}, ∃ b2 : \{w8}, ∃ b3 : \{w8}, ∃ r : \{lb}, zs == CONS(b0, CONS(b1, CONS(b2, CONS(b3, r)))))",
    () => seq([
      @tactics.gen_tac,
      @tactics.disch_tac,
      have("LENGTH((zs : \{lb})) == SUC(SUC(SUC(SUC(LENGTH(zs) - 4))))", @int.asm_arith_tac),
      @tactics.pop_assum(th => @tactics.mp_tac(th)),
      @simp.rewrite_tac(ths([@lists.thm("LENGTH_EQ_CONS")])),
      @tactics.repeat_tac(@tactics.strip_tac),
      subst_vars(),
      @meson.meson_tac(ths([])),
    ]),
  )
  let _ = lemma(
    "word_sub_add",
    "∀ m : Num, ∀ k : Num, word_sub((word(m + k) : \{w}), word(k)) == word(m)",
    () => seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(ths([@words.thm("WORD_ADD")])),
      g => @tactics.accept_tac(@words.word_rule(g.1))(g),
    ]),
  )
  let _ = lemma(
    "word_sub_suc",
    "∀ m : Num, word_sub((word(SUC(m)) : \{w}), word(1)) == word(m)",
    () => seq([@tactics.gen_tac, @simp.rewrite_tac(ths([@arith.thm("ADD1"), @logic.thm("word_sub_add")]))]),
  )
  let _ = lemma(
    "val_and255",
    "∀ x : \{w}, val(word_and(x, word(255))) < 256",
    () => seq([
      @tactics.gen_tac,
      @tactics.mp_tac(@bool.ispecl(@list.List([tm("(x : \{w})"), tm("(word(255) : \{w})")]), @bool.conjunct2(@words.thm("VAL_WORD_AND_LE")))),
      @simp.rewrite_tac(ths(val_word)),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "val_ushr24",
    "∀ x : \{w}, val(word_jushr(x, word(24))) < 256",
    () => seq([
      @tactics.gen_tac,
      @simp.rewrite_tac(ths([@words.thm("word_jushr"), @words.thm("VAL_WORD_USHR")] + val_word)),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.simp_tac(ths([@arith.thm("RDIV_LT_EQ"), @int.arith_rule(tm("!(16777216 == 0)"))])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.mp_tac(@bool.ispec(tm("(x : \{w})"), @words.thm("VAL_BOUND"))),
      @simp.rewrite_tac(ths([@words.thm("DIMINDEX_32")])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.rewrite_tac(ths([])),
    ]),
  )
  let _ = lemma(
    "tab_index",
    "∀ x : \{w}, ∀ k : Num, k + 256 <= 1024 → val(word_and(x, word(255))) + k < 1024",
    () => seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.mp_tac(@bool.spec(tm("(x : \{w})"), @logic.thm("val_and255"))),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "tab_index24",
    "∀ x : \{w}, ∀ k : Num, k + 256 <= 1024 → val(word_jushr(x, word(24))) + k < 1024",
    () => seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.mp_tac(@bool.spec(tm("(x : \{w})"), @logic.thm("val_ushr24"))),
      @int.asm_arith_tac,
    ]),
  )
  // the table entries the code reads, by the table and the index it computes
  let entry = (name : String, k : Int, j : String, bound : String) => lemma(
    name,
    "∀ x : \{w}, EL(val(\{j}) + \{256 * k}, crc_tables) == crc_bits(\{8 * (k + 1)}, \{j})",
    () => seq([
      @tactics.gen_tac,
      @tactics.mp_tac(@bool.ispecl(@list.List([tm(k.to_string()), tm(j)]), @logic.thm("crc_tables_el"))),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.rewrite_tac(ths([@logic.thm(bound)])),
    ]),
  )
  let and_ = (s : String) => "word_and(\{s}, word(255))"
  let _ = entry("crc_tab3", 3, and_("(x : \{w})"), "val_and255")
  let _ = entry("crc_tab2", 2, and_("word_jushr((x : \{w}), word(8))"), "val_and255")
  let _ = entry("crc_tab1", 1, and_("word_jushr((x : \{w}), word(16))"), "val_and255")
  let _ = entry("crc_tab0", 0, "word_jushr((x : \{w}), word(24))", "val_ushr24")
  let _ = entry("crc_tab0_byte", 0, and_("(x : \{w})"), "val_and255")
  let _ = lemma(
    "crc_upd4",
    "∀ c : \{w}, ∀ b0 : \{w8}, ∀ b1 : \{w8}, ∀ b2 : \{w8}, ∀ b3 : \{w8}, crc_upd(c, [b0, b1, b2, b3]) == crc_bits(32, word_xor(c, deserialise_i32([b0, b1, b2, b3])))",
    () => seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.simp_tac(ths([@logic.thm("crc_upd_word"), @lists.thm("LENGTH"), @int.arith_rule(tm("SUC(SUC(SUC(SUC(0)))) <= 4"))])),
      @simp.rewrite_tac(ths([@wasm.thm("deserialise_i32")])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
    ]),
  )
}

///|
/// `t` proved by `proof`, as an assumption.
fn have_tm(t : @kernel.Term, proof : @tactics.Tactic) -> @tactics.Tactic {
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
fn val_words_tac() -> @tactics.Tactic {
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
          seq([@tactics.match_mp_tac(@logic.thm("val_word_small")), @int.asm_arith_tac]),
        ),
      )
    })
    let is_val_word = (t : @kernel.Term) => @basics.is_eq(t) &&
      (try Some(@equal.lhs(t)) catch { _ => None }) is Some(l) &&
      found.iter().any(vw => @basics.aconv(vw, l))
    seq(haves + [@logic.use_eqs(is_val_word)])(g)
  }
}

///|
/// The assumptions as facts about numbers: word equalities and comparisons
/// as their values', lengths of appends and conses as sums.
fn num_facts_tac() -> @tactics.Tactic raise {
  seq([
    @tactics.rule_assum_tac(
      @simp.rewrite_rule(
        ths([
          @equal.gsym(@words.thm("VAL_EQ")),
          @words.thm("WORD_UGT"),
          @lists.thm("LENGTH_APPEND"),
          @lists.thm("LENGTH"),
          @equal.gsym(@lists.thm("LENGTH_EQ_NIL")),
        ]),
      ),
    ),
    have("val((n : \{w32})) < 4294967296", seq([
      @tactics.mp_tac(@bool.ispec(tm("(n : \{w32})"), @words.thm("VAL_BOUND"))),
      @simp.rewrite_tac(ths([@words.thm("DIMINDEX_32")])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
    ])),
    val_words_tac(),
  ])
}

///|
/// bs replaced by its split in the state, and an older split of it by this
/// one.
fn split_tac() -> @tactics.Tactic {
  g => {
    // the assumptions bs == APPEND(ys, zs): the byte loop's (ys1) wins
    let splits = g.0
      .to_array()
      .map(a => a.1)
      .filter(th => {
        let c = @kernel.concl(th)
        @basics.is_eq(c) &&
        @equal.lhs(c) is Var("bs", _) &&
        @logic.head_name(@equal.rhs(c)) == "APPEND"
      }) catch {
      _ => []
    }
    let first_arg = (th : @kernel.Thm) => @logic.show(@kernel.rand(@kernel.rator(@equal.rhs(@kernel.concl(th)))))
    let inner = splits.iter().find_first(th => (try first_arg(th) catch { _ => "" }) == "ys1")
    let primary = match inner {
      Some(th) => [th]
      None => if splits.is_empty() { [] } else { [splits[0]] }
    }
    seq([
      // every split back to bs, then bs to the chosen split
      @simp.rewrite_tac(ths(splits.map(th => @equal.gsym(th)))),
      @simp.rewrite_tac(ths(primary)),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths(primary))),
    ])(g)
  }
}

///|
/// The conditions of crc32_code_spec, in order.
fn crc32_vcs() -> Array[@tactics.Tactic] raise {
  let w = w32
  let lb = "List[\{w8}]"
  // the fact to prove in each conjunct, tried in turn
  let conjuncts = (tacs : Array[@tactics.Tactic]) => seq([
    @tactics.repeat_tac(@tactics.conj_tac),
    @tactics.first(@list.List(tacs.map(solve))),
  ])
  let len_rws = [@lists.thm("LENGTH_APPEND"), @lists.thm("LENGTH"), @int.arith_rule(tm("∀ m : Num, SUC(SUC(SUC(SUC(m)))) == m + 4"))]
  let ptr = seq([
    @simp.rewrite_tac(ths([@lists.thm("LENGTH_APPEND"), @lists.thm("LENGTH")])),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
    @simp.rewrite_tac(ths([@words.thm("WORD_ADD"), @words.thm("WORD_ADD_ASSOC")])),
  ])
  let appends = @simp.rewrite_tac(ths([@equal.gsym(@lists.thm("APPEND_ASSOC")), @lists.thm("APPEND")]))
  let arith = @int.asm_arith_tac
  let zero_eq = @int.arith_rule(tm("∀ m : Num, (0 == m) == (m == 0)"))
  let refl = @simp.rewrite_tac(ths([]))
  let assumption = @tactics.first_assum(th => @tactics.accept_tac(th))
  // entering the first loop, or skipping it: nothing read yet
  let start = seq([
    @tactics.exists_tac(tm("(NIL : \{lb})")),
    @tactics.exists_tac(tm("(bs : \{lb})")),
    num_facts_tac(),
    @simp.asm_rewrite_tac(
      ths([@lists.thm("LENGTH"), @lists.thm("APPEND"), @logic.thm("crc_upd"), @words.thm("WORD_ADD_0"), @words.thm("WORD_VAL")]),
    ),
    @tactics.try_tac(arith),
  ])
  let in_bounds = seq([split_tac(), num_facts_tac(), @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))]))), arith])
  let index = @tactics.first(
    @list.List(
      [@logic.thm("tab_index"), @logic.thm("tab_index24")].map(th => solve(seq([
        @tactics.match_mp_tac(th),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
      ]))),
    ),
  )
  // four bytes read: the register by the four tables is crc_upd of them
  let step4 = seq([
    split_tac(),
    have(
      "∃ b0 : \{w8}, ∃ b1 : \{w8}, ∃ b2 : \{w8}, ∃ b3 : \{w8}, ∃ r : \{lb}, (zs : \{lb}) == CONS(b0, CONS(b1, CONS(b2, CONS(b3, r))))",
      seq([@tactics.match_mp_tac(@logic.thm("length4")), assumption]),
    ),
    @tactics.first_x_assum(th => @tactics.strip_assume_tac(th)),
    @logic.subst_only("zs"),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths(len_rws + [@logic.thm("word_sub_add")]))),
    @simp.rewrite_tac(ths(len_rws + [@logic.thm("word_sub_add")])),
    @tactics.exists_tac(tm("APPEND((ys : \{lb}), [(b0 : \{w8}), (b1 : \{w8}), (b2 : \{w8}), (b3 : \{w8})])")),
    @tactics.exists_tac(tm("(r : \{lb})")),
    num_facts_tac(),
    @simp.rewrite_tac(ths([@logic.thm("el_len0"), @logic.thm("el_len_add"), @lists.thm("EL_CONS")])),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
    @simp.rewrite_tac(ths([@lists.thm("EL_CONS")])),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
    @simp.rewrite_tac(ths([@lists.thm("EL_CONS")])),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
    @simp.rewrite_tac(ths([@lists.thm("EL_CONS")])),
    @simp.rewrite_tac(
      ths([
        @logic.thm("crc_tab3"), @logic.thm("crc_tab2"), @logic.thm("crc_tab1"), @logic.thm("crc_tab0"), @logic.thm("crc_upd_append"),
        @logic.thm("crc_upd4"),
      ]),
    ),
    @simp.rewrite_tac(ths([@equal.gsym(@logic.thm("crc_bits32_tables"))])),
    conjuncts([refl, ptr, appends, arith]),
  ])
  // one byte read: the register by the first table is crc_upd of it
  let byte = seq([
    @simp.rewrite_tac(ths([@logic.thm("el_len0"), @lists.thm("EL_CONS")])),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
    @simp.rewrite_tac(
      ths([
        @lists.thm("EL_CONS"), @logic.thm("crc_tab0_byte"), @logic.thm("crc_upd_append"), @logic.thm("crc_upd"), @logic.thm("crc_byte_table"),
      ]),
    ),
  ])
  let cons1 = seq([
    split_tac(),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))]))),
    have(
      "∃ u : \{w8}, ∃ U2 : \{lb}, (zs1 : \{lb}) == CONS(u, U2)",
      seq([@tactics.match_mp_tac(@logic.thm("nonempty_cons")), assumption]),
    ),
    @tactics.first_x_assum(th => @tactics.strip_assume_tac(th)),
    @logic.subst_only("zs1"),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@lists.thm("LENGTH"), @logic.thm("word_sub_suc")]))),
    @simp.rewrite_tac(ths([@lists.thm("LENGTH"), @logic.thm("word_sub_suc")])),
  ])
  let step1 = seq([
    cons1,
    @tactics.exists_tac(tm("APPEND((ys1 : \{lb}), [(u : \{w8})])")),
    @tactics.exists_tac(tm("(U2 : \{lb})")),
    num_facts_tac(),
    byte,
    conjuncts([refl, ptr, appends, seq([@simp.rewrite_tac(ths([@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))])), assumption])]),
  ])
  // the pointer at the end is p + n
  let at_end = (len : String) => seq([
    have(
      "(n : \{w}) == word(\{len})",
      seq([
        @simp.rewrite_tac(ths([@equal.gsym(@words.thm("VAL_EQ"))])),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@lists.thm("LENGTH")]))),
        val_words_tac(),
        arith,
      ]),
    ),
    @logic.use_eqs(t => @basics.is_eq(t) && (@equal.lhs(t) catch { _ => t }) is Var("n", _)),
  ])
  let last1 = seq([
    cons1,
    num_facts_tac(),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([zero_eq, @lists.thm("LENGTH_EQ_NIL")]))),
    @logic.subst_only("U2"),
    at_end("LENGTH((ys1 : \{lb})) + 1"),
    byte,
    conjuncts([refl, ptr]),
  ])
  let none_left = seq([
    split_tac(),
    num_facts_tac(),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([zero_eq, @lists.thm("LENGTH_EQ_NIL")]))),
    @logic.subst_only("zs"),
    at_end("LENGTH((ys : \{lb}))"),
    @simp.rewrite_tac(ths([@lists.thm("APPEND_NIL")])),
  ])
  let enter1 = seq([
    split_tac(),
    @tactics.exists_tac(tm("(ys : \{lb})")),
    @tactics.exists_tac(tm("(zs : \{lb})")),
    num_facts_tac(),
    @simp.rewrite_tac(ths([@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))])),
    @tactics.first_assum(th => @tactics.accept_tac(th)),
  ])
  [
    start, // 1: entering the four-byte loop
    in_bounds, // 2: the word read is in the input
    index, // 3-6: the table entries read are in the tables
    index,
    index,
    index,
    step4, // 7: four bytes read, and again
    step4, // 8: four bytes read, and out
    start, // 9: fewer than four bytes: no loop
    enter1, // 10: entering the byte loop
    in_bounds, // 11: the byte read is in the input
    index, // 12: the entry read is in the first table
    step1, // 13: a byte read, and again
    last1, // 14: the last byte read
    none_left, // 15: no byte left: no loop
  ]
}

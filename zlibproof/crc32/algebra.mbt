// T[k,j] is j after k+1 zero bytes. The packed table is in the exact
// order in which its initializer writes i32s, including the upper rows.

///|
let ws : String = "List[Word[32]]"

///|
fn algebra() -> Unit raise {
  def("crc32_public", "crc32_public((c : Word[32]),(xs : \{bs})) == word_not(crc_upd(word_not(c),xs))")
  let _ = lemma(
    "crc32_public_append",
    "∀ c : Word[32], ∀ xs : \{bs}, ∀ ys : \{bs}, crc32_public(crc32_public(c,xs),ys) == crc32_public(c,APPEND(xs,ys))",
    rw([thm("crc32_public"), thm("crc_upd_append"), @words.thm("WORD_NOT_NOT")]),
    kind="theorem",
  )
  let _ = lemma(
    "crc32_public_zero",
    "∀ xs : \{bs}, crc32_public(word(0),xs) == crc32(xs)",
    rw([thm("crc32_public"),thm("crc32")]),
  )
  def("crc_table_word","crc_table_word(k,j) == crc_bits(8*(k+1),(word(j) : Word[32]))")
  def("crc_entry","crc_entry(i) == crc_table_word(DIV(i,256),MOD(i,256))")
  def("crc_slices","crc_slices == list_of_seq(crc_entry,2048)")
  def("crc_table_ok","crc_table_ok((xs : \{bs})) == (xs == words_bytes(crc_slices))",
    doc="Eight consecutive rows of 256 little-endian words, exactly 8192 bytes.")
  let _ = lemma("crc_slices_length","LENGTH(crc_slices) == 2048",
    rw([thm("crc_slices"),@lists.thm("LENGTH_LIST_OF_SEQ")]))
  let _ = lemma("crc_table_size","LENGTH(words_bytes(crc_slices)) == 8192",
    seq([rw([thm("length_words_bytes"),thm("crc_slices_length")]),calc()]))
  let _ = lemma("crc_slices_el",
    "∀ i : Num, i < 2048 → EL(i,crc_slices) == crc_entry(i)",
    seq([strip(),asimp([thm("crc_slices"),@lists.thm("EL_LIST_OF_SEQ")])]))
  let div_rules = [@arith.thm("DIV_MULT_ADD"),@arith.thm("MOD_MULT_ADD"),
    @arith.thm("DIV_LT"),@arith.thm("MOD_LT"),@arith.thm("ADD_CLAUSES"),arith("!(256 == 0)")]
  let _ = lemma("crc_row0",
    "∀ j : Num, j < 256 → crc_entry(j) == crc_bits(8,word(j))",
    seq([strip(),asimp([thm("crc_entry"),thm("crc_table_word")]+div_rules),calc()]))
  let _ = lemma("crc_slices_at",
    "∀ k : Num, ∀ j : Word[32], k < 8 && val(j) < 256 → EL(val(j)+256*k,crc_slices) == crc_bits(8*(k+1),j)",
    seq([strip(),have("val((j : Word[32]))+256*(k : Num) < 2048",@int.asm_arith_tac),
      asimp([thm("crc_slices_el"), thm("crc_entry"),thm("crc_table_word"),@words.thm("WORD_VAL")]+div_rules)]))
  let _ = lemma("crc_slices_first_four",
    "∀ k : Num, ∀ j : Word[32], k < 4 && val(j) < 256 → EL(val(j)+256*k,crc_slices) == EL(val(j)+256*k,crc_tables)",
    seq([strip(),have("(k : Num) < 8",@int.asm_arith_tac),asimp([thm("crc_slices_at"),thm("crc_tables_el")])]))
  let _ = lemma("crc_shift_byte",
    "∀ c : Word[32], crc_bits(8,c) == word_xor(word_jushr(c,word(8)),crc_bits(8,word_and(c,word(255))))",
    seq([
      gen(),
      @tactics.conv_tac(@equal.land_conv(@equal.rand_conv(@simp.rewr_conv(at("word_byte_split",["(c : Word[32])"]))))),
      rw([thm("crc_bits_xor"),thm("crc_bits_shl8_8"),@words.thm("word_jushr"),
        @words.thm("DIMINDEX_32"),@words.thm("VAL_WORD")]),
      calc(),@tactics.match_accept_tac(@words.thm("WORD_XOR_SYM")),
    ]))
  let advance = (x : String) => "word_xor(word_jushr(\{x},word(8)),crc_table_word(0,val(word_and(\{x},word(255)))))"
  let _ = lemma("crc_table_recurrence",
    "∀ k : Num, ∀ j : Num, crc_table_word(k+1,j) == \{advance("crc_table_word(k,j)")}",
    seq([gen(),rw([thm("crc_table_word"),@words.thm("WORD_VAL"),
      arith("∀ k : Num, 8*(k+1+1) == 8*(k+1)+8"),thm("crc_bits_add")]),
      calc(),@tactics.match_accept_tac(thm("crc_shift_byte"))]),kind="theorem")
  let _ = lemma("crc_row_next",
    "∀ i : Num, crc_entry(i+256) == word_xor(word_jushr(crc_entry(i),word(8)),crc_entry(val(word_and(crc_entry(i),word(255)))))",
    seq([
      gen(),asimp([thm("crc_row0"),thm("val_and255"),@words.thm("WORD_VAL")]),
      have("DIV((i : Num)+256,256) == DIV(i,256)+1 && MOD(i+256,256) == MOD(i,256)",
        seq([@tactics.subst1_tac(arith("(i : Num)+256 == i+256*1")),
          asimp(div_rules+[@arith.thm("ADD_SYM")])])),
      arw([thm("crc_entry"),thm("crc_table_word"),
        arith("∀ k : Num, 8*(k+1+1) == 8*(k+1)+8"),thm("crc_bits_add")]),
      @tactics.match_accept_tac(thm("crc_shift_byte")),
    ]))
  let _ = lemma("crc_machine_bit",
    "∀ x : Word[32], word_xor(word_mul(word_and(x,word(1)),word(3988292384)),word_jushr(x,word(1))) == crc_bit(x)",
    seq([gen(),rw([thm("crc_bit"),@words.thm("WORD_AND_1"),@words.thm("word_jushr"),
      @words.thm("DIMINDEX_32"),@words.thm("VAL_WORD")]),calc(),@class.cond_cases_tac,
      arw([@equal.gsym(@words.thm("WORD_MUL")),@arith.thm("MULT_CLAUSES"),@words.thm("WORD_XOR_0")]),
      @tactics.match_accept_tac(@words.thm("WORD_XOR_SYM"))]))
  let mut steps = "x"
  let mut eight = "0"
  for _ in 0..<8 {
    steps = "crc_bit(\{steps})"
    eight = "SUC(\{eight})"
  }
  let _ = lemma("crc_eight_bits","∀ x : Word[32], \{steps} == crc_bits(8,x)",
    seq([gen(),@tactics.subst1_tac(arith("8 == \{eight}")),rw([thm("crc_bits")])]))
  prove_eight()
}

///|
fn xor4(x : String, k : Int) -> String {
  let terms = [0,8,16,24].mapi((i,s) => {
    let j = if s == 0 { x } else { "word_jushr(\{x},word(\{s}))" }
    let j = if s == 24 { j } else { "word_and(\{j},word(255))" }
    "crc_bits(\{8*(k+1-i)},\{j})"
  })
  "word_xor(word_xor(\{terms[0]},\{terms[1]}),word_xor(\{terms[2]},\{terms[3]}))"
}

///|
fn prove_eight() -> Unit raise {
  let _ = lemma("crc_bits64_tables",
    "∀ x : Word[32], crc_bits(64,x) == \{xor4("x",7)}",
    seq([gen(),
      @tactics.conv_tac(@equal.land_conv(@simp.rewr_conv(@equal.conv_rule(@calc_num.num_reduce_conv,at("crc_bits_add",["32","32","(x : Word[32])"]))))),
      @tactics.conv_tac(@equal.land_conv(@equal.rand_conv(@simp.rewr_conv(thm("crc_bits32_tables"))))),
      rw([thm("crc_bits_xor"),@equal.gsym(thm("crc_bits_add")),@words.thm("WORD_XOR_ASSOC")]),calc()]))
  let vars = "∀ c : Word[32], ∀ a : Word[32], ∀ b : Word[32], "
  let pair = "crc_bits(32,word_xor(crc_bits(32,word_xor(c,a)),b))"
  let _ = lemma("crc_eight_linear",
    vars + "\{pair} == word_xor(crc_bits(64,word_xor(c,a)),crc_bits(32,b))",
    seq([gen(),@tactics.conv_tac(@equal.land_conv(@simp.rewr_conv(thm("crc_bits_xor")))),
      rw([@equal.gsym(thm("crc_bits_add"))]),calc()]))
  let _ = lemma("crc_eight_tables",
    vars + "\{pair} == word_xor(\{xor4("word_xor(c,a)",7)},\{xor4("b",3)})",
    seq([gen(),@tactics.conv_tac(@equal.land_conv(@simp.rewr_conv(thm("crc_eight_linear")))),@tactics.conv_tac(@equal.land_conv(@equal.land_conv(@simp.rewr_conv(thm("crc_bits64_tables"))))),@tactics.conv_tac(@equal.land_conv(@equal.rand_conv(@simp.rewr_conv(thm("crc_bits32_tables"))))),rw([@words.thm("WORD_XOR_ASSOC")])]),
    kind="theorem")
  prove_fourway_algebra()
}

///|
fn crc_bit_eval_conv(t : @kernel.Term) -> @kernel.Thm raise {
  let cond = @simp.rewrite_conv(@list.List([@class.thm("COND_CLAUSES")]))
  @equal.thenc(
    @equal.rand_conv(@words.word_reduce_conv),
    @equal.thenc(
      @simp.rewr_conv(thm("crc_bit")),
      @equal.thenc(@words.word_reduce_conv, @equal.thenc(cond, @words.word_reduce_conv)),
    ),
  )(t)
}

///|
/// Evaluate crc_bits(n, word(x)) given th_k : |- crc_bits(n, word(2147483648)) == word(k)
/// in 32 steps using crc_shift_step, then square 13 times to prove crc_bits(8192, 0x80000000) = K1024.
fn eval_crc_bits_by_shift(n : Int, th_k : @kernel.Thm, x : UInt) -> @kernel.Thm raise {
  let step_th = thm("crc_shift_step")
  let add1 = @arith.thm("ADD1")
  let bits_suc = @bool.conjunct2(thm("crc_bits"))
  let mut p_th = th_k
  let mut acc : @kernel.Term = tm("(word(0) : Word[32])")
  let mut m_val = x
  // Maintain eq : |- word_xor(acc, crc_bits(n + j, word(m_val))) == crc_bits(n, word(x))
  let mut eq = @simp.rewrite_conv(ths([@words.thm("WORD_XOR_0"), @arith.thm("ADD_CLAUSES")]))(
    tm("word_xor((word(0) : Word[32]), crc_bits(\{n} + 0, (word(\{x.to_uint64()}) : Word[32])))"),
  )
  for j in 0..<32 {
    let nj = n + j
    let nj_th = @calc_num.num_reduce_conv(tm("\{n} + \{j}"))
    let p_at = @equal.conv_rule(@equal.land_conv(@equal.rator_conv(@equal.rand_conv(_ => @equal.sym(nj_th)))), p_th)
    // p_at : |- crc_bits(n + j, word(2147483648)) == word(p_val)
    let p_val = @kernel.rand(@kernel.concl(p_at))
    let p_eq = @equal.sym(p_at)
    let inst = @bool.ispecl(
      @list.List([tm("\{n} + \{j}"), tm("(word(\{m_val.to_uint64()}) : Word[32])"), acc, p_val]),
      step_th,
    )
    let s1 = @bool.mp(inst, p_eq)
    // s1 : |- word_xor(word_xor(acc, word_mul(p_val, word_jushr(m, 31))), crc_bits((n+j)+1, word_jshl(m, 1))) == word_xor(acc, crc_bits(n+j, m))
    let s2 = @kernel.trans(s1, eq)
    // Reduce new acc, (n+j)+1 -> n+(j+1), and word_jshl(m, 1)
    let next_m = m_val << 1
    let lhs_conv = @equal.thenc(
      @equal.land_conv(@words.word_reduce_conv),
      @equal.rand_conv(
        @equal.thenc(
          @equal.rator_conv(@equal.rand_conv(@equal.thenc(@calc_num.num_reduce_conv, _ => @equal.sym(@calc_num.num_reduce_conv(tm("\{n} + \{j + 1}")))))),
          @equal.rand_conv(@words.word_reduce_conv),
        ),
      ),
    )
    let s3 = @equal.conv_rule(@equal.land_conv(lhs_conv), s2)
    acc = @kernel.rand(@kernel.rator(@kernel.rand(@kernel.rator(@kernel.concl(s3)))))
    eq = s3
    m_val = next_m
    if j < 31 {
      // Advance p_th : crc_bits(nj + 1, 0x80000000) == crc_bit(p_val)
      let suc_eq = @calc_num.num_reduce_conv(tm("SUC(\{nj})"))
      // crc_bits(nj + 1, c) = crc_bits(1 + nj, c) = crc_bits(nj, crc_bit(c))?
      // Better: crc_bits(nj + 1, c) = crc_bits(1, crc_bits(nj, c)) via crc_bits_add!
      let add_th = @bool.ispecl(@list.List([tm("\{nj}"), tm("1"), tm("(word(2147483648) : Word[32])")]), thm("crc_bits_add"))
      let add_l = @equal.conv_rule(@equal.land_conv(@equal.rator_conv(@equal.rand_conv(@calc_num.num_reduce_conv))), add_th)
      let rhs1 = @equal.conv_rule(
        @equal.rand_conv(
          @equal.thenc(
            @equal.rand_conv(_ => p_th),
            @equal.thenc(
              @equal.rator_conv(@equal.rand_conv(_ => @equal.sym(@calc_num.num_reduce_conv(tm("SUC(0)"))))),
              @equal.thenc(
                @simp.rewr_conv(bits_suc),
                @equal.thenc(
                  @simp.rewr_conv(@bool.conjunct1(thm("crc_bits"))),
                  crc_bit_eval_conv,
                ),
              ),
            ),
          ),
        ),
        add_l,
      )
      p_th = rhs1
      ignore((add1, suc_eq))
    }
  }
  // At j = 32, m_val = 0, so eq : |- word_xor(acc, crc_bits(n + 32, word(0))) == crc_bits(n, word(x))
  let fin = @equal.conv_rule(
    @equal.land_conv(@simp.rewrite_conv(ths([thm("crc_bits_zero"), @words.thm("WORD_XOR_0")]))),
    eq,
  )
  @equal.sym(fin)
}

///|
fn prove_fourway_algebra() -> Unit raise {
  let _ = lemma("crc_bit_zero", "crc_bit((word(0) : Word[32])) == word(0)",
    seq([@tactics.conv_tac(@equal.land_conv(crc_bit_eval_conv)), rw([])]))
  let _ = lemma("crc_bits_zero", "∀ k : Num, crc_bits(k,(word(0) : Word[32])) == word(0)",
    seq([@nums.induct_tac, asimp([thm("crc_bits"), thm("crc_bit_zero")])]))
  let _ = lemma("crc_upd_zero_xor",
    "∀ xs : \{bs}, ∀ a : Word[32], ∀ b : Word[32], crc_upd(word_xor(a,b),xs) == word_xor(crc_bits(8*LENGTH(xs),a),crc_upd(b,xs))",
    seq([
      @lists.list_induct_tac,
      rw([thm("crc_upd"),@lists.thm("LENGTH"),@arith.thm("MULT_CLAUSES"),thm("crc_bits")]),
      strip(),
      rw([thm("crc_upd"),thm("crc_byte"),@lists.thm("LENGTH"),@arith.thm("MULT_CLAUSES")]),
      have("crc_bits(8,word_xor(word_xor((a : Word[32]),(b : Word[32])),word_zx((h : Word[8])))) == word_xor(crc_bits(8,a),crc_bits(8,word_xor(b,word_zx(h))))",
        rw([@equal.gsym(@words.thm("WORD_XOR_ASSOC")),thm("crc_bits_xor")])),
      arw([@equal.gsym(thm("crc_bits_add")),arith("∀ m : Num, 8 + 8 * m == 8 * m + 8")]),
    ]))
  let _ = lemma("crc_upd_split",
    "∀ c : Word[32], ∀ xs : \{bs}, crc_upd(c,xs) == word_xor(crc_bits(8*LENGTH(xs),c),crc_upd(word(0),xs))",
    seq([gen(),@tactics.mp_tac(at("crc_upd_zero_xor",["(xs : \{bs})","(c : Word[32])","(word(0) : Word[32])"])),
      rw([@words.thm("WORD_XOR_0")])]))
  let _ = lemma("crc_jushr31",
    "∀ m : Word[32], word_jushr(m,word(31)) == (if 2147483648 <= val(m) { word(1) } else { word(0) })",
    seq([gen(),
      @tactics.mp_tac(at("val_jushr",["(m : Word[32])","(word(31) : Word[32])"])),
      rw([@words.thm("VAL_WORD"),@words.thm("DIMINDEX_32")]),calc(),
      @tactics.disch_tac,
      @tactics.mp_tac(@bool.ispec(tm("(m : Word[32])"),@words.thm("VAL_BOUND"))),
      rw([@words.thm("DIMINDEX_32")]),calc(),@tactics.disch_tac,
      @tactics.thenl(
        @class.asm_cases_tac(tm("2147483648 <= val((m : Word[32]))")),
        @list.List([
          seq([asimp([@equal.gsym(@words.thm("VAL_EQ")),@words.thm("VAL_WORD"),@words.thm("DIMINDEX_32")]),
            calc(),
            have("DIV(val((m : Word[32])),2147483648) == 1",
              seq([@tactics.mp_tac(@bool.ispecl(@list.List([tm("val((m : Word[32]))"),tm("2147483648")]),@arith.thm("DIVISION"))),
                @int.asm_arith_tac])),
            arw([])]),
          seq([asimp([@equal.gsym(@words.thm("VAL_EQ")),@words.thm("VAL_WORD"),@words.thm("DIMINDEX_32")]),
            calc(),
            have("DIV(val((m : Word[32])),2147483648) == 0",
              seq([@tactics.match_mp_tac(@arith.thm("DIV_LT")),@int.asm_arith_tac])),
            arw([])]),
        ]),
      ),
    ]))
  let _ = lemma("crc_bit_shl1",
    "∀ m : Word[32], crc_bit(word_jshl(m,word(1))) == word_ushr(word_jshl(m,word(1)),1)",
    seq([gen(),rw([thm("crc_bit"),@words.thm("word_jshl"),@words.thm("DIMINDEX_32"),@words.thm("VAL_WORD")]),
      calc(),
      have("!bit(0,word_shl((m : Word[32]),1))",
        seq([rw([@words.thm("BIT_WORD_SHL"),@words.thm("DIMINDEX_32")]),calc()])),
      arw([])]))
  let _ = lemma("crc_top_disjoint",
    "∀ x : Word[32], word_and(word(2147483648),word_ushr(x,1)) == word(0)",
    seq([gen(),
      have("val(word_ushr((x : Word[32]),1)) < EXP(2,31)", seq([
        @tactics.mp_tac(@bool.ispec(tm("(x : Word[32])"),@words.thm("VAL_BOUND"))),
        rw([@words.thm("VAL_WORD_USHR"),@words.thm("DIMINDEX_32")]),calc(),
        @tactics.disch_tac,
        @tactics.mp_tac(@bool.ispecl(@list.List([tm("val((x : Word[32]))"),tm("2")]),@arith.thm("DIVISION"))),
        @int.asm_arith_tac])),
      have("word_and(word_ushr((x : Word[32]),1),word(2147483647)) == word_ushr(x,1)", seq([
        rw([@equal.gsym(@words.thm("VAL_EQ"))]),
        @tactics.mp_tac(@bool.ispecl(@list.List([tm("word_ushr((x : Word[32]),1)"),tm("31")]),@words.thm("VAL_WORD_AND_MASK_WORD"))),
        rw([@words.thm("DIMINDEX_32")]),calc(),
        @tactics.disch_then(t => rw([t])),
        @tactics.match_mp_tac(@arith.thm("MOD_LT")),
        @tactics.first_assum(t => @tactics.mp_tac(t)),calc(),@int.asm_arith_tac])),
      @tactics.first_x_assum(t => @tactics.conv_tac(@equal.land_conv(@equal.rand_conv(@simp.rewr_conv(@equal.sym(t)))))),
      have("∀ a : Word[32], ∀ b : Word[32], ∀ c : Word[32], word_and(a,word_and(b,c)) == word_and(word_and(a,c),b)",
        seq([gen(),@words.word_bitwise_tac])),
      have("∀ b : Word[32], word_and((word(0) : Word[32]),b) == word(0)",
        seq([gen(),@words.word_bitwise_tac])),
      have("word_and((word(2147483648) : Word[32]),word(2147483647)) == word(0)",
        seq([@tactics.conv_tac(@equal.land_conv(@words.word_reduce_conv)),rw([])])),
      arw([])]))
  let _ = lemma("crc_shift_msb_split",
    "∀ m : Word[32], m == word_xor(word_mul(word(2147483648),word_jushr(m,word(31))),crc_bit(word_jshl(m,word(1))))",
    seq([gen(),rw([thm("crc_bit_shl1"),thm("crc_jushr31")]),
      @tactics.mp_tac(at("val_jshl",["(m : Word[32])","(word(1) : Word[32])"])),
      rw([@words.thm("VAL_WORD"),@words.thm("DIMINDEX_32")]),calc(),@tactics.disch_tac,
      @tactics.mp_tac(@bool.ispec(tm("(m : Word[32])"),@words.thm("VAL_BOUND"))),
      rw([@words.thm("DIMINDEX_32")]),calc(),@tactics.disch_tac,
      @tactics.thenl(
        @class.asm_cases_tac(tm("2147483648 <= val((m : Word[32]))")),
        @list.List([
          seq([
            asimp([@equal.gsym(@words.thm("WORD_MUL")),@arith.thm("MULT_CLAUSES")]),
            have("word_xor(word(2147483648),word_ushr(word_jshl((m : Word[32]),word(1)),1)) == word_add(word(2147483648),word_ushr(word_jshl(m,word(1)),1))",
              seq([
                @tactics.mp_tac(@bool.ispecl(@list.List([tm("(word(2147483648) : Word[32])"),tm("word_ushr(word_jshl((m : Word[32]),word(1)),1)")]),@words.thm("WORD_OR_XOR"))),
                @tactics.mp_tac(@bool.ispecl(@list.List([tm("(word(2147483648) : Word[32])"),tm("word_ushr(word_jshl((m : Word[32]),word(1)),1)")]),@words.thm("WORD_ADD_OR"))),
                rw([thm("crc_top_disjoint")]),@meson.meson_tac(ths([]))])),
            arw([@equal.gsym(@words.thm("VAL_EQ")),@words.thm("VAL_WORD_ADD"),@words.thm("VAL_WORD_USHR"),@words.thm("VAL_WORD"),@words.thm("DIMINDEX_32")]),
            calc(),
            have("MOD(2 * val((m : Word[32])),4294967296) == 2 * (val(m) - 2147483648)",
              seq([@tactics.match_mp_tac(@arith.thm("MOD_UNIQ")),exs(["1"]),@int.asm_arith_tac])),
            arw([]),
            have("DIV(2 * (val((m : Word[32])) - 2147483648),2) == val(m) - 2147483648",
              seq([@tactics.match_mp_tac(@arith.thm("DIV_UNIQ")),exs(["0"]),@int.asm_arith_tac])),
            arw([]),
            have("2147483648 + (val((m : Word[32])) - 2147483648) == val(m)", @int.asm_arith_tac),
            asimp([@arith.thm("MOD_LT")])]),
          seq([
            asimp([@equal.gsym(@words.thm("WORD_MUL")),@arith.thm("MULT_CLAUSES"),@words.thm("WORD_XOR_0")]),
            arw([@equal.gsym(@words.thm("VAL_EQ")),@words.thm("VAL_WORD_USHR"),@words.thm("DIMINDEX_32")]),
            calc(),
            have("MOD(2 * val((m : Word[32])),4294967296) == 2 * val(m)",
              seq([@tactics.match_mp_tac(@arith.thm("MOD_LT")),@int.asm_arith_tac])),
            arw([]),
            have("DIV(2 * val((m : Word[32])),2) == val(m)",
              seq([@tactics.match_mp_tac(@arith.thm("DIV_UNIQ")),exs(["0"]),@int.asm_arith_tac])),
            arw([])]),
        ]),
      ),
    ]))
  let _ = lemma("crc_mul_01",
    "∀ p : Word[32], word_mul(p,word(0)) == word(0) && word_mul(p,word(1)) == p",
    seq([gen(),
      @tactics.subst1_tac(@equal.sym(@bool.ispec(tm("(p : Word[32])"),@words.thm("WORD_VAL")))),
      rw([@equal.gsym(@words.thm("WORD_MUL")),@arith.thm("MULT_CLAUSES"),@words.thm("WORD_VAL")])]))
  let _ = lemma("crc_bits_one",
    "∀ x : Word[32], crc_bits(1,x) == crc_bit(x)",
    seq([gen(),@tactics.subst1_tac(arith("1 == SUC(0)")),rw([thm("crc_bits")])]))
  let _ = lemma("crc_shift_step",
    "∀ k : Num, ∀ m : Word[32], ∀ acc : Word[32], ∀ p : Word[32], p == crc_bits(k,word(2147483648)) → word_xor(word_xor(acc,word_mul(p,word_jushr(m,word(31)))),crc_bits(k+1,word_jshl(m,word(1)))) == word_xor(acc,crc_bits(k,m))",
    seq([strip(),arw([]),
      @tactics.conv_tac(@equal.rand_conv(@equal.rand_conv(@equal.rand_conv(@simp.rewr_conv(thm("crc_shift_msb_split")))))),
      rw([arith("∀ k : Num, k + 1 == 1 + k")]),
      rw([thm("crc_bits_xor"),thm("crc_jushr31"),thm("crc_bits_add"),thm("crc_bits_one")]),
      @class.asm_cases_tac(tm("2147483648 <= val((m : Word[32]))")),
      asimp([thm("crc_mul_01"),thm("crc_bits_zero"),@words.thm("WORD_XOR_0"),@words.thm("WORD_XOR_ASSOC")])]))
  let _ = lemma("crc_mod_mult_mod",
    "∀ x : Num, ∀ a : Num, ∀ b : Num, !(a == 0) && !(b == 0) → MOD(MOD(x,b*a),a) == MOD(x,a)",
    seq([strip(),
      have("!((b : Num) * (a : Num) == 0)", rw([@arith.thm("MULT_EQ_0")])),
      @tactics.mp_tac(@bool.ispecl(@list.List([tm("(x : Num)"),tm("(b : Num) * (a : Num)")]),@arith.thm("DIVISION"))),
      arw([]),strip(),
      @tactics.first_assum(t => @tactics.conv_tac(@equal.rand_conv(@equal.land_conv(@simp.rewr_conv(t))))),
      rw([@arith.thm("MULT_ASSOC"),@arith.thm("MOD_MULT_ADD")])]))
  let _ = lemma("crc_shl1_mod",
    "∀ m : Word[32], ∀ j : Num, j < 32 && MOD(val(m),EXP(2,j)) == 0 → MOD(val(word_jshl(m,word(1))),EXP(2,j+1)) == 0",
    seq([strip(),
      have("val(word_jshl((m : Word[32]),word(1))) == MOD(2 * val(m), EXP(2,32))",
        seq([@tactics.mp_tac(at("val_jshl",["(m : Word[32])","(word(1) : Word[32])"])),
          rw([@words.thm("VAL_WORD"),@words.thm("DIMINDEX_32")]),calc(),rw([])])),
      arw([]),
      have("EXP(2,32) == EXP(2,31-(j : Num)) * EXP(2,j+1)",
        seq([rw([@equal.gsym(@arith.thm("EXP_ADD"))]),
          @tactics.ap_term_tac,@int.asm_arith_tac])),
      @tactics.first_assum(t => @tactics.conv_tac(@equal.land_conv(@equal.land_conv(@equal.rand_conv(@simp.rewr_conv(t)))))),
      @tactics.mp_tac(at("crc_mod_mult_mod",["2 * val((m : Word[32]))","EXP(2,(j : Num)+1)","EXP(2,31-j)"])),
      have("!(EXP(2,(j : Num)+1) == 0) && !(EXP(2,31-j) == 0) && !(EXP(2,j) == 0)",
        rw([@arith.thm("EXP_EQ_0"),arith("!(2 == 0)")])),
      arw([]),@tactics.disch_then(t => rw([t])),
      @tactics.mp_tac(@bool.ispecl(@list.List([tm("val((m : Word[32]))"),tm("EXP(2,(j : Num))")]),@arith.thm("DIVISION"))),
      arw([@arith.thm("ADD_CLAUSES")]),strip(),
      @tactics.first_assum(t => @tactics.conv_tac(@equal.land_conv(@equal.land_conv(@equal.rand_conv(@simp.rewr_conv(t)))))),
      rw([@arith.thm("EXP_ADD"),@arith.thm("EXP_1")]),
      have("2 * (DIV(val((m : Word[32])),EXP(2,(j : Num))) * EXP(2,j)) == (EXP(2,j) * 2) * DIV(val(m),EXP(2,j))",
        seq([
          @tactics.conv_tac(@equal.land_conv(
            @equal.thenc(
              @simp.rewr_conv(@arith.thm("MULT_SYM")),
              @equal.thenc(
                @equal.orelsec(@simp.rewr_conv(@arith.thm("MULT_ASSOC")), @simp.rewr_conv(@equal.gsym(@arith.thm("MULT_ASSOC")))),
                @simp.rewr_conv(@arith.thm("MULT_SYM")),
              ),
            ),
          )),
          rw([]),
        ])),
      asimp([@arith.thm("MOD_MULT"),@arith.thm("MULT_EQ_0"),@arith.thm("EXP_EQ_0"),arith("!(2 == 0)")]),
    ]))
  let _ = lemma("crc_mod_2p32_zero",
    "∀ m : Word[32], MOD(val(m),EXP(2,32)) == 0 → m == word(0)",
    seq([strip(),
      @tactics.mp_tac(@bool.ispec(tm("(m : Word[32])"),@words.thm("VAL_BOUND"))),
      rw([@words.thm("DIMINDEX_32")]),
      @tactics.disch_then(t => @tactics.mp_tac(@drule.match_mp(@arith.thm("MOD_LT"))(t))),
      @tactics.disch_then(t => seq([
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([t]))),
        @tactics.subst1_tac(@equal.sym(@bool.ispec(tm("(m : Word[32])"),@words.thm("WORD_VAL")))),
        arw([]),
      ]))]))
  // Prove crc_bits(8192, word(2147483648)) == word(1680310286) by 13 doublings!
  let mut k_th = @equal.conv_rule(
    @equal.rand_conv(
      @equal.thenc(
        @equal.rator_conv(@equal.rand_conv(_ => @equal.sym(@calc_num.num_reduce_conv(tm("SUC(0)"))))),
        @equal.thenc(
          @simp.rewr_conv(@bool.conjunct2(thm("crc_bits"))),
          @equal.thenc(@simp.rewr_conv(@bool.conjunct1(thm("crc_bits"))), crc_bit_eval_conv),
        ),
      ),
    ),
    @kernel.refl(tm("crc_bits(1,(word(2147483648) : Word[32]))")),
  )
  let mut n = 1
  let mut k_u : UInt = 0x40000000U
  for _ in 0..<13 {
    let doubled = @bool.ispecl(@list.List([tm("\{n}"), tm("\{n}"), tm("(word(2147483648) : Word[32])")]), thm("crc_bits_add"))
    let doubled_l = @equal.conv_rule(@equal.land_conv(@equal.rator_conv(@equal.rand_conv(@calc_num.num_reduce_conv))), doubled)
    let inner = eval_crc_bits_by_shift(n, k_th, k_u)
    let step = @equal.conv_rule(@equal.rand_conv(@equal.thenc(@equal.rand_conv(_ => k_th), _ => inner)), doubled_l)
    k_th = step
    // Mirror the exact 32-step shift in UInt32 to feed the next doubling step
    let mut res : UInt = 0U
    let mut p = k_u
    let mut m = k_u
    for _j in 0..<32 {
      if (m & 0x80000000U) != 0U {
        res = res ^ p
      }
      m = m << 1
      p = (p >> 1) ^ ((p & 1U) * 0xEDB88320U)
    }
    k_u = res
    n = n * 2
  }
  assert_eq(n, 8192)
  assert_eq(k_u, 1680310286U)
  @logic.record("crc_k1024", k_th, kind="theorem")
}

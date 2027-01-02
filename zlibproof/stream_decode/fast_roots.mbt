// Soundness invariant and helper rules for LSB-first Huffman root lookup tables.

///|
fn sd_fast_root_rules() -> Unit raise {
  let a = @arith.thm
  let l = @lists.thm
  let w = @words.thm
  let calc = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let root = "(root : \{bs})"
  let lens = "(lens : \{sd_ns})"
  let rb = "(rbits : Num)"
  let idx = "(idx : Num)"
  let ent = "le_bits(\{root},16*\{idx},16)"
  def(
    "sd_root_valid",
    "sd_root_valid(\{root},\{lens},\{rb}) == (" +
    "LENGTH(root) == 2*EXP(2,rbits) && " +
    "(∀ idx : Num, idx < EXP(2,rbits) → \{ent} == 0 || (" +
    "1 <= MOD(\{ent},16) && MOD(\{ent},16) <= rbits && DIV(\{ent},16) < LENGTH(lens) && " +
    "(∀ c : \{bs}, ∀ p : Num, p+rbits <= 8*LENGTH(c) && le_bits(c,p,rbits) == idx → " +
    "decode_symbol(c,p,lens,15) == (DIV(\{ent},16),p+MOD(\{ent},16))))))",
    doc="Soundness invariant for an rbits-wide LSB-first Huffman root lookup table: every nonzero u16 entry (sym << 4) | d predicts decode_symbol at depth 15.",
  )
  // word_or(word_shl(y, k), x) == word_add(word_shl(y, k), x) for k in {1, 4}
  for (k, bound, mask_v) in [(1, 2, 1), (4, 16, 15)] {
    let mask = @equal.conv_rule(
      @calc_num.num_reduce_conv,
      @bool.ispec(
        tm("\{k}"),
        @bool.ispec(
          tm("(x : Word[32])"),
          @bool.conjunct1(w("WORD_AND_MASK_WORD")),
        ),
      ),
    )
    let disjoint = @words.bitblast_rule(
      tm(
        "word_and(word_shl((y : Word[32]),\{k}),word_and((x : Word[32]),word(\{mask_v}))) == word(0)",
      ),
    )
    let _ = lemma(
      "sd_or_shl_add_\{k}",
      "∀ y : Word[32], ∀ x : Word[32], val(x) < \{bound} → word_or(word_shl(y,\{k}),x) == word_add(word_shl(y,\{k}),x)",
      seq([
        strip,
        @logic.have(
          "word_and((x : Word[32]),word(\{mask_v})) == x",
          seq([
            rw([@bool.gen_all(mask)]),
            @tactics.mp_tac(
              @bool.ispecl(
                @list.List([tm("val((x : Word[32]))"), tm("\{bound}")]),
                a("MOD_LT"),
              ),
            ),
            @tactics.ants_tac,
            @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
            @tactics.disch_then(t => rw([t, w("WORD_VAL")])),
          ]),
        ),
        @tactics.mp_tac(
          @bool.ispecl(
            @list.List([
              tm("word_shl((y : Word[32]),\{k})"),
              tm("(x : Word[32])"),
            ]),
            w("WORD_ADD_OR"),
          ),
        ),
        @tactics.undisch_then(
          tm("word_and((x : Word[32]),word(\{mask_v})) == x"),
          t => {
            let d = @simp.rewrite_rule(ths([t]))(disjoint)
            rw([d])
          },
        ),
        @tactics.disch_then(t => rw([t])),
      ]),
    )
  }
  let _ = lemma(
    "sd_stream_bit_zero",
    "∀ m : Num, ∀ b : Num, b < 8*m → stream_bit(REPLICATE(m,(word(0) : Word[8])),b) == 0",
    seq([
      strip,
      @logic.have(
        "DIV((b : Num),8) < (m : Num)",
        seq([
          @tactics.mp_tac(
            @bool.ispecl(@list.List([tm("(b : Num)"), tm("8")]), a("DIVISION")),
          ),
          @int.asm_arith_tac,
        ]),
      ),
      rw([thm("stream_bit")]),
      @simp.asm_simp_tac(ths([thm("sd_el_fill"), w("VAL_WORD_0"), a("DIV_0"), a("MOD_0")])),
    ]),
  )
  let _ = lemma(
    "sd_le_bits_zero",
    "∀ k : Num, ∀ m : Num, ∀ b : Num, b+k <= 8*m → le_bits(REPLICATE(m,(word(0) : Word[8])),b,k) == 0",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([thm("le_bits")]),
        seq([
          strip,
          rw([thm("le_bits")]),
          sd_fact("sd_stream_bit_zero", ["(m : Num)", "(b : Num)"], @int.asm_arith_tac),
          @tactics.first_x_assum(ih => {
            @tactics.mp_tac(@bool.ispecl(@list.List([tm("(m : Num)"), tm("(b : Num)+1")]), ih))
          }),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
          ),
          arw([a("MULT_CLAUSES"), a("ADD_CLAUSES")]),
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "sd_root_zero",
    "∀ lens : \{sd_ns}, ∀ rbits : Num, sd_root_valid(REPLICATE(2*EXP(2,rbits),(word(0) : Word[8])),lens,rbits)",
    seq([
      rw([thm("sd_root_valid"), l("LENGTH_REPLICATE")]),
      strip,
      @tactics.disj1_tac,
      @tactics.match_mp_tac(thm("sd_le_bits_zero")),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_le_bits_mod",
    "∀ c : \{bs}, ∀ p : Num, ∀ d : Num, ∀ rbits : Num, d <= rbits → " +
    "MOD(le_bits(c,p,rbits),EXP(2,d)) == le_bits(c,p,d)",
    seq([
      strip,
      sd_fact("sd_le_cut", ["(c : \{bs})", "(p : Num)", rb, "(d : Num)"], arw([])),
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_fast_code_space",
    "∀ lens : \{sd_ns}, ∀ d : Num, ∀ k : Num, " +
    "sd_alphabet(lens,15) && 1 <= d && d <= 15 && k < count(lens,d) → " +
    "first(lens,d)+k < EXP(2,d)",
    seq([
      rw([thm("sd_alphabet")]),
      @tactics.thenl(
        strip,
        @list.List([
          seq([
            @tactics.undisch_tac(tm("tree_complete(\{lens},15)")),
            rw([thm("tree_complete")]),
            strip,
            @logic.have("(d : Num)+(15-d) == 15", @int.asm_arith_tac),
            @logic.have(
              "code_space(\{lens},(d : Num)+(15-d)) <= EXP(2,d+(15-d))",
              arw([a("LE_REFL")]),
            ),
            @tactics.mp_tac(
              at("dynamic_kraft_prefix", [
                "15-(d : Num)",
                lens,
                "(d : Num)",
              ]),
            ),
            arw([thm("code_space")]),
            @int.asm_arith_tac,
          ]),
          seq([
            @tactics.undisch_tac(tm("tree_singleton(\{lens})")),
            rw([thm("tree_singleton")]),
            strip,
            @tactics.thenl(
              @class.asm_cases_tac(tm("(d : Num) == 1")),
              @list.List([
                seq([
                  @logic.have(
                    "first(\{lens},1) == 0 && EXP(2,1) == 2",
                    seq([
                      rw([
                        arith("1 == SUC(0)"),
                        thm("first"),
                        thm("count"),
                        a("EXP"),
                        a("ADD_CLAUSES"),
                        a("MULT_CLAUSES"),
                      ]),
                      calc,
                    ]),
                  ),
                  @tactics.undisch_tac(
                    tm("(k : Num) < count(\{lens},(d : Num))"),
                  ),
                  arw([]),
                  @int.asm_arith_tac,
                ]),
                seq([
                  @logic.have(
                    "count(\{lens},(d : Num)) == 0",
                    seq([
                      rw([thm("count")]),
                      @logic.have("!((d : Num) == 0)", @int.asm_arith_tac),
                      arw([l("LENGTH_EQ_NIL")]),
                      @tactics.undisch_tac(
                        tm("ALL((x : Num) => x <= 1,\{lens})"),
                      ),
                      @tactics.spec_tac(tm(lens), tm(lens)),
                      @lists.list_induct_tac,
                      rw([l("ALL"), l("FILTER")]),
                      strip,
                      @logic.have(
                        "!((h : Num) == (d : Num))",
                        @int.asm_arith_tac,
                      ),
                      @simp.asm_simp_tac(ths([])),
                    ]),
                  ),
                  @int.asm_arith_tac,
                ]),
              ]),
            ),
          ]),
          seq([
            @logic.have(
              "count(\{lens},(d : Num)) == 0",
              seq([
                rw([thm("count")]),
                @logic.have("!((d : Num) == 0)", @int.asm_arith_tac),
                arw([l("LENGTH_EQ_NIL")]),
                @tactics.undisch_tac(tm("ALL((x : Num) => x == 0,\{lens})")),
                @tactics.spec_tac(tm(lens), tm(lens)),
                @lists.list_induct_tac,
                rw([l("ALL"), l("FILTER")]),
                strip,
                @logic.have("!((h : Num) == (d : Num))", @int.asm_arith_tac),
                @simp.asm_simp_tac(ths([])),
              ]),
            ),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_rev_step",
    "∀ b : Num, ∀ rev : Num, ∀ code : Num, ∀ target : Num, " +
    "0 < b && rev*EXP(2,b)+reverse_bits(b,code) == target → " +
    "(2*rev+MOD(code,2))*EXP(2,b-1)+reverse_bits(b-1,DIV(code,2)) == target",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([arith("!(0 < 0)")]),
        seq([
          rw([a("SUC_SUB1"), thm("reverse_bits"), a("EXP")]),
          strip,
          @tactics.pop_assum(t => @tactics.mp_tac(t)),
          rw([a("RIGHT_ADD_DISTRIB"), a("MULT_ASSOC")]),
          @logic.have(
            "EXP(2,(n : Num))*MOD((code : Num),2) == MOD(code,2)*EXP(2,n)",
            rw([a("MULT_SYM")]),
          ),
          @logic.have(
            "((rev : Num)*2)*EXP(2,(n : Num)) == (2*rev)*EXP(2,n)",
            rw([a("MULT_SYM")]),
          ),
          arw([]),
          @int.arith_tac,
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "sd_root_write",
    "∀ root : \{bs}, ∀ lens : \{sd_ns}, ∀ rbits : Num, ∀ d : Num, ∀ k : Num, ∀ j : Num, " +
    "sd_root_valid(root,lens,rbits) && sd_alphabet(lens,15) && " +
    "1 <= d && d <= rbits && rbits <= 9 && k < count(lens,d) && LENGTH(lens) <= 288 && " +
    "j < EXP(2,rbits) && MOD(j,EXP(2,d)) == reverse_bits(d,first(lens,d)+k) → " +
    "sd_root_valid(sd_write16(root,2*j,word(16*symbol_at(lens,d,k,0)+d)),lens,rbits)",
    seq([
      strip,
      @tactics.assume_tac(
        @simp.pure_once_rewrite_rule(ths([thm("sd_root_valid")]))(
          @kernel.assume_rule(tm("sd_root_valid(\{root},\{lens},\{rb})")),
        ),
      ),
      @logic.split_conjs(),
      sd_fact(
        "sd_symbol_bound",
        [lens, "(d : Num)", "(k : Num)", "0"],
        @int.asm_arith_tac,
      ),
      sd_fact(
        "sd_fast_code_space",
        [lens, "(d : Num)", "(k : Num)"],
        @int.asm_arith_tac,
      ),
      @logic.have(
        "16*symbol_at(\{lens},(d : Num),(k : Num),0)+d < 65536",
        @int.asm_arith_tac,
      ),
      @logic.have(
        "val((word(16*symbol_at(\{lens},(d : Num),(k : Num),0)+d) : Word[32])) == 16*symbol_at(lens,d,k,0)+d",
        seq([
          rw([w("VAL_WORD"), w("DIMINDEX_32")]),
          calc,
          @tactics.match_mp_tac(a("MOD_LT")),
          @int.asm_arith_tac,
        ]),
      ),
      sd_fact(
        "sd_write16_view",
        [
          root,
          "2*(j : Num)",
          "(word(16*symbol_at(\{lens},(d : Num),(k : Num),0)+d) : Word[32])",
        ],
        @int.asm_arith_tac,
      ),
      rw([thm("sd_root_valid")]),
      arw([]),
      gen,
      @tactics.disch_tac,
      @tactics.thenl(
        @class.asm_cases_tac(tm("(idx : Num) == (j : Num)")),
        @list.List([
          seq([
            @tactics.disj2_tac,
            @logic.have("16*(j : Num) == 8*(2*j)", @int.arith_tac),
            arw([]),
            @logic.have(
              "DIV(16*symbol_at(\{lens},(d : Num),(k : Num),0)+d,16) == symbol_at(lens,d,k,0) && " +
              "MOD(16*symbol_at(lens,d,k,0)+d,16) == d",
              seq([
                @tactics.match_mp_tac(a("DIVMOD_UNIQ")),
                @int.asm_arith_tac,
              ]),
            ),
            arw([a("ADD_CLAUSES")]),
            @tactics.thenl(
              @tactics.repeat_tac(@tactics.conj_tac),
              @list.List([
                @int.asm_arith_tac,
                seq([
                  strip,
                  @logic.have(
                    "SUC((d : Num)-1) == d && d+(15-d) == 15 && (first(\{lens},d)+(k : Num))-first(lens,d) == k",
                    @int.asm_arith_tac,
                  ),
                  @logic.split_conjs(),
                  @tactics.mp_tac(
                    at("canonical_code_inverse", [
                      "(d : Num)-1",
                      "(c : \{bs})",
                      "(p : Num)",
                      lens,
                      "15-(d : Num)",
                      "first(\{lens},(d : Num))+(k : Num)",
                    ]),
                  ),
                  sd_fact(
                    "sd_le_bits_mod",
                    ["(c : \{bs})", "(p : Num)", "(d : Num)", rb],
                    @int.asm_arith_tac,
                  ),
                  @logic.have(
                    "le_bits((c : \{bs}),(p : Num),(d : Num)) == reverse_bits(d,first(\{lens},d)+(k : Num))",
                    seq([
                      @tactics.undisch_tac(
                        tm(
                          "MOD(le_bits((c : \{bs}),(p : Num),\{rb}),EXP(2,(d : Num))) == le_bits(c,p,d)",
                        ),
                      ),
                      arw([]),
                      @tactics.disch_then(t => @tactics.accept_tac(@equal.sym(t))),
                    ]),
                  ),
                  @logic.have(
                    "in_bits((c : \{bs}),(p : Num),(d : Num))",
                    seq([rw([thm("in_bits")]), @int.asm_arith_tac]),
                  ),
                  @logic.have(
                    "first(\{lens},(d : Num)) <= first(lens,d)+(k : Num) && first(lens,d)+k < first(lens,d)+count(lens,d)",
                    @int.asm_arith_tac,
                  ),
                  @logic.split_conjs(),
                  arw([]),
                  @tactics.disch_then(t => @tactics.accept_tac(t)),
                ]),
              ]),
            ),
          ]),
          seq([
            @logic.have(
              "le_bits(sd_write16(\{root},2*(j : Num),(word(16*symbol_at(\{lens},(d : Num),(k : Num),0)+d) : Word[32])),16*(idx : Num),16) == le_bits(root,16*idx,16)",
              seq([
                @logic.have("16*(idx : Num) == 8*(2*idx)", @int.arith_tac),
                arw([]),
                @tactics.match_mp_tac(thm("sd_write16_other16")),
                @int.asm_arith_tac,
              ]),
            ),
            arw([]),
            @tactics.first_x_assum(t => {
              guard @basics.is_forall(@kernel.concl(t)) else {
                return @tactics.no_tac
              }
              @tactics.mp_tac(@bool.spec(tm(idx), t))
            }),
            arw([]),
            @tactics.disch_then(t => @tactics.accept_tac(t)),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  let load0 = @bool.gen_all(
    @simp.rewrite_rule(
      ths([w("WORD_ADD_0"), w("VAL_WORD_0"), a("ADD_CLAUSES")]),
    )(
      at("sd_table_load32", [
        "(v : List[Value])",
        "(l : List[Value])",
        word("p"),
        word("word(0)"),
        "(xs : \{bs})",
        "(al : Num)",
        "0",
        "(fp : \{rty})",
      ]),
    ),
  )
  @logic.record("sd_root_load0", load0)
  let wrap_second = (name : String, base_rule : @kernel.Thm) => {
    let q0 = "(q0 : (\{heap}) -> Bool)"
    let fp2 = "(gs : List[Value]) => (ms : Num) => star(\{q0},(fp : \{rty})(gs,ms))"
    let th0 = @bool.spec_all(base_rule)
    let inst = normal(@kernel.inst_rule(@list.List([(tm(fp2), tm("(fp : \{rty})"))]), th0))
    let swapped = @simp.pure_once_rewrite_rule(ths([thm("star_left_comm")]))(inst)
    @logic.record(name, @bool.gen_all(swapped))
  }
  wrap_second("sd_fr_load0", load0)
  wrap_second("sd_fr_load32", thm("sd_table_load32"))
  wrap_second("sd_fr_load16", thm("sd_table_load16"))
  let _ = lemma(
    "sd_shl1_val",
    "∀ x : Word[32], val(x) <= 15 → val(word_jshl(word(1),x)) == EXP(2,val(x))",
    seq([
      strip,
      @logic.have(
        "EXP(2,val(\{word("x")})) <= EXP(2,15)",
        seq([rw([a("LE_EXP")]), @int.asm_arith_tac]),
      ),
      @tactics.pop_assum(t => @tactics.mp_tac(t)),
      calc,
      @tactics.disch_tac,
      sd_fact("val_jshl", [word("word(1)"), word("x")], @int.asm_arith_tac),
      arw([w("VAL_WORD_1"), a("MULT_CLAUSES")]),
      @tactics.match_mp_tac(a("MOD_LT")),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_shl_1",
    "∀ x : Word[32], val(x) < 2147483648 → val(word_jshl(x,word(1))) == 2*val(x)",
    seq([
      strip,
      sd_fact("val_jshl", [word("x"), word("word(1)")], seq([rw([w("VAL_WORD_1")]), @int.arith_tac])),
      arw([w("VAL_WORD_1")]),
      calc,
      @logic.have("val(\{word("x")})*2 == 2*val(x)", @int.arith_tac),
      arw([]),
      @tactics.match_mp_tac(a("MOD_LT")),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_shl_2",
    "∀ x : Word[32], val(x) < 1073741824 → val(word_jshl(x,word(2))) == 4*val(x)",
    seq([
      strip,
      sd_fact("val_jshl", [word("x"), word("word(2)")], seq([rw([w("VAL_WORD"), w("DIMINDEX_32")]), calc, @int.arith_tac])),
      arw([w("VAL_WORD"), w("DIMINDEX_32")]),
      calc,
      @logic.have("val(\{word("x")})*4 == 4*val(x)", @int.arith_tac),
      arw([]),
      @tactics.match_mp_tac(a("MOD_LT")),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_pack_ent",
    "∀ s : Num, ∀ d : Num, s < 288 && d <= 15 → " +
    "word_or(word_jshl(word(s),word(4)),word(d)) == (word(16*s+d) : Word[32])",
    seq([
      strip,
      @logic.have(
        "(s : Num) < 4294967296 && (d : Num) < 16 && 16*s+d < 4294967296",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      @logic.have(
        "word_shl((word((s : Num)) : Word[32]),4) == word_jshl(word(s),word(4))",
        seq([rw([w("word_jshl"), w("VAL_WORD"), w("DIMINDEX_32")]), calc]),
      ),
      @tactics.mp_tac(
        at("sd_or_shl_add_4", [
          "(word((s : Num)) : Word[32])",
          "(word((d : Num)) : Word[32])",
        ]),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([
            rw([w("VAL_WORD"), w("DIMINDEX_32")]),
            calc,
            @simp.asm_simp_tac(ths([a("MOD_LT")])),
            @int.asm_arith_tac,
          ]),
          @tactics.disch_then(t => @tactics.assume_tac(t)),
        ]),
      ),
      rw([@equal.gsym(w("VAL_EQ"))]),
      @tactics.undisch_then(
        tm("word_shl((word((s : Num)) : Word[32]),4) == word_jshl(word(s),word(4))"),
        t => rw([@equal.sym(t)]),
      ),
      arw([w("VAL_WORD_ADD"), w("VAL_WORD_SHL"), w("VAL_WORD"), w("DIMINDEX_32")]),
      calc,
      @logic.have("MOD((s : Num),4294967296) == s", seq([@tactics.match_mp_tac(a("MOD_LT")), @int.asm_arith_tac])),
      @logic.have("MOD((d : Num),4294967296) == d", seq([@tactics.match_mp_tac(a("MOD_LT")), @int.asm_arith_tac])),
      @logic.have("MOD(16*(s : Num),4294967296) == 16*s", seq([@tactics.match_mp_tac(a("MOD_LT")), @int.asm_arith_tac])),
      arw([]),
      @tactics.refl_tac,
    ]),
  )
  let _ = lemma(
    "sd_rev_word_step",
    "∀ rev : Word[32], ∀ code : Word[32], val(rev) < 1024 → " +
    "val(word_or(word_and(code,word(1)),word_jshl(rev,word(1)))) == 2*val(rev)+MOD(val(code),2) && " +
    "val(word_jushr(code,word(1))) == DIV(val(code),2)",
    seq([
      strip,
      @logic.have(
        "val(word_and(\{word("code")},word(1))) == MOD(val(code),2) && MOD(val(code),2) < 2",
        seq([
          @tactics.mp_tac(
            @equal.conv_rule(@calc_num.num_reduce_conv, at("val_low_mask", [word("code"), "1"])),
          ),
          @tactics.mp_tac(
            @bool.ispecl(
              @list.List([tm("val(\{word("code")})"), tm("2")]),
              a("DIVISION"),
            ),
          ),
          @int.arith_tac,
        ]),
      ),
      @logic.split_conjs(),
      @logic.have(
        "word_or(word_and(\{word("code")},word(1)),word_jshl(\{word("rev")},word(1))) == " +
        "word_add(word_jshl(rev,word(1)),word_and(code,word(1)))",
        seq([
          @simp.once_rewrite_tac(
            ths([
              @words.bitblast_rule(
                tm("word_or((a : Word[32]),(b : Word[32])) == word_or(b,a)"),
              ),
            ]),
          ),
          rw([w("word_jshl"), w("VAL_WORD_1"), w("DIMINDEX_32")]),
          calc,
          @tactics.match_mp_tac(thm("sd_or_shl_add_1")),
          arw([]),
        ]),
      ),
      sd_fact("val_jshl", [word("rev"), word("word(1)")], seq([rw([w("VAL_WORD_1")]), @int.arith_tac])),
      sd_fact("val_jushr", [word("code"), word("word(1)")], seq([rw([w("VAL_WORD_1")]), @int.arith_tac])),
      arw([w("VAL_WORD_ADD"), w("VAL_WORD_1"), w("DIMINDEX_32")]),
      calc,
      @logic.have("MOD(2*val(\{word("rev")}),4294967296) == 2*val(rev)", seq([@tactics.match_mp_tac(a("MOD_LT")), @int.asm_arith_tac])),
      arw([]),
      @tactics.match_mp_tac(a("MOD_LT")),
      @int.asm_arith_tac,
    ]),
  )
}

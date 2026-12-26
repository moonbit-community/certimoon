// Verified Zlib (4-byte BE Adler32) and Gzip (8-byte LE CRC32 + ISIZE)
// streaming trailer verification for function 25 (trailer).

///|
fn sd_rw_fact(
  name : String,
  args : Array[String],
  tac : @tactics.Tactic,
) -> @tactics.Tactic raise {
  seq([
    @tactics.mp_tac(at(name, args)),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([
        tac,
        @tactics.disch_then(u => {
          seq([
            @tactics.rule_assum_tac(@simp.rewrite_rule(ths([u]))),
            rw([u]),
            @tactics.assume_tac(u),
          ])
        }),
      ]),
    ),
  ])
}

///|
fn sd_frame_word_rules() -> Unit raise {
  let w = @words.thm
  let num = @tactics.conv_tac(@words.word_reduce_conv)
  let calc = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let _ = lemma(
    "sd_ilt_val",
    "∀ a : Word[32], ∀ b : Word[32], val(a) < 2147483648 && val(b) < 2147483648 → (word_ilt(a,b) == (val(a) < val(b)))",
    seq([
      strip,
      rw([w("WORD_ILT"), w("ival"), w("DIMINDEX_32")]),
      calc,
      @class.cond_cases_tac,
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @class.cond_cases_tac,
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_igt_val",
    "∀ a : Word[32], ∀ b : Word[32], val(a) < 2147483648 && val(b) < 2147483648 → (word_igt(a,b) == (val(b) < val(a)))",
    seq([
      strip,
      rw([w("WORD_IGT"), w("ival"), w("DIMINDEX_32")]),
      calc,
      @class.cond_cases_tac,
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @class.cond_cases_tac,
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_ige_val",
    "∀ a : Word[32], ∀ b : Word[32], val(a) < 2147483648 && val(b) < 2147483648 → (word_ige(a,b) == (val(b) <= val(a)))",
    seq([
      strip,
      rw([w("WORD_IGE"), w("ival"), w("DIMINDEX_32")]),
      calc,
      @class.cond_cases_tac,
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @class.cond_cases_tac,
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_ilt_num",
    "∀ a : Num, ∀ b : Num, a < 2147483648 && b < 2147483648 → (word_ilt((word(a) : Word[32]),word(b)) == (a < b))",
    seq([
      strip,
      sd_fact("zval", ["(a : Num)"], @int.asm_arith_tac),
      sd_fact("zval", ["(b : Num)"], @int.asm_arith_tac),
      sd_fact("sd_ilt_val", ["(word((a : Num)) : Word[32])", "(word((b : Num)) : Word[32])"], @int.asm_arith_tac),
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_igt_word_num",
    "∀ a : Word[32], ∀ b : Num, val(a) < 2147483648 && b < 2147483648 → (word_igt(a,(word(b) : Word[32])) == (b < val(a)))",
    seq([
      strip,
      sd_fact("zval", ["(b : Num)"], @int.asm_arith_tac),
      sd_fact("sd_igt_val", ["(a : Word[32])", "(word((b : Num)) : Word[32])"], @int.asm_arith_tac),
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_igt_num",
    "∀ a : Num, ∀ b : Num, a < 2147483648 && b < 2147483648 → (word_igt((word(a) : Word[32]),word(b)) == (b < a))",
    seq([
      strip,
      sd_fact("zval", ["(a : Num)"], @int.asm_arith_tac),
      sd_fact("zval", ["(b : Num)"], @int.asm_arith_tac),
      sd_fact("sd_igt_val", ["(word((a : Num)) : Word[32])", "(word((b : Num)) : Word[32])"], @int.asm_arith_tac),
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_ige_word_num",
    "∀ a : Word[32], ∀ b : Num, val(a) < 2147483648 && b < 2147483648 → (word_ige(a,(word(b) : Word[32])) == (b <= val(a)))",
    seq([
      strip,
      sd_fact("zval", ["(b : Num)"], @int.asm_arith_tac),
      sd_fact("sd_ige_val", ["(a : Word[32])", "(word((b : Num)) : Word[32])"], @int.asm_arith_tac),
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_val_add_num",
    "∀ a : Word[32], ∀ b : Num, val(a)+b < 4294967296 → val(word_add(a,(word(b) : Word[32]))) == val(a)+b",
    seq([
      strip,
      sd_fact("zval", ["(b : Num)"], @int.asm_arith_tac),
      sd_fact("val_add_nowrap", ["(a : Word[32])", "(word((b : Num)) : Word[32])"], @int.asm_arith_tac),
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_and_wasm",
    "∀ p : Bool, ∀ q : Bool, (word_and(wasm_bool(p),wasm_bool(q)) == word(0)) == !(p && q)",
    seq([
      gen,
      @class.bool_cases_tac(tm("(p : Bool)")),
      @class.bool_cases_tac(tm("(q : Bool)")),
      rw([@wasm.thm("wasm_bool")]),
      num,
      rw([]),
    ]),
  )
  let _ = lemma(
    "sd_val_zx8",
    "∀ b : Word[8], val((word_zx(b) : Word[32])) == val(b)",
    seq([
      gen,
      @tactics.mp_tac(at("val_byte_bound", ["(b : Word[8])"])),
      rw([w("word_zx"), w("VAL_WORD"), w("DIMINDEX_32")]),
      calc,
      strip,
      @tactics.match_mp_tac(@arith.thm("MOD_LT")),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_eq_word_num",
    "∀ w : Word[32], ∀ n : Num, n < 4294967296 → ((w == word(n)) == (val(w) == n))",
    seq([
      strip,
      rw([@equal.gsym(w("VAL_EQ")), w("VAL_WORD"), w("DIMINDEX_32")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
    ]),
  )
  let _ = lemma(
    "sd_eq_num",
    "∀ a : Num, ∀ b : Num, a < 4294967296 && b < 4294967296 → (((word(a) : Word[32]) == word(b)) == (a == b))",
    seq([
      strip,
      rw([@equal.gsym(w("VAL_EQ")), w("VAL_WORD"), w("DIMINDEX_32")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
    ]),
  )
  let _ = lemma(
    "sd_or_wasm",
    "∀ p : Bool, ∀ q : Bool, (word_or(wasm_bool(p),wasm_bool(q)) == word(0)) == (!p && !q)",
    seq([
      gen,
      @class.bool_cases_tac(tm("(p : Bool)")),
      @class.bool_cases_tac(tm("(q : Bool)")),
      rw([@wasm.thm("wasm_bool")]),
      num,
      rw([]),
    ]),
  )
  for pair in [(8, 255, 256), (16, 65535, 65536), (24, 16777215, 16777216)] {
    let (k, mask_v, bound) = pair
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
                @arith.thm("MOD_LT"),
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
            let d = @simp.rewrite_rule(ths([t]))(
              @bool.ispecl(
                @list.List([tm("(y : Word[32])"), tm("(x : Word[32])")]),
                @bool.genl(
                  @list.List([tm("(y : Word[32])"), tm("(x : Word[32])")]),
                  disjoint,
                ),
              ),
            )
            rw([d])
          },
        ),
        @tactics.disch_then(t => rw([t])),
      ]),
    )
  }
  let _ = lemma(
    "sd_take_suc",
    "∀ xs : \{bs}, ∀ k : Num, k < LENGTH(xs) → take(SUC(k),xs) == APPEND(take(k,xs),[EL(k,xs)])",
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        seq([rw([@lists.thm("LENGTH"), @arith.thm("LT")])]),
        @tactics.thenl(
          @nums.induct_tac,
          @list.List([
            rw([@wasm.thm("take"), @lists.thm("APPEND"), @lists.thm("EL"), @lists.thm("HD")]),
            seq([
              rw([
                @lists.thm("LENGTH"),
                @lists.thm("EL"),
                @lists.thm("TL"),
                @wasm.thm("take"),
                @lists.thm("APPEND"),
                @arith.thm("LT_SUC"),
              ]),
              @tactics.disch_tac,
              @simp.asm_simp_tac(ths([])),
            ]),
          ]),
        ),
      ]),
    ),
  )
  let _ = lemma(
    "sd_drop_length",
    "∀ xs : \{bs}, drop(LENGTH(xs),xs) == NIL",
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        rw([@lists.thm("LENGTH"), @wasm.thm("drop")]),
        seq([gen, arw([@lists.thm("LENGTH"), @wasm.thm("drop")])]),
      ]),
    ),
  )
  let _ = lemma(
    "sd_drop_suc_cons",
    "∀ k : Num, ∀ xs : \{bs}, k < LENGTH(xs) → drop(k,xs) == CONS(EL(k,xs),drop(SUC(k),xs))",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        @tactics.thenl(
          @lists.list_induct_tac,
          @list.List([
            rw([@lists.thm("LENGTH"), @arith.thm("LT")]),
            rw([@wasm.thm("drop"), @lists.thm("EL"), @lists.thm("HD")]),
          ]),
        ),
        @tactics.thenl(
          @lists.list_induct_tac,
          @list.List([
            rw([@lists.thm("LENGTH"), @arith.thm("LT")]),
            seq([
              rw([
                @lists.thm("LENGTH"),
                @wasm.thm("drop"),
                @lists.thm("EL"),
                @lists.thm("TL"),
                @arith.thm("LT_SUC"),
              ]),
              strip,
              @tactics.first_assum(ih => @tactics.match_mp_tac(ih)),
              arw([]),
            ]),
          ]),
        ),
      ]),
    ),
  )
  let _ = lemma(
    "sd_take_1_cons",
    "∀ xs : \{bs}, 1 <= LENGTH(xs) → take(1,xs) == [EL(0,xs)]",
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        seq([rw([@lists.thm("LENGTH")]), @int.arith_tac]),
        rw([arith("1 == SUC(0)"), @wasm.thm("take"), @lists.thm("EL"), @lists.thm("HD")]),
      ]),
    ),
  )
  let _ = lemma(
    "sd_take_2_cons",
    "∀ xs : \{bs}, 2 <= LENGTH(xs) → take(2,xs) == [EL(0,xs),EL(1,xs)]",
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        seq([rw([@lists.thm("LENGTH")]), @int.arith_tac]),
        @tactics.thenl(
          @tactics.struct_cases_tac(
            @bool.ispec(tm("(t : \{bs})"), @ind_types.cases("list")),
          ),
          @list.List([
            seq([rw([@lists.thm("LENGTH")]), @int.arith_tac]),
            rw([
              arith("2 == SUC(SUC(0))"),
              arith("1 == SUC(0)"),
              @wasm.thm("take"),
              @lists.thm("EL"),
              @lists.thm("HD"),
              @lists.thm("TL"),
            ]),
          ]),
        ),
      ]),
    ),
  )
}

///|
fn sd_trailer_math_rules() -> Unit raise {
  let acc = word("acc")
  let aux = word("aux")
  let b = "(b : Word[8])"
  let bs_ = "(bs : \{bs})"
  let be_eq = @recursion.new_recursive_definition(@ind_types.thm("list_RECURSION"))(
    tm(
      "(sd_be_shift : (\{bs},Word[32]) -> Word[32])(NIL,\{acc}) == acc && " +
      "sd_be_shift(CONS(\{b},\{bs_}),acc) == sd_be_shift(bs,word_or(word_zx(b),word_jshl(acc,word(8))))",
    ),
  )
  @logic.record("sd_be_shift", be_eq, kind="definition")
  let le_eq = @recursion.new_recursive_definition(@ind_types.thm("list_RECURSION"))(
    tm(
      "(sd_le_shift : (\{bs},Num,Word[32],Word[32]) -> (Word[32],Word[32]))(NIL,(cnt : Num),\{acc},\{aux}) == (acc,aux) && " +
      "sd_le_shift(CONS(\{b},\{bs_}),cnt,acc,aux) == " +
      "(if cnt < 4 { sd_le_shift(bs,SUC(cnt),word_or(word_jshl(word_zx(b),word_jshl(word(cnt),word(3))),acc),aux) } " +
      "else { sd_le_shift(bs,SUC(cnt),acc,word_or(word_jshl(word_zx(b),word_jshl(word_sub(word(cnt),word(4)),word(3))),aux)) })",
    ),
  )
  @logic.record("sd_le_shift", le_eq, kind="definition")
  let _ = lemma(
    "sd_be_shift_append",
    "∀ xs : \{bs}, ∀ ys : \{bs}, ∀ acc : Word[32], sd_be_shift(APPEND(xs,ys),acc) == sd_be_shift(ys,sd_be_shift(xs,acc))",
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        rw([be_eq, @lists.thm("APPEND")]),
        seq([gen, arw([be_eq, @lists.thm("APPEND")])]),
      ]),
    ),
  )
  let _ = lemma(
    "sd_le_shift_append",
    "∀ xs : \{bs}, ∀ ys : \{bs}, ∀ cnt : Num, ∀ acc : Word[32], ∀ aux : Word[32], " +
    "sd_le_shift(APPEND(xs,ys),cnt,acc,aux) == sd_le_shift(ys,cnt+LENGTH(xs),FST(sd_le_shift(xs,cnt,acc,aux)),SND(sd_le_shift(xs,cnt,acc,aux)))",
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        rw([
          le_eq,
          @lists.thm("APPEND"),
          @lists.thm("LENGTH"),
          @arith.thm("ADD_CLAUSES"),
          @pair.thm("FST"),
          @pair.thm("SND"),
        ]),
        seq([
          gen,
          rw([le_eq, @lists.thm("APPEND"), @lists.thm("LENGTH")]),
          @class.cond_cases_tac,
          arw([@arith.thm("ADD_CLAUSES")]),
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "sd_be_shift_take_suc",
    "∀ xs : \{bs}, ∀ k : Num, ∀ acc : Word[32], k < LENGTH(xs) → " +
    "sd_be_shift(take(SUC(k),xs),acc) == word_or(word_zx(EL(k,xs)),word_jshl(sd_be_shift(take(k,xs),acc),word(8)))",
    seq([
      strip,
      sd_fact("sd_take_suc", [sd_xs, "(k : Num)"], arw([])),
      arw([thm("sd_be_shift_append"), be_eq]),
    ]),
  )
  let _ = lemma(
    "sd_le_shift_take_suc",
    "∀ xs : \{bs}, ∀ k : Num, ∀ cnt : Num, ∀ acc : Word[32], ∀ aux : Word[32], k < LENGTH(xs) → " +
    "sd_le_shift(take(SUC(k),xs),cnt,acc,aux) == " +
    "(if cnt+k < 4 { (word_or(word_jshl(word_zx(EL(k,xs)),word_jshl(word(cnt+k),word(3))),FST(sd_le_shift(take(k,xs),cnt,acc,aux))), SND(sd_le_shift(take(k,xs),cnt,acc,aux))) } " +
    "else { (FST(sd_le_shift(take(k,xs),cnt,acc,aux)), word_or(word_jshl(word_zx(EL(k,xs)),word_jshl(word_sub(word(cnt+k),word(4)),word(3))),SND(sd_le_shift(take(k,xs),cnt,acc,aux)))) })",
    seq([
      strip,
      sd_fact("sd_take_suc", [sd_xs, "(k : Num)"], arw([])),
      sd_fact("length_take", [sd_xs, "(k : Num)"], @int.asm_arith_tac),
      arw([thm("sd_le_shift_append"), le_eq]),
      @class.cond_cases_tac,
      rw([]),
    ]),
  )
  let w = @words.thm
  let calc = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let _ = lemma(
    "sd_be_shift_byte",
    "∀ acc : Word[32], ∀ b : Word[8], word_or(word_zx(b),word_jshl(acc,word(8))) == word_add(word_shl(acc,8),word_zx(b))",
    seq([
      gen,
      rw([w("word_jshl"), w("VAL_WORD"), w("DIMINDEX_32")]),
      calc,
      @tactics.conv_tac(@equal.land_conv(@simp.rewr_conv(w("WORD_OR_SYM")))),
      @tactics.match_mp_tac(thm("sd_or_shl_add_8")),
      @tactics.mp_tac(at("val_byte_bound", ["(b : Word[8])"])),
      rw([thm("sd_val_zx8")]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_be_shift_4",
    "∀ b0 : Word[8], ∀ b1 : Word[8], ∀ b2 : Word[8], ∀ b3 : Word[8], " +
    "val(sd_be_shift([b0,b1,b2,b3],word(0))) == adler_trailer([b0,b1,b2,b3],0)",
    seq([
      gen,
      rw([
        be_eq,
        thm("sd_be_shift_byte"),
        thm("adler_trailer"),
        thm("zbyte"),
        @arith.thm("ADD_CLAUSES"),
      ]),
      rw([
        arith("1 == SUC(0)"),
        arith("2 == SUC(SUC(0))"),
        arith("3 == SUC(SUC(SUC(0)))"),
        @lists.thm("EL"),
        @lists.thm("HD"),
        @lists.thm("TL"),
      ]),
      seq(
        ["b0", "b1", "b2", "b3"].map(v => {
          @tactics.assume_tac(at("val_byte_bound", ["(\{v} : Word[8])"]))
        }),
      ),
      rw([
        w("word_zx"),
        w("WORD_SHL_WORD"),
        @equal.gsym(w("WORD_ADD")),
        w("VAL_WORD"),
        w("DIMINDEX_32"),
      ]),
      calc,
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List([
            tm(
              "256*(256*(256*(0+val((b0 : Word[8])))+val((b1 : Word[8])))+val((b2 : Word[8])))+val((b3 : Word[8]))",
            ),
            tm("4294967296"),
          ]),
          @arith.thm("MOD_LT"),
        ),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          @int.asm_arith_tac,
          @tactics.disch_then(t => seq([rw([t]), @int.arith_tac])),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_le_pack4",
    "∀ b0 : Word[8], ∀ b1 : Word[8], ∀ b2 : Word[8], ∀ b3 : Word[8], " +
    "word_or(word_shl((word_zx(b3) : Word[32]),24),word_or(word_shl(word_zx(b2),16),word_or(word_shl(word_zx(b1),8),word_or(word_shl(word_zx(b0),0),word(0))))) == deserialise_i32([b0,b1,b2,b3])",
    seq([
      gen,
      seq(
        ["b0", "b1", "b2", "b3"].map(v => {
          @tactics.assume_tac(at("val_byte_bound", ["(\{v} : Word[8])"]))
        }),
      ),
      rw([w("WORD_SHL_ZERO"), w("WORD_OR_0")]),
      @logic.have(
        "word_or(word_shl((word_zx((b1 : Word[8])) : Word[32]),8),word_zx((b0 : Word[8]))) == word(256*val(b1)+val(b0))",
        seq([
          @tactics.mp_tac(
            at("sd_or_shl_add_8", [
              "(word_zx((b1 : Word[8])) : Word[32])",
              "(word_zx((b0 : Word[8])) : Word[32])",
            ]),
          ),
          rw([thm("sd_val_zx8")]),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              @int.asm_arith_tac,
              seq([
                @tactics.disch_then(t => {
                  rw([t, w("word_zx"), w("WORD_SHL_WORD"), @equal.gsym(w("WORD_ADD"))])
                }),
                calc,
                @tactics.ap_term_tac,
                @int.arith_tac,
              ]),
            ]),
          ),
        ]),
      ),
      arw([]),
      @logic.have(
        "word_or(word_shl((word_zx((b2 : Word[8])) : Word[32]),16),word(256*val((b1 : Word[8]))+val((b0 : Word[8])))) == word(65536*val(b2)+256*val(b1)+val(b0))",
        seq([
          @tactics.mp_tac(
            at("sd_or_shl_add_16", [
              "(word_zx((b2 : Word[8])) : Word[32])",
              "(word(256*val((b1 : Word[8]))+val((b0 : Word[8]))) : Word[32])",
            ]),
          ),
          rw([w("VAL_WORD"), w("DIMINDEX_32")]),
          calc,
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              seq([
                @tactics.mp_tac(
                  @bool.ispecl(
                    @list.List([
                      tm("256*val((b1 : Word[8]))+val((b0 : Word[8]))"),
                      tm("4294967296"),
                    ]),
                    @arith.thm("MOD_LT"),
                  ),
                ),
                @tactics.thenl(
                  @tactics.ants_tac,
                  @list.List([
                    @int.asm_arith_tac,
                    @tactics.disch_then(t => seq([rw([t]), @int.asm_arith_tac])),
                  ]),
                ),
              ]),
              seq([
                @tactics.disch_then(t => {
                  rw([t, w("word_zx"), w("WORD_SHL_WORD"), @equal.gsym(w("WORD_ADD"))])
                }),
                calc,
                @tactics.ap_term_tac,
                @int.arith_tac,
              ]),
            ]),
          ),
        ]),
      ),
      arw([]),
      @logic.have(
        "word_or(word_shl((word_zx((b3 : Word[8])) : Word[32]),24),word(65536*val((b2 : Word[8]))+256*val((b1 : Word[8]))+val((b0 : Word[8])))) == word(16777216*val(b3)+65536*val(b2)+256*val(b1)+val(b0))",
        seq([
          @tactics.mp_tac(
            at("sd_or_shl_add_24", [
              "(word_zx((b3 : Word[8])) : Word[32])",
              "(word(65536*val((b2 : Word[8]))+256*val((b1 : Word[8]))+val((b0 : Word[8]))) : Word[32])",
            ]),
          ),
          rw([w("VAL_WORD"), w("DIMINDEX_32")]),
          calc,
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              seq([
                @tactics.mp_tac(
                  @bool.ispecl(
                    @list.List([
                      tm(
                        "65536*val((b2 : Word[8]))+256*val((b1 : Word[8]))+val((b0 : Word[8]))",
                      ),
                      tm("4294967296"),
                    ]),
                    @arith.thm("MOD_LT"),
                  ),
                ),
                @tactics.thenl(
                  @tactics.ants_tac,
                  @list.List([
                    @int.asm_arith_tac,
                    @tactics.disch_then(t => seq([rw([t]), @int.asm_arith_tac])),
                  ]),
                ),
              ]),
              seq([
                @tactics.disch_then(t => {
                  rw([t, w("word_zx"), w("WORD_SHL_WORD"), @equal.gsym(w("WORD_ADD"))])
                }),
                calc,
                @tactics.ap_term_tac,
                @int.arith_tac,
              ]),
            ]),
          ),
        ]),
      ),
      arw([@wasm.thm("deserialise_i32"), @wasm.thm("num_of_bytes")]),
      @tactics.ap_term_tac,
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_le_shift_8",
    "∀ b0 : Word[8], ∀ b1 : Word[8], ∀ b2 : Word[8], ∀ b3 : Word[8], " +
    "∀ b4 : Word[8], ∀ b5 : Word[8], ∀ b6 : Word[8], ∀ b7 : Word[8], " +
    "FST(sd_le_shift([b0,b1,b2,b3,b4,b5,b6,b7],0,word(0),word(0))) == gzip_le32([b0,b1,b2,b3,b4,b5,b6,b7],0) && " +
    "SND(sd_le_shift([b0,b1,b2,b3,b4,b5,b6,b7],0,word(0),word(0))) == gzip_le32([b0,b1,b2,b3,b4,b5,b6,b7],4)",
    seq([
      gen,
      seq(Array::makei(9, _ => seq([rw([le_eq]), calc]))),
      rw([
        @pair.thm("FST"),
        @pair.thm("SND"),
        thm("gzip_le32"),
        @wasm.thm("take"),
        @wasm.thm("drop"),
        arith("4 == SUC(SUC(SUC(SUC(0))))"),
        w("word_jshl"),
        w("DIMINDEX_32"),
      ]),
      calc,
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([w("WORD_SHL_WORD"), w("VAL_WORD"), w("DIMINDEX_32")]),
      calc,
      rw([thm("sd_le_pack4")]),
    ]),
  )
}

///|
fn sd_trailer_defs() -> Unit raise {
  let xs = sd_xs
  let input = "(input : \{bs})"
  let off = word("off")
  let len = word("len")
  let eof = word("eof")
  let c0 = "sd_at(\{xs},0)"
  let cnt = "sd_at(\{xs},124)"
  let acc = word("word(sd_at(\{xs},128))")
  let aux = word("word(sd_at(\{xs},132))")
  // Zlib 4-byte BE trailer
  let zrem = "4-\{cnt}"
  let avail = "val(\{len})-\{c0}"
  let zk = "(if \{zrem} <= \{avail} { \{zrem} } else { \{avail} })"
  let zslice = "take(\{zk},drop(val(\{off})+\{c0},\{input}))"
  let zacc = "sd_be_shift(\{zslice},\{acc})"
  let zxs0 = "sd_write(\{xs},0,word(\{c0}+\{zk}))"
  let zxs_save = "sd_write(sd_write(\{zxs0},124,word(\{cnt}+\{zk})),128,\{zacc})"
  let zstarve_rc = "(if \{eof} == word(0) { (word(1) : Word[32]) } else { word(4294967295) })"
  let zstarve_ph = "(if \{eof} == word(0) { (word(21) : Word[32]) } else { word(11) })"
  let zmatch = "word(sd_at(\{zxs0},36)) == \{zacc}"
  let zdone_rc = "(if \{zmatch} { (word(0) : Word[32]) } else { word(4294967289) })"
  let zdone_ph = "(if \{zmatch} { (word(10) : Word[32]) } else { word(11) })"
  let zpub_starve = sd_publish(zxs_save, zstarve_ph, zstarve_rc)
  let zpub_done = sd_publish(zxs0, zdone_ph, zdone_rc)
  def(
    "sd_trailer_zlib_out",
    "sd_trailer_zlib_out(\{xs},\{input},\{off},\{len},\{eof}) == " +
    "(if \{cnt}+\{zk} < 4 { (\{zstarve_rc},\{zpub_starve}) } " +
    "else { (\{zdone_rc},\{zpub_done}) })",
  )
  // Gzip 8-byte LE trailer
  let grem = "8-\{cnt}"
  let gk = "(if \{grem} <= \{avail} { \{grem} } else { \{avail} })"
  let gslice = "take(\{gk},drop(val(\{off})+\{c0},\{input}))"
  let gpair = "sd_le_shift(\{gslice},\{cnt},\{acc},\{aux})"
  let gacc = "FST(\{gpair})"
  let gaux = "SND(\{gpair})"
  let gxs0 = "sd_write(\{xs},0,word(\{c0}+\{gk}))"
  let gxs_save = "sd_write(sd_write(sd_write(\{gxs0},124,word(\{cnt}+\{gk})),128,\{gacc}),132,\{gaux})"
  let gstarve_rc = "(if \{eof} == word(0) { (word(1) : Word[32]) } else { word(4294967295) })"
  let gstarve_ph = "(if \{eof} == word(0) { (word(22) : Word[32]) } else { word(11) })"
  let gmatch = "word(sd_at(\{gxs0},36)) == \{gacc} && word(sd_at(\{gxs0},40)) == \{gaux}"
  let gdone_rc = "(if \{gmatch} { (word(0) : Word[32]) } else { word(4294967289) })"
  let gdone_ph = "(if \{gmatch} { (word(10) : Word[32]) } else { word(11) })"
  let gpub_starve = sd_publish(gxs_save, gstarve_ph, gstarve_rc)
  let gpub_done = sd_publish(gxs0, gdone_ph, gdone_rc)
  def(
    "sd_trailer_gzip_out",
    "sd_trailer_gzip_out(\{xs},\{input},\{off},\{len},\{eof}) == " +
    "(if \{cnt}+\{gk} < 8 { (\{gstarve_rc},\{gpub_starve}) } " +
    "else { (\{gdone_rc},\{gpub_done}) })",
  )
}

///|
fn sd_trailer_contract(zlib : Bool) -> Contract {
  let ph = if zlib { 21 } else { 22 }
  let limit = if zlib { 3 } else { 7 }
  let out = if zlib {
    "sd_trailer_zlib_out(\{sd_xs},(input : \{bs}),\{word("off")},\{word("len")},\{word("eof")})"
  } else {
    "sd_trailer_gzip_out(\{sd_xs},(input : \{bs}),\{word("off")},\{word("len")},\{word("eof")})"
  }
  let mem = (buf : String) => {
    region(["pts(val(\{word("p")}),\{buf})", "pts(val(\{word("src")}),(input : \{bs}))"])
  }
  let req = "sd_room(\{word("p")},\{sd_xs}) && LENGTH((input : \{bs})) < 2147483648 && " +
    "val(\{word("src")})+LENGTH(input) <= 4294967296 && val(\{word("off")})+val(\{word("len")}) <= LENGTH(input) && " +
    "sd_at(\{sd_xs},0) <= val(\{word("len")}) && sd_at(\{sd_xs},124) <= \{limit} && " +
    "\{word("phase")} == word(\{ph}) && val(\{word("eof")}) <= 1"
  exact_contract(
    25,
    ["p", "src", "off", "len", "phase", "eof"],
    ["xs : " + bs, "input : " + bs],
    ["p", "src", "off", "len", "phase", "eof"],
    ["FST(\{out})"],
    mem(sd_xs),
    mem("SND(\{out})"),
    req~,
    name=if zlib { "trailer_zlib" } else { "trailer_gzip" },
  )
}

///|
fn sd_trailer_body(ctx : Calls, f : Contract, zlib : Bool) -> @kernel.Thm raise {
  let tag = if zlib { "tz" } else { "tg" }
  let orig = tm(f.goal())
  let body = arbitrary_labels(orig)
  let (vars, triple) = @basics.strip_forall(body)
  let a = parts(triple)
  let ins = ops(f)
  let xs = sd_xs
  let input = "(input : \{bs})"
  let p = word("p")
  let src = word("src")
  let off = word("off")
  let len = word("len")
  let phase = word("phase")
  let eof = word("eof")
  let c0 = "sd_at(\{xs},0)"
  let cnt = "sd_at(\{xs},124)"
  let acc = word("word(sd_at(\{xs},128))")
  let aux = word("word(sd_at(\{xs},132))")
  let limit = if zlib { 3 } else { 7 }
  let ph = if zlib { 21 } else { 22 }
  let base_req = "sd_room(\{p},\{xs}) && LENGTH(\{input}) < 2147483648 && " +
    "val(\{src})+LENGTH(\{input}) <= 4294967296 && val(\{off})+val(\{len}) <= LENGTH(\{input}) && " +
    "\{c0} <= val(\{len}) && \{cnt} <= \{limit} && \{phase} == word(\{ph}) && val(\{eof}) <= 1"
  let mem = (buf : String, cond : String) => {
    sd_keep_frame(
      cond,
      ["pts(val(\{p}),\{buf})", "pts(val(\{src}),\{input})"],
    )
  }
  let frame_p = (cond : String) => {
    sd_keep_frame(cond, ["pts(val(\{src}),\{input})"])
  }
  let frame_src = (buf : String, cond : String) => {
    sd_keep_frame(cond, ["pts(val(\{p}),\{buf})"])
  }
  let off_vals = [0, 12, 32, 36, 40, 124, 128, 132].map(k => {
    @words.word_reduce_conv(tm("val(\{word("word(\{k})")})"))
  })
  let base_rws = sd_exp_rws() +
    off_vals +
    [
      thm("wasm_bool_zero"),
      thm("sd_and_wasm"),
      thm("sd_room"),
      @words.thm("VAL_WORD_0"),
      @words.thm("VAL_WORD_1"),
      @words.thm("WORD_VAL"),
      @class.taut(tm("∀ p : Bool, !(!p) == p")),
      arith("∀ n : Num, 0 < SUC(n)"),
      arith("∀ n : Num, 1 < SUC(SUC(n))"),
      arith("∀ n : Num, 2 < SUC(SUC(SUC(n)))"),
      arith("∀ n : Num, 3 < SUC(SUC(SUC(SUC(n))))"),
      arith("∀ n : Num, 4 < SUC(SUC(SUC(SUC(SUC(n)))))"),
    ]
  let room_tac = seq([
    rw([thm("sd_room")]),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_room")]))),
    @int.asm_arith_tac,
  ])
  let write_view_tac = (buf : String, at_off : Int32, v : String) => {
    seq([
      rw([thm("sd_room")]),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_room")]))),
      sd_fact("sd_write_view", [buf, at_off.to_string(), word(v)], @int.asm_arith_tac),
      @int.asm_arith_tac,
    ])
  }
  fn read_cell_t(
    name : String,
    cur_buf : String,
    cond : String,
    regs : Array[String],
    at_off : Int32,
    arg_ops : Array[@kernel.Term],
    from : @kernel.Term,
    tac : @tactics.Tactic,
  ) -> Piece raise {
    let call = ctx.call(
      body,
      "header_read",
      [p, word("word(\{at_off})"), cur_buf, frame_p(cond)],
      regs,
    )
    let prep = scalar_piece(
      name,
      body,
      from,
      arg_ops,
      call.entry(),
      rws=base_rws,
      vcs=[tac],
    )
    prep.then_(call)
  }
  fn read_cell(
    name : String,
    cur_buf : String,
    cond : String,
    regs : Array[String],
    at_off : Int32,
    arg_ops : Array[@kernel.Term],
    from : @kernel.Term,
  ) -> Piece raise {
    read_cell_t(name, cur_buf, cond, regs, at_off, arg_ops, from, room_tac)
  }
  fn write_cell_t(
    name : String,
    cur_buf : String,
    cond : String,
    regs : Array[String],
    at_off : Int32,
    val_w : String,
    arg_ops : Array[@kernel.Term],
    from : @kernel.Term,
    tac : @tactics.Tactic,
  ) -> Piece raise {
    let call = ctx.call(
      body,
      "write_at",
      [p, word("word(\{at_off})"), word(val_w), cur_buf, frame_p(cond)],
      regs,
    )
    let prep = scalar_piece(
      name,
      body,
      from,
      arg_ops,
      call.entry(),
      rws=base_rws,
      vcs=[tac],
    )
    prep.then_(call)
  }
  fn write_cell(
    name : String,
    cur_buf : String,
    cond : String,
    regs : Array[String],
    at_off : Int32,
    val_w : String,
    arg_ops : Array[@kernel.Term],
    from : @kernel.Term,
  ) -> Piece raise {
    write_cell_t(name, cur_buf, cond, regs, at_off, val_w, arg_ops, from, room_tac)
  }
  fn pub_arm_t(
    name : String,
    cur_buf : String,
    cond : String,
    regs : Array[String],
    ph_w : String,
    rc_w : String,
    arm_ops : Array[@kernel.Term],
    from : @kernel.Term,
    tac : @tactics.Tactic,
  ) -> Piece raise {
    let call = ctx.call(
      body,
      "publish",
      [p, word(ph_w), word(rc_w), cur_buf, frame_p(cond)],
      regs,
    )
    let prep = scalar_piece(
      name,
      body,
      from,
      arm_ops[:3].to_owned(),
      call.entry(),
      rws=base_rws,
      vcs=[tac],
    )
    let norm = scalar_piece(
      name + "_norm",
      body,
      call.exit_(),
      [],
      sd_exp_view(regs, [rc_w], mem(sd_publish(cur_buf, ph_w, rc_w), cond)),
      rws=base_rws + [@class.thm("ETA_AX")],
    )
    prep.then_(call).then_(norm)
  }

  // Prologue: read offsets 0 -> r7, 124 -> r6, 128 -> r8, then test phase == 21
  let regs0 = [p, src, off, len, phase, eof, word("word(0)"), word("word(0)"), word("word(0)"), word("word(0)"), word("word(0)")]
  let r7_w = word("word(\{c0})")
  let r6_w = word("word(\{cnt})")
  let r8_w = acc
  let regs1 = [p, src, off, len, phase, eof, word("word(0)"), r7_w, word("word(0)"), word("word(0)"), word("word(0)")]
  let regs2 = [p, src, off, len, phase, eof, r6_w, r7_w, word("word(0)"), word("word(0)"), word("word(0)")]
  let regs3 = [p, src, off, len, phase, eof, r6_w, r7_w, r8_w, word("word(0)"), word("word(0)")]
  let s0 = read_cell(tag + "_r0", xs, base_req, regs0, 0, ins[:2].to_owned(), a[5])
  let s1_mid = sd_exp_view(regs1, [], mem(xs, base_req))
  let s0_set = scalar_piece(tag + "_s0", body, s0.exit_(), [ins[3]], s1_mid, rws=base_rws)
  let s1 = read_cell(tag + "_r124", xs, base_req, regs1, 124, ins[4:6].to_owned(), s1_mid)
  let s2_mid = sd_exp_view(regs2, [], mem(xs, base_req))
  let s1_set = scalar_piece(tag + "_s1", body, s1.exit_(), [ins[7]], s2_mid, rws=base_rws)
  let s2 = read_cell(tag + "_r128", xs, base_req, regs2, 128, ins[8:10].to_owned(), s2_mid)
  let s3_mid = sd_exp_view(regs3, [], mem(xs, base_req))
  let s2_set = scalar_piece(tag + "_s2", body, s2.exit_(), [ins[11]], s3_mid, rws=base_rws)
  let prologue = s0.then_(s0_set).then_(s1).then_(s1_set).then_(s2).then_(s2_set)

  let if_phase = ins[15]
  let phase_test = "wasm_bool(\{phase} == word(21))"
  let cmp_phase = scalar_piece(
    tag + "_cmp_ph",
    body,
    s3_mid,
    ins[12:15].to_owned(),
    sd_exp_view(regs3, [phase_test], mem(xs, base_req)),
    rws=base_rws,
  )

  if zlib {
    let z_ops = sd_arms(if_phase, 1)
    let rem = "4-\{cnt}"
    let avail = "val(\{len})-\{c0}"
    let zk = "(if \{rem} <= \{avail} { \{rem} } else { \{avail} })"
    let r = "(r : Num)"
    let j = "(\{zk}-\{r})"
    let zacc_j = (k_expr : String) => {
      "sd_be_shift(take(\{k_expr},drop(val(\{off})+\{c0},\{input})),\{acc})"
    }
    let loop_regs = (k_expr : String) => {
      [p, src, off, len, phase, eof, "word(\{cnt}+\{k_expr})", "word(\{c0}+\{k_expr})", zacc_j(k_expr), word("word(0)"), word("word(0)")]
    }
    let at_start = sd_exp_view(
      loop_regs("0"),
      [],
      mem(xs, base_req),
    )
    let done_loop = sd_exp_view(loop_regs(zk), [], mem(xs, base_req))

    // Construct loop invariant explicitly with r
    let inv_tm = (r_var : String) => {
      let jj = "(\{zk}-\{r_var})"
      sd_exp_view(
        loop_regs(jj),
        [],
        mem(xs, "\{base_req} && \{r_var} <= \{zk}"),
      )
    }
    let ranked_r = inv_tm("(r : Num)")
    let back_r = tm(
      "(\{state_lambda} vs == NIL && (∃ t : Num, t < (r : Num) && (\{@term_syntax.print_term(inv_tm("(t : Num)"))})(NIL,lc,gs,ms,h)))",
    )
    let z_loop_op = z_ops[0]
    let zl = @basics.dest_list(parts(z_loop_op)[1]).to_array()
    let more_labs = @basics.list_mk_icomb("CONS", @list.List([back_r, a[8]]))
    let loop_body_goal = @bool.list_mk_forall(
      @list.List(vars.to_array() + [tm("(r : Num)")]),
      @basics.list_mk_icomb(
        "sl_triple_g",
        @list.List(a[:5].to_owned() + [ranked_r, parts(z_loop_op)[1], done_loop, more_labs]),
      ),
    )
    let loop_cond = "word_and(wasm_bool(word_ilt((word(\{cnt}+\{j}) : Word[32]),word(4))),wasm_bool(word_igt(\{len},word(\{c0}+\{j}))))"
    let zl_test = scalar_piece(
      "tz_ltest",
      loop_body_goal,
      ranked_r,
      zl[:7].to_owned(),
      sd_exp_view(loop_regs(j), [loop_cond], mem(xs, "\{base_req} && \{r} <= \{zk}")),
      rws=base_rws,
    )
    let z_if_op = zl[7]
    let zbody = sd_arms(z_if_op, 1)
    let inner_labs = @basics.list_mk_icomb("CONS", @list.List([done_loop, more_labs]))
    let zbody_goal = @bool.list_mk_forall(
      @list.List(vars.to_array() + [tm("(r : Num)")]),
      @basics.list_mk_icomb(
        "sl_triple_g",
        @list.List(a[:5].to_owned() + [ranked_r, parts(z_if_op)[1], tm(@logic.sa_false), inner_labs]),
      ),
    )
    let cond_true = "!(\{loop_cond} == word(0))"
    let cond_false = "\{loop_cond} == word(0)"
    let loop_pos = tm(cond_true)
    let loop_neg = tm(cond_false)
    let r_pos_tac = seq([
      sd_rw_fact("sd_ilt_num", ["\{cnt}+\{j}", "4"], @int.asm_arith_tac),
      sd_rw_fact("sd_igt_word_num", [len, "\{c0}+\{j}"], @int.asm_arith_tac),
      rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
      @int.asm_arith_tac,
    ])
    let w_idx = "word_add(\{off},word(\{c0}+\{j}))"
    let w_call = ctx.call(
      zbody_goal,
      "width",
      [src, w_idx, input, frame_src(xs, "\{base_req} && \{r} <= \{zk} && 0 < \{r}")],
      loop_regs(j),
    )
    let w_prep = scalar_piece(
      "tz_wprep",
      zbody_goal,
      sd_exp_view(loop_regs(j), [], mem(xs, "\{base_req} && \{r} <= \{zk} && \{cond_true}")),
      zbody[:4].to_owned(),
      w_call.entry(),
      rws=base_rws,
      vcs=[
        seq([
          @logic.have("0 < (r : Num)", r_pos_tac),
          sd_rw_fact("sd_val_add_num", [off, "\{c0}+\{j}"], @int.asm_arith_tac),
          rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
          @int.asm_arith_tac,
        ]),
      ],
    )
    let z_step_tail = scalar_piece(
      "tz_step",
      zbody_goal,
      w_call.exit_(),
      zbody[5:].to_owned(),
      tm(@logic.sa_false),
      rws=base_rws,
      vcs=[
        seq([
          sd_witness(["(r : Num)-1"]),
          @tactics.conj_tac,
          @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
          @logic.have(
            "val(\{w_idx}) == val(\{off})+\{c0}+\{j}",
            seq([
              sd_rw_fact("sd_val_add_num", [off, "\{c0}+\{j}"], @int.asm_arith_tac),
              rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
              @tactics.conv_tac(@calc_num.num_reduce_conv),
              @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
              @int.asm_arith_tac,
            ]),
          ),
          @logic.have(
            "\{zk}-((r : Num)-1) == SUC(\{j})",
            @int.asm_arith_tac,
          ),
          @logic.have(
            "\{j} < LENGTH(drop(val(\{off})+\{c0},\{input}))",
            seq([rw([thm("length_drop")]), @int.asm_arith_tac]),
          ),
          sd_fact("el_drop", [input, "val(\{off})+\{c0}", j], @int.asm_arith_tac),
          sd_fact("sd_be_shift_take_suc", ["drop(val(\{off})+\{c0},\{input})", j, acc], arw([])),
          arw([
            thm("st"),
            @equal.gsym(@words.thm("WORD_ADD")),
            @words.thm("WORD_OR_SYM"),
          ]),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
          @tactics.try_tac(@logic.solve(seq([@tactics.ap_term_tac, @int.asm_arith_tac]))),
          @tactics.try_tac(@logic.solve(arw([@arith.thm("ADD_ASSOC")]))),
        ]),
      ],
    )
    let z_yes = w_prep.then_(w_call).then_(z_step_tail)
    let z_no = scalar_piece(
      "tz_no",
      zbody_goal,
      sd_exp_view(loop_regs(j), [], mem(xs, "\{base_req} && \{r} <= \{zk} && \{cond_false}")),
      [],
      done_loop,
      rws=base_rws,
      vcs=[
        seq([
          @logic.have("(r : Num) == 0", seq([
            sd_rw_fact("sd_ilt_num", ["\{cnt}+\{j}", "4"], @int.asm_arith_tac),
            sd_rw_fact("sd_igt_word_num", [len, "\{c0}+\{j}"], @int.asm_arith_tac),
            rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
            @int.asm_arith_tac,
          ])),
          arw([thm("st"), @arith.thm("SUB_0")]),
        ]),
      ],
    )
    // Helper to inject cond into pre for branch arms
    let guard_pre = (pc : Piece, cond : @kernel.Term) => {
      let ca = parts(@kernel.concl(pc.safe))
      let entail = @tactics.prove(
        @bool.mk_imp(
          cond,
          tm("\{state_all}(\{@term_syntax.print_term(ranked_r)})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(pc.entry())})(vs,lc,gs,ms,h)"),
        ),
        seq([rw(base_rws), @logic.beta_goal(), rw(base_rws), strip, arw([]), @tactics.try_tac(@tactics.first_x_assum(u => @logic.solve(seq([@tactics.mp_tac(u), arw([])])))), @logic.show_goal("trailer_guard")]),
      )
      let e = @bool.undisch(entail)
      let safe = @bool.mp(
        @bool.ispecl(
          @list.List(ca[:5].to_owned() + [ca[5], ranked_r, ca[6], ca[7], ca[8]]),
          thm("sl_pre_g"),
        ),
        @bool.conj(e, pc.safe),
      )
      let term = @bool.mp(
        @bool.ispecl(
          @list.List(ca[1:4].to_owned() + [ca[5], ranked_r, ca[6], parts(@kernel.concl(pc.term))[5]]),
          thm("sl_term_pre"),
        ),
        @bool.conj(e, pc.term),
      )
      Piece::{ safe, term, }
    }
    let z_if = branch(
      z_if_op,
      loop_cond,
      guard_pre(z_yes, loop_pos),
      guard_pre(z_no, loop_neg),
      done_loop,
    )
    let z_iter = zl_test.then_(z_if)
    let z_rank_dec = rw([])
    let z_rank_init = seq([
      rw([thm("st")]),
      @logic.beta_goal(),
      gen,
      @tactics.disch_then(@tactics.strip_assume_tac),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          arw([]),
          seq([
            sd_witness([zk]),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                @int.asm_arith_tac,
                seq([arw([@arith.thm("SUB_REFL"), @wasm.thm("take"), thm("sd_be_shift"), @arith.thm("ADD_CLAUSES")]), @int.asm_arith_tac]),
              ]),
            ),
          ]),
        ]),
      ),
    ])
    let z_enter = scalar_piece(
      "tz_enter",
      body,
      s3_mid,
      [],
      at_start,
      rws=base_rws + [@wasm.thm("take"), thm("sd_be_shift"), @arith.thm("ADD_CLAUSES")],
    )
    let z_loop = z_iter.ranked(
      "sd_tz_loop",
      "r",
      zk,
      @term_syntax.print_term(at_start),
      z_rank_dec,
      z_rank_init,
    )

    // Post-loop: write_at(p, 0, word(c0 + zk))
    let zxs0 = "sd_write(\{xs},0,word(\{c0}+\{zk}))"
    let regs_end = loop_regs(zk)
    let z_w0 = write_cell("tz_w0", xs, base_req, regs_end, 0, "word(\{c0}+\{zk})", z_ops[1:4].to_owned(), done_loop)

    // Starved branch: if (i32.lt_s(r6, 4))
    let starve_cond = "wasm_bool(word_ilt((word(\{cnt}+\{zk}) : Word[32]),word(4)))"
    let z_cmp_s = scalar_piece(
      "tz_cmp_s",
      body,
      z_w0.exit_(),
      z_ops[5:8].to_owned(),
      sd_exp_view(regs_end, [starve_cond], mem(zxs0, base_req)),
      rws=base_rws,
    )
    let zs_ops = sd_arms(z_ops[8], 1)
    let zxs_124 = "sd_write(\{zxs0},124,word(\{cnt}+\{zk}))"
    let zxs_save = "sd_write(\{zxs_124},128,\{zacc_j(zk)})"
    let z_w124 = write_cell_t(
      "tz_w124",
      zxs0,
      base_req,
      regs_end,
      124,
      "word(\{cnt}+\{zk})",
      zs_ops[:3].to_owned(),
      sd_exp_view(regs_end, [], mem(zxs0, base_req)),
      write_view_tac(xs, 0, "word(\{c0}+\{zk})"),
    )
    let z_w128 = write_cell_t(
      "tz_w128",
      zxs_124,
      base_req,
      regs_end,
      128,
      zacc_j(zk),
      zs_ops[4:7].to_owned(),
      z_w124.exit_(),
      seq([
        rw([thm("sd_room")]),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_room")]))),
        sd_fact("sd_write_view", [xs, "0", word("word(\{c0}+\{zk})")], @int.asm_arith_tac),
        sd_fact("sd_write_view", [zxs0, "124", word("word(\{cnt}+\{zk})")], @int.asm_arith_tac),
        @int.asm_arith_tac,
      ]),
    )
    let z_eof_get = scalar_piece(
      "tz_eof_get",
      body,
      z_w128.exit_(),
      [zs_ops[8]],
      sd_exp_view(regs_end, [eof], mem(zxs_save, base_req)),
      rws=base_rws,
    )
    let room_save_tac = seq([
      rw([thm("sd_room")]),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_room")]))),
      sd_fact("sd_write_view", [xs, "0", word("word(\{c0}+\{zk})")], @int.asm_arith_tac),
      sd_fact("sd_write_view", [zxs0, "124", word("word(\{cnt}+\{zk})")], @int.asm_arith_tac),
      sd_fact("sd_write_view", [zxs_124, "128", zacc_j(zk)], @int.asm_arith_tac),
      @int.asm_arith_tac,
    ])
    let z_eof_yes = pub_arm_t("tz_eof_y", zxs_save, base_req, regs_end, "word(11)", "word(4294967295)", sd_arms(zs_ops[9], 1), sd_exp_view(regs_end, [], mem(zxs_save, base_req)), room_save_tac)
    let z_eof_no = pub_arm_t("tz_eof_n", zxs_save, base_req, regs_end, "word(21)", "word(1)", sd_arms(zs_ops[9], 2), sd_exp_view(regs_end, [], mem(zxs_save, base_req)), room_save_tac)
    let zstarve_rc = "if \{eof} == word(0) { word(1) } else { word(4294967295) }"
    let zstarve_ph = "if \{eof} == word(0) { word(21) } else { word(11) }"
    let zstarve_post = sd_exp_view(
      regs_end,
      [zstarve_rc],
      mem(sd_publish(zxs_save, zstarve_ph, zstarve_rc), base_req),
    )
    let z_eof_if = branch(zs_ops[9], eof, z_eof_yes, z_eof_no, zstarve_post)
    let z_starve_body_ret = {
      let pub_done = z_w124.then_(z_w128).then_(z_eof_get).then_(z_eof_if)
      let ca = parts(@kernel.concl(pub_done.safe))
      let rule = @bool.ispecl(
        @list.List(ca[:5].to_owned() + parts(pub_done.exit_()) + [tm("(NIL : List[B_e])"), tm(@logic.sa_false), ca[8]]),
        thm("sl_return_st_g"),
      )
      let need = @basics.dest_imp(@kernel.concl(rule)).0
      let h_starve = tm("!(\{starve_cond} == word(0))")
      let proof = @tactics.prove(
        @bool.mk_imp(h_starve, need),
        seq([
          rw(base_rws),
          @logic.beta_goal(),
          rw(base_rws),
          strip,
          @logic.have(
            "\{cnt}+\{zk} < 4",
            seq([
              sd_rw_fact("sd_ilt_num", ["\{cnt}+\{zk}", "4"], @int.asm_arith_tac),
              rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
              @tactics.conv_tac(@calc_num.num_reduce_conv),
              @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
              @int.asm_arith_tac,
            ]),
          ),
          sd_witness(["(NIL : List[Value])", values([zstarve_rc])]),
          arw([thm("st"), @lists.thm("APPEND"), thm("sd_trailer_zlib_out"), @pair.thm("FST"), @pair.thm("SND")] + base_rws),
          @logic.show_goal("tz_starve_ret"),
        ]),
      )
      let safe = normal(@bool.mp(rule, @bool.undisch(proof)))
      let ret_pc = Piece::{ safe, term: @logic.term_of_bound(module_ok(), safe), }
      pub_done.then_(ret_pc)
    }
    let z_s_no_id = scalar_piece(
      "tz_s_skip",
      body,
      sd_exp_view(regs_end, [], mem(zxs0, base_req)),
      [],
      sd_exp_view(regs_end, [], mem(zxs0, base_req)),
      rws=base_rws,
    )
    let z_s_after = sd_exp_view(
      regs_end,
      [],
      mem(zxs0, "\{base_req} && \{starve_cond} == word(0)"),
    )
    let z_starve_if = branch(
      z_ops[8],
      starve_cond,
      z_starve_body_ret,
      z_s_no_id,
      z_s_after,
    )

    // Checksum comparison: header_read(p, 36) == r8
    let cond_done = "\{base_req} && \{starve_cond} == word(0)"
    let z_r36 = read_cell_t(
      "tz_r36",
      zxs0,
      cond_done,
      regs_end,
      36,
      z_ops[9:11].to_owned(),
      z_s_after,
      write_view_tac(xs, 0, "word(\{c0}+\{zk})"),
    )
    let match_test = "wasm_bool(word(sd_at(\{zxs0},36)) == \{zacc_j(zk)})"
    let z_cmp_m = scalar_piece(
      "tz_cmp_m",
      body,
      z_r36.exit_(),
      z_ops[12:14].to_owned(),
      sd_exp_view(regs_end, [match_test], mem(zxs0, cond_done)),
      rws=base_rws,
    )
    let zm_ops = sd_arms(z_ops[14], 1)
    let z_ok_pub = pub_arm_t(
      "tz_ok_pub",
      zxs0,
      cond_done,
      regs_end,
      "word(10)",
      "word(0)",
      zm_ops[:3].to_owned(),
      sd_exp_view(regs_end, [], mem(zxs0, cond_done)),
      write_view_tac(xs, 0, "word(\{c0}+\{zk})"),
    )
    let z_ok_ret = {
      let ca = parts(@kernel.concl(z_ok_pub.safe))
      let rule = @bool.ispecl(
        @list.List(ca[:5].to_owned() + parts(z_ok_pub.exit_()) + [tm("(NIL : List[B_e])"), tm(@logic.sa_false), ca[8]]),
        thm("sl_return_st_g"),
      )
      let need = @basics.dest_imp(@kernel.concl(rule)).0
      let h_m = tm("!(\{match_test} == word(0))")
      let proof = @tactics.prove(
        @bool.mk_imp(h_m, need),
        seq([
          rw(base_rws),
          @logic.beta_goal(),
          rw(base_rws),
          strip,
          @logic.have(
            "!(\{cnt}+\{zk} < 4)",
            seq([
              sd_rw_fact("sd_ilt_num", ["\{cnt}+\{zk}", "4"], @int.asm_arith_tac),
              rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
              @tactics.conv_tac(@calc_num.num_reduce_conv),
              @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
              @int.asm_arith_tac,
            ]),
          ),
          sd_witness(["(NIL : List[Value])", values(["word(0)"])]),
          arw([thm("st"), @lists.thm("APPEND"), thm("sd_trailer_zlib_out"), @pair.thm("FST"), @pair.thm("SND")] + base_rws),
          @logic.show_goal("tz_ok_ret"),
        ]),
      )
      let safe = normal(@bool.mp(rule, @bool.undisch(proof)))
      z_ok_pub.then_(Piece::{ safe, term: @logic.term_of_bound(module_ok(), safe), })
    }
    let z_m_no = scalar_piece(
      "tz_m_skip",
      body,
      sd_exp_view(regs_end, [], mem(zxs0, cond_done)),
      [],
      sd_exp_view(regs_end, [], mem(zxs0, cond_done)),
      rws=base_rws,
    )
    let cond_bad = "\{cond_done} && \{match_test} == word(0)"
    let z_m_after = sd_exp_view(regs_end, [], mem(zxs0, cond_bad))
    let z_m_if = branch(z_ops[14], match_test, z_ok_ret, z_m_no, z_m_after)
    let z_bad_pub = pub_arm_t(
      "tz_bad_pub",
      zxs0,
      cond_bad,
      regs_end,
      "word(11)",
      "word(4294967289)",
      z_ops[15:18].to_owned(),
      z_m_after,
      write_view_tac(xs, 0, "word(\{c0}+\{zk})"),
    )
    let z_bad_ret = {
      let ca = parts(@kernel.concl(z_bad_pub.safe))
      let rule = @bool.ispecl(
        @list.List(ca[:5].to_owned() + parts(z_bad_pub.exit_()) + [tm("(NIL : List[B_e])"), tm(@logic.sa_false), ca[8]]),
        thm("sl_return_st_g"),
      )
      let need = @basics.dest_imp(@kernel.concl(rule)).0
      let proof = @tactics.prove(
        need,
        seq([
          rw(base_rws),
          @logic.beta_goal(),
          rw(base_rws),
          strip,
          @logic.have(
            "!(\{cnt}+\{zk} < 4)",
            seq([
              sd_rw_fact("sd_ilt_num", ["\{cnt}+\{zk}", "4"], @int.asm_arith_tac),
              rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
              @tactics.conv_tac(@calc_num.num_reduce_conv),
              @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
              @int.asm_arith_tac,
            ]),
          ),
          sd_witness(["(NIL : List[Value])", values(["word(4294967289)"])]),
          arw([thm("st"), @lists.thm("APPEND"), thm("sd_trailer_zlib_out"), @pair.thm("FST"), @pair.thm("SND")] + base_rws),
          @logic.show_goal("tz_bad_ret"),
        ]),
      )
      let safe = normal(@bool.mp(rule, proof))
      z_bad_pub.then_(Piece::{ safe, term: @logic.term_of_bound(module_ok(), safe), })
    }
    let z_then = z_enter
      .then_(z_loop)
      .then_(z_w0)
      .then_(z_cmp_s)
      .then_(z_starve_if)
      .then_(z_r36)
      .then_(z_cmp_m)
      .then_(z_m_if)
      .then_(z_bad_ret)
    // False arm of `if (phase == 21)` is impossible since phase == word(21) in base_req!
    let z_else_arm = scalar_piece(
      "tz_else_id",
      body,
      sd_exp_view(regs3, [], mem(xs, base_req)),
      [],
      sd_exp_view(regs3, [], mem(xs, base_req)),
      rws=base_rws,
    )
    // Wait: branch calls post_under(post, neg, arw([thm("st")]), h) on `no` arm!
    // If post == sa_false, `arw([thm("st")])` won't automatically rewrite wasm_bool_zero.
    // So instead prove z_else_arm has post = sa_false under hyp `phase_test == word(0)`:
    let z_else_impossible = {
      let pre_e = sd_exp_view(regs3, [], mem(xs, base_req))
      let ca = parts(@kernel.concl(z_else_arm.safe))
      let neg_h = tm("\{phase_test} == word(0)")
      let entail = @tactics.prove(
        @bool.mk_imp(
          neg_h,
          tm("\{state_all}(\{@term_syntax.print_term(pre_e)})(vs,lc,gs,ms,h) → (\{@logic.sa_false})(vs,lc,gs,ms,h)"),
        ),
        seq([rw(base_rws), @logic.beta_goal(), rw(base_rws), strip, arw([]), @tactics.try_tac(@tactics.first_x_assum(u => @logic.solve(seq([@tactics.mp_tac(u), arw([])])))), @logic.show_goal("trailer_guard")]),
      )
      let safe = @bool.mp(
        @bool.ispecl(
          @list.List(ca[:6].to_owned() + [ca[5], ca[6], ca[7], tm(@logic.sa_false), ca[8], ca[8]]),
          thm("sl_conseq_g"),
        ),
        @bool.conj(
          @tactics.prove(tm("\{state_all}(\{@term_syntax.print_term(pre_e)})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(pre_e)})(vs,lc,gs,ms,h)"), rw([])),
          @bool.conj(
            z_else_arm.safe,
            @bool.conj(
              @bool.undisch(entail),
              @tactics.prove(tm("LENGTH(\{@term_syntax.print_term(ca[8])}) == LENGTH(\{@term_syntax.print_term(ca[8])}) && (∀ i : Num, \{state_all}i < LENGTH(\{@term_syntax.print_term(ca[8])}) && EL(i,\{@term_syntax.print_term(ca[8])})(vs,lc,gs,ms,h) → EL(i,\{@term_syntax.print_term(ca[8])})(vs,lc,gs,ms,h))"), seq([rw([]), strip, arw([])])),
            ),
          ),
        ),
      )
      Piece::{ safe, term: z_else_arm.term, }
    }
    let phase_if = branch(if_phase, phase_test, z_then, z_else_impossible, tm(@logic.sa_false))
    let dead_tail = sd_dead_code(body, ins[16:].to_owned())
    let full = prologue.then_(cmp_phase).then_(phase_if).then_(dead_tail)
    let labels = parts(@basics.strip_forall(orig).1)[8]
    let safe = @kernel.inst_rule(@list.List([(labels, a[8])]), full.safe)
    return ctx.finish(f, { ..full, safe, })
  }

  // Gzip branch (phase == 22): `if (phase == 21)` then-arm is impossible!
  let g_then_impossible = {
    let pre_t = sd_exp_view(regs3, [], mem(xs, base_req))
    let pos_h = tm("!(\{phase_test} == word(0))")
    let bad_p = @tactics.prove(
      @bool.mk_imp(
        pos_h,
        tm("\{state_all}(\{@term_syntax.print_term(pre_t)})(vs,lc,gs,ms,h) → (\{@logic.sa_false})(vs,lc,gs,ms,h)"),
      ),
      seq([
        rw(base_rws),
        @logic.beta_goal(),
        rw(base_rws),
        strip,
        @tactics.undisch_tac(tm("\{phase} == word(21)")),
        arw([]),
        @tactics.conv_tac(@words.word_reduce_conv),
        rw([]),
      ]),
    )
    let bs_t = parts(if_phase)[1]
    let safe_dead = normal(
      @bool.ispecl(
        @list.List(a[:5].to_owned() + [bs_t, tm(@logic.sa_false), a[8]]),
        thm("sl_false_g"),
      ),
    )
    let term_dead = @tactics.prove(
      @basics.list_mk_icomb(
        "sl_term",
        @list.List(a[1:4].to_owned() + [tm(@logic.sa_false), bs_t, tm("0")]),
      ),
      rw(["sl_term", "keep", "lift", "star"].map(thm)),
    )
    let dead_t = Piece::{ safe: safe_dead, term: term_dead, }
    let ca = parts(@kernel.concl(dead_t.safe))
    let e = @bool.undisch(bad_p)
    let safe = @bool.mp(
      @bool.ispecl(
        @list.List(ca[:5].to_owned() + [ca[5], pre_t, ca[6], ca[7], ca[8]]),
        thm("sl_pre_g"),
      ),
      @bool.conj(e, dead_t.safe),
    )
    let term = @bool.mp(
      @bool.ispecl(
        @list.List(ca[1:4].to_owned() + [ca[5], pre_t, ca[6], parts(@kernel.concl(dead_t.term))[5]]),
        thm("sl_term_pre"),
      ),
      @bool.conj(e, dead_t.term),
    )
    Piece::{ safe, term, }
  }
  let g_else_id = scalar_piece("tg_skip_z", body, s3_mid, [], s3_mid, rws=base_rws)
  let phase_if = branch(if_phase, phase_test, g_then_impossible, g_else_id, s3_mid)

  // Read offset 132 -> r9
  let r9_w = aux
  let regs4 = [p, src, off, len, phase, eof, r6_w, r7_w, r8_w, r9_w, word("word(0)")]
  let s3 = read_cell("tg_r132", xs, base_req, regs3, 132, ins[16:18].to_owned(), s3_mid)
  let s4_mid = sd_exp_view(regs4, [], mem(xs, base_req))
  let s3_set = scalar_piece("tg_s3", body, s3.exit_(), [ins[19]], s4_mid, rws=base_rws)

  let rem = "8-\{cnt}"
  let avail = "val(\{len})-\{c0}"
  let gk = "(if \{rem} <= \{avail} { \{rem} } else { \{avail} })"
  let r = "(r : Num)"
  let j = "(\{gk}-\{r})"
  let gpair_j = (k_expr : String) => {
    "sd_le_shift(take(\{k_expr},drop(val(\{off})+\{c0},\{input})),\{cnt},\{acc},\{aux})"
  }
  let g_loop_regs = (k_expr : String, r10_w : String) => {
    [
      p, src, off, len, phase, eof,
      "word(\{cnt}+\{k_expr})",
      "word(\{c0}+\{k_expr})",
      "FST(\{gpair_j(k_expr)})",
      "SND(\{gpair_j(k_expr)})",
      r10_w,
    ]
  }
  let prev_b = (k_expr : String) => {
    "if \{k_expr} == 0 { word(0) } else { word_zx(EL(val(\{off})+\{c0}+(\{k_expr}-1),\{input})) }"
  }
  let inv_tm = (r_var : String) => {
    let jj = "(\{gk}-\{r_var})"
    sd_exp_view(
      g_loop_regs(jj, prev_b(jj)),
      [],
      mem(xs, "\{base_req} && \{r_var} <= \{gk}"),
    )
  }
  let ranked_r = inv_tm("(r : Num)")
  let at_start = sd_exp_view(g_loop_regs("0", prev_b("0")), [], mem(xs, base_req))
  let done_loop = sd_exp_view(g_loop_regs(gk, prev_b(gk)), [], mem(xs, base_req))
  let back_r = tm(
    "(\{state_lambda} vs == NIL && (∃ t : Num, t < (r : Num) && (\{@term_syntax.print_term(inv_tm("(t : Num)"))})(NIL,lc,gs,ms,h)))",
  )
  let g_loop_op = ins[20]
  let gl = @basics.dest_list(parts(g_loop_op)[1]).to_array()
  let more_labs = @basics.list_mk_icomb("CONS", @list.List([back_r, a[8]]))
  let loop_body_goal = @bool.list_mk_forall(
    @list.List(vars.to_array() + [tm("(r : Num)")]),
    @basics.list_mk_icomb(
      "sl_triple_g",
      @list.List(a[:5].to_owned() + [ranked_r, parts(g_loop_op)[1], done_loop, more_labs]),
    ),
  )
  let loop_cond = "word_and(wasm_bool(word_ilt((word(\{cnt}+\{j}) : Word[32]),word(8))),wasm_bool(word_igt(\{len},word(\{c0}+\{j}))))"
  let gl_test = scalar_piece(
    "tg_ltest",
    loop_body_goal,
    ranked_r,
    gl[:7].to_owned(),
    sd_exp_view(g_loop_regs(j, prev_b(j)), [loop_cond], mem(xs, "\{base_req} && \{r} <= \{gk}")),
    rws=base_rws,
  )
  let g_if_op = gl[7]
  let gbody = sd_arms(g_if_op, 1)
  let inner_labs = @basics.list_mk_icomb("CONS", @list.List([done_loop, more_labs]))
  let gbody_goal = @bool.list_mk_forall(
    @list.List(vars.to_array() + [tm("(r : Num)")]),
    @basics.list_mk_icomb(
      "sl_triple_g",
      @list.List(a[:5].to_owned() + [ranked_r, parts(g_if_op)[1], tm(@logic.sa_false), inner_labs]),
    ),
  )
  let cond_true = "!(\{loop_cond} == word(0))"
  let cond_false = "\{loop_cond} == word(0)"
  let loop_pos = tm(cond_true)
  let loop_neg = tm(cond_false)
  let g_r_pos_tac = seq([
    sd_rw_fact("sd_ilt_num", ["\{cnt}+\{j}", "8"], @int.asm_arith_tac),
    sd_rw_fact("sd_igt_word_num", [len, "\{c0}+\{j}"], @int.asm_arith_tac),
    rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
    @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
    @int.asm_arith_tac,
  ])
  let w_idx = "word_add(\{off},word(\{c0}+\{j}))"
  let w_call = ctx.call(
    gbody_goal,
    "width",
    [src, w_idx, input, frame_src(xs, "\{base_req} && \{r} <= \{gk} && 0 < \{r}")],
    g_loop_regs(j, prev_b(j)),
  )
  let w_prep = scalar_piece(
    "tg_wprep",
    gbody_goal,
    sd_exp_view(g_loop_regs(j, prev_b(j)), [], mem(xs, "\{base_req} && \{r} <= \{gk} && \{cond_true}")),
    gbody[:4].to_owned(),
    w_call.entry(),
    rws=base_rws,
    vcs=[
      seq([
        @logic.have("0 < (r : Num)", g_r_pos_tac),
        sd_rw_fact("sd_val_add_num", [off, "\{c0}+\{j}"], @int.asm_arith_tac),
        rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let b_w = word("word_zx(EL(val(\{off})+\{c0}+\{j},\{input}))")
  let lt4_w = "wasm_bool(word_ilt((word(\{cnt}+\{j}) : Word[32]),word(4)))"
  let g_regs_b = g_loop_regs(j, b_w)
  let g_s1 = scalar_piece(
    "tg_step_cmp",
    gbody_goal,
    w_call.exit_(),
    gbody[5:9].to_owned(),
    sd_exp_view(g_regs_b, [lt4_w], mem(xs, "\{base_req} && \{r} <= \{gk} && 0 < \{r}")),
    rws=base_rws,
    vcs=[
      seq([
        @logic.have(
          "val(\{w_idx}) == val(\{off})+\{c0}+\{j}",
          seq([
            sd_rw_fact("sd_val_add_num", [off, "\{c0}+\{j}"], @int.asm_arith_tac),
            rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
            @int.asm_arith_tac,
          ]),
        ),
        arw(base_rws),
      ]),
    ],
  )
  let g_regs_mid = [
    p, src, off, len, phase, eof,
    "word(\{cnt}+\{j})",
    "word(\{c0}+\{j})",
    "FST(\{gpair_j("SUC(\{j})")})",
    "SND(\{gpair_j("SUC(\{j})")})",
    b_w,
  ]
  let g_upd_vc = seq([
    @logic.have(
      "\{j} < LENGTH(drop(val(\{off})+\{c0},\{input}))",
      seq([rw([thm("length_drop")]), @int.asm_arith_tac]),
    ),
    sd_rw_fact("sd_ilt_num", ["\{cnt}+\{j}", "4"], @int.asm_arith_tac),
    sd_fact("el_drop", [input, "val(\{off})+\{c0}", j], @int.asm_arith_tac),
    sd_fact("sd_le_shift_take_suc", ["drop(val(\{off})+\{c0},\{input})", j, cnt, acc, aux], arw([])),
    arw([
      thm("st"),
      @equal.gsym(@words.thm("WORD_ADD")),
      @pair.thm("FST"),
      @pair.thm("SND"),
    ] + base_rws),
    @tactics.repeat_tac(@tactics.conj_tac),
    @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
    @tactics.try_tac(@logic.solve(seq([@tactics.ap_term_tac, @int.asm_arith_tac]))),
  ])
  let g_lt4_pre = sd_exp_view(g_regs_b, [], mem(xs, "\{base_req} && \{r} <= \{gk} && 0 < \{r}"))
  let g_lt4_post = sd_exp_view(g_regs_mid, [], mem(xs, "\{base_req} && \{r} <= \{gk} && 0 < \{r}"))
  let g_lt4_goal = sd_with_lab(gbody_goal, g_lt4_post)
  let g_lt4_y_raw = scalar_piece(
    "tg_lt4_y",
    g_lt4_goal,
    sd_exp_view(g_regs_b, [], mem(xs, "\{base_req} && \{r} <= \{gk} && 0 < \{r} && !(\{lt4_w} == word(0))")),
    sd_arms(gbody[9], 1),
    sd_exp_view(g_regs_mid, [], mem(xs, "\{base_req} && \{r} <= \{gk} && 0 < \{r} && !(\{lt4_w} == word(0))")),
    rws=base_rws,
    vcs=[g_upd_vc],
  )
  let g_lt4_n_raw = scalar_piece(
    "tg_lt4_n",
    g_lt4_goal,
    sd_exp_view(g_regs_b, [], mem(xs, "\{base_req} && \{r} <= \{gk} && 0 < \{r} && \{lt4_w} == word(0)")),
    sd_arms(gbody[9], 2),
    sd_exp_view(g_regs_mid, [], mem(xs, "\{base_req} && \{r} <= \{gk} && 0 < \{r} && \{lt4_w} == word(0)")),
    rws=base_rws,
    vcs=[g_upd_vc],
  )
  let g_guard_lt4 = (pc : Piece, cond : @kernel.Term) => {
    let ca = parts(@kernel.concl(pc.safe))
    let entail = @tactics.prove(
      @bool.mk_imp(
        cond,
        tm("\{state_all}(\{@term_syntax.print_term(g_lt4_pre)})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(pc.entry())})(vs,lc,gs,ms,h)"),
      ),
      seq([rw(base_rws), @logic.beta_goal(), rw(base_rws), strip, arw([]), @tactics.try_tac(@tactics.first_x_assum(u => @logic.solve(seq([@tactics.mp_tac(u), arw([])]))))]),
    )
    let e = @bool.undisch(entail)
    let safe = @bool.mp(
      @bool.ispecl(
        @list.List(ca[:5].to_owned() + [ca[5], g_lt4_pre, ca[6], ca[7], ca[8]]),
        thm("sl_pre_g"),
      ),
      @bool.conj(e, pc.safe),
    )
    let term = @bool.mp(
      @bool.ispecl(
        @list.List(ca[1:4].to_owned() + [ca[5], g_lt4_pre, ca[6], parts(@kernel.concl(pc.term))[5]]),
        thm("sl_term_pre"),
      ),
      @bool.conj(e, pc.term),
    )
    Piece::{ safe, term, }
  }
  let g_lt4_if = branch(
    gbody[9],
    lt4_w,
    g_guard_lt4(g_lt4_y_raw, tm("!(\{lt4_w} == word(0))")),
    g_guard_lt4(g_lt4_n_raw, tm("\{lt4_w} == word(0)")),
    g_lt4_post,
  )
  let g_step_end = scalar_piece(
    "tg_step_end",
    gbody_goal,
    g_lt4_if.exit_(),
    gbody[10:].to_owned(),
    tm(@logic.sa_false),
    rws=base_rws,
    vcs=[
      seq([
        sd_witness(["(r : Num)-1"]),
        @tactics.conj_tac,
        @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
        @logic.have("\{gk}-((r : Num)-1) == SUC(\{j})", @int.asm_arith_tac),
        arw([
          thm("st"),
          @equal.gsym(@words.thm("WORD_ADD")),
          @nums.thm("NOT_SUC"),
          @arith.thm("SUC_SUB1"),
        ] + base_rws),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
        @tactics.try_tac(@logic.solve(seq([@tactics.ap_term_tac, @int.asm_arith_tac]))),
        @tactics.try_tac(@logic.solve(arw([@arith.thm("ADD_ASSOC")]))),
      ]),
    ],
  )
  let g_yes = w_prep.then_(w_call).then_(g_s1).then_(g_lt4_if).then_(g_step_end)
  let g_no = scalar_piece(
    "tg_no",
    gbody_goal,
    sd_exp_view(g_loop_regs(j, prev_b(j)), [], mem(xs, "\{base_req} && \{r} <= \{gk} && \{cond_false}")),
    [],
    done_loop,
    rws=base_rws,
    vcs=[
      seq([
        @logic.have("(r : Num) == 0", seq([
          sd_rw_fact("sd_ilt_num", ["\{cnt}+\{j}", "8"], @int.asm_arith_tac),
          sd_rw_fact("sd_igt_word_num", [len, "\{c0}+\{j}"], @int.asm_arith_tac),
          rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
          @int.asm_arith_tac,
        ])),
        arw([thm("st"), @arith.thm("SUB_0")]),
      ]),
    ],
  )
  let g_guard_pre = (pc : Piece, cond : @kernel.Term) => {
    let ca = parts(@kernel.concl(pc.safe))
    let entail = @tactics.prove(
      @bool.mk_imp(
        cond,
        tm("\{state_all}(\{@term_syntax.print_term(ranked_r)})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(pc.entry())})(vs,lc,gs,ms,h)"),
      ),
      seq([rw(base_rws), @logic.beta_goal(), rw(base_rws), strip, arw([]), @tactics.try_tac(@tactics.first_x_assum(u => @logic.solve(seq([@tactics.mp_tac(u), arw([])])))), @logic.show_goal("trailer_guard")]),
    )
    let e = @bool.undisch(entail)
    let safe = @bool.mp(
      @bool.ispecl(
        @list.List(ca[:5].to_owned() + [ca[5], ranked_r, ca[6], ca[7], ca[8]]),
        thm("sl_pre_g"),
      ),
      @bool.conj(e, pc.safe),
    )
    let term = @bool.mp(
      @bool.ispecl(
        @list.List(ca[1:4].to_owned() + [ca[5], ranked_r, ca[6], parts(@kernel.concl(pc.term))[5]]),
        thm("sl_term_pre"),
      ),
      @bool.conj(e, pc.term),
    )
    Piece::{ safe, term, }
  }
  let g_if = branch(
    g_if_op,
    loop_cond,
    g_guard_pre(g_yes, loop_pos),
    g_guard_pre(g_no, loop_neg),
    done_loop,
  )
  let g_iter = gl_test.then_(g_if)
  let g_rank_dec = rw([])
  let g_rank_init = seq([
    rw([thm("st")]),
    @logic.beta_goal(),
    gen,
    @tactics.disch_then(@tactics.strip_assume_tac),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        arw([]),
        seq([
          sd_witness([gk]),
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([
              @int.asm_arith_tac,
              seq([arw([@arith.thm("SUB_REFL"), @wasm.thm("take"), thm("sd_le_shift"), @pair.thm("FST"), @pair.thm("SND"), @arith.thm("ADD_CLAUSES")]), @int.asm_arith_tac]),
            ]),
          ),
        ]),
      ]),
    ),
  ])
  let g_enter = scalar_piece(
    "tg_enter",
    body,
    s4_mid,
    [],
    at_start,
    rws=base_rws + [@wasm.thm("take"), thm("sd_le_shift"), @pair.thm("FST"), @pair.thm("SND"), @arith.thm("ADD_CLAUSES")],
  )
  let g_loop = g_iter.ranked(
    "sd_tg_loop",
    "r",
    gk,
    @term_syntax.print_term(at_start),
    g_rank_dec,
    g_rank_init,
  )

  // Post-loop Gzip: write_at(p, 0, c0 + gk)
  let gxs0 = "sd_write(\{xs},0,word(\{c0}+\{gk}))"
  let regs_end = g_loop_regs(gk, prev_b(gk))
  let g_w0 = write_cell("tg_w0", xs, base_req, regs_end, 0, "word(\{c0}+\{gk})", ins[21:24].to_owned(), done_loop)
  let g_starve_cond = "wasm_bool(word_ilt((word(\{cnt}+\{gk}) : Word[32]),word(8)))"
  let g_cmp_s = scalar_piece(
    "tg_cmp_s",
    body,
    g_w0.exit_(),
    ins[25:28].to_owned(),
    sd_exp_view(regs_end, [g_starve_cond], mem(gxs0, base_req)),
    rws=base_rws,
  )
  let gs_ops = sd_arms(ins[28], 1)
  let gxs_124 = "sd_write(\{gxs0},124,word(\{cnt}+\{gk}))"
  let gxs_128 = "sd_write(\{gxs_124},128,FST(\{gpair_j(gk)}))"
  let gxs_save = "sd_write(\{gxs_128},132,SND(\{gpair_j(gk)}))"
  let g_w124 = write_cell_t(
    "tg_w124",
    gxs0,
    base_req,
    regs_end,
    124,
    "word(\{cnt}+\{gk})",
    gs_ops[:3].to_owned(),
    sd_exp_view(regs_end, [], mem(gxs0, base_req)),
    write_view_tac(xs, 0, "word(\{c0}+\{gk})"),
  )
  let g_w128 = write_cell_t(
    "tg_w128",
    gxs_124,
    base_req,
    regs_end,
    128,
    "FST(\{gpair_j(gk)})",
    gs_ops[4:7].to_owned(),
    g_w124.exit_(),
    seq([
      rw([thm("sd_room")]),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_room")]))),
      sd_fact("sd_write_view", [xs, "0", word("word(\{c0}+\{gk})")], @int.asm_arith_tac),
      sd_fact("sd_write_view", [gxs0, "124", word("word(\{cnt}+\{gk})")], @int.asm_arith_tac),
      @int.asm_arith_tac,
    ]),
  )
  let g_w132 = write_cell_t(
    "tg_w132",
    gxs_128,
    base_req,
    regs_end,
    132,
    "SND(\{gpair_j(gk)})",
    gs_ops[8:11].to_owned(),
    g_w128.exit_(),
    seq([
      rw([thm("sd_room")]),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_room")]))),
      sd_fact("sd_write_view", [xs, "0", word("word(\{c0}+\{gk})")], @int.asm_arith_tac),
      sd_fact("sd_write_view", [gxs0, "124", word("word(\{cnt}+\{gk})")], @int.asm_arith_tac),
      sd_fact("sd_write_view", [gxs_124, "128", "FST(\{gpair_j(gk)})"], @int.asm_arith_tac),
      @int.asm_arith_tac,
    ]),
  )
  let g_eof_get = scalar_piece(
    "tg_eof_get",
    body,
    g_w132.exit_(),
    [gs_ops[12]],
    sd_exp_view(regs_end, [eof], mem(gxs_save, base_req)),
    rws=base_rws,
  )
  let groom_save_tac = seq([
    rw([thm("sd_room")]),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_room")]))),
    sd_fact("sd_write_view", [xs, "0", word("word(\{c0}+\{gk})")], @int.asm_arith_tac),
    sd_fact("sd_write_view", [gxs0, "124", word("word(\{cnt}+\{gk})")], @int.asm_arith_tac),
    sd_fact("sd_write_view", [gxs_124, "128", "FST(\{gpair_j(gk)})"], @int.asm_arith_tac),
    sd_fact("sd_write_view", [gxs_128, "132", "SND(\{gpair_j(gk)})"], @int.asm_arith_tac),
    @int.asm_arith_tac,
  ])
  let g_eof_yes = pub_arm_t("tg_eof_y", gxs_save, base_req, regs_end, "word(11)", "word(4294967295)", sd_arms(gs_ops[13], 1), sd_exp_view(regs_end, [], mem(gxs_save, base_req)), groom_save_tac)
  let g_eof_no = pub_arm_t("tg_eof_n", gxs_save, base_req, regs_end, "word(22)", "word(1)", sd_arms(gs_ops[13], 2), sd_exp_view(regs_end, [], mem(gxs_save, base_req)), groom_save_tac)
  let gstarve_rc = "if \{eof} == word(0) { word(1) } else { word(4294967295) }"
  let gstarve_ph = "if \{eof} == word(0) { word(22) } else { word(11) }"
  let gstarve_post = sd_exp_view(
    regs_end,
    [gstarve_rc],
    mem(sd_publish(gxs_save, gstarve_ph, gstarve_rc), base_req),
  )
  let g_eof_if = branch(gs_ops[13], eof, g_eof_yes, g_eof_no, gstarve_post)
  let g_starve_body_ret = {
    let pub_done = g_w124.then_(g_w128).then_(g_w132).then_(g_eof_get).then_(g_eof_if)
    let ca = parts(@kernel.concl(pub_done.safe))
    let rule = @bool.ispecl(
      @list.List(ca[:5].to_owned() + parts(pub_done.exit_()) + [tm("(NIL : List[B_e])"), tm(@logic.sa_false), ca[8]]),
      thm("sl_return_st_g"),
    )
    let need = @basics.dest_imp(@kernel.concl(rule)).0
    let h_starve = tm("!(\{g_starve_cond} == word(0))")
    let proof = @tactics.prove(
      @bool.mk_imp(h_starve, need),
      seq([
        rw(base_rws),
        @logic.beta_goal(),
        rw(base_rws),
        strip,
        @logic.have(
          "\{cnt}+\{gk} < 8",
          seq([
            sd_rw_fact("sd_ilt_num", ["\{cnt}+\{gk}", "8"], @int.asm_arith_tac),
            rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
            @int.asm_arith_tac,
          ]),
        ),
        sd_witness(["(NIL : List[Value])", values([gstarve_rc])]),
        arw([thm("st"), @lists.thm("APPEND"), thm("sd_trailer_gzip_out"), @pair.thm("FST"), @pair.thm("SND")] + base_rws),
        @logic.show_goal("tg_starve_ret"),
      ]),
    )
    let safe = normal(@bool.mp(rule, @bool.undisch(proof)))
    pub_done.then_(Piece::{ safe, term: @logic.term_of_bound(module_ok(), safe), })
  }
  let g_s_no_id = scalar_piece(
    "tg_s_skip",
    body,
    sd_exp_view(regs_end, [], mem(gxs0, base_req)),
    [],
    sd_exp_view(regs_end, [], mem(gxs0, base_req)),
    rws=base_rws,
  )
  let g_cond_done = "\{base_req} && \{g_starve_cond} == word(0)"
  let g_s_after = sd_exp_view(regs_end, [], mem(gxs0, g_cond_done))
  let g_starve_if = branch(ins[28], g_starve_cond, g_starve_body_ret, g_s_no_id, g_s_after)

  // Checksum + ISIZE comparison:
  // read(36) == r8 && (if true { read(40) == r9 } else { 0 })
  let g_r36 = read_cell_t(
    "tg_r36",
    gxs0,
    g_cond_done,
    regs_end,
    36,
    ins[29:31].to_owned(),
    g_s_after,
    write_view_tac(xs, 0, "word(\{c0}+\{gk})"),
  )
  let m1 = "wasm_bool(word(sd_at(\{gxs0},36)) == FST(\{gpair_j(gk)}))"
  let g_cmp_m1 = scalar_piece(
    "tg_cmp_m1",
    body,
    g_r36.exit_(),
    ins[32:34].to_owned(),
    sd_exp_view(regs_end, [m1], mem(gxs0, g_cond_done)),
    rws=base_rws,
  )
  let g_m2_ops = sd_arms(ins[34], 1)
  let g_r40 = read_cell_t(
    "tg_r40",
    gxs0,
    g_cond_done,
    regs_end,
    40,
    g_m2_ops[:2].to_owned(),
    sd_exp_view(regs_end, [], mem(gxs0, g_cond_done)),
    write_view_tac(xs, 0, "word(\{c0}+\{gk})"),
  )
  let m2 = "wasm_bool(word(sd_at(\{gxs0},40)) == SND(\{gpair_j(gk)}))"
  let g_cmp_m2 = scalar_piece(
    "tg_cmp_m2",
    body,
    g_r40.exit_(),
    g_m2_ops[3:].to_owned(),
    sd_exp_view(regs_end, [m2], mem(gxs0, g_cond_done)),
    rws=base_rws,
  )
  let g_m2_yes = g_r40.then_(g_cmp_m2)
  let g_m2_no = scalar_piece(
    "tg_m2_no",
    body,
    sd_exp_view(regs_end, [], mem(gxs0, g_cond_done)),
    sd_arms(ins[34], 2),
    sd_exp_view(regs_end, ["word(0)"], mem(gxs0, g_cond_done)),
    rws=base_rws,
  )
  let gmatch_w = "(if \{m1} == word(0) { word(0) } else { \{m2} })"
  let g_m2_post = sd_exp_view(regs_end, [gmatch_w], mem(gxs0, g_cond_done))
  let g_m2_if = branch(ins[34], m1, g_m2_yes, g_m2_no, g_m2_post)

  let g_fin_yes = pub_arm_t(
    "tg_fin_y",
    gxs0,
    g_cond_done,
    regs_end,
    "word(10)",
    "word(0)",
    sd_arms(ins[35], 1),
    sd_exp_view(regs_end, [], mem(gxs0, g_cond_done)),
    write_view_tac(xs, 0, "word(\{c0}+\{gk})"),
  )
  let g_fin_no = pub_arm_t(
    "tg_fin_n",
    gxs0,
    g_cond_done,
    regs_end,
    "word(11)",
    "word(4294967289)",
    sd_arms(ins[35], 2),
    sd_exp_view(regs_end, [], mem(gxs0, g_cond_done)),
    write_view_tac(xs, 0, "word(\{c0}+\{gk})"),
  )
  let g_fin_if = branch(
    ins[35],
    gmatch_w,
    g_fin_yes,
    g_fin_no,
    sd_exp_view(
      regs_end,
      ["if \{gmatch_w} == word(0) { word(4294967289) } else { word(0) }"],
      mem(
        sd_publish(
          gxs0,
          "if \{gmatch_w} == word(0) { word(11) } else { word(10) }",
          "if \{gmatch_w} == word(0) { word(4294967289) } else { word(0) }",
        ),
        g_cond_done,
      ),
    ),
  )
  let w1_ne_0 = @words.word_reduce_conv(tm("(word(1) : Word[32]) == word(0)"))
  let g_fin_vc = seq([
    @logic.have(
      "!(\{cnt}+\{gk} < 8)",
      seq([
        sd_rw_fact("sd_ilt_num", ["\{cnt}+\{gk}", "8"], @int.asm_arith_tac),
        rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
        @int.asm_arith_tac,
      ]),
    ),
    @class.asm_cases_tac(tm("word(sd_at(\{gxs0},36)) == FST(\{gpair_j(gk)})")),
    @tactics.pop_assum(h1 => seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([h1]))), rw([h1])])),
    @class.asm_cases_tac(tm("word(sd_at(\{gxs0},40)) == SND(\{gpair_j(gk)})")),
    @tactics.pop_assum(h2 => seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([h2]))), rw([h2])])),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths(base_rws + [@wasm.thm("wasm_bool"), w1_ne_0]))),
    arw(base_rws + [@wasm.thm("wasm_bool"), w1_ne_0, @pair.thm("FST"), @pair.thm("SND")] + sd_stars()),
  ])
  let g_finish = scalar_piece(
    "tg_finish",
    body,
    g_fin_if.exit_(),
    [],
    a[7],
    rws=base_rws + [thm("sd_trailer_gzip_out"), @pair.thm("FST"), @pair.thm("SND")],
    vcs=[g_fin_vc],
  )
  let full = prologue
    .then_(cmp_phase)
    .then_(phase_if)
    .then_(s3)
    .then_(s3_set)
    .then_(g_enter)
    .then_(g_loop)
    .then_(g_w0)
    .then_(g_cmp_s)
    .then_(g_starve_if)
    .then_(g_r36)
    .then_(g_cmp_m1)
    .then_(g_m2_if)
    .then_(g_fin_if)
    .then_(g_finish)
  let labels = parts(@basics.strip_forall(orig).1)[8]
  let safe = @kernel.inst_rule(@list.List([(labels, a[8])]), full.safe)
  ctx.finish(f, { ..full, safe, })
}

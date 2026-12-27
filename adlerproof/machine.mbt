// Self-contained word arithmetic bridges for the SIMD Adler-32 proof.
// Prefixed with `adler_` so loading alongside inflateproof, deflateproof,
// or streamdecodeproof never collides on recorded theorem names.

///|
fn adler_machine_rules() -> Unit raise {
  let w = @words.thm
  let small = lemma(
    "adler_zval",
    "∀ m : Num, m < 4294967296 → val((word(m) : Word[32])) == m",
    seq([
      strip(),
      rw([w("VAL_WORD"), w("DIMINDEX_32")]),
      calc(),
      asimp([@arith.thm("MOD_LT")]),
    ]),
  )
  let _ = lemma(
    "adler_zmod",
    "∀ a : Num, a < 4294967296 → word_umod((word(a) : Word[32]),word(65521)) == word(MOD(a,65521))",
    seq([
      strip(),
      rw([w("word_umod"), w("modular")]),
      asimp([small, arith("65521 < 4294967296")]),
    ]),
  )
  let _ = lemma(
    "adler_zand_bool",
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
  @logic.record(
    "adler_zmask_65535",
    @equal.conv_rule(
      @calc_num.num_reduce_conv,
      @bool.gen(
        tm("(x : Word[32])"),
        at("val_low_mask", ["(x : Word[32])", "16"]),
      ),
    ),
  )
  let mask = @equal.conv_rule(
    @calc_num.num_reduce_conv,
    @bool.ispec(
      tm("16"),
      @bool.ispec(
        tm("(x : Word[32])"),
        @bool.conjunct1(w("WORD_AND_MASK_WORD")),
      ),
    ),
  )
  let disjoint = @words.bitblast_rule(
    tm(
      "word_and(word_shl((y : Word[32]),16),word_and((x : Word[32]),word(65535))) == word(0)",
    ),
  )
  let _ = lemma(
    "adler_pack_words",
    "∀ a : Num, ∀ b : Num, a < 65521 → word_or(word_jshl((word(b) : Word[32]),word(16)),word(a)) == word(65536*b+a)",
    seq([
      strip(),
      have(
        "word_and((word((a : Num)) : Word[32]),word(65535)) == word(a)",
        seq([
          rw([@bool.gen_all(mask)]),
          have("(a : Num) < 4294967296 && a < 65536", @int.asm_arith_tac),
          @logic.split_conjs(),
          asimp([small, @arith.thm("MOD_LT")]),
        ]),
      ),
      rw([w("word_jshl"), w("VAL_WORD"), w("DIMINDEX_32")]),
      calc(),
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List([
            tm("word_shl((word((b : Num)) : Word[32]),16)"),
            tm("(word((a : Num)) : Word[32])"),
          ]),
          w("WORD_ADD_OR"),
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
          rw([@equal.gsym(w("WORD_ADD")), w("WORD_SHL_WORD")]),
        ])
      }),
      calc(),
      rw([]),
    ]),
  )
}

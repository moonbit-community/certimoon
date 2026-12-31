// Self-contained word arithmetic bridges for the SIMD Adler-32 proof.
// Prefixed with `adler_` so loading alongside inflateproof, deflateproof,
// or streamdecodeproof never collides on recorded theorem names.

///|
fn adler_machine_rules() -> Unit raise {
  let w = @words.thm
  let x = word_var("x")
  let y = word_var("y")
  let a = word32(num_var("a"))
  let b = word32(num_var("b"))
  let small = lemma_q(
    "adler_zval",
    q("∀ m : Num, m < 4294967296 → val((word(m) : Word[32])) == m"),
    seq([
      strip(),
      rw([w("VAL_WORD"), w("DIMINDEX_32")]),
      calc(),
      asimp([@arith.thm("MOD_LT")]),
    ]),
  )
  let _ = lemma_q(
    "adler_zmod",
    q(
      (
        #|∀ a : Num,
        #|  a < 4294967296 →
        #|  word_umod((word(a) : Word[32]),word(65521)) == word(MOD(a,65521))
      ),
    ),
    seq([
      strip(),
      rw([w("word_umod"), w("modular")]),
      asimp([small, arith_q(q("65521 < 4294967296"))]),
    ]),
  )
  let _ = lemma_q(
    "adler_zand_bool",
    q(
      "∀ p : Bool, ∀ q : Bool, (word_and(wasm_bool(p),wasm_bool(q)) == word(0)) == !(p && q)",
    ),
    seq([
      gen(),
      @class.bool_cases_tac(@kernel.mk_var("p", @kernel.bool_ty)),
      @class.bool_cases_tac(@kernel.mk_var("q", @kernel.bool_ty)),
      rw([@wasm.thm("wasm_bool")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
    ]),
  )
  @logic.record(
    "adler_zmask_65535",
    @equal.conv_rule(
      @calc_num.num_reduce_conv,
      @bool.gen(x, at_q("val_low_mask", [q("x"), q("16")], ctx=[x])),
    ),
  )
  let mask = @equal.conv_rule(
    @calc_num.num_reduce_conv,
    @bool.ispec(
      nat(16),
      @bool.ispec(x, @bool.conjunct1(w("WORD_AND_MASK_WORD"))),
    ),
  )
  let disjoint = @words.bitblast_rule(
    elab_term(
      q("word_and(word_shl(y,16),word_and(x,word(65535))) == word(0)"),
      ctx=[x, y],
    ),
  )
  let masked = q("word_and((word(a) : Word[32]),word(65535)) == word(a)")
  let _ = lemma_q(
    "adler_pack_words",
    q(
      (
        #|∀ a : Num, ∀ b : Num,
        #|  a < 65521 →
        #|  word_or(word_jshl((word(b) : Word[32]),word(16)),word(a)) == word(65536*b+a)
      ),
    ),
    seq([
      strip(),
      have_q(
        masked,
        seq([
          rw([@bool.gen_all(mask)]),
          have_q(q("a < 4294967296 && a < 65536"), @int.asm_arith_tac),
          @logic.split_conjs(),
          asimp([small, @arith.thm("MOD_LT")]),
        ]),
      ),
      rw([w("word_jshl"), w("VAL_WORD"), w("DIMINDEX_32")]),
      calc(),
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List([app("word_shl", [b, nat(16)]), a]),
          w("WORD_ADD_OR"),
        ),
      ),
      @tactics.undisch_then(elab_term(masked, ctx=[num_var("a")]), t => {
        let d = @simp.rewrite_rule(ths([t]))(
          @bool.ispecl(
            @list.List([b, a]),
            @bool.genl(@list.List([y, x]), disjoint),
          ),
        )
        rw([d])
      }),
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

// Unsigned bridges for symbolic execution. The machine wraps at 2^32,
// whereas the spec's cursors, lengths and checksums are natural numbers.

///|
fn prove_unsigned() -> Unit raise {
  let xy = "∀ x : Word[32], ∀ y : Word[32], "
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let rw = (ts : Array[@kernel.Thm]) => @simp.rewrite_tac(ths(ts))
  let calc = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let dim = @words.thm("DIMINDEX_32")
  let _ = lemma(
    "val_add_nowrap",
    xy +
    "val(x) + val(y) < 4294967296 → val(word_add(x, y)) == val(x) + val(y)",
    seq([
      strip,
      rw([@words.thm("VAL_WORD_ADD"), dim]),
      calc,
      @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
    ]),
  )
  let _ = lemma(
    "val_sub_nowrap",
    xy + "val(y) <= val(x) → val(word_sub(x, y)) == val(x) - val(y)",
    seq([strip, @simp.asm_rewrite_tac(ths([@words.thm("VAL_WORD_SUB_CASES")]))]),
  )
  for (cmp, op) in [("ult", "<"), ("ule", "<="), ("ugt", ">"), ("uge", ">=")] {
    ignore(
      lemma(
        "val_" + cmp,
        xy + "word_\{cmp}(x, y) == (val(x) \{op} val(y))",
        rw([@words.thm("WORD_" + cmp.to_upper())]),
      ),
    )
  }
  for
    (op, rhs) in [
      ("shl", "MOD(EXP(2, val(y)) * val(x), 4294967296)"),
      ("ushr", "DIV(val(x), EXP(2, val(y)))"),
    ] {
    ignore(
      lemma(
        "val_j" + op,
        xy + "val(y) < 32 → val(word_j\{op}(x, y)) == \{rhs}",
        seq([
          strip,
          @simp.asm_simp_tac(
            ths([
              @words.thm("word_j" + op),
              dim,
              @arith.thm("MOD_LT"),
              @words.thm("VAL_WORD_" + op.to_upper()),
            ]),
          ),
          calc,
        ]),
      ),
    )
  }
  let _ = lemma(
    "val_low_mask",
    "∀ x : Word[32], ∀ k : Num, val(word_and(x, word(EXP(2, k) - 1))) == MOD(val(x), EXP(2, k))",
    rw([@words.thm("VAL_WORD_AND_MASK_WORD")]),
  )
  let _ = lemma(
    "val_byte_bound",
    "∀ b : Word[8], val(b) < 256",
    seq([
      @tactics.gen_tac,
      @tactics.mp_tac(@bool.ispec(tm("(b : Word[8])"), @words.thm("VAL_BOUND"))),
      rw([@words.thm("DIMINDEX_8")]),
      calc,
      rw([]),
    ]),
  )
  let zx = lemma(
    "val_byte_zx",
    "∀ b : Word[8], val((word_zx(b) : Word[32])) == val(b)",
    seq([
      @tactics.gen_tac,
      @tactics.match_mp_tac(@words.thm("VAL_WORD_ZX")),
      rw([dim, @words.thm("DIMINDEX_8")]),
      calc,
    ]),
  )
  let _ = lemma(
    "val_low_byte",
    "∀ x : Word[32], val((word_zx(x) : Word[8])) == MOD(val(x), 256)",
    seq([rw([@words.thm("VAL_WORD_ZX_GEN"), @words.thm("DIMINDEX_8")]), calc]),
  )
  let _ = lemma(
    "byte_roundtrip",
    "∀ b : Word[8], (word_zx((word_zx(b) : Word[32])) : Word[8]) == b",
    seq([
      @tactics.gen_tac,
      @simp.once_rewrite_tac(ths([@words.thm("word_zx")])),
      rw([zx, @words.thm("WORD_VAL")]),
    ]),
  )
  for
    (n, bytes, rhs) in [
      (2, "a, b", "val(a) + 256 * val(b)"),
      (
        4, "a, b, c, d", "val(a) + 256 * (val(b) + 256 * (val(c) + 256 * val(d)))",
      ),
    ] {
    let vars = bytes
      .split(", ")
      .map(x => "∀ \{x} : Word[8], ")
      .collect()
      .join("")
    let bounds = bytes
      .split(", ")
      .collect()
      .map(x => {
        @tactics.mp_tac(
          @bool.spec(tm("(\{x} : Word[8])"), thm("val_byte_bound")),
        )
      })
    ignore(
      lemma(
        "val_pack_le" + n.to_string(),
        vars + "val(deserialise_i32([\{bytes}])) == \{rhs}",
        seq(
          [
            @tactics.repeat_tac(@tactics.gen_tac),
            rw([
              @wasm.thm("deserialise_i32"),
              @wasm.thm("num_of_bytes"),
              @words.thm("VAL_WORD"),
              dim,
              @arith.thm("MULT_CLAUSES"),
              @arith.thm("ADD_CLAUSES"),
            ]),
            calc,
            @tactics.match_mp_tac(@arith.thm("MOD_LT")),
          ] +
          bounds +
          [@int.arith_tac],
        ),
      ),
    )
  }
  let _ = lemma(
    "val_rem_u",
    xy + "val(word_umod(x, y)) == MOD(val(x), val(y))",
    rw([@words.thm("VAL_WORD_UMOD")]),
  )
  let _ = lemma(
    "int_rem_u_nonzero",
    xy + "!(val(y) == 0) → int_rem_u(x, y) == SOME(word_umod(x, y))",
    seq([
      rw([@wasm.thm("int_rem_u"), @words.thm("VAL_EQ_0")]),
      strip,
      @simp.asm_rewrite_tac(ths([])),
    ]),
  )
  // A literal divisor can itself wrap to zero. Keep this test local to
  // int_rem_u rather than rewriting every word comparison in a state.
  let _ = lemma(
    "int_rem_u_literal",
    "∀ x : Word[32], ∀ n : Num, int_rem_u(x, word(n)) == (if MOD(n, 4294967296) == 0 { NONE } else { SOME(word_umod(x, word(n))) })",
    seq([
      rw([
        @wasm.thm("int_rem_u"),
        @equal.gsym(@words.thm("VAL_EQ_0")),
        @words.thm("VAL_WORD"),
        dim,
      ]),
      calc,
    ]),
  )
  let _ = lemma(
    "st_rem_u",
    "∀ v : List[Value], ∀ l : List[Value], ∀ r : \{rty}, " +
    xy +
    "!(val(y) == 0) → sl_triple(st(APPEND(v, [V_num(ConstInt32(x)), V_num(ConstInt32(y))]), l, r), [Binop(T_i32, Binop_i(Rem(U)))], st(APPEND(v, [V_num(ConstInt32(word_umod(x, y)))]), l, r))",
    seq([
      strip,
      @tactics.match_mp_tac(thm("st_binop")),
      @simp.asm_simp_tac(
        ths(
          ["app_binop", "app_binop_i_v", "app_binop_i", "map_option"].map(
            @wasm.thm,
          ) +
          [thm("int_rem_u_nonzero")],
        ),
      ),
    ]),
  )
}

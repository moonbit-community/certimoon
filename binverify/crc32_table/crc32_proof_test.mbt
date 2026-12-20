// Binary verification of the compiled MoonBit table-driven `crc32` function
// with its 256-entry IEEE 802.3 lookup table embedded in the module's static
// data segment and referenced via immutable `global 0` (10032).
//
// Everything here is test-only (`*_test.mbt` and `for "test"` imports):
// `moon build binverify/crc32_table --target wasm --release` emits a self-contained
// Wasm module with zero HOL Light, CertiMoon, allocator, or decref code.
//
// Two things are proved in the HOL Light kernel with zero new axioms:
// 1. `crc32tab_data_ok`: the exact 1,028 bytes extracted from `(data (;0;))`
//    at offset 10028..11056 of `crc32_table.wasm` equal
//    `serialise_i32(word(256)) ++ words_bytes(crc32tab_table0)`, where
//    `crc32tab_table0` is defined directly from package `crc32`'s bitwise
//    `crc_bits(8, word(i))`.
// 2. `crc32tab_closed` / `crc32tab_closed_10032`: running the extracted
//    3-function Wasm module (`call 2`) with `global 0 = 10032` and those
//    exact data-segment bytes at 10028..11056 computes `crc32(bs)` while
//    preserving memory, globals, functions, tables, and caller locals.

///|
using @logic {
  body_post,
  body_pre,
  call_post,
  call_pre,
  def,
  fprop,
  have,
  heap,
  lemma,
  program,
  record,
  rty,
  sassn,
  section,
  seq,
  solve,
  subst_vars,
  sym_prove,
  thm,
  ths,
  tm,
  w32,
  w8,
}

///|
let crc32tab_theory_ref : Ref[@logic.Extension?] = Ref::{ val: None }

///|
fn crc32tab_extension() -> @logic.Extension raise {
  match crc32tab_theory_ref.val {
    Some(ext) => ext
    None => {
      @crc32.load()
      let ext = @logic.extend_theory(
        "crc32_table",
        fn() raise { build_crc32tab_theory() },
        title="Compiled MoonBit Table-Driven CRC-32",
      )
      crc32tab_theory_ref.val = Some(ext)
      ext
    }
  }
}

///|
/// `crc_bit(w)` for a concrete 32-bit word literal `w`, to a word literal.
fn crc32tab_bit_conv(t : @kernel.Term) -> @kernel.Thm raise {
  guard @basics.strip_comb(t).0 is Const("crc_bit", _) else {
    raise Failure("crc32tab_bit_conv")
  }
  let cond = @simp.rewrite_conv(@list.List([@class.thm("COND_CLAUSES")]))
  @equal.thenc(
    @equal.rand_conv(@words.word_reduce_conv),
    @equal.thenc(
      @simp.rewr_conv(@crc32.thm("crc_bit")),
      @equal.thenc(
        @words.word_reduce_conv,
        @equal.thenc(cond, @words.word_reduce_conv),
      ),
    ),
  )(t)
}

///|
fn crc32tab_blast_tac() -> @tactics.Tactic {
  g => @tactics.accept_tac(@words.word_blast(g.1))(g)
}

///|
fn bytes_list_str(bytes : Array[Int], start : Int, len : Int) -> String {
  let parts = []
  for k in 0..<len {
    parts.push("(word(\{bytes[start + k]}) : \{w8})")
  }
  "[" + parts.join(", ") + "]"
}

///|
/// Prove that the exact 1,028 bytes extracted from `(data (;0;))` at
/// `crc32tab_global_inits[0] - 4` (offset 10028..11056) equal
/// `serialise_i32(word(256)) ++ words_bytes(crc32tab_table0)`.
fn prove_crc32tab_data() -> Unit raise {
  let w = w32
  let lb = "List[\{w8}]"
  let val_word = [@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]

  def(
    "crc32tab_table0",
    "crc32tab_table0 == list_of_seq((i : Num) => crc_bits(8, (word(i) : \{w})), 256)",
  )
  let _ = lemma(
    "crc32tab_table0_length",
    "LENGTH(crc32tab_table0) == 256",
    @simp.rewrite_tac(ths([thm("crc32tab_table0"), @lists.thm("LENGTH_LIST_OF_SEQ")])),
  )
  let _ = lemma(
    "crc32tab_table0_el",
    "∀ j : \{w}, val(j) < 256 → EL(val(j), crc32tab_table0) == crc_bits(8, j)",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.asm_simp_tac(
        ths([thm("crc32tab_table0"), @lists.thm("EL_LIST_OF_SEQ"), @words.thm("WORD_VAL")]),
      ),
    ]),
  )

  // Universal little-endian byte serialisation for 4 bytes < 256.
  let div_step = (a : String, b : String) => have(
    "DIV(\{a} + 256 * (\{b}), 256) == \{b}",
    @simp.asm_simp_tac(
      ths([@arith.thm("DIV_MULT_ADD"), @arith.thm("DIV_LT"), @arith.thm("ADD_CLAUSES")]),
    ),
  )
  let ser_bytes = lemma(
    "crc32tab_serialise_i32_bytes",
    "∀ n0 : Num, ∀ n1 : Num, ∀ n2 : Num, ∀ n3 : Num, n0 < 256 && n1 < 256 && n2 < 256 && n3 < 256 → serialise_i32((word(n0 + 256 * (n1 + 256 * (n2 + 256 * n3))) : \{w})) == [(word(n0) : \{w8}), word(n1), word(n2), word(n3)]",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.rewrite_tac(ths([@wasm.thm("serialise_i32")] + val_word)),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      have(
        "MOD(n0 + 256 * (n1 + 256 * (n2 + 256 * n3)), 4294967296) == n0 + 256 * (n1 + 256 * (n2 + 256 * n3))",
        seq([@tactics.match_mp_tac(@arith.thm("MOD_LT")), @int.asm_arith_tac]),
      ),
      @simp.asm_rewrite_tac(ths([])),
      @tactics.subst1_tac(@int.arith_rule(tm("4 == SUC(SUC(SUC(SUC(0))))"))),
      @simp.rewrite_tac(ths([@wasm.thm("le_bytes"), @lists.thm("CONS_11")])),
      have("!(256 == 0)", @int.arith_tac),
      div_step("(n0 : Num)", "(n1 : Num) + 256 * ((n2 : Num) + 256 * (n3 : Num))"),
      div_step("(n1 : Num)", "(n2 : Num) + 256 * (n3 : Num)"),
      div_step("(n2 : Num)", "(n3 : Num)"),
      @simp.asm_rewrite_tac(ths([])),
      @simp.rewrite_tac(ths([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_8")])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.asm_simp_tac(ths([@arith.thm("MOD_MULT_ADD"), @arith.thm("MOD_LT")])),
    ]),
  )

  let seq_cons = lemma(
    "crc32tab_list_of_seq_cons",
    "∀ f : (Num) -> \{w}, ∀ k : Num, ∀ n : Num, list_of_seq((i : Num) => f(k + i), n + 1) == CONS(f(k), list_of_seq((i : Num) => f((k + 1) + i), n))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(
        ths([
          @lists.thm("LIST_EQ"),
          @lists.thm("LENGTH_LIST_OF_SEQ"),
          @lists.thm("LENGTH"),
        ]),
      ),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          @int.arith_tac,
          seq([
            @tactics.x_gen_tac(tm("(x : Num)")),
            @tactics.disch_tac,
            have("(x : Num) < (n : Num) + 1", @int.asm_arith_tac),
            @simp.asm_simp_tac(ths([@lists.thm("EL_LIST_OF_SEQ"), @lists.thm("EL_CONS")])),
            @tactics.thenl(
              @class.asm_cases_tac(tm("(x : Num) == 0")),
              @list.List([
                seq([
                  @tactics.conv_tac(@equal.top_depth_conv(@equal.beta_conv)),
                  @simp.asm_rewrite_tac(ths([@arith.thm("ADD_CLAUSES")])),
                ]),
                seq([
                  have("(x : Num) - 1 < (n : Num)", @int.asm_arith_tac),
                  @simp.asm_simp_tac(ths([@lists.thm("EL_LIST_OF_SEQ")])),
                  @tactics.conv_tac(@equal.top_depth_conv(@equal.beta_conv)),
                  @tactics.ap_term_tac,
                  @int.asm_arith_tac,
                ]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )

  let seq_add = lemma(
    "crc32tab_list_of_seq_add",
    "∀ f : (Num) -> \{w}, ∀ k : Num, ∀ m : Num, ∀ n : Num, list_of_seq((i : Num) => f(k + i), m + n) == APPEND(list_of_seq((i : Num) => f(k + i), m), list_of_seq((i : Num) => f((k + m) + i), n))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(
        ths([
          @lists.thm("LIST_EQ"),
          @lists.thm("LENGTH_APPEND"),
          @lists.thm("LENGTH_LIST_OF_SEQ"),
        ]),
      ),
      @tactics.x_gen_tac(tm("(x : Num)")),
      @tactics.disch_tac,
      @simp.asm_simp_tac(
        ths([@lists.thm("EL_APPEND"), @lists.thm("LENGTH_LIST_OF_SEQ"), @lists.thm("EL_LIST_OF_SEQ")]),
      ),
      @tactics.thenl(
        @class.asm_cases_tac(tm("(x : Num) < (m : Num)")),
        @list.List([
          seq([
            @simp.asm_simp_tac(ths([@lists.thm("EL_LIST_OF_SEQ")])),
            @tactics.conv_tac(@equal.top_depth_conv(@equal.beta_conv)),
          ]),
          seq([
            have("(x : Num) - (m : Num) < (n : Num)", @int.asm_arith_tac),
            @simp.asm_simp_tac(ths([@lists.thm("EL_LIST_OF_SEQ")])),
            @tactics.conv_tac(@equal.top_depth_conv(@equal.beta_conv)),
            @tactics.ap_term_tac,
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
  )

  let words_bytes_append = lemma(
    "crc32tab_words_bytes_append",
    "∀ xs : List[\{w}], ∀ ys : List[\{w}], words_bytes(APPEND(xs, ys)) == APPEND(words_bytes(xs), words_bytes(ys))",
    seq([
      @lists.list_induct_tac,
      @simp.asm_rewrite_tac(ths([thm("words_bytes"), @lists.thm("APPEND"), @lists.thm("APPEND_ASSOC")])),
    ]),
  )

  let bytes_step = lemma(
    "crc32tab_bytes_step",
    "∀ k : Num, ∀ n : Num, ∀ n0 : Num, ∀ n1 : Num, ∀ n2 : Num, ∀ n3 : Num, ∀ rest : \{lb}, n0 < 256 && n1 < 256 && n2 < 256 && n3 < 256 && crc_bits(8, (word(k) : \{w})) == word(n0 + 256 * (n1 + 256 * (n2 + 256 * n3))) && words_bytes(list_of_seq((i : Num) => crc_bits(8, (word((k + 1) + i) : \{w})), n)) == rest → words_bytes(list_of_seq((i : Num) => crc_bits(8, (word(k + i) : \{w})), n + 1)) == CONS(word(n0), CONS(word(n1), CONS(word(n2), CONS(word(n3), rest))))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List([
            tm("(i : Num) => crc_bits(8, (word(i) : \{w}))"),
            tm("(k : Num)"),
            tm("(n : Num)"),
          ]),
          seq_cons,
        ),
      ),
      @tactics.conv_tac(@equal.top_depth_conv(@equal.beta_conv)),
      @tactics.disch_then(th => @simp.rewrite_tac(ths([th]))),
      @simp.asm_rewrite_tac(ths([thm("words_bytes"), @lists.thm("APPEND")])),
      have(
        "serialise_i32((word(n0 + 256 * (n1 + 256 * (n2 + 256 * n3))) : \{w})) == [(word(n0) : \{w8}), word(n1), word(n2), word(n3)]",
        seq([@tactics.match_mp_tac(ser_bytes), @simp.asm_rewrite_tac(ths([]))]),
      ),
      @simp.asm_rewrite_tac(ths([@lists.thm("APPEND")])),
    ]),
  )

  // Compute `⊢ crc_bits(8, word(k)) == word(tbl[k])` for all k = 0..255
  // using 8 basis vectors (k = 1, 2, 4, ..., 128) + linearity (`crc_bits_xor`).
  let bits8_unfold = @tactics.prove(
    tm(
      "∀ c : \{w}, crc_bits(8, c) == crc_bit(crc_bit(crc_bit(crc_bit(crc_bit(crc_bit(crc_bit(crc_bit(c))))))))",
    ),
    seq([
      @tactics.gen_tac,
      @simp.rewrite_tac(
        ths([
          @int.arith_rule(tm("8 == SUC(SUC(SUC(SUC(SUC(SUC(SUC(SUC(0))))))))")),
          @crc32.thm("crc_bits"),
        ]),
      ),
    ]),
  )
  let eval_crc8 = (k : Int) => {
    let t = tm("crc_bits(8, (word(\{k}) : \{w}))")
    @equal.thenc(
      @simp.rewr_conv(bits8_unfold),
      @equal.depth_conv(crc32tab_bit_conv),
    )(t)
  }
  let crc8_thms : Array[@kernel.Thm] = Array::make(256, eval_crc8(0))
  for bit_idx in 0..<8 {
    let k = 1 << bit_idx
    crc8_thms[k] = eval_crc8(k)
  }
  let crc_bits_8_xor = @bool.spec(tm("8"), @crc32.thm("crc_bits_xor"))
  let crc8_fn = tm("crc_bits(8)")
  for k in 1..<256 {
    if (k & (k - 1)) != 0 {
      let lowbit = k & -k
      let rest = k ^ lowbit
      let w_eq = @equal.sym(
        @words.word_reduce_conv(
          tm("word_xor((word(\{rest}) : \{w}), (word(\{lowbit}) : \{w}))"),
        ),
      )
      // crc_bits(8, word(k)) == crc_bits(8, word_xor(word(rest), word(lowbit)))
      let s1 = @equal.ap_term(crc8_fn, w_eq)
      // == word_xor(crc_bits(8, word(rest)), crc_bits(8, word(lowbit)))
      let s2 = @bool.ispecl(
        @list.List([tm("(word(\{rest}) : \{w})"), tm("(word(\{lowbit}) : \{w})")]),
        crc_bits_8_xor,
      )
      // == word_xor(word(v_rest), word(v_lowbit))
      let s3 = @kernel.mk_comb_rule(
        @equal.ap_term(tm("(word_xor : (\{w}, \{w}) -> \{w})"), crc8_thms[rest]),
        crc8_thms[lowbit],
      )
      // == word(v_k)
      let s4 = @words.word_reduce_conv(@equal.rhs(@kernel.concl(s3)))
      crc8_thms[k] = @kernel.trans(s1, @kernel.trans(s2, @kernel.trans(s3, s4)))
    }
  }

  // Slice offset inside `crc32tab_data_0_bytes` where the 4-byte length header
  // (`256`) and 1,024-byte table live (`global 0 - 4 - data_0_offset = 28`).
  let hdr_off = crc32tab_global_inits[0] - 4 - crc32tab_data_0_offset
  let tbl_off = hdr_off + 4
  assert_eq(hdr_off, 28)
  assert_eq(crc32tab_data_0_bytes.length(), tbl_off + 1024)

  // Define the literal extracted bytes in 4 clean 64-entry (256-byte) quarters
  // plus the 4-byte length header.
  def("crc32tab_hdr_bytes", "crc32tab_hdr_bytes == " + bytes_list_str(crc32tab_data_0_bytes, hdr_off, 4))
  def("crc32tab_q0_bytes", "crc32tab_q0_bytes == " + bytes_list_str(crc32tab_data_0_bytes, tbl_off, 256))
  def("crc32tab_q1_bytes", "crc32tab_q1_bytes == " + bytes_list_str(crc32tab_data_0_bytes, tbl_off + 256, 256))
  def("crc32tab_q2_bytes", "crc32tab_q2_bytes == " + bytes_list_str(crc32tab_data_0_bytes, tbl_off + 512, 256))
  def("crc32tab_q3_bytes", "crc32tab_q3_bytes == " + bytes_list_str(crc32tab_data_0_bytes, tbl_off + 768, 256))
  def(
    "crc32tab_data_bytes",
    "crc32tab_data_bytes == APPEND(crc32tab_hdr_bytes, APPEND(crc32tab_q0_bytes, APPEND(crc32tab_q1_bytes, APPEND(crc32tab_q2_bytes, crc32tab_q3_bytes))))",
  )

  // Prove each 64-entry quarter matches `words_bytes(list_of_seq(..., 64))`
  // by O(1) bottom-up application of `crc32tab_bytes_step`.
  let nil_th = (k : Int) => @tactics.prove(
    tm("words_bytes(list_of_seq((i : Num) => crc_bits(8, (word(\{k} + i) : \{w})), 0)) == (NIL : \{lb})"),
    @simp.rewrite_tac(ths([@lists.thm("list_of_seq"), thm("words_bytes")])),
  )
  let prove_quarter = (start : Int, q_name : String) => {
    let mut acc = nil_th(start + 64)
    for step = 63; step >= 0; step = step - 1 {
      let k = start + step
      let n = 63 - step
      let off = tbl_off + 4 * k
      let b0 = crc32tab_data_0_bytes[off]
      let b1 = crc32tab_data_0_bytes[off + 1]
      let b2 = crc32tab_data_0_bytes[off + 2]
      let b3 = crc32tab_data_0_bytes[off + 3]
      let rest_tm = @equal.rhs(@kernel.concl(acc))
      let lt0 = @bool.eqt_elim(@calc_num.num_reduce_conv(tm("\{b0} < 256")))
      let lt1 = @bool.eqt_elim(@calc_num.num_reduce_conv(tm("\{b1} < 256")))
      let lt2 = @bool.eqt_elim(@calc_num.num_reduce_conv(tm("\{b2} < 256")))
      let lt3 = @bool.eqt_elim(@calc_num.num_reduce_conv(tm("\{b3} < 256")))
      let packed_eq = @calc_num.num_reduce_conv(
        tm("\{b0} + 256 * (\{b1} + 256 * (\{b2} + 256 * \{b3}))"),
      )
      let crc_eq = @kernel.trans(
        crc8_thms[k],
        @equal.ap_term(tm("(word : (Num) -> \{w})"), @equal.sym(packed_eq)),
      )
      let k1_pat = tm("\{k} + 1")
      let k1_eq = @calc_num.num_reduce_conv(k1_pat)
      let lhs_k1 = tm(
        "words_bytes(list_of_seq((i : Num) => crc_bits(8, (word((\{k} + 1) + i) : \{w})), \{n}))",
      )
      let lhs_eq = @equal.once_depth_conv(t => {
        if @basics.aconv(t, k1_pat) {
          k1_eq
        } else {
          raise Failure("skip")
        }
      })(lhs_k1)
      let acc_k1 = @kernel.trans(lhs_eq, acc)
      let inst = @bool.ispecl(
        @list.List([
          tm("\{k}"),
          tm("\{n}"),
          tm("\{b0}"),
          tm("\{b1}"),
          tm("\{b2}"),
          tm("\{b3}"),
          rest_tm,
        ]),
        bytes_step,
      )
      let raw = @bool.mp(
        inst,
        @bool.conj(lt0, @bool.conj(lt1, @bool.conj(lt2, @bool.conj(lt3, @bool.conj(crc_eq, acc_k1))))),
      )
      let n1_eq = @calc_num.num_reduce_conv(tm("\{n} + 1"))
      let lhs_raw_eq = @equal.rand_conv(@equal.rand_conv(_ => n1_eq))(
        @equal.lhs(@kernel.concl(raw)),
      )
      acc = @kernel.trans(@equal.sym(lhs_raw_eq), raw)
    }
    let eq_def = @kernel.trans(acc, @equal.sym(thm(q_name)))
    record(q_name + "_ok", eq_def, kind="lemma")
    eq_def
  }

  let q0_ok = prove_quarter(0, "crc32tab_q0_bytes")
  let q1_ok = prove_quarter(64, "crc32tab_q1_bytes")
  let q2_ok = prove_quarter(128, "crc32tab_q2_bytes")
  let q3_ok = prove_quarter(192, "crc32tab_q3_bytes")

  let hdr_ok = lemma(
    "crc32tab_hdr_bytes_ok",
    "serialise_i32((word(256) : \{w})) == crc32tab_hdr_bytes",
    seq([
      @simp.rewrite_tac(ths([thm("crc32tab_hdr_bytes")])),
      @tactics.mp_tac(
        @bool.ispecl(@list.List(["0", "1", "0", "0"].map(tm)), ser_bytes),
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.rewrite_tac(ths([])),
    ]),
  )

  let split_at = (k : Int, m : Int, n : Int) => {
    let th = @bool.ispecl(
      @list.List([
        tm("(i : Num) => crc_bits(8, (word(i) : \{w}))"),
        tm("\{k}"),
        tm("\{m}"),
        tm("\{n}"),
      ]),
      seq_add,
    )
    let th = @equal.conv_rule(@equal.top_depth_conv(@equal.beta_conv), th)
    @equal.conv_rule(@calc_num.num_reduce_conv, th)
  }
  let _ = lemma(
    "crc32tab_data_ok",
    "crc32tab_data_bytes == APPEND(serialise_i32((word(256) : \{w})), words_bytes(crc32tab_table0))",
    seq([
      @simp.rewrite_tac(
        ths([
          thm("crc32tab_data_bytes"),
          @equal.gsym(hdr_ok),
          @equal.gsym(q0_ok),
          @equal.gsym(q1_ok),
          @equal.gsym(q2_ok),
          @equal.gsym(q3_ok),
          thm("crc32tab_table0"),
        ]),
      ),
      @tactics.ap_term_tac,
      have(
        "list_of_seq((i : Num) => crc_bits(8, (word(i) : \{w})), 256) == list_of_seq((i : Num) => crc_bits(8, (word(0 + i) : \{w})), 256)",
        @simp.rewrite_tac(ths([@arith.thm("ADD_CLAUSES")])),
      ),
      @tactics.pop_assum(th => @simp.rewrite_tac(ths([th]))),
      @simp.rewrite_tac(
        ths([
          split_at(0, 64, 192),
          split_at(64, 64, 128),
          split_at(128, 64, 64),
          words_bytes_append,
        ]),
      ),
    ]),
  )
}

///|
/// Pure signed-word comparisons, byte/table load rules, and global-get rule.
fn prove_crc32tab_rules() -> Unit raise {
  let w = w32
  let lb = "List[\{w8}]"
  let i = (x : String) => "V_num(ConstInt32(\{x}))"
  let val_word = [@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]
  let ival_nonneg = (x : String) => have(
    "ival((\{x} : \{w})) == int_of_num(val(\{x}))",
    seq([
      @tactics.match_mp_tac(thm("crc32tab_ival_nonneg")),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "crc32tab_ival_nonneg",
    "∀ x : \{w}, val(x) < 2147483648 → ival(x) == int_of_num(val(x))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.rewrite_tac(ths([@words.thm("ival"), @words.thm("DIMINDEX_32")])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.rewrite_tac(ths([@int.thm("INT_OF_NUM_LT")])),
      have("!(2147483648 <= val((x : \{w})))", @int.asm_arith_tac),
      have("val((x : \{w})) < 2147483648", @int.asm_arith_tac),
      @simp.asm_rewrite_tac(ths([])),
    ]),
  )
  let rel = (name : String, op : String, num_op : String, ints : Array[String]) => lemma(
    name,
    "∀ x : \{w}, ∀ y : \{w}, val(x) < 2147483648 && val(y) < 2147483648 → (\{op}(x, y) == \{num_op})",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.rewrite_tac(ths([@words.thm(op), @words.thm("irelational2")])),
      ival_nonneg("x"),
      ival_nonneg("y"),
      @simp.asm_rewrite_tac(ths(ints.map(@int.thm))),
      @tactics.try_tac(@int.arith_tac),
    ]),
  )
  let _ = rel("crc32tab_ilt", "word_ilt", "(val(x) < val(y))", ["INT_OF_NUM_LT"])
  let _ = rel("crc32tab_ile", "word_ile", "(val(x) <= val(y))", ["INT_OF_NUM_LE"])
  let _ = rel("crc32tab_ige", "word_ige", "(val(y) <= val(x))", [
    "INT_OF_NUM_GE", "INT_OF_NUM_LE",
  ])
  let _ = lemma(
    "crc32tab_val_lt",
    "∀ n : Num, n < 4294967296 → val((word(n) : \{w})) == n",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.rewrite_tac(ths(val_word)),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.match_mp_tac(@arith.thm("MOD_LT")),
      @simp.asm_rewrite_tac(ths([])),
    ]),
  )
  let _ = lemma(
    "crc32tab_and_255",
    "∀ x : \{w}, val(word_and(x, word(255))) < 256",
    seq([
      @tactics.gen_tac,
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List([tm("(x : \{w})"), tm("(word(255) : \{w})")]),
          @bool.conjunct2(@words.thm("VAL_WORD_AND_LE")),
        ),
      ),
      @simp.rewrite_tac(ths(val_word)),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "crc32tab_jshl_2",
    "∀ x : \{w}, word_jshl(x, word(2)) == word_mul(x, word(4))",
    seq([
      @tactics.gen_tac,
      @simp.rewrite_tac(
        ths([
          @equal.gsym(@words.thm("VAL_EQ")),
          @words.thm("word_jshl"),
          @words.thm("VAL_WORD_SHL"),
          @words.thm("VAL_WORD_MUL"),
        ] + val_word),
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.rewrite_tac(ths([@arith.thm("MULT_SYM")])),
    ]),
  )
  let _ = lemma(
    "crc32tab_ones",
    "word_not((word(0) : \{w})) == word(4294967295)",
    crc32tab_blast_tac(),
  )
  let _ = lemma(
    "crc32tab_upd_snoc",
    "∀ c : \{w}, ∀ ys : \{lb}, ∀ b : \{w8}, crc_upd(c, APPEND(ys, [b])) == crc_byte(crc_upd(c, ys), b)",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(
        ths([@crc32.thm("crc_upd_append"), @crc32.thm("crc_upd")]),
      ),
    ]),
  )
  let _ = lemma(
    "crc32tab_split_next",
    "∀ bs : \{lb}, ∀ ys : \{lb}, ∀ zs : \{lb}, APPEND(ys, zs) == bs && LENGTH(ys) < LENGTH(bs) → APPEND(APPEND(ys, [EL(LENGTH(ys), bs)]), TL(zs)) == bs",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.struct_cases_tac(
        @bool.ispec(tm("(zs : \{lb})"), @lists.thm("list_CASES")),
      ),
      @simp.rewrite_tac(
        ths([
          @lists.thm("APPEND_NIL"),
          @lists.thm("LENGTH_APPEND"),
          @lists.thm("LENGTH"),
          @lists.thm("TL"),
        ]),
      ),
      @tactics.repeat_tac(@tactics.strip_tac),
      subst_vars(),
      @tactics.try_tac(solve(@int.asm_arith_tac)),
      @simp.rewrite_tac(
        ths([
          @lists.thm("EL_APPEND"),
          @int.arith_rule(tm("∀ n : Num, !(n < n)")),
          @arith.thm("SUB_REFL"),
          @lists.thm("EL"),
          @lists.thm("HD"),
          @equal.gsym(@lists.thm("APPEND_ASSOC")),
          @lists.thm("APPEND"),
        ]),
      ),
    ]),
  )

  // Rule for `global.get 0` when the state's GProp records
  // `0 < LENGTH(gs) && EL(0, gs) == V_num(ConstInt32(t))`.
  let g_state = (q : String) => "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => 0 < LENGTH(gs) && EL(0, gs) == \{i("(t : \{w})")} && \{q}"
  let g_base = @bool.ispecl(
    @list.List([
      tm("st((v : List[Value]), (l : List[Value]), \{g_state("(Q : \{rty})(gs, ms, h)")})"),
      tm("0"),
    ]),
    thm("sl_global_get"),
  )
  guard @basics.strip_comb(@kernel.concl(g_base)).1.to_array() is [gb_p, _, gb_q] else {
    raise Failure("st_crc32tab_global_get")
  }
  let _ = lemma(
    "st_crc32tab_global_get",
    "∀ v : List[Value], ∀ l : List[Value], ∀ t : \{w}, ∀ Q : \{rty}, sl_triple(st(v, l, \{g_state("Q(gs, ms, h)")}), [Global_get(0)], st(APPEND(v, [\{i("t")}]), l, \{g_state("Q(gs, ms, h)")}))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.match_mp_tac(thm("sl_conseq")),
      @tactics.exists_tac(gb_p),
      @tactics.exists_tac(gb_q),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          solve(@tactics.accept_tac(g_base)),
          solve(
            seq([
              @tactics.repeat_tac(@tactics.gen_tac),
              @simp.rewrite_tac(ths([thm("st")])),
              @tactics.repeat_tac(@tactics.strip_tac),
              subst_vars(),
              @simp.asm_rewrite_tac(ths([])),
            ]),
          ),
        ]),
      ),
    ]),
  )

  // Rule for `i32.load8_u` on `P + J` with `pts(val(P), bs)` at front.
  let b_rws = [
    thm("st"),
    thm("star_pure_r"),
    @class.thm("ETA_AX"),
    thm("pts_split"),
    @lists.thm("LENGTH_APPEND"),
    @lists.thm("LENGTH"),
    @lists.thm("APPEND"),
    @arith.thm("ADD_0"),
    thm("star_assoc"),
    thm("star_comm"),
    thm("star_left_comm"),
  ]
  let b_at = "val(word_add((P : \{w}), (J : \{w}))) == val(P) + LENGTH((ys : \{lb}))"
  let b_frame = "(vs0 : List[Value]) => (ls : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => vs0 == (v : List[Value]) && ls == (l : List[Value]) && 0 < LENGTH(gs) && EL(0, gs) == \{i("(t : \{w})")} && star(pts(val((P : \{w})), (ys : \{lb})), star(pts(val(P) + LENGTH(ys) + 1, (zs : \{lb})), (fp : \{rty})(gs, ms)), h)"
  let b_one = "APPEND(ys, APPEND([b], zs))"
  let b_base = @bool.ispecl(
    @list.List(
      [
        b_frame, "word_add((P : \{w}), (J : \{w}))", "(al : Num)", "0", "Tp_i8", "U",
        "[(b : \{w8})]",
      ].map(tm),
    ),
    thm("sl_load_packed_i32"),
  )
  guard @basics.strip_comb(@basics.dest_imp(@kernel.concl(b_base)).1).1.to_array() is [bb_p, _, bb_q] else {
    raise Failure("st_crc32tab_byte_load_split")
  }
  let b_ent = (at : @kernel.Thm) => seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @simp.rewrite_tac(ths([thm("st"), thm("star_pure_r"), @class.thm("ETA_AX")])),
    @tactics.repeat_tac(@tactics.strip_tac),
    subst_vars(),
    @tactics.try_tac(@tactics.exists_tac(tm("(v : List[Value])"))),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths(b_rws + [at]))),
    @tactics.rule_assum_tac(th => @equal.conv_rule(@calc_num.num_reduce_conv, th)),
    @simp.rewrite_tac(ths(b_rws + [at])),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
    @simp.asm_rewrite_tac(ths(b_rws + [at])),
  ])
  let _ = lemma(
    "st_crc32tab_byte_load_split",
    "∀ v : List[Value], ∀ l : List[Value], ∀ t : \{w}, ∀ P : \{w}, ∀ fp : \{rty}, ∀ J : \{w}, ∀ al : Num, ∀ ys : \{lb}, ∀ zs : \{lb}, ∀ b : \{w8}, \{b_at} → sl_triple(st(APPEND(v, [\{i("word_add(P, J)")}]), l, \{g_state("star(pts(val(P), \{b_one}), fp(gs, ms), h)")}), [Load(T_i32, SOME((Tp_i8, U)), al, 0)], st(APPEND(v, [\{i("deserialise_i32(sign_extend(U, 4, [b]))")}]), l, \{g_state("star(pts(val(P), \{b_one}), fp(gs, ms), h)")}))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.match_mp_tac(thm("sl_conseq")),
      @tactics.exists_tac(bb_p),
      @tactics.exists_tac(bb_q),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          solve(
            seq([
              @tactics.match_mp_tac(b_base),
              @simp.rewrite_tac(ths([@lists.thm("LENGTH"), @wasm.thm("tp_num_length")])),
              @tactics.conv_tac(@calc_num.num_reduce_conv),
            ]),
          ),
          solve(b_ent(@kernel.assume_rule(tm(b_at)))),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "st_crc32tab_byte_load",
    "∀ v : List[Value], ∀ l : List[Value], ∀ t : \{w}, ∀ P : \{w}, ∀ bs : \{lb}, ∀ fp : \{rty}, ∀ J : \{w}, ∀ al : Num, val(P) + LENGTH(bs) <= 4294967296 && val(J) < LENGTH(bs) → sl_triple(st(APPEND(v, [\{i("word_add(P, J)")}]), l, \{g_state("star(pts(val(P), bs), fp(gs, ms), h)")}), [Load(T_i32, SOME((Tp_i8, U)), al, 0)], st(APPEND(v, [\{i("word_zx(EL(val(J), bs))")}]), l, \{g_state("star(pts(val(P), bs), fp(gs, ms), h)")}))",
    seq([
      @simp.rewrite_tac(ths([@equal.gsym(thm("deserialise_byte"))])),
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.mp_tac(
        @bool.ispecl(@list.List([tm("(bs : \{lb})"), tm("val((J : \{w}))")]), thm("split1")),
      ),
      @simp.asm_rewrite_tac(ths([])),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @logic.use_eqs(t => @logic.eq_of(t, "EL")),
      @logic.subst_only("bs"),
      @tactics.match_mp_tac(thm("st_crc32tab_byte_load_split")),
      @tactics.rule_assum_tac(
        @simp.rewrite_rule(ths([@lists.thm("LENGTH_APPEND"), @lists.thm("LENGTH")])),
      ),
      @tactics.first_assum(th => if @logic.eq_of(@kernel.concl(th), "LENGTH") {
        @simp.rewrite_tac(ths([th]))
      } else {
        @tactics.no_tac
      }),
      @tactics.match_mp_tac(thm("data_addr")),
      @tactics.exists_tac(tm("LENGTH((ys : \{lb})) + 1")),
      @int.asm_arith_tac,
    ]),
  )

  // Rule for `i32.load` from the embedded table at `t + (J << 2)`:
  // returns `crc_bits(8, J)` directly when `val(J) < 256`.
  let fp_g = g_state("(fp : \{rty})(gs, ms, h)")
  let arr_inst = @bool.ispecl(
    @list.List(
      [
        "(v : List[Value])",
        "(l : List[Value])",
        "(t : \{w})",
        "crc32tab_table0",
        fp_g,
        "(J : \{w})",
        "(al : Num)",
      ].map(tm),
    ),
    thm("st_arr_load_at"),
  )
  guard @basics.strip_comb(@basics.dest_imp(@kernel.concl(arr_inst)).1).1.to_array() is [ap, _, aq] else {
    raise Failure("st_crc32tab_table_load")
  }
  let _ = lemma(
    "st_crc32tab_table_load",
    "∀ v : List[Value], ∀ l : List[Value], ∀ t : \{w}, ∀ fp : \{rty}, ∀ J : \{w}, ∀ al : Num, val(t) + 1024 < 4294967296 && val(J) < 256 → sl_triple(st(APPEND(v, [\{i("word_add(t, word_jshl(J, word(2)))")}]), l, \{g_state("star(arr(val(t), crc32tab_table0), fp(gs, ms), h)")}), [Load(T_i32, NONE, al, 0)], st(APPEND(v, [\{i("crc_bits(8, J)")}]), l, \{g_state("star(arr(val(t), crc32tab_table0), fp(gs, ms), h)")}))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.rewrite_tac(ths([thm("crc32tab_jshl_2")])),
      have(
        "crc_bits(8, (J : \{w})) == EL(val(J), crc32tab_table0)",
        seq([
          @tactics.mp_tac(@bool.spec(tm("(J : \{w})"), thm("crc32tab_table0_el"))),
          @simp.asm_rewrite_tac(ths([])),
          @tactics.disch_then(th => @tactics.accept_tac(@equal.sym(th))),
        ]),
      ),
      @tactics.pop_assum(th => @simp.rewrite_tac(ths([th]))),
      @tactics.match_mp_tac(thm("sl_conseq")),
      @tactics.exists_tac(ap),
      @tactics.exists_tac(aq),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          solve(
            seq([
              @tactics.match_mp_tac(arr_inst),
              @simp.rewrite_tac(ths([thm("crc32tab_table0_length")])),
              @int.asm_arith_tac,
            ]),
          ),
          solve(
            seq([
              @tactics.repeat_tac(@tactics.gen_tac),
              @simp.rewrite_tac(ths([thm("st"), thm("star_pure_r"), @class.thm("ETA_AX")])),
              @tactics.repeat_tac(@tactics.strip_tac),
              @simp.asm_rewrite_tac(ths([])),
            ]),
          ),
        ]),
      ),
    ]),
  )
}

///|
fn crc32tab_locals(n : Int, bound : Map[Int, String], scratch~ : String = "s") -> String {
  let slots = []
  for k in 0..<n {
    match bound.get(k) {
      Some(expr) => slots.push(expr)
      None => slots.push("\{scratch}(\{k})")
    }
  }
  "[" + slots.join(", ") + "]"
}

///|
fn crc32tab_scratch_fn(start : Int, vals : Array[String]) -> String {
  let mut body = vals[vals.length() - 1]
  for idx = vals.length() - 2; idx >= 0; idx = idx - 1 {
    body = "if k == \{start + idx} { \{vals[idx]} } else { \{body} }"
  }
  "(k : Num) => \{body}"
}

///|
fn prove_crc32tab_module() -> Unit raise {
  let w = w32
  let lb = "List[\{w8}]"
  let i = (x : String) => "V_num(ConstInt32(\{x}))"
  let z = i("word(0)")
  let i32 = "T_num(T_i32)"

  let len_code = program(
    "crc32tab_array_length_code",
    @term_syntax.print_term(@wasm.code_of_wat(crc32tab_func_0_wat)),
  )
  let range_code = program(
    "crc32tab_check_range_code",
    @term_syntax.print_term(@wasm.code_of_wat(crc32tab_func_1_wat)),
  )
  let crc_code = program(
    "crc32tab_code",
    @term_syntax.print_term(@wasm.code_of_wat(crc32tab_func_2_wat)),
  )

  let p_len = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => args == [\{i("(p : \{w})")}] && star(pts(val(word_sub(p, word(4))), serialise_i32((n : \{w}))), (R : \{rty})(gs, ms), h)"
  let q_len = "(res : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => res == [\{i("(n : \{w})")}] && star(pts(val(word_sub((p : \{w}), word(4))), serialise_i32(n)), (R : \{rty})(gs, ms), h)"
  let p_range = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => args == [\{i("(idx : \{w})")}, \{i("(lo : \{w})")}, \{i("(hi : \{w})")}] && word_ige(idx, lo) && word_ile(idx, hi) && (R : \{rty})(gs, ms, h)"
  let q_range = "(res : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => res == NIL && (R : \{rty})(gs, ms, h)"

  // Heap region: input Bytes at `p` (header at `p - 4`), embedded table at `t` (header 256 at `t - 4`),
  // plus global 0 holding `t`.
  let g_cond = (t : String) => "0 < LENGTH(gs) && EL(0, gs) == \{i(t)}"
  let pts_bs = (p : String, bs : String) => "pts(val(\{p}), \{bs})"
  let pts_bs_hdr = (p : String, bs : String) => "pts(val(word_sub(\{p}, word(4))), serialise_i32(word(LENGTH(\{bs}))))"
  let arr_tbl = (t : String) => "arr(val(\{t}), crc32tab_table0)"
  let pts_tbl_hdr = (t : String) => "pts(val(word_sub(\{t}, word(4))), serialise_i32((word(256) : \{w})))"

  let full_heap = (t : String, p : String, bs : String, fp : String) =>
    "star(\{pts_bs(p, bs)}, star(\{pts_bs_hdr(p, bs)}, star(\{arr_tbl(t)}, star(\{pts_tbl_hdr(t)}, \{fp}(gs, ms)))))"
  let full_mem = (t : String, p : String, bs : String, fp : String, h : String) =>
    "\{g_cond(t)} && \{full_heap(t, p, bs, fp)}(\{h})"
  let m = (h : String) => full_mem("(t : \{w})", "(p : \{w})", "(bs : \{lb})", "(fp : \{rty})", h)

  let p_crc = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => args == [\{i("(p : \{w})")}] && val((t : \{w})) + 1024 < 4294967296 && val(p) + LENGTH((bs : \{lb})) <= 4294967296 && LENGTH(bs) < 2147483648 && \{m("h")}"
  let q_crc = "(res : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => res == [\{i("crc32((bs : \{lb}))")}] && \{m("h")}"

  def(
    "crc32tab_spec",
    "crc32tab_spec((inst : Inst), (a : Num), (P : \{fprop}), (Q : \{fprop})) == (" +
    "(a == sfunc_ind(inst, 0) && (∃ p : \{w}, ∃ n : \{w}, ∃ R : \{rty}, P == (\{p_len}) && Q == (\{q_len}))) || " +
    "(a == sfunc_ind(inst, 1) && (∃ idx : \{w}, ∃ lo : \{w}, ∃ hi : \{w}, ∃ R : \{rty}, P == (\{p_range}) && Q == (\{q_range}))) || " +
    "(a == sfunc_ind(inst, 2) && (∃ t : \{w}, ∃ p : \{w}, ∃ bs : \{lb}, ∃ fp : \{rty}, P == (\{p_crc}) && Q == (\{q_crc}))))",
  )

  let spec_case = (name : String, idx : Int, vars : Array[String], p : String, q : String, disj : Array[@tactics.Tactic]) => lemma(
    name,
    "∀ inst : Inst, " +
    vars.map(v => "∀ \{v}, ").join("") +
    "crc32tab_spec(inst, sfunc_ind(inst, \{idx}), \{p}, \{q})",
    seq(
      [
        @tactics.repeat_tac(@tactics.gen_tac),
        @simp.rewrite_tac(ths([thm("crc32tab_spec")])),
      ] +
      disj +
      vars.map(v => @tactics.exists_tac(tm("(" + v + ")"))) +
      [@simp.rewrite_tac(ths([]))],
    ),
  )
  let len_call = spec_case("crc32tab_len_call", 0, ["p : \{w}", "n : \{w}", "R : \{rty}"], p_len, q_len, [@tactics.disj1_tac])
  let range_call = spec_case("crc32tab_range_call", 1, ["idx : \{w}", "lo : \{w}", "hi : \{w}", "R : \{rty}"], p_range, q_range, [@tactics.disj2_tac, @tactics.disj1_tac])
  let crc_call = spec_case("crc32tab_crc_call", 2, ["t : \{w}", "p : \{w}", "bs : \{lb}", "fp : \{rty}"], p_crc, q_crc, [@tactics.disj2_tac, @tactics.disj2_tac])

  // 0: array_length(p)
  let pb0 = body_pre("(\{p_len})", "args", "NIL")
  let qb0 = body_post("(\{q_len})")
  let len_body = sym_prove(
    "crc32tab_array_length_body",
    "∀ fs : List[Cl], ∀ tabs : List[(Tab_t, List[V_ref])], ∀ inst : Inst, ∀ p : \{w}, ∀ n : \{w}, ∀ R : \{rty}, ∀ args : List[Value], sl_triple_g(crc32tab_spec(inst), fs, tabs, inst, \{qb0}, \{pb0}, \{len_code}, \{qb0}, [\{qb0}])",
    [],
    [],
    rules=["st_const", "st_binop", "st_local_get", "st_cell_load"],
    kind="lemma",
  )

  // 1: check_range(idx, lo, hi)
  let pb1 = body_pre("(\{p_range})", "args", "NIL")
  let qb1 = body_post("(\{q_range})")
  let range_body = sym_prove(
    "crc32tab_check_range_body",
    "∀ fs : List[Cl], ∀ tabs : List[(Tab_t, List[V_ref])], ∀ inst : Inst, ∀ idx : \{w}, ∀ lo : \{w}, ∀ hi : \{w}, ∀ R : \{rty}, ∀ args : List[Value], sl_triple_g(crc32tab_spec(inst), fs, tabs, inst, \{qb1}, \{pb1}, \{range_code}, \{qb1}, [\{qb1}])",
    [],
    [],
    rules=["st_local_get", "st_relop"],
    kind="lemma",
  )

  // 2: crc32(p) with 1 parameterized loop and global 0 = table pointer
  let zeros18 = "[" + Array::make(18, z).join(", ") + "]"
  let pb2 = body_pre("(\{p_crc})", "args", zeros18)
  let qb2 = body_post("(\{q_crc})")
  let loop_ty = "EL(2, inst_types(inst)) == Tf([\{i32}, \{i32}], [\{i32}])"
  let iw = "(word(LENGTH((ys : \{lb}))) : \{w})"
  let c0 = "crc_upd((word(4294967295) : \{w}), (ys : \{lb}))"
  let nw = "(word(LENGTH((bs : \{lb}))) : \{w})"
  let bb = "EL(val(\{iw}), (bs : \{lb}))"
  let bw = "(word_zx(\{bb}) : \{w})"
  let idx_expr = "word_and(word_xor(\{c0}, \{bw}), word(255))"
  let bb_num = "EL(LENGTH((ys : \{lb})), (bs : \{lb}))"
  let bw_num = "(word_zx(\{bb_num}) : \{w})"
  let idx_num = "word_and(word_xor(\{c0}, \{bw_num}), word(255))"
  let t_load_num = "crc_bits(8, \{idx_num})"

  let inv = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "∃ ys : \{lb}, ∃ zs : \{lb}, ∃ s : (Num) -> Value, " +
    "vs == [\{i("(word(LENGTH(ys)) : \{w})")}, \{i("crc_upd((word(4294967295) : \{w}), ys)")}] && " +
    "lc == \{crc32tab_locals(19, { 0: i("(p : \{w})") })} && " +
    "APPEND(ys, zs) == (bs : \{lb}) && \{m("h")}"

  // Helper GProps for each of the 5 calls inside the loop body:
  let r_after_bs_hdr = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => \{g_cond("(t : \{w})")} && star(\{pts_bs("(p : \{w})", "(bs : \{lb})")}, star(\{arr_tbl("(t : \{w})")}, star(\{pts_tbl_hdr("(t : \{w})")}, (fp : \{rty})(gs, ms))), h)"
  let r_bs_first = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => \{g_cond("(t : \{w})")} && star(\{pts_bs("(p : \{w})", "(bs : \{lb})")}, star(\{pts_bs_hdr("(p : \{w})", "(bs : \{lb})")}, star(\{arr_tbl("(t : \{w})")}, star(\{pts_tbl_hdr("(t : \{w})")}, (fp : \{rty})(gs, ms)))), h)"
  let r_after_tbl_hdr = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => \{g_cond("(t : \{w})")} && star(\{arr_tbl("(t : \{w})")}, star(\{pts_bs("(p : \{w})", "(bs : \{lb})")}, star(\{pts_bs_hdr("(p : \{w})", "(bs : \{lb})")}, (fp : \{rty})(gs, ms))), h)"
  let r_tbl_first = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => \{g_cond("(t : \{w})")} && star(\{arr_tbl("(t : \{w})")}, star(\{pts_tbl_hdr("(t : \{w})")}, star(\{pts_bs("(p : \{w})", "(bs : \{lb})")}, star(\{pts_bs_hdr("(p : \{w})", "(bs : \{lb})")}, (fp : \{rty})(gs, ms)))), h)"

  // Normalize any `star` permutation + pure global condition in one tactic.
  let heap_norm_rws = [
    thm("star_pure_r"),
    @class.thm("ETA_AX"),
    thm("star_assoc"),
    thm("star_comm"),
    thm("star_left_comm"),
  ]
  let star_rearrange = seq([
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("star_pure_r"), @class.thm("ETA_AX")]))),
    @tactics.repeat_tac(@tactics.strip_tac),
    @simp.rewrite_tac(ths([thm("star_pure_r"), @class.thm("ETA_AX")])),
    @simp.asm_rewrite_tac(ths([])),
    @tactics.try_tac(
      seq([
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths(heap_norm_rws))),
        @simp.rewrite_tac(ths(heap_norm_rws)),
        @simp.asm_rewrite_tac(ths([])),
      ]),
    ),
  ])

  let len_split = have(
    "LENGTH((ys : \{lb})) + LENGTH((zs : \{lb})) == LENGTH((bs : \{lb}))",
    seq([
      @tactics.first_assum(th =>
        if @basics.aconv(@kernel.concl(th), tm("APPEND((ys : \{lb}), (zs : \{lb})) == (bs : \{lb})")) {
          @tactics.mp_tac(@equal.ap_term(tm("(LENGTH : (\{lb}) -> Num)"), th))
        } else {
          @tactics.no_tac
        }
      ),
      @simp.rewrite_tac(ths([@lists.thm("LENGTH_APPEND")])),
    ]),
  )
  let val_ys_bs = seq([
    len_split,
    have(
      "val((\{iw} : \{w})) == LENGTH((ys : \{lb}))",
      seq([@tactics.match_mp_tac(thm("crc32tab_val_lt")), @int.asm_arith_tac]),
    ),
    have(
      "val((\{nw} : \{w})) == LENGTH((bs : \{lb}))",
      seq([@tactics.match_mp_tac(thm("crc32tab_val_lt")), @int.asm_arith_tac]),
    ),
  ])
  let ys_lt_bs = seq([
    val_ys_bs,
    have(
      "LENGTH((ys : \{lb})) < LENGTH((bs : \{lb}))",
      seq([
        @tactics.mp_tac(@bool.ispecl(@list.List([tm(iw), tm(nw)]), thm("crc32tab_ilt"))),
        @simp.asm_rewrite_tac(ths([])),
        @int.asm_arith_tac,
      ]),
    ),
  ])

  let crc_body = sym_prove(
    "crc32tab_body",
    "∀ fs : List[Cl], ∀ tabs : List[(Tab_t, List[V_ref])], ∀ inst : Inst, ∀ t : \{w}, ∀ p : \{w}, ∀ bs : \{lb}, ∀ fp : \{rty}, ∀ args : List[Value], \{loop_ty} → sl_triple_g(crc32tab_spec(inst), fs, tabs, inst, \{qb2}, \{pb2}, \{crc_code}, \{qb2}, [\{qb2}])",
    [inv],
    [
      // VC 1: loop entry (ys = NIL, zs = bs, all 18 scratch locals = 0)
      seq([
        @tactics.exists_tac(tm("(NIL : \{lb})")),
        @tactics.exists_tac(tm("(bs : \{lb})")),
        @tactics.exists_tac(tm("(k : Num) => \{z}")),
        @tactics.conv_tac(@equal.top_depth_conv(@equal.beta_conv)),
        @simp.rewrite_tac(
          ths([@lists.thm("LENGTH"), @lists.thm("APPEND"), @crc32.thm("crc_upd")]),
        ),
      ]),
      // VC 2: first `call 0` (array_length(p)) heap rearrangement
      star_rearrange,
      // VC 3: in-loop `call 1` (check_range(i, 0, len - 1)) precondition
      seq([
        ys_lt_bs,
        have(
          "val(word_sub((\{nw} : \{w}), word(1))) == LENGTH((bs : \{lb})) - 1",
          seq([
            @simp.rewrite_tac(ths([@words.thm("VAL_WORD_SUB_CASES"), @words.thm("VAL_WORD_1")])),
            @simp.asm_rewrite_tac(ths([])),
            have("1 <= LENGTH((bs : \{lb}))", @int.asm_arith_tac),
            @simp.asm_rewrite_tac(ths([])),
          ]),
        ),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            seq([
              have(
                "word_ige((\{iw} : \{w}), word(0)) == (val((word(0) : \{w})) <= val((\{iw} : \{w})))",
                seq([
                  @tactics.match_mp_tac(thm("crc32tab_ige")),
                  @simp.rewrite_tac(ths([@words.thm("VAL_WORD_0")])),
                  @int.asm_arith_tac,
                ]),
              ),
              @simp.asm_rewrite_tac(ths([@words.thm("VAL_WORD_0")])),
              @int.asm_arith_tac,
            ]),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                seq([
                  have(
                    "word_ile((\{iw} : \{w}), word_sub((\{nw} : \{w}), word(1))) == (val((\{iw} : \{w})) <= val(word_sub((\{nw} : \{w}), word(1))))",
                    seq([@tactics.match_mp_tac(thm("crc32tab_ile")), @int.asm_arith_tac]),
                  ),
                  @simp.asm_rewrite_tac(ths([])),
                  @int.asm_arith_tac,
                ]),
                star_rearrange,
              ]),
            ),
          ]),
        ),
      ]),
      // VC 4: in-loop `i32.load8_u` bounds side condition
      seq([ys_lt_bs, @int.asm_arith_tac]),
      // VC 5: in-loop `call 0` (array_length(t)) heap rearrangement
      star_rearrange,
      // VC 6: in-loop `call 1` (check_range(idx, 0, 256 - 1)) precondition
      seq([
        have(
          "val(\{idx_expr}) < 256",
          @tactics.match_accept_tac(thm("crc32tab_and_255")),
        ),
        have(
          "val(word_sub((word(256) : \{w}), word(1))) == 255",
          seq([
            @simp.rewrite_tac(
              ths([
                @words.thm("VAL_WORD_SUB_CASES"),
                @words.thm("VAL_WORD_1"),
                @words.thm("VAL_WORD"),
                @words.thm("DIMINDEX_32"),
              ]),
            ),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
          ]),
        ),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            seq([
              have(
                "word_ige(\{idx_expr}, word(0)) == (val((word(0) : \{w})) <= val(\{idx_expr}))",
                seq([
                  @tactics.match_mp_tac(thm("crc32tab_ige")),
                  @simp.rewrite_tac(ths([@words.thm("VAL_WORD_0")])),
                  @int.asm_arith_tac,
                ]),
              ),
              @simp.asm_rewrite_tac(ths([@words.thm("VAL_WORD_0")])),
              @int.asm_arith_tac,
            ]),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                seq([
                  have(
                    "word_ile(\{idx_expr}, word_sub((word(256) : \{w}), word(1))) == (val(\{idx_expr}) <= val(word_sub((word(256) : \{w}), word(1))))",
                    seq([@tactics.match_mp_tac(thm("crc32tab_ile")), @int.asm_arith_tac]),
                  ),
                  @simp.asm_rewrite_tac(ths([])),
                  @int.asm_arith_tac,
                ]),
                star_rearrange,
              ]),
            ),
          ]),
        ),
      ]),
      // VC 7: in-loop `i32.load` table bounds side condition
      seq([
        have(
          "val(\{idx_expr}) < 256",
          @tactics.match_accept_tac(thm("crc32tab_and_255")),
        ),
        @int.asm_arith_tac,
      ]),
      // VC 8: `br 1` back-edge (ys' = ys ++ [bs[i]], zs' = TL(zs), c' = crc_byte(c, bs[i]))
      seq([
        ys_lt_bs,
        @simp.asm_rewrite_tac(ths([])),
        @tactics.exists_tac(tm("APPEND((ys : \{lb}), [\{bb_num}])")),
        @tactics.exists_tac(tm("TL((zs : \{lb}))")),
        @tactics.exists_tac(
          tm(
            crc32tab_scratch_fn(1, [
              i(iw),
              i(c0),
              i(idx_num),
              i(bw_num),
              i(nw),
              i("word_add(\{iw}, word(1))"),
              i("word_xor(\{t_load_num}, word_jushr(\{c0}, word(8)))"),
              i(t_load_num),
              i("word_jushr(\{c0}, word(8))"),
              i("(t : \{w})"),
              i(idx_num),
              i("word_xor(\{c0}, \{bw_num})"),
              i(bw_num),
              i(bw_num),
              i("(t : \{w})"),
              i(idx_num),
              i("(p : \{w})"),
              i(iw),
            ]),
          ),
        ),
        @tactics.conv_tac(@equal.top_depth_conv(@equal.beta_conv)),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @simp.rewrite_tac(
          ths([
            @lists.thm("LENGTH_APPEND"),
            @lists.thm("LENGTH"),
            @int.arith_rule(tm("SUC(0) == 1")),
            @words.thm("WORD_ADD"),
            thm("crc32tab_upd_snoc"),
            @crc32.thm("crc_byte_table"),
          ]),
        ),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            seq([
              @tactics.match_mp_tac(thm("crc32tab_split_next")),
              @simp.asm_rewrite_tac(ths([])),
            ]),
            star_rearrange,
          ]),
        ),
      ]),
      // VC 9: loop exit (`!(i <_s len)`) -> `c ^ 0xFFFFFFFF == crc32(bs)`
      seq([
        val_ys_bs,
        have(
          "LENGTH((ys : \{lb})) == LENGTH((bs : \{lb}))",
          seq([
            @tactics.mp_tac(@bool.ispecl(@list.List([tm(iw), tm(nw)]), thm("crc32tab_ilt"))),
            @simp.asm_rewrite_tac(ths([])),
            @int.asm_arith_tac,
          ]),
        ),
        have(
          "(zs : \{lb}) == NIL",
          seq([
            @simp.rewrite_tac(ths([@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))])),
            @int.asm_arith_tac,
          ]),
        ),
        have(
          "(ys : \{lb}) == (bs : \{lb})",
          @meson.asm_meson_tac(ths([@lists.thm("APPEND_NIL")])),
        ),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            @simp.asm_rewrite_tac(
              ths([@crc32.thm("crc32"), @crc32.thm("xor_ones"), thm("crc32tab_ones")]),
            ),
            star_rearrange,
          ]),
        ),
      ]),
    ],
    specs=[len_call, range_call],
    calls=[
      (0, ["(inst : Inst)", "(p : \{w})", nw, r_after_bs_hdr]),
      (0, ["(inst : Inst)", "(p : \{w})", nw, r_after_bs_hdr]),
      (1, ["(inst : Inst)", iw, "(word(0) : \{w})", "word_sub(\{nw}, word(1))", r_bs_first]),
      (0, ["(inst : Inst)", "(t : \{w})", "(word(256) : \{w})", r_after_tbl_hdr]),
      (1, ["(inst : Inst)", idx_expr, "(word(0) : \{w})", "word_sub((word(256) : \{w}), word(1))", r_tbl_first]),
    ],
    rules=[
      "st_const", "st_binop", "st_relop", "st_local_get", "st_local_set", "st_local_tee",
      "st_crc32tab_global_get", "st_crc32tab_byte_load", "st_crc32tab_table_load",
    ],
    kind="lemma",
  )

  // 3. Combine all 3 verified function bodies via sl_funs_g
  let tf0 = "Tf([\{i32}], [\{i32}])"
  let tf1 = "Tf([\{i32}, \{i32}, \{i32}], (NIL : List[Valtype]))"
  let tf2 = "Tf([\{i32}], [\{i32}])"
  let locals18_tys = "[" + Array::make(18, i32).join(", ") + "]"
  let natives =
    "EL(sfunc_ind(inst, 0), fs) == Func_native(inst, \{tf0}, (NIL : List[Valtype]), \{len_code}) && " +
    "EL(sfunc_ind(inst, 1), fs) == Func_native(inst, \{tf1}, (NIL : List[Valtype]), \{range_code}) && " +
    "EL(sfunc_ind(inst, 2), fs) == Func_native(inst, \{tf2}, \{locals18_tys}, \{crc_code})"

  let zeros_rws = [
    @wasm.thm("n_zeros"),
    @lists.thm("MAP"),
    @wasm.thm("bitzero"),
    @wasm.thm("bitzero_num"),
    @wasm.thm("those"),
    @wasm.thm("map_option"),
  ]
  let witnesses = (t1 : String, t2 : String, ts : String, code : String, zs : String) =>
    seq([t1, t2, ts, code, zs].map(t => @tactics.exists_tac(tm(t))))
  let parts = (body : @kernel.Thm, vars : Array[String], has_ty : Bool) =>
    seq([
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          solve(@tactics.first_assum(th => @tactics.accept_tac(th))),
          solve(
            seq([
              @tactics.x_gen_tac(tm("(args : List[Value])")),
              if has_ty {
                seq([
                  @tactics.match_mp_tac(
                    @bool.ispecl(
                      @list.List(
                        (["(fs : List[Cl])", "(tabs : List[(Tab_t, List[V_ref])])", "(inst : Inst)"] + vars + ["(args : List[Value])"]).map(tm),
                      ),
                      body,
                    ),
                  ),
                  @tactics.first_assum(th => @tactics.accept_tac(th)),
                ])
              } else {
                @tactics.accept_tac(
                  @bool.ispecl(
                    @list.List(
                      (["(fs : List[Cl])", "(tabs : List[(Tab_t, List[V_ref])])", "(inst : Inst)"] + vars + ["(args : List[Value])"]).map(tm),
                    ),
                    body,
                  ),
                )
              },
            ]),
          ),
          solve(
            seq([
              @simp.rewrite_tac(ths(zeros_rws)),
              @tactics.repeat_tac(
                seq([
                  @tactics.conv_tac(@equal.changed_conv(@equal.top_depth_conv(x => @ind_types.match_conv(x)))),
                  @simp.rewrite_tac(ths(zeros_rws)),
                ]),
              ),
            ]),
          ),
          solve(
            seq([
              @tactics.repeat_tac(@tactics.gen_tac),
              @simp.rewrite_tac(ths([])),
              @tactics.repeat_tac(@tactics.strip_tac),
              @simp.asm_rewrite_tac(ths([@lists.thm("LENGTH")])),
            ]),
          ),
        ]),
      ),
    ])

  let specs_th = lemma(
    "crc32tab_module_specs",
    "∀ fs : List[Cl], ∀ tabs : List[(Tab_t, List[V_ref])], ∀ inst : Inst, \{natives} && \{loop_ty} → (∀ n : Num, specs_ok(n, crc32tab_spec(inst), fs, tabs, inst))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.match_mp_tac(thm("sl_funs_g")),
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(ths([thm("crc32tab_spec")])),
      @tactics.thenl(
        @tactics.repeat_tac(@tactics.strip_tac),
        @list.List([
          seq([
            subst_vars(),
            witnesses("[\{i32}]", "[\{i32}]", "(NIL : List[Valtype])", len_code, "(NIL : List[Value])"),
            parts(len_body, ["(p : \{w})", "(n : \{w})", "(R : \{rty})"], false),
          ]),
          seq([
            subst_vars(),
            witnesses("[\{i32}, \{i32}, \{i32}]", "(NIL : List[Valtype])", "(NIL : List[Valtype])", range_code, "(NIL : List[Value])"),
            parts(range_body, ["(idx : \{w})", "(lo : \{w})", "(hi : \{w})", "(R : \{rty})"], false),
          ]),
          seq([
            subst_vars(),
            witnesses("[\{i32}]", "[\{i32}]", locals18_tys, crc_code, zeros18),
            parts(crc_body, ["(t : \{w})", "(p : \{w})", "(bs : \{lb})", "(fp : \{rty})"], true),
          ]),
        ]),
      ),
    ]),
  )

  // 4. Module triple for calling exported `crc32` (`call 2`)
  let pre_m = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => vs == APPEND(vs0, [\{i("p")}]) && lc == lc0 && \{full_mem("t", "p", "bs", "fp", "h")}"
  let post_m = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => vs == APPEND(vs0, [\{i("crc32(bs)")}]) && lc == lc0 && \{full_mem("t", "p", "bs", "fp", "h")}"
  let simple = seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @simp.rewrite_tac(ths([])),
    @tactics.repeat_tac(@tactics.strip_tac),
    subst_vars(),
    @tactics.try_tac(@tactics.exists_tac(tm("[\{i("(p : \{w})")}]"))),
    @tactics.try_tac(@tactics.exists_tac(tm("[\{i("crc32((bs : \{lb}))")}]"))),
    @simp.asm_rewrite_tac(ths([])),
  ])
  let call_th = @tactics.prove(
    tm(
      "∀ fs : List[Cl], ∀ tabs : List[(Tab_t, List[V_ref])], ∀ inst : Inst, ∀ t : \{w}, ∀ p : \{w}, ∀ bs : \{lb}, ∀ fp : \{rty}, ∀ vs0 : List[Value], ∀ lc0 : List[Value], \{natives} && \{loop_ty} && val(t) + 1024 < 4294967296 && val(p) + LENGTH(bs) <= 4294967296 && LENGTH(bs) < 2147483648 → sl_triple_m(fs, tabs, inst, \{pre_m}, [Call(2)], \{post_m}, NIL)",
    ),
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.match_mp_tac(thm("sl_triple_m_of_g")),
      @tactics.exists_tac(tm("crc32tab_spec((inst : Inst))")),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([@tactics.match_mp_tac(specs_th), @simp.asm_rewrite_tac(ths([]))]),
          seq([
            @tactics.match_mp_tac(thm("sl_conseq_g")),
            @tactics.exists_tac(tm(call_pre("(\{p_crc})", "vs0", "lc0"))),
            @tactics.exists_tac(tm(call_post("(\{q_crc})", "vs0", "lc0"))),
            @tactics.exists_tac(tm("(NIL : List[\{sassn}])")),
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.first(
              @list.List([
                solve(seq([@tactics.match_mp_tac(thm("sl_call_g")), @tactics.match_accept_tac(crc_call)])),
                solve(simple),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )
  record("crc32tab_call", call_th, kind="example")

  // 5. Closed adequacy theorems over `reduce_trans` and the extracted data segment.
  prove_crc32tab_closed(call_th, natives, loop_ty)
}

///|
/// `crc32tab_closed` and `crc32tab_closed_10032`: closed run-level theorems
/// directly on linear memory bytes containing the compiled `.wasm` module's
/// literal extracted `crc32tab_data_bytes` table and global 0 pointing to it.
fn prove_crc32tab_closed(
  call_th : @kernel.Thm,
  natives : String,
  loop_ty : String,
) -> Unit raise {
  let w = w32
  let bytes = "List[\{w8}]"
  let i = (x : String) => "V_num(ConstInt32(\{x}))"
  let m0 = "EL((j : Num), s_mems((s : Wstore)))"
  let mem_ty = "(Limit_t, List[\{w8}])"
  let rest = "star(pts(0, (before : \{bytes})), star(pts(val((t : \{w})) + 1024, (gap : \{bytes})), pts(val((p : \{w})) + LENGTH((bs : \{bytes})), (after : \{bytes}))))"
  let fp = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => gs == gvals((s : Wstore), (f : Wframe)) && ms == mem_length(\{m0}) && \{rest}(h)"

  let triple = @bool.ispecl(
    @list.List(
      [
        "(fs : List[Cl])",
        "s_tabs((s : Wstore))",
        "(inst : Inst)",
        "(t : \{w})",
        "(p : \{w})",
        "(bs : \{bytes})",
        fp,
        "(vs0 : List[Value])",
        "f_locs((f : Wframe))",
      ].map(tm),
    ),
    call_th,
  )
  let triple = @equal.conv_rule(@equal.try_conv(@equal.redepth_conv(@equal.beta_conv)), triple)
  let args = @basics.strip_comb(@basics.dest_imp(@kernel.concl(triple)).1).1.to_array()
  let stack = "APPEND((vs0 : List[Value]), [\{i("(p : \{w})")}])"
  let adequate = @equal.conv_rule(
    @equal.try_conv(@equal.redepth_conv(@equal.beta_conv)),
    @bool.ispecl(
      @list.List(
        [
          tm("(fs : List[Cl])"),
          tm("s_tabs((s : Wstore))"),
          tm("(inst : Inst)"),
          args[3],
          tm("[Call(2)]"),
          args[5],
          tm("(j : Num)"),
          tm("(s : Wstore)"),
          tm("(f : Wframe)"),
          tm(stack),
          tm("(s2 : Wstore)"),
          tm("(f2 : Wframe)"),
          tm("(es2 : List[Einstr])"),
        ],
      ),
      thm("sl_triple_m_adequate_whole"),
    ),
  )

  let layout = "APPEND((before : \{bytes}), APPEND(crc32tab_data_bytes, APPEND((gap : \{bytes}), APPEND(serialise_i32(word(LENGTH((bs : \{bytes})))), APPEND(bs, (after : \{bytes}))))))"
  let heap_pat = "star(pts(val((p : \{w})), (bs : \{bytes})), star(pts(val(word_sub(p, word(4))), serialise_i32(word(LENGTH(bs)))), star(arr(val((t : \{w})), crc32tab_table0), star(pts(val(word_sub(t, word(4))), serialise_i32((word(256) : \{w}))), \{rest}))))"

  let mem_layout = lemma(
    "crc32tab_mem_layout",
    "∀ t : \{w}, ∀ p : \{w}, ∀ bs : \{bytes}, ∀ before : \{bytes}, ∀ gap : \{bytes}, ∀ after : \{bytes}, ∀ m : \{mem_ty}, 4 <= val(t) && LENGTH(before) + 4 == val(t) && val(t) + 1024 + LENGTH(gap) + 4 == val(p) → (\{heap_pat}(heap_of(m)) == (SND(m) == \{layout}))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      have(
        "val(word_sub((t : \{w}), word(4))) == val(t) - 4",
        seq([
          @simp.rewrite_tac(ths([@words.thm("VAL_WORD_SUB_CASES"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")])),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          @simp.asm_rewrite_tac(ths([])),
        ]),
      ),
      have(
        "val(word_sub((p : \{w}), word(4))) == val(p) - 4",
        seq([
          @simp.rewrite_tac(ths([@words.thm("VAL_WORD_SUB_CASES"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")])),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          have("4 <= val((p : \{w}))", @int.asm_arith_tac),
          @simp.asm_rewrite_tac(ths([])),
        ]),
      ),
      have(
        "\{heap_pat} == pts(0, \{layout})",
        seq([
          @simp.rewrite_tac(
            ths([
              thm("crc32tab_data_ok"),
              thm("arr"),
              thm("pts_split"),
              @arith.thm("ADD_CLAUSES"),
              thm("serialise_i32_length"),
              thm("length_words_bytes"),
              thm("crc32tab_table0_length"),
              @lists.thm("LENGTH_APPEND"),
            ]),
          ),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          have("LENGTH((before : \{bytes})) == val((t : \{w})) - 4", @int.asm_arith_tac),
          have("(val((t : \{w})) - 4) + 4 == val(t)", @int.asm_arith_tac),
          have("(val((t : \{w})) - 4) + 4 + 1024 == val(t) + 1024", @int.asm_arith_tac),
          have("(val((t : \{w})) - 4) + 1028 == val(t) + 1024", @int.asm_arith_tac),
          have("val((t : \{w})) + 1024 + LENGTH((gap : \{bytes})) == val((p : \{w})) - 4", @int.asm_arith_tac),
          have("(val((p : \{w})) - 4) + 4 == val(p)", @int.asm_arith_tac),
          @simp.asm_rewrite_tac(ths([])),
          @simp.rewrite_tac(ths([thm("star_assoc"), thm("star_comm"), thm("star_left_comm")])),
        ]),
      ),
      @simp.asm_rewrite_tac(ths([])),
      @simp.rewrite_tac(ths([thm("pts"), thm("heap_of_pts_heap"), thm("pts_heap_eq")])),
    ]),
  )

  let closed = lemma(
    "crc32tab_closed",
    "∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num, ∀ t : \{w}, ∀ p : \{w}, ∀ bs : \{bytes}, ∀ before : \{bytes}, ∀ gap : \{bytes}, ∀ after : \{bytes}, ∀ vs0 : List[Value], ∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr], \{natives} && \{loop_ty} && s_funcs(s) == fs && f_inst(f) == inst && smem_ind(inst) == SOME(j) && j < LENGTH(s_mems(s)) && globs_ok(s, f) && gvals(s, f) == [\{i("t")}] && 4 <= val(t) && val(t) + 1024 < 4294967296 && val(p) + LENGTH(bs) <= 4294967296 && LENGTH(bs) < 2147483648 && LENGTH(before) + 4 == val(t) && val(t) + 1024 + LENGTH(gap) + 4 == val(p) && SND(EL(j, s_mems(s))) == \{layout} && reduce_trans((s, f, APPEND(MAP(v_to_e, \{stack}), [Basic(Call(2))])), (s2, f2, es2)) → (es2 == MAP(v_to_e, APPEND(vs0, [\{i("crc32(bs)")}])) && s_funcs(s2) == fs && s_tabs(s2) == s_tabs(s) && f_inst(f2) == inst && f_locs(f2) == f_locs(f) && gvals(s2, f2) == [\{i("t")}] && SND(EL(j, s_mems(s2))) == \{layout}) || (∃ s3 : Wstore, ∃ f3 : Wframe, ∃ es3 : List[Einstr], reduce(s2, f2, es2, s3, f3, es3))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      have(
        "∀ m : \{mem_ty}, \{heap_pat}(heap_of(m)) == (SND(m) == \{layout})",
        seq([
          @tactics.gen_tac,
          @tactics.match_mp_tac(mem_layout),
          @simp.asm_rewrite_tac(ths([])),
        ]),
      ),
      @tactics.mp_tac(triple),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@simp.asm_rewrite_tac(ths([])), @tactics.disch_tac]),
      ),
      @tactics.mp_tac(adequate),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.first(
              @list.List([
                solve(@simp.asm_rewrite_tac(ths([@lists.thm("MAP")]))),
                solve(
                  seq([
                    @simp.asm_rewrite_tac(
                      ths([
                        @lists.thm("LENGTH"),
                        @lists.thm("EL"),
                        @lists.thm("HD"),
                        @arith.thm("LT_0"),
                        @equal.gsym(thm("star_assoc")),
                        thm("star_pure_r"),
                        @class.thm("ETA_AX"),
                      ]),
                    ),
                    @simp.asm_rewrite_tac(ths([thm("star_assoc")])),
                  ]),
                ),
              ]),
            ),
          ]),
          @tactics.thenl(
            @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
            @list.List([
              seq([
                @tactics.rule_assum_tac(
                  @simp.rewrite_rule(ths([@equal.gsym(thm("star_assoc")), thm("star_pure_r"), @class.thm("ETA_AX")])),
                ),
                @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("star_assoc")]))),
                @tactics.repeat_tac(
                  @tactics.first_x_assum(th =>
                    if @basics.is_conj(@kernel.concl(th)) {
                      @tactics.strip_assume_tac(th)
                    } else {
                      @tactics.no_tac
                    }
                  ),
                ),
                @tactics.disj1_tac,
                @simp.asm_rewrite_tac(ths([])),
                @tactics.mp_tac(
                  @bool.ispecl(
                    @list.List(
                      [
                        "(t : \{w})",
                        "(p : \{w})",
                        "(bs : \{bytes})",
                        "(before : \{bytes})",
                        "(gap : \{bytes})",
                        "(after : \{bytes})",
                        "EL((j : Num), s_mems((s2 : Wstore)))",
                      ].map(tm),
                    ),
                    mem_layout,
                  ),
                ),
                @simp.asm_rewrite_tac(ths([])),
              ]),
              seq([
                @tactics.disj2_tac,
                @tactics.exists_tac(tm("(s3 : Wstore)")),
                @tactics.exists_tac(tm("(f3 : Wframe)")),
                @tactics.exists_tac(tm("(es3 : List[Einstr])")),
                @tactics.first_assum(th => @tactics.accept_tac(th)),
              ]),
            ]),
          ),
        ]),
      ),
    ]),
    kind="theorem",
  )

  // Specialize `crc32tab_closed` directly to the compiled module's exact global 0
  // address (`10032` from `crc32tab_global_inits[0]`, data segment at `10028..11056`).
  let tbl_addr = crc32tab_global_inits[0]
  let hdr_addr = tbl_addr - 4
  let tbl_end = tbl_addr + 1024
  let _ = lemma(
    "crc32tab_closed_10032",
    "∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num, ∀ p : \{w}, ∀ bs : \{bytes}, ∀ before : \{bytes}, ∀ gap : \{bytes}, ∀ after : \{bytes}, ∀ vs0 : List[Value], ∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr], \{natives} && \{loop_ty} && s_funcs(s) == fs && f_inst(f) == inst && smem_ind(inst) == SOME(j) && j < LENGTH(s_mems(s)) && globs_ok(s, f) && gvals(s, f) == [\{i("(word(\{tbl_addr}) : \{w})")}] && val(p) + LENGTH(bs) <= 4294967296 && LENGTH(bs) < 2147483648 && LENGTH(before) == \{hdr_addr} && \{tbl_end} + LENGTH(gap) + 4 == val(p) && SND(EL(j, s_mems(s))) == \{layout} && reduce_trans((s, f, APPEND(MAP(v_to_e, \{stack}), [Basic(Call(2))])), (s2, f2, es2)) → (es2 == MAP(v_to_e, APPEND(vs0, [\{i("crc32(bs)")}])) && s_funcs(s2) == fs && s_tabs(s2) == s_tabs(s) && f_inst(f2) == inst && f_locs(f2) == f_locs(f) && gvals(s2, f2) == [\{i("(word(\{tbl_addr}) : \{w})")}] && SND(EL(j, s_mems(s2))) == \{layout}) || (∃ s3 : Wstore, ∃ f3 : Wframe, ∃ es3 : List[Einstr], reduce(s2, f2, es2, s3, f3, es3))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List(
            [
              "(fs : List[Cl])",
              "(inst : Inst)",
              "(s : Wstore)",
              "(f : Wframe)",
              "(j : Num)",
              "(word(\{tbl_addr}) : \{w})",
              "(p : \{w})",
              "(bs : \{bytes})",
              "(before : \{bytes})",
              "(gap : \{bytes})",
              "(after : \{bytes})",
              "(vs0 : List[Value])",
              "(s2 : Wstore)",
              "(f2 : Wframe)",
              "(es2 : List[Einstr])",
            ].map(tm),
          ),
          closed,
        ),
      ),
      have(
        "val((word(\{tbl_addr}) : \{w})) == \{tbl_addr}",
        seq([@tactics.match_mp_tac(thm("crc32tab_val_lt")), @int.arith_tac]),
      ),
      @simp.asm_rewrite_tac(ths([])),
      @tactics.ants_tac,
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
}

///|
fn build_crc32tab_theory() -> Unit raise {
  section("Embedded lookup table data segment verification (crc32_proof_test.mbt)")
  prove_crc32tab_data()
  section("Signed comparisons, globals and load rules (crc32_proof_test.mbt)")
  prove_crc32tab_rules()
  section("The compiled MoonBit table-driven crc32 module (crc32_proof_test.mbt)")
  prove_crc32tab_module()
}

///|
test "crc32tab proofs are closed, axiom-clean, and preserve core logic listing" {
  @crc32.load()
  let core = @logic.listing_json()
  let ext = crc32tab_extension()
  @testkit.check_axioms()
  assert_eq(@logic.listing_json(), core)
  assert_eq(crc32tab_export_name, "crc32")
  assert_eq(crc32tab_export_index, 2)
  assert_eq(crc32tab_func_indices, [0, 1, 2])
  assert_eq(crc32tab_memory_min, 1)
  assert_true(crc32tab_memory_max is None)
  assert_eq(crc32tab_type_params, [["i32"], ["i32", "i32", "i32"], ["i32", "i32"]])
  assert_eq(crc32tab_type_results, [["i32"], [], ["i32"]])
  assert_eq(crc32tab_global_types, ["i32"])
  assert_eq(crc32tab_global_mutable, [false])
  assert_eq(crc32tab_global_inits, [10032])
  assert_eq(crc32tab_data_0_offset, 10000)
  assert_eq(crc32tab_data_0_bytes.length(), 1056)
  assert_eq(crc32tab_func_0_params, ["i32"])
  assert_eq(crc32tab_func_0_results, ["i32"])
  assert_eq(crc32tab_func_0_locals.length(), 0)
  assert_eq(crc32tab_func_1_params, ["i32", "i32", "i32"])
  assert_eq(crc32tab_func_1_results.length(), 0)
  assert_eq(crc32tab_func_1_locals.length(), 0)
  assert_eq(crc32tab_func_2_params, ["i32"])
  assert_eq(crc32tab_func_2_results, ["i32"])
  assert_eq(crc32tab_func_2_locals.length(), 18)
  for name in ext.names() {
    assert_true(@kernel.hyp(@logic.thm(name)).is_empty(), msg=name)
  }
}

///|
/// Non-vacuity check: execute the actual compiled 3-function Wasm module with
/// the actual 1,028-byte extracted lookup table data segment in linear memory
/// and global 0 pointing to it (`@wasm.run`) on `b""` and `b"a"`, discharging
/// every single hypothesis of `crc32tab_closed` in the HOL Light kernel.
test "crc32tab_closed non-vacuity on concrete runs with extracted table" {
  let _ = crc32tab_extension()
  @testkit.check_axioms()
  let i32 = "T_num(T_i32)"
  let types = "[Tf([\{i32}], [\{i32}]), Tf([\{i32}, \{i32}, \{i32}], NIL), Tf([\{i32}, \{i32}], [\{i32}])]"
  // Global 0 points to the embedded table at offset 8 (header 256 at 4..8,
  // 1024-byte table at 8..1032, gap empty, input header at 1032..1036, input
  // bytes at 1036..).
  let inst = "Inst(\{types}, [0, 1, 2], NIL, [0], [0], NIL, NIL)"
  let locals18 = "[" + Array::make(18, i32).join(", ") + "]"
  let body0 = @term_syntax.print_term(@wasm.code_of_wat(crc32tab_func_0_wat))
  let body1 = @term_syntax.print_term(@wasm.code_of_wat(crc32tab_func_1_wat))
  let body2 = @term_syntax.print_term(@wasm.code_of_wat(crc32tab_func_2_wat))
  let fs = "[" +
    "Func_native(\{inst}, Tf([\{i32}], [\{i32}]), NIL, \{body0}), " +
    "Func_native(\{inst}, Tf([\{i32}, \{i32}, \{i32}], NIL), NIL, \{body1}), " +
    "Func_native(\{inst}, Tf([\{i32}], [\{i32}]), \{locals18}, \{body2})]"
  let globs = "[Global(T_immut, V_num(ConstInt32(word(8))))]"
  let byte = (n : Int) => "(word(\{n}) : Word[8])"
  let before = "[\{byte(0xAA)}, \{byte(0xBB)}, \{byte(0xCC)}, \{byte(0xDD)}]"
  let after = "[\{byte(0xEE)}, \{byte(0xFF)}]"
  let frame = "Wframe([V_num(ConstInt32(word(77)))], \{inst})"

  // Extract the exact 1,028 table bytes (header + 256 words) from the binary.
  let table_slice = crc32tab_data_0_bytes[28:]
  let table_raw = table_slice.to_owned()

  let conv = @wasm.compute_conv(
    [
      thm("globs_ok"),
      thm("gvals"),
      @wasm.thm("g_val"),
      @bool.conjunct1(@arith.thm("LT")),
      thm("crc32tab_data_bytes"),
      thm("crc32tab_hdr_bytes"),
      thm("crc32tab_q0_bytes"),
      thm("crc32tab_q1_bytes"),
      thm("crc32tab_q2_bytes"),
      thm("crc32tab_q3_bytes"),
    ] +
    @logic.program_defs(),
  )

  for tc in [([], "0"), ([0x61], "3904355907")] {
    let (data_bytes, expected_r) = tc
    let bs = if data_bytes.is_empty() {
      "(NIL : List[Word[8]])"
    } else {
      "[" + data_bytes.map(byte).join(", ") + "]"
    }
    let all_bytes = [0xAA, 0xBB, 0xCC, 0xDD] +
      table_raw +
      [data_bytes.length(), 0, 0, 0] +
      data_bytes +
      [0xEE, 0xFF]
    let mem_bytes = "[" + all_bytes.map(byte).join(", ") + "]"
    let store = "Wstore(\{fs}, NIL, [(Limit_t(0, NONE), \{mem_bytes})], \{globs}, NIL, NIL)"
    let start_cfg = tm(
      "(\{store}, \{frame}, [Basic(EConstNum(ConstInt32(word(1036)))), Basic(Call(2))])",
    )
    let run = @wasm.run(start_cfg)
    assert_true(@kernel.hyp(run).is_empty())
    let end_cfg = @kernel.rand(@kernel.concl(run))
    let expected_end = tm(
      "(\{store}, \{frame}, [Basic(EConstNum(ConstInt32(word(\{expected_r}))))])",
    )
    assert_true(
      @basics.aconv(end_cfg, expected_end),
      msg="len=\{data_bytes.length()}: got " + @term_syntax.print_term(end_cfg),
    )

    let inst_closed = @bool.ispecl(
      @list.List(
        [
          fs,
          inst,
          store,
          frame,
          "0",
          "(word(8) : Word[32])",
          "(word(1036) : Word[32])",
          bs,
          before,
          "(NIL : List[Word[8]])",
          after,
          "(NIL : List[Value])",
          store,
          frame,
          "[Basic(EConstNum(ConstInt32(word(\{expected_r}))))]",
        ].map(tm),
      ),
      thm("crc32tab_closed"),
    )
    let (hyps_tm, _) = @basics.dest_imp(@kernel.concl(inst_closed))
    let parts = []
    let mut cur = hyps_tm
    while @basics.is_conj(cur) {
      let (a, b) = @basics.dest_conj(cur)
      parts.push(a)
      cur = b
    }
    parts.push(cur)
    let proved = []
    for k, h in parts {
      if k == parts.length() - 1 {
        let eq_cfg = @kernel.eq_mp(
          @equal.sym(
            @simp.rewrite_conv(
              ths([@lists.thm("APPEND"), @lists.thm("MAP"), @wasm.thm("v_to_e")]),
            )(h),
          ),
          run,
        )
        proved.push(eq_cfg)
      } else if @kernel.is_comb(h) &&
        @kernel.is_const(@basics.strip_comb(h).0) &&
        @kernel.dest_const(@basics.strip_comb(h).0).0 == "globs_ok" {
        proved.push(
          @tactics.prove(
            h,
            seq([
              @simp.rewrite_tac(
                ths([
                  thm("globs_ok"),
                  @wasm.thm("inst_globs"),
                  @wasm.thm("f_inst"),
                  @wasm.thm("s_globs"),
                  @lists.thm("LENGTH"),
                ]),
              ),
              @tactics.repeat_tac(@tactics.strip_tac),
              @tactics.try_tac(solve(@int.asm_arith_tac)),
              have("(i : Num) == 0", @int.asm_arith_tac),
              @simp.asm_rewrite_tac(ths([@lists.thm("EL"), @lists.thm("HD")])),
              @int.arith_tac,
            ]),
          ),
        )
      } else {
        let th = conv(h)
        assert_true(
          @basics.aconv(@equal.rhs(@kernel.concl(th)), tm("T")),
          msg="hyp[\{k}] failed to reduce to T: " +
            @term_syntax.print_term(@equal.rhs(@kernel.concl(th))),
        )
        proved.push(@bool.eqt_elim(th))
      }
    }
    let mut all_hyps = proved[proved.length() - 1]
    for idx = proved.length() - 2; idx >= 0; idx = idx - 1 {
      all_hyps = @bool.conj(proved[idx], all_hyps)
    }
    let derived = @bool.mp(inst_closed, all_hyps)
    assert_true(@kernel.hyp(derived).is_empty())
  }
}

///|
test "the crc32tab theory listing" (t : @test.Test) {
  t.write(crc32tab_extension().listing())
  t.snapshot(filename="theory.md")
}

///|
test "the crc32tab theory as data" (t : @test.Test) {
  t.write(crc32tab_extension().listing_json())
  t.snapshot(filename="theory.json")
}

///|
test "what each crc32tab theorem depends on" (t : @test.Test) {
  t.write(crc32tab_extension().dependencies())
  t.snapshot(filename="dependencies.md")
}

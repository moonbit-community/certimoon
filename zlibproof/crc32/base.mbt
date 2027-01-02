// Bit-linearity, word-splitting algebra, small word bounds, and separation-logic
// load rules for the verified slice-by-8 IEEE CRC-32 kernels.

///|
let w32 : String = "Word[32]"

///|
let w8 : String = "Word[8]"

///|
let rty : String = "(List[Value]) -> (Num) -> \{hprop}"

///|
fn blast_tac() -> @tactics.Tactic {
  g => @tactics.accept_tac(@words.word_blast(g.1))(g)
}

///|
fn prove_crc_base() -> Unit raise {
  let w = w32
  let _ = lemma(
    "crc_bit_xor",
    "∀ a : \{w}, ∀ b : \{w}, crc_bit(word_xor(a, b)) == word_xor(crc_bit(a), crc_bit(b))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(
        ths([
          @logic.thm("crc_bit"),
          @words.thm("BIT_WORD_XOR"),
          @words.thm("DIMINDEX_32"),
        ]),
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @class.asm_cases_tac(tm("bit(0, (a : \{w}))")),
      @class.asm_cases_tac(tm("bit(0, (b : \{w}))")),
      @simp.asm_rewrite_tac(ths([@words.thm("WORD_USHR_XOR")])),
      @words.word_bitwise_tac,
    ]),
  )
  let crc_bits = @logic.thm("crc_bits")
  let _ = lemma(
    "crc_bits_xor",
    "∀ n : Num, ∀ a : \{w}, ∀ b : \{w}, crc_bits(n, word_xor(a, b)) == word_xor(crc_bits(n, a), crc_bits(n, b))",
    seq([
      @nums.induct_tac,
      @simp.asm_rewrite_tac(ths([crc_bits, @logic.thm("crc_bit_xor")])),
    ]),
  )
  let _ = lemma(
    "crc_bits_add",
    "∀ m : Num, ∀ n : Num, ∀ c : \{w}, crc_bits(m + n, c) == crc_bits(n, crc_bits(m, c))",
    seq([
      @nums.induct_tac,
      @simp.asm_rewrite_tac(ths([crc_bits, @arith.thm("ADD_CLAUSES")])),
    ]),
  )
  let _ = lemma(
    "crc_bits_low",
    "∀ k : Num, ∀ c : \{w}, (∀ i : Num, i < k → !bit(i, c)) → crc_bits(k, c) == word_ushr(c, k)",
    seq([
      @nums.induct_tac,
      @simp.rewrite_tac(ths([crc_bits, @words.thm("WORD_USHR_ZERO")])),
      @tactics.repeat_tac(@tactics.strip_tac),
      have(
        "!bit(0, (c : \{w}))",
        seq([
          @tactics.first_assum(th => @tactics.mp_tac(@bool.spec(tm("0"), th))),
          @simp.rewrite_tac(ths([@arith.thm("LT_0")])),
        ]),
      ),
      @simp.asm_rewrite_tac(ths([@logic.thm("crc_bit")])),
      have(
        "crc_bits((k : Num), word_ushr((c : \{w}), 1)) == word_ushr(word_ushr(c, 1), k)",
        seq([
          @tactics.first_x_assum(@tactics.match_mp_tac),
          @simp.rewrite_tac(ths([@words.thm("BIT_WORD_USHR")])),
          @tactics.strip_tac,
          @tactics.strip_tac,
          @tactics.first_x_assum(@tactics.match_mp_tac),
          @int.asm_arith_tac,
        ]),
      ),
      @simp.asm_rewrite_tac(
        ths([@words.thm("WORD_USHR_COMPOSE"), @arith.thm("ADD1")]),
      ),
      @simp.rewrite_tac(ths([@arith.thm("ADD_SYM")])),
    ]),
  )
  let _ = lemma(
    "crc_bits_shl",
    "∀ k : Num, ∀ y : \{w}, crc_bits(k, word_shl(y, k)) == word_ushr(word_shl(y, k), k)",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.match_mp_tac(@logic.thm("crc_bits_low")),
      @simp.rewrite_tac(ths([@words.thm("BIT_WORD_SHL")])),
      @int.arith_tac,
    ]),
  )
  // Word splitting into bytes
  let _ = lemma(
    "word_bytes_split",
    "∀ x : \{w}, x == word_xor(word_xor(word_xor(word_and(x, word(255)), word_shl(word_and(word_ushr(x, 8), word(255)), 8)), word_shl(word_and(word_ushr(x, 16), word(255)), 16)), word_shl(word_ushr(x, 24), 24))",
    seq([@tactics.gen_tac, blast_tac()]),
  )
  let _ = lemma(
    "word_byte_split",
    "∀ x : \{w}, x == word_xor(word_and(x, word(255)), word_shl(word_ushr(x, 8), 8))",
    seq([@tactics.gen_tac, blast_tac()]),
  )
  let after = (name : String, n : Int32, k : Int32, y : String) => {
    lemma(
      name,
      "∀ x : \{w}, crc_bits(\{n}, word_shl(\{y}, \{k})) == crc_bits(\{n - k}, \{y})",
      seq([
        @tactics.gen_tac,
        @tactics.subst1_tac(@int.arith_rule(tm("\{n} == \{k} + \{n - k}"))),
        @simp.rewrite_tac(
          ths([@logic.thm("crc_bits_add"), @logic.thm("crc_bits_shl")]),
        ),
        @tactics.ap_term_tac,
        blast_tac(),
      ]),
    )
  }
  let _ = after("crc_bits_shl8", 32, 8, "word_and(word_ushr(x, 8), word(255))")
  let _ = after(
    "crc_bits_shl16", 32, 16, "word_and(word_ushr(x, 16), word(255))",
  )
  let _ = after("crc_bits_shl24", 32, 24, "word_ushr(x, 24)")
  let _ = lemma(
    "crc_bits_shl8_8",
    "∀ x : \{w}, crc_bits(8, word_shl(word_ushr(x, 8), 8)) == word_ushr(x, 8)",
    seq([
      @tactics.gen_tac,
      @simp.rewrite_tac(ths([@logic.thm("crc_bits_shl")])),
      blast_tac(),
    ]),
  )
  let jushr = @words.thm("word_jushr")
  let val_word = [@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]
  let _ = lemma(
    "crc_bits32_tables",
    "∀ x : \{w}, crc_bits(32, x) == word_xor(word_xor(word_xor(crc_bits(32, word_and(x, word(255))), crc_bits(24, word_and(word_jushr(x, word(8)), word(255)))), crc_bits(16, word_and(word_jushr(x, word(16)), word(255)))), crc_bits(8, word_jushr(x, word(24))))",
    seq([
      @tactics.gen_tac,
      @simp.rewrite_tac(ths([jushr] + val_word)),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.conv_tac(
        @equal.land_conv(
          @equal.rand_conv(
            @simp.rewr_conv(
              @bool.spec(tm("(x : \{w})"), @logic.thm("word_bytes_split")),
            ),
          ),
        ),
      ),
      @simp.rewrite_tac(
        ths([
          @logic.thm("crc_bits_xor"),
          @logic.thm("crc_bits_shl8"),
          @logic.thm("crc_bits_shl16"),
          @logic.thm("crc_bits_shl24"),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "crc_byte_table",
    "∀ c : \{w}, ∀ b : \{w8}, crc_byte(c, b) == word_xor(crc_bits(8, word_and(word_xor(c, word_zx(b)), word(255))), word_jushr(c, word(8)))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(ths([@logic.thm("crc_byte"), jushr] + val_word)),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.conv_tac(
        @equal.land_conv(
          @equal.rand_conv(
            @simp.rewr_conv(
              @bool.spec(
                tm("word_xor((c : \{w}), word_zx((b : \{w8})))"),
                @logic.thm("word_byte_split"),
              ),
            ),
          ),
        ),
      ),
      @simp.rewrite_tac(
        ths([@logic.thm("crc_bits_xor"), @logic.thm("crc_bits_shl8_8")]),
      ),
      @tactics.ap_term_tac,
      blast_tac(),
    ]),
  )
  // Word / list lemmas for crc_upd
  let crc_upd = @logic.thm("crc_upd")
  let nob = @wasm.thm("num_of_bytes")
  let _ = lemma(
    "xor_ones",
    "∀ c : \{w}, word_xor(c, word(4294967295)) == word_not(c)",
    seq([@tactics.gen_tac, blast_tac()]),
  )
  let _ = lemma(
    "crc_upd_append",
    "∀ xs : List[\{w8}], ∀ ys : List[\{w8}], ∀ c : \{w}, crc_upd(c, APPEND(xs, ys)) == crc_upd(crc_upd(c, xs), ys)",
    seq([
      @lists.list_induct_tac,
      @simp.asm_rewrite_tac(ths([crc_upd, @lists.thm("APPEND")])),
    ]),
  )
  let _ = lemma(
    "word_zx_shl_disjoint",
    "∀ h : \{w8}, ∀ x : \{w}, word_and(word_zx(h), word_shl(x, 8)) == word(0)",
    seq([@tactics.repeat_tac(@tactics.gen_tac), blast_tac()]),
  )
  let mod_lt = (t : String) => {
    have(
      t,
      seq([@tactics.match_mp_tac(@arith.thm("MOD_LT")), @int.asm_arith_tac]),
    )
  }
  let _ = lemma(
    "word_byte_cons",
    "∀ h : \{w8}, ∀ N : Num, N < 16777216 → (word(val(h) + 256 * N) : \{w}) == word_xor(word_zx(h), word_shl(word(N), 8))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.mp_tac(@bool.ispec(tm("(h : \{w8})"), @words.thm("VAL_BOUND"))),
      @simp.rewrite_tac(ths([@words.thm("DIMINDEX_8")])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.disch_tac,
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List([
            tm("(word_zx((h : \{w8})) : \{w})"),
            tm("word_shl((word((N : Num)) : \{w}), 8)"),
          ]),
          @words.thm("WORD_OR_XOR"),
        ),
      ),
      @simp.rewrite_tac(ths([@logic.thm("word_zx_shl_disjoint")])),
      @tactics.disch_then(th => @simp.rewrite_tac(ths([@equal.gsym(th)]))),
      @simp.rewrite_tac(ths([@equal.gsym(@words.thm("VAL_EQ"))])),
      @simp.simp_tac(
        ths([
          @words.thm("VAL_WORD_OR_DISJOINT"),
          @logic.thm("word_zx_shl_disjoint"),
        ]),
      ),
      @simp.rewrite_tac(
        ths(
          [
            @words.thm("VAL_WORD_ZX_GEN"),
            @words.thm("VAL_WORD_SHL"),
            @words.thm("DIMINDEX_8"),
          ] +
          val_word,
        ),
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      mod_lt("MOD(val((h : \{w8})), 4294967296) == val(h)"),
      mod_lt("MOD((N : Num), 4294967296) == N"),
      mod_lt("MOD(256 * (N : Num), 4294967296) == 256 * N"),
      mod_lt(
        "MOD(val((h : \{w8})) + 256 * (N : Num), 4294967296) == val(h) + 256 * N",
      ),
      @simp.asm_rewrite_tac(ths([])),
    ]),
  )
  let _ = lemma(
    "word_shl_ushr8",
    "∀ N : Num, N < 16777216 → word_ushr(word_shl((word(N) : \{w}), 8), 8) == word(N)",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.rewrite_tac(
        ths(
          [
            @equal.gsym(@words.thm("VAL_EQ")),
            @words.thm("VAL_WORD_USHR"),
            @words.thm("VAL_WORD_SHL"),
          ] +
          val_word,
        ),
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      mod_lt("MOD((N : Num), 4294967296) == N"),
      mod_lt("MOD(256 * (N : Num), 4294967296) == 256 * N"),
      @simp.asm_rewrite_tac(ths([])),
      @tactics.match_mp_tac(@arith.thm("DIV_MULT")),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "crc_upd_word",
    "∀ bs : List[\{w8}], ∀ c : \{w}, LENGTH(bs) <= 4 → crc_upd(c, bs) == crc_bits(8 * LENGTH(bs), word_xor(c, word(num_of_bytes(bs))))",
    seq([
      @lists.list_induct_tac,
      @simp.rewrite_tac(
        ths([
          crc_upd,
          nob,
          @lists.thm("LENGTH"),
          @arith.thm("MULT_CLAUSES"),
          @logic.thm("crc_bits"),
          @words.thm("WORD_XOR_0"),
        ]),
      ),
      @tactics.repeat_tac(@tactics.strip_tac),
      have("LENGTH((t : List[\{w8}])) <= 3", @int.asm_arith_tac),
      have(
        "num_of_bytes((t : List[\{w8}])) < 16777216",
        seq([
          @tactics.mp_tac(
            @bool.ispec(
              tm("(t : List[\{w8}])"),
              @logic.thm("num_of_bytes_bound"),
            ),
          ),
          @tactics.mp_tac(
            @bool.ispecl(
              @list.List([tm("256"), tm("LENGTH((t : List[\{w8}]))"), tm("3")]),
              @arith.thm("LE_EXP"),
            ),
          ),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          @simp.asm_rewrite_tac(ths([])),
          @int.arith_tac,
        ]),
      ),
      @simp.asm_simp_tac(
        ths([
          @int.arith_rule(tm("4 <= 4")),
          @int.arith_rule(tm("∀ L : Num, L <= 3 → L <= 4")),
        ]),
      ),
      @tactics.subst1_tac(
        @int.arith_rule(
          tm("8 * (LENGTH((t : List[\{w8}])) + 1) == 8 + 8 * LENGTH(t)"),
        ),
      ),
      @simp.asm_simp_tac(
        ths([@logic.thm("crc_bits_add"), @logic.thm("word_byte_cons")]),
      ),
      @tactics.ap_term_tac,
      @simp.asm_simp_tac(
        ths([
          @words.thm("WORD_XOR_ASSOC"),
          @logic.thm("crc_bits_xor"),
          @logic.thm("crc_bits_shl"),
          @logic.thm("word_shl_ushr8"),
          @logic.thm("crc_byte"),
        ]),
      ),
    ]),
  )
  // Small word/index bounds used by cursor & source proofs
  let _ = lemma(
    "word_sub_add",
    "∀ m : Num, ∀ k : Num, word_sub((word(m + k) : \{w}), word(k)) == word(m)",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(ths([@words.thm("WORD_ADD")])),
      g => @tactics.accept_tac(@words.word_rule(g.1))(g),
    ]),
  )
  let _ = lemma(
    "val_and255",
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
    "val_ushr24",
    "∀ x : \{w}, val(word_jushr(x, word(24))) < 256",
    seq([
      @tactics.gen_tac,
      @simp.rewrite_tac(
        ths([@words.thm("word_jushr"), @words.thm("VAL_WORD_USHR")] + val_word),
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.simp_tac(
        ths([@arith.thm("RDIV_LT_EQ"), @int.arith_rule(tm("!(16777216 == 0)"))]),
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.mp_tac(@bool.ispec(tm("(x : \{w})"), @words.thm("VAL_BOUND"))),
      @simp.rewrite_tac(ths([@words.thm("DIMINDEX_32")])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.rewrite_tac(ths([])),
    ]),
  )
}

///|
fn region_ent(at_th : @kernel.Thm) -> @tactics.Tactic raise {
  let rws = [
    @logic.thm("st"),
    @logic.thm("star_pure_r"),
    @class.thm("ETA_AX"),
    @logic.thm("pts_split"),
    @lists.thm("LENGTH_APPEND"),
    @lists.thm("LENGTH"),
    @lists.thm("APPEND"),
    @arith.thm("ADD_0"),
    @logic.thm("star_assoc"),
    @logic.thm("star_comm"),
    @logic.thm("star_left_comm"),
    at_th,
  ]
  seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @simp.rewrite_tac(
      ths([@logic.thm("st"), @logic.thm("star_pure_r"), @class.thm("ETA_AX")]),
    ),
    @tactics.repeat_tac(@tactics.strip_tac),
    subst_vars(),
    @tactics.try_tac(@tactics.exists_tac(tm("(v : List[Value])"))),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths(rws))),
    @tactics.rule_assum_tac(th => {
      @equal.conv_rule(@calc_num.num_reduce_conv, th)
    }),
    @simp.rewrite_tac(ths(rws)),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
    @simp.asm_rewrite_tac(ths(rws)),
  ])
}

///|
fn region_rule(
  name : String,
  stmt : String,
  base : String,
  args : Array[String],
  at_s : String,
  len : @tactics.Tactic,
) -> Unit raise {
  let inst = @bool.ispecl(@list.List(args.map(tm)), @logic.thm(base))
  let (_, triple) = @basics.dest_imp(@kernel.concl(inst))
  let (_, parts) = @basics.strip_comb(triple)
  guard parts.to_array() is [p, _, q] else {
    raise Failure("region_rule: " + base)
  }
  let at_th = @kernel.assume_rule(tm(at_s))
  let _ = lemma(
    name,
    stmt,
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.match_mp_tac(@logic.thm("sl_conseq")),
      @tactics.exists_tac(p),
      @tactics.exists_tac(q),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          solve(seq([@tactics.match_mp_tac(inst), len])),
          solve(region_ent(at_th)),
        ]),
      ),
    ]),
  )
}

///|
fn index_tac(
  split : String,
  args : Array[String],
  rule : String,
  n : Int32,
) -> @tactics.Tactic raise {
  let lb = "List[\{w8}]"
  seq([
    @tactics.repeat_tac(@tactics.strip_tac),
    @tactics.mp_tac(@bool.ispecl(@list.List(args.map(tm)), @logic.thm(split))),
    @simp.asm_rewrite_tac(ths([])),
    @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
    @logic.use_eqs(t => @logic.eq_of(t, "EL")),
    @logic.subst_only("bs"),
    @tactics.match_mp_tac(@logic.thm(rule)),
    @tactics.rule_assum_tac(
      @simp.rewrite_rule(
        ths([@lists.thm("LENGTH_APPEND"), @lists.thm("LENGTH")]),
      ),
    ),
    @tactics.first_assum(th => {
      if @logic.eq_of(@kernel.concl(th), "LENGTH") {
        @simp.rewrite_tac(ths([th]))
      } else {
        @tactics.no_tac
      }
    }),
    @tactics.match_mp_tac(@logic.thm("data_addr")),
    @tactics.exists_tac(tm("LENGTH((ys : \{lb})) + \{n}")),
    @int.asm_arith_tac,
  ])
}

///|
fn prove_crc_load_rules() -> Unit raise {
  let w = w32
  let lb = "List[\{w8}]"
  let i = (x : String) => "V_num(ConstInt32(\{x}))"
  let reg = (xs : String, bytes : String) => {
    "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => star(arr(val(TB), \{xs}), star(pts(val(P), \{bytes}), fp(gs, ms)), h)"
  }
  let val_word = [@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]
  let _ = lemma(
    "split_el",
    "∀ l : List[A], ∀ k : Num, k < LENGTH(l) → (∃ ys : List[A], ∃ x : A, ∃ zs : List[A], l == APPEND(ys, CONS(x, zs)) && LENGTH(ys) == k && EL(k, l) == x)",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      have(
        "∃ vi : List[A], ∃ vs : List[A], LENGTH(vi) == (k : Num) && (l : List[A]) == APPEND(vi, CONS(EL(k, l), vs))",
        seq([
          @tactics.match_mp_tac(@logic.thm("split_at")),
          @tactics.first_assum(th => @tactics.accept_tac(th)),
        ]),
      ),
      @tactics.first_x_assum(th => @tactics.strip_assume_tac(th)),
      @tactics.exists_tac(tm("(vi : List[A])")),
      @tactics.exists_tac(tm("EL((k : Num), (l : List[A]))")),
      @tactics.exists_tac(tm("(vs : List[A])")),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          solve(@tactics.first_assum(th => @tactics.accept_tac(th))),
          solve(@simp.rewrite_tac(ths([]))),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "split1",
    "∀ bs : \{lb}, ∀ j : Num, j < LENGTH(bs) → (∃ ys : \{lb}, ∃ b : \{w8}, ∃ zs : \{lb}, bs == APPEND(ys, APPEND([b], zs)) && LENGTH(ys) == j && EL(j, bs) == b)",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.rewrite_tac(ths([@lists.thm("APPEND")])),
      @tactics.match_mp_tac(@logic.thm("split_el")),
      @tactics.first_assum(th => @tactics.accept_tac(th)),
    ]),
  )
  let _ = lemma(
    "deserialise_byte",
    "∀ b : \{w8}, deserialise_i32(sign_extend(U, 4, [b])) == word_zx(b)",
    seq([
      @tactics.gen_tac,
      @tactics.subst1_tac(@int.arith_rule(tm("4 == SUC(SUC(SUC(SUC(0))))"))),
      @simp.rewrite_tac(
        ths(
          [
            "sign_extend", "bytes_takefill", "takefill", "deserialise_i32", "num_of_bytes",
            "zero_byte",
          ].map(@wasm.thm) +
          [
            @words.thm("VAL_WORD_0"),
            @arith.thm("MULT_CLAUSES"),
            @arith.thm("ADD_CLAUSES"),
            @words.thm("word_zx"),
          ],
        ),
      ),
    ]),
  )
  let _ = lemma(
    "data_addr",
    "∀ P : \{w}, ∀ J : \{w}, ∀ N : Num, val(P) + N <= 4294967296 && val(J) < N → val(word_add(P, J)) == val(P) + val(J)",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.rewrite_tac(
        ths([@words.thm("VAL_WORD_ADD"), @words.thm("DIMINDEX_32")]),
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.match_mp_tac(@arith.thm("MOD_LT")),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "tab_addr",
    "∀ TB : \{w}, ∀ J : \{w}, ∀ N : Num, ∀ off : Num, val(TB) + 4 * N <= 4294967296 && MOD(off, 4) == 0 && val(J) + DIV(off, 4) < N → val(word_add(TB, word_jshl(J, word(2)))) + off == val(TB) + 4 * (val(J) + DIV(off, 4))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.rewrite_tac(
        ths(
          [
            @words.thm("word_jshl"),
            @words.thm("VAL_WORD_ADD"),
            @words.thm("VAL_WORD_SHL"),
          ] +
          val_word,
        ),
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      have(
        "MOD(4 * val((J : \{w})), 4294967296) == 4 * val(J)",
        seq([@tactics.match_mp_tac(@arith.thm("MOD_LT")), @int.asm_arith_tac]),
      ),
      @simp.asm_rewrite_tac(ths([])),
      have(
        "MOD(val((TB : \{w})) + 4 * val((J : \{w})), 4294967296) == val(TB) + 4 * val(J)",
        seq([@tactics.match_mp_tac(@arith.thm("MOD_LT")), @int.asm_arith_tac]),
      ),
      @simp.asm_rewrite_tac(ths([])),
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List([tm("(off : Num)"), tm("4")]),
          @arith.thm("DIVISION"),
        ),
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.asm_rewrite_tac(ths([])),
      @int.arith_tac,
    ]),
  )
  let vars = "∀ v : List[Value], ∀ l : List[Value], ∀ TB : \{w}, ∀ xs : List[\{w}], ∀ P : \{w}, ∀ fp : \{rty}, ∀ J : \{w}, ∀ al : Num, ∀ ys : \{lb}, ∀ zs : \{lb}"
  let at_s = "val(word_add((P : \{w}), (J : \{w}))) == val(P) + LENGTH((ys : \{lb}))"
  let frame = (n : String) => {
    "(vs0 : List[Value]) => (ls : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => vs0 == (v : List[Value]) && ls == (l : List[Value]) && star(arr(val((TB : \{w})), (xs : List[\{w}])), star(pts(val((P : \{w})), (ys : \{lb})), star(pts(val(P) + LENGTH(ys) + \{n}, (zs : \{lb})), (fp : \{rty})(gs, ms))), h)"
  }
  let one = "APPEND(ys, APPEND([b], zs))"
  region_rule(
    "st_crc_byte_load_split",
    "\{vars}, ∀ b : \{w8}, \{at_s} → sl_triple(st(APPEND(v, [\{i("word_add(P, J)")}]), l, \{reg("xs", one)}), [Load(T_i32, SOME((Tp_i8, U)), al, 0)], st(APPEND(v, [\{i("deserialise_i32(sign_extend(U, 4, [b]))")}]), l, \{reg("xs", one)}))",
    "sl_load_packed_i32",
    [
      frame("1"),
      "word_add((P : \{w}), (J : \{w}))",
      "(al : Num)",
      "0",
      "Tp_i8",
      "U",
      "[(b : \{w8})]",
    ],
    at_s,
    seq([
      @simp.rewrite_tac(ths([@lists.thm("LENGTH"), @wasm.thm("tp_num_length")])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
    ]),
  )
  let ivars = "∀ v : List[Value], ∀ l : List[Value], ∀ TB : \{w}, ∀ xs : List[\{w}], ∀ P : \{w}, ∀ bs : \{lb}, ∀ fp : \{rty}, ∀ J : \{w}, ∀ al : Num"
  let _ = lemma(
    "st_crc_byte_load",
    "\{ivars}, val(P) + LENGTH(bs) <= 4294967296 && val(J) < LENGTH(bs) → sl_triple(st(APPEND(v, [\{i("word_add(P, J)")}]), l, \{reg("xs", "bs")}), [Load(T_i32, SOME((Tp_i8, U)), al, 0)], st(APPEND(v, [\{i("word_zx(EL(val(J), bs))")}]), l, \{reg("xs", "bs")}))",
    seq([
      @simp.rewrite_tac(ths([@equal.gsym(@logic.thm("deserialise_byte"))])),
      index_tac(
        "split1",
        ["(bs : \{lb})", "val((J : \{w}))"],
        "st_crc_byte_load_split",
        1,
      ),
    ]),
  )
  let _ = lemma(
    "st_crc_tab_load",
    "∀ v : List[Value], ∀ l : List[Value], ∀ TB : \{w}, ∀ xs : List[\{w}], ∀ P : \{w}, ∀ bs : \{lb}, ∀ fp : \{rty}, ∀ J : \{w}, ∀ al : Num, ∀ off : Num, val(TB) + 4 * LENGTH(xs) <= 4294967296 && MOD(off, 4) == 0 && val(J) + DIV(off, 4) < LENGTH(xs) → sl_triple(st(APPEND(v, [\{i("word_add(TB, word_jshl(J, word(2)))")}]), l, \{reg("xs", "bs")}), [Load(T_i32, NONE, al, off)], st(APPEND(v, [\{i("EL(val(J) + DIV(off, 4), xs)")}]), l, \{reg("xs", "bs")}))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List([
            tm("(xs : List[\{w}])"),
            tm("val((J : \{w})) + DIV((off : Num), 4)"),
          ]),
          @logic.thm("split_el"),
        ),
      ),
      @simp.asm_rewrite_tac(ths([])),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @logic.use_eqs(t => @logic.eq_of(t, "EL")),
      @logic.subst_only("xs"),
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List(
            [
              "(v : List[Value])",
              "(l : List[Value])",
              "val((TB : \{w}))",
              "(ys : List[\{w}])",
              "(x : \{w})",
              "(zs : List[\{w}])",
              "(gs : List[Value]) => (ms : Num) => star(pts(val((P : \{w})), (bs : \{lb})), (fp : \{rty})(gs, ms))",
              "word_add((TB : \{w}), word_jshl((J : \{w}), word(2)))",
              "(al : Num)",
              "(off : Num)",
            ].map(tm),
          ),
          @logic.thm("st_arr_load"),
        ),
      ),
      @simp.rewrite_tac(ths([])),
      @tactics.disch_then(th => @tactics.match_mp_tac(th)),
      @tactics.first_x_assum(th => {
        if @logic.eq_of(@kernel.concl(th), "LENGTH") {
          @simp.rewrite_tac(ths([th]))
        } else {
          @tactics.no_tac
        }
      }),
      @tactics.match_mp_tac(@logic.thm("tab_addr")),
      @tactics.exists_tac(
        tm(
          "LENGTH(APPEND((ys : List[\{w}]), CONS((x : \{w}), (zs : List[\{w}]))))",
        ),
      ),
      @simp.asm_rewrite_tac(ths([])),
    ]),
  )
}

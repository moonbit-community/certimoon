// The loads CRC-32 makes, as sym_prove rules on exact states whose memory
// is two regions and a frame:
//
//   star(arr(val(TB), xs), star(pts(val(P), bs), fp(gs, ms)))
//
// the tables, the words xs at TB, and the input, the bytes bs at P.
//
// - st_crc_tab_load: i32.load at TB + (J << 2) with offset off reads the
//   word EL(val(J) + off / 4, xs);
// - st_crc_word_load: i32.load at P + J reads the bytes J to J + 3 of bs
//   as a little-endian word;
// - st_crc_byte_load: i32.load8_u at P + J reads byte J of bs.
//
// Each is first proved with the list split at what it reads (the _split
// rules, from the core logic's sl_load_i32, sl_load_packed_i32 and
// st_arr_load), then with the split found from the index.

///|
/// The precondition of a rule, with a frame p, as the core's entailments
/// take it apart: the stack and locals equal v and l, the heap split.
fn region_ent(at : @kernel.Thm) -> @tactics.Tactic raise {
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
    at,
  ]
  seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @simp.rewrite_tac(ths([@logic.thm("st"), @logic.thm("star_pure_r"), @class.thm("ETA_AX")])),
    @tactics.repeat_tac(@tactics.strip_tac),
    subst_vars(),
    @tactics.try_tac(@tactics.exists_tac(tm("(v : List[Value])"))),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths(rws))),
    @tactics.rule_assum_tac(th => @equal.conv_rule(@calc_num.num_reduce_conv, th)),
    @simp.rewrite_tac(ths(rws)),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
    @simp.asm_rewrite_tac(ths(rws)),
  ])
}

///|
/// A rule from a core load rule `base` at `args` (its frame first), by
/// consequence: the core rule's precondition and postcondition from and to
/// the exact states, `at` the address the load reads.
fn region_rule(
  name : String,
  stmt : String,
  base : String,
  args : Array[String],
  at : String,
  len : @tactics.Tactic,
) -> Unit raise {
  ignore(
    lemma(name, stmt, () => {
      let inst = @bool.ispecl(@list.List(args.map(tm)), @logic.thm(base))
      let (_, triple) = @basics.dest_imp(@kernel.concl(inst))
      let (_, parts) = @basics.strip_comb(triple)
      guard parts.to_array() is [p, _, q] else {
        raise Failure("region_rule: " + base)
      }
      let at_th = @kernel.assume_rule(tm(at))
      seq([
        @tactics.repeat_tac(@tactics.strip_tac),
        @tactics.match_mp_tac(@logic.thm("sl_conseq")),
        @tactics.exists_tac(p),
        @tactics.exists_tac(q),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(@list.List([
          solve(seq([@tactics.match_mp_tac(inst), len])),
          solve(region_ent(at_th)),
        ])),
      ])
    }),
  )
}

///|
fn prove_crc_rules() -> Unit raise {
  let w = w32
  let lb = "List[\{w8}]"
  let i = (x : String) => "V_num(ConstInt32(\{x}))"
  let region = (xs : String, bs : String) => "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => star(arr(val(TB), \{xs}), star(pts(val(P), \{bs}), fp(gs, ms)), h)"
  let val_word = [@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]
  // splitting a list at an index, with fresh names for what is there
  let _ = lemma(
    "split_el",
    "∀ l : List[A], ∀ k : Num, k < LENGTH(l) → (∃ ys : List[A], ∃ x : A, ∃ zs : List[A], l == APPEND(ys, CONS(x, zs)) && LENGTH(ys) == k && EL(k, l) == x)",
    () => seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      have(
        "∃ vi : List[A], ∃ vs : List[A], LENGTH(vi) == (k : Num) && (l : List[A]) == APPEND(vi, CONS(EL(k, l), vs))",
        seq([@tactics.match_mp_tac(@logic.thm("split_at")), @tactics.first_assum(th => @tactics.accept_tac(th))]),
      ),
      @tactics.first_x_assum(th => @tactics.strip_assume_tac(th)),
      @tactics.exists_tac(tm("(vi : List[A])")),
      @tactics.exists_tac(tm("EL((k : Num), (l : List[A]))")),
      @tactics.exists_tac(tm("(vs : List[A])")),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(@list.List([solve(@tactics.first_assum(th => @tactics.accept_tac(th))), solve(@simp.rewrite_tac(ths([])))])),
    ]),
  )
  let _ = lemma(
    "length3",
    "∀ t : \{lb}, 3 <= LENGTH(t) → (∃ a : \{w8}, ∃ b : \{w8}, ∃ c : \{w8}, ∃ r : \{lb}, t == CONS(a, CONS(b, CONS(c, r))))",
    () => seq([
      @tactics.gen_tac,
      @tactics.disch_tac,
      have("LENGTH((t : \{lb})) == SUC(SUC(SUC(LENGTH(t) - 3)))", @int.asm_arith_tac),
      @tactics.pop_assum(th => @tactics.mp_tac(th)),
      @simp.rewrite_tac(ths([@lists.thm("LENGTH_EQ_CONS")])),
      @tactics.repeat_tac(@tactics.strip_tac),
      subst_vars(),
      @meson.meson_tac(ths([])),
    ]),
  )
  let len_vi = (t : @kernel.Term) => @logic.eq_of(t, "LENGTH")
  let _ = lemma(
    "split4",
    "∀ bs : \{lb}, ∀ j : Num, j + 4 <= LENGTH(bs) → (∃ ys : \{lb}, ∃ b0 : \{w8}, ∃ b1 : \{w8}, ∃ b2 : \{w8}, ∃ b3 : \{w8}, ∃ zs : \{lb}, bs == APPEND(ys, APPEND([b0, b1, b2, b3], zs)) && LENGTH(ys) == j && EL(j, bs) == b0 && EL(j + 1, bs) == b1 && EL(j + 2, bs) == b2 && EL(j + 3, bs) == b3)",
    () => {
      let e = "(bs : \{lb}) == APPEND((vi : \{lb}), CONS(EL((j : Num), bs), (vs : \{lb})))"
      let bs_eq = (t : @kernel.Term) => @basics.is_eq(t) && (@equal.lhs(t) catch { _ => t }) is Var("bs", _)
      let el = seq([
        @tactics.first_assum(th => if bs_eq(@kernel.concl(th)) {
          @simp.once_rewrite_tac(ths([th]))
        } else {
          @tactics.no_tac
        }),
        @simp.rewrite_tac(ths([@lists.thm("EL_APPEND")])),
        @logic.use_eqs(len_vi),
        @simp.rewrite_tac(
          ths([
            @int.arith_rule(tm("∀ m : Num, ∀ n : Num, !(m + n < m)")),
            @arith.thm("ADD_SUB2"),
            @lists.thm("EL_CONS"),
          ]),
        ),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @simp.rewrite_tac(ths([@lists.thm("EL_CONS")])),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @simp.rewrite_tac(ths([])),
      ])
      seq([
        @tactics.repeat_tac(@tactics.strip_tac),
        have(
          "∃ vi : \{lb}, ∃ vs : \{lb}, LENGTH(vi) == (j : Num) && (bs : \{lb}) == APPEND(vi, CONS(EL(j, bs), vs))",
          seq([@tactics.match_mp_tac(@logic.thm("split_at")), @int.asm_arith_tac]),
        ),
        @tactics.first_x_assum(th => @tactics.strip_assume_tac(th)),
        have(
          "3 <= LENGTH((vs : \{lb}))",
          seq([
            @tactics.first_assum(th => if @kernel.concl(th) == tm(e) {
              @tactics.mp_tac(@equal.ap_term(tm("(LENGTH : (\{lb}) -> Num)"), th))
            } else {
              @tactics.no_tac
            }),
            @simp.rewrite_tac(ths([@lists.thm("LENGTH_APPEND"), @lists.thm("LENGTH")])),
            @int.asm_arith_tac,
          ]),
        ),
        have(
          "∃ a : \{w8}, ∃ b : \{w8}, ∃ c : \{w8}, ∃ r : \{lb}, (vs : \{lb}) == CONS(a, CONS(b, CONS(c, r)))",
          seq([@tactics.match_mp_tac(@logic.thm("length3")), @tactics.first_assum(th => @tactics.accept_tac(th))]),
        ),
        @tactics.first_x_assum(th => @tactics.strip_assume_tac(th)),
        @tactics.exists_tac(tm("(vi : \{lb})")),
        @tactics.exists_tac(tm("EL((j : Num), (bs : \{lb}))")),
        @tactics.exists_tac(tm("(a : \{w8})")),
        @tactics.exists_tac(tm("(b : \{w8})")),
        @tactics.exists_tac(tm("(c : \{w8})")),
        @tactics.exists_tac(tm("(r : \{lb})")),
        @simp.rewrite_tac(ths([@lists.thm("APPEND")])),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(@list.List([
          solve(seq([@logic.subst_only("vs"), @tactics.first_assum(th => @tactics.accept_tac(th))])),
          solve(@tactics.first_assum(th => @tactics.accept_tac(th))),
          solve(@simp.rewrite_tac(ths([]))),
          solve(seq([@logic.subst_only("vs"), el])),
        ])),
      ])
    },
  )
  let _ = lemma(
    "split1",
    "∀ bs : \{lb}, ∀ j : Num, j < LENGTH(bs) → (∃ ys : \{lb}, ∃ b : \{w8}, ∃ zs : \{lb}, bs == APPEND(ys, APPEND([b], zs)) && LENGTH(ys) == j && EL(j, bs) == b)",
    () => seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.rewrite_tac(ths([@lists.thm("APPEND")])),
      @tactics.match_mp_tac(@logic.thm("split_el")),
      @tactics.first_assum(th => @tactics.accept_tac(th)),
    ]),
  )
  let _ = lemma(
    "deserialise_byte",
    "∀ b : \{w8}, deserialise_i32(sign_extend(U, 4, [b])) == word_zx(b)",
    () => seq([
      @tactics.gen_tac,
      @tactics.subst1_tac(@int.arith_rule(tm("4 == SUC(SUC(SUC(SUC(0))))"))),
      @simp.rewrite_tac(
        ths(
          ["sign_extend", "bytes_takefill", "takefill", "deserialise_i32", "num_of_bytes", "zero_byte"].map(@wasm.thm) +
          [@words.thm("VAL_WORD_0"), @arith.thm("MULT_CLAUSES"), @arith.thm("ADD_CLAUSES"), @words.thm("word_zx")],
        ),
      ),
    ]),
  )
  let _ = lemma(
    "data_addr",
    "∀ P : \{w}, ∀ J : \{w}, ∀ N : Num, val(P) + N <= 4294967296 && val(J) < N → val(word_add(P, J)) == val(P) + val(J)",
    () => seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.rewrite_tac(ths([@words.thm("VAL_WORD_ADD"), @words.thm("DIMINDEX_32")])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.match_mp_tac(@arith.thm("MOD_LT")),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "tab_addr",
    "∀ TB : \{w}, ∀ J : \{w}, ∀ N : Num, ∀ off : Num, val(TB) + 4 * N <= 4294967296 && MOD(off, 4) == 0 && val(J) + DIV(off, 4) < N → val(word_add(TB, word_jshl(J, word(2)))) + off == val(TB) + 4 * (val(J) + DIV(off, 4))",
    () => seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.rewrite_tac(ths([@words.thm("word_jshl"), @words.thm("VAL_WORD_ADD"), @words.thm("VAL_WORD_SHL")] + val_word)),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      have("MOD(4 * val((J : \{w})), 4294967296) == 4 * val(J)", seq([@tactics.match_mp_tac(@arith.thm("MOD_LT")), @int.asm_arith_tac])),
      @simp.asm_rewrite_tac(ths([])),
      have(
        "MOD(val((TB : \{w})) + 4 * val((J : \{w})), 4294967296) == val(TB) + 4 * val(J)",
        seq([@tactics.match_mp_tac(@arith.thm("MOD_LT")), @int.asm_arith_tac]),
      ),
      @simp.asm_rewrite_tac(ths([])),
      @tactics.mp_tac(@bool.ispecl(@list.List([tm("(off : Num)"), tm("4")]), @arith.thm("DIVISION"))),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.asm_rewrite_tac(ths([])),
      @int.arith_tac,
    ]),
  )
  // the rules with the list split at what they read
  let vars = "∀ v : List[Value], ∀ l : List[Value], ∀ TB : \{w}, ∀ xs : List[\{w}], ∀ P : \{w}, ∀ fp : \{rty}, ∀ J : \{w}, ∀ al : Num, ∀ ys : \{lb}, ∀ zs : \{lb}"
  let at = "val(word_add((P : \{w}), (J : \{w}))) == val(P) + LENGTH((ys : \{lb}))"
  let frame = (n : String) => "(vs0 : List[Value]) => (ls : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => vs0 == (v : List[Value]) && ls == (l : List[Value]) && star(arr(val((TB : \{w})), (xs : List[\{w}])), star(pts(val((P : \{w})), (ys : \{lb})), star(pts(val(P) + LENGTH(ys) + \{n}, (zs : \{lb})), (fp : \{rty})(gs, ms))), h)"
  let four = "APPEND(ys, APPEND([b0, b1, b2, b3], zs))"
  region_rule(
    "st_crc_word_load_split",
    "\{vars}, ∀ b0 : \{w8}, ∀ b1 : \{w8}, ∀ b2 : \{w8}, ∀ b3 : \{w8}, \{at} → sl_triple(st(APPEND(v, [\{i("word_add(P, J)")}]), l, \{region("xs", four)}), [Load(T_i32, NONE, al, 0)], st(APPEND(v, [\{i("deserialise_i32([b0, b1, b2, b3])")}]), l, \{region("xs", four)}))",
    "sl_load_i32",
    [frame("4"), "word_add((P : \{w}), (J : \{w}))", "(al : Num)", "0", "[(b0 : \{w8}), (b1 : \{w8}), (b2 : \{w8}), (b3 : \{w8})]"],
    at,
    seq([@simp.rewrite_tac(ths([@lists.thm("LENGTH")])), @tactics.conv_tac(@calc_num.num_reduce_conv)]),
  )
  let one = "APPEND(ys, APPEND([b], zs))"
  region_rule(
    "st_crc_byte_load_split",
    "\{vars}, ∀ b : \{w8}, \{at} → sl_triple(st(APPEND(v, [\{i("word_add(P, J)")}]), l, \{region("xs", one)}), [Load(T_i32, SOME((Tp_i8, U)), al, 0)], st(APPEND(v, [\{i("deserialise_i32(sign_extend(U, 4, [b]))")}]), l, \{region("xs", one)}))",
    "sl_load_packed_i32",
    [frame("1"), "word_add((P : \{w}), (J : \{w}))", "(al : Num)", "0", "Tp_i8", "U", "[(b : \{w8})]"],
    at,
    seq([@simp.rewrite_tac(ths([@lists.thm("LENGTH"), @wasm.thm("tp_num_length")])), @tactics.conv_tac(@calc_num.num_reduce_conv)]),
  )
  // the rules by index
  let ivars = "∀ v : List[Value], ∀ l : List[Value], ∀ TB : \{w}, ∀ xs : List[\{w}], ∀ P : \{w}, ∀ bs : \{lb}, ∀ fp : \{rty}, ∀ J : \{w}, ∀ al : Num"
  let _ = lemma(
    "st_crc_word_load",
    "\{ivars}, val(P) + LENGTH(bs) <= 4294967296 && val(J) + 4 <= LENGTH(bs) → sl_triple(st(APPEND(v, [\{i("word_add(P, J)")}]), l, \{region("xs", "bs")}), [Load(T_i32, NONE, al, 0)], st(APPEND(v, [\{i("deserialise_i32([EL(val(J), bs), EL(val(J) + 1, bs), EL(val(J) + 2, bs), EL(val(J) + 3, bs)])")}]), l, \{region("xs", "bs")}))",
    () => index_tac("split4", ["(bs : \{lb})", "val((J : \{w}))"], "st_crc_word_load_split", 4),
  )
  let _ = lemma(
    "st_crc_byte_load",
    "\{ivars}, val(P) + LENGTH(bs) <= 4294967296 && val(J) < LENGTH(bs) → sl_triple(st(APPEND(v, [\{i("word_add(P, J)")}]), l, \{region("xs", "bs")}), [Load(T_i32, SOME((Tp_i8, U)), al, 0)], st(APPEND(v, [\{i("word_zx(EL(val(J), bs))")}]), l, \{region("xs", "bs")}))",
    () => seq([
      @simp.rewrite_tac(ths([@equal.gsym(@logic.thm("deserialise_byte"))])),
      index_tac("split1", ["(bs : \{lb})", "val((J : \{w}))"], "st_crc_byte_load_split", 1),
    ]),
  )
  let _ = lemma(
    "st_crc_tab_load",
    "∀ v : List[Value], ∀ l : List[Value], ∀ TB : \{w}, ∀ xs : List[\{w}], ∀ P : \{w}, ∀ bs : \{lb}, ∀ fp : \{rty}, ∀ J : \{w}, ∀ al : Num, ∀ off : Num, val(TB) + 4 * LENGTH(xs) <= 4294967296 && MOD(off, 4) == 0 && val(J) + DIV(off, 4) < LENGTH(xs) → sl_triple(st(APPEND(v, [\{i("word_add(TB, word_jshl(J, word(2)))")}]), l, \{region("xs", "bs")}), [Load(T_i32, NONE, al, off)], st(APPEND(v, [\{i("EL(val(J) + DIV(off, 4), xs)")}]), l, \{region("xs", "bs")}))",
    () => seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.mp_tac(
        @bool.ispecl(@list.List([tm("(xs : List[\{w}])"), tm("val((J : \{w})) + DIV((off : Num), 4)")]), @logic.thm("split_el")),
      ),
      @simp.asm_rewrite_tac(ths([])),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @logic.use_eqs(t => @logic.eq_of(t, "EL")),
      @logic.subst_only("xs"),
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List(
            [
              "(v : List[Value])", "(l : List[Value])", "val((TB : \{w}))", "(ys : List[\{w}])", "(x : \{w})", "(zs : List[\{w}])",
              "(gs : List[Value]) => (ms : Num) => star(pts(val((P : \{w})), (bs : \{lb})), (fp : \{rty})(gs, ms))",
              "word_add((TB : \{w}), word_jshl((J : \{w}), word(2)))", "(al : Num)", "(off : Num)",
            ].map(tm),
          ),
          @logic.thm("st_arr_load"),
        ),
      ),
      @simp.rewrite_tac(ths([])),
      @tactics.disch_then(th => @tactics.match_mp_tac(th)),
      @tactics.first_x_assum(th => if @logic.eq_of(@kernel.concl(th), "LENGTH") {
        @simp.rewrite_tac(ths([th]))
      } else {
        @tactics.no_tac
      }),
      @tactics.match_mp_tac(@logic.thm("tab_addr")),
      @tactics.exists_tac(tm("LENGTH(APPEND((ys : List[\{w}]), CONS((x : \{w}), (zs : List[\{w}]))))")),
      @simp.asm_rewrite_tac(ths([])),
    ]),
  )
}

///|
/// A rule by index from its _split rule: the list split by `split` at the
/// index (`args`), the bytes read renamed, and the address checked.
fn index_tac(split : String, args : Array[String], rule : String, n : Int) -> @tactics.Tactic raise {
  let lb = "List[\{w8}]"
  seq([
    @tactics.repeat_tac(@tactics.strip_tac),
    @tactics.mp_tac(@bool.ispecl(@list.List(args.map(tm)), @logic.thm(split))),
    @simp.asm_rewrite_tac(ths([])),
    @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
    @logic.use_eqs(t => @logic.eq_of(t, "EL")),
    @logic.subst_only("bs"),
    @tactics.match_mp_tac(@logic.thm(rule)),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@lists.thm("LENGTH_APPEND"), @lists.thm("LENGTH")]))),
    @tactics.first_assum(th => if @logic.eq_of(@kernel.concl(th), "LENGTH") {
      @simp.rewrite_tac(ths([th]))
    } else {
      @tactics.no_tac
    }),
    @tactics.match_mp_tac(@logic.thm("data_addr")),
    @tactics.exists_tac(tm("LENGTH((ys : \{lb})) + \{n}")),
    @int.asm_arith_tac,
  ])
}

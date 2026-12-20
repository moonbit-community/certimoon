// Discharge the effective-address condition once, then split at the
// logical index. Alignment hints are independent of the immediate offset.

///|
fn prove_slices() -> Unit raise {
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let _ = lemma(
    "byte_offset_addr",
    "∀ P : Word[32], ∀ J : Word[32], ∀ N : Num, ∀ off : Num, val(P) + N <= 4294967296 && val(J) + off < N → val(word_add(P, J)) + off == val(P) + (val(J) + off)",
    seq([
      strip,
      have(
        "val((P : Word[32])) + val((J : Word[32])) < 4294967296", @int.asm_arith_tac,
      ),
      @simp.asm_simp_tac(ths([thm("val_add_nowrap"), @arith.thm("ADD_ASSOC")])),
    ]),
  )
  let _ = lemma(
    "array_offset_addr",
    "∀ P : Word[32], ∀ J : Word[32], ∀ N : Num, ∀ off : Num, val(P) + 4 * N <= 4294967296 && MOD(off, 4) == 0 && val(J) + DIV(off, 4) < N → val(word_add(P, word_jshl(J, word(2)))) + off == val(P) + 4 * (val(J) + DIV(off, 4))",
    seq([
      strip,
      @simp.rewrite_tac(
        ths(
          [
            "word_jshl", "VAL_WORD_ADD", "VAL_WORD_SHL", "VAL_WORD", "DIMINDEX_32",
          ].map(@words.thm),
        ),
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      have("4 * val((J : Word[32])) < 4294967296", @int.asm_arith_tac),
      have(
        "val((P : Word[32])) + 4 * val((J : Word[32])) < 4294967296", @int.asm_arith_tac,
      ),
      @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
      @tactics.mp_tac(
        readonly_inst(@arith.thm("DIVISION"), ["(off : Num)", "4"]),
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.asm_rewrite_tac(ths([])),
      @int.arith_tac,
    ]),
  )
  for byte in [true, false] {
    let ty = if byte { w8 } else { w32 }
    let region = if byte { "pts" } else { "arr" }
    let index = if byte { "val(J) + off" } else { "val(J) + DIV(off, 4)" }
    let addr = if byte {
      "word_add(P, J)"
    } else {
      "word_add(P, word_jshl(J, word(2)))"
    }
    let hyp = if byte {
      "val(P) + LENGTH(xs) <= 4294967296"
    } else {
      "val(P) + 4 * LENGTH(xs) <= 4294967296 && MOD(off, 4) == 0"
    }
    let vars = "∀ v : List[Value], ∀ l : List[Value], ∀ P : Word[32], ∀ xs : List[\{ty}], ∀ fp : \{rty}, ∀ J : Word[32], ∀ al : Num, ∀ off : Num, "
    let whole = (xs : String) => {
      "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => star(\{region}(val(P), \{xs}), fp(gs, ms), h)"
    }
    let pre = "\{hyp} && \{index} < LENGTH(xs) → "
    let ix = if byte {
      "val((J : Word[32])) + (off : Num)"
    } else {
      "val((J : Word[32])) + DIV((off : Num), 4)"
    }
    let split = "LENGTH((vi : List[\{ty}])) == \{ix}"
    let eq = "(xs : List[\{ty}]) == APPEND((vi : List[\{ty}]), CONS(EL(\{ix}, xs), (vs : List[\{ty}])))"
    let proof = (base : String) => {
      seq([
        strip,
        have(
          "∃ vi : List[\{ty}], ∃ vs : List[\{ty}], \{split} && \{eq}",
          seq([
            @tactics.match_mp_tac(thm("split_at")),
            @tactics.first_assum(th => @tactics.accept_tac(th)),
          ]),
        ),
        @tactics.first_x_assum(th => @tactics.strip_assume_tac(th)),
        @tactics.undisch_then(tm(eq), th => @simp.once_rewrite_tac(ths([th]))),
        @tactics.undisch_then(tm(split), th => {
          seq([
            @tactics.assume_tac(th),
            @simp.rewrite_tac(
              ths([@equal.gsym(th), thm("el_split"), thm("list_update_split")]),
            ),
          ])
        }),
        @tactics.match_mp_tac(thm(base)),
        @simp.asm_rewrite_tac(ths([])),
        @tactics.match_mp_tac(
          thm(if byte { "byte_offset_addr" } else { "array_offset_addr" }),
        ),
        @tactics.exists_tac(tm("LENGTH((xs : List[\{ty}]))")),
        @simp.asm_rewrite_tac(ths([])),
      ])
    }
    let read = if byte {
      "word_zx(EL(\{index}, xs))"
    } else {
      "EL(\{index}, xs)"
    }
    let write = if byte { "word_zx(x)" } else { "x" }
    let lp = if byte { "SOME((Tp_i8, U))" } else { "NONE" }
    let sp = if byte { "SOME(Tp_i8)" } else { "NONE" }
    let load = lemma(
      if byte {
        "st_load_byte_offset"
      } else {
        "st_arr_load_offset"
      },
      vars +
      pre +
      "sl_triple(st(APPEND(v, [V_num(ConstInt32(\{addr}))]), l, \{whole("xs")}), [Load(T_i32, \{lp}, al, off)], st(APPEND(v, [V_num(ConstInt32(\{read}))]), l, \{whole("xs")}))",
      proof(if byte { "st_load_byte_split" } else { "st_arr_load" }),
    )
    let store = lemma(
      if byte {
        "st_store_byte_offset"
      } else {
        "st_arr_store_offset"
      },
      vars +
      "∀ x : Word[32], " +
      pre +
      "sl_triple(st(APPEND(v, [V_num(ConstInt32(\{addr})), V_num(ConstInt32(x))]), l, \{whole("xs")}), [Store(T_i32, \{sp}, al, off)], st(v, l, \{whole("list_update(xs, \{index}, \{write})")}))",
      proof(if byte { "st_store_byte_split" } else { "st_arr_store" }),
    )
    if byte {
      for (name, th) in [("st_load_byte_at", load), ("st_store_byte_at", store)] {
        let args = [
          "(v : List[Value])",
          "(l : List[Value])",
          "(P : Word[32])",
          "(xs : List[Word[8]])",
          "(fp : \{rty})",
          "(J : Word[32])",
          "(al : Num)",
          "0",
        ]
        record(
          name,
          @bool.gen_all(
            @simp.rewrite_rule(ths([@arith.thm("ADD_CLAUSES")]))(
              readonly_inst(th, args),
            ),
          ),
        )
      }
    }
  }
  prove_prefix_store()
}

///|
fn prove_prefix_store() -> Unit raise {
  let rw = (ts : Array[@kernel.Thm]) => @simp.rewrite_tac(ths(ts))
  let assoc = @equal.gsym(@lists.thm("APPEND_ASSOC"))
  let _ = lemma(
    "prefix_append_byte",
    "∀ out : List[Word[8]], ∀ u : Word[8], ∀ tail : List[Word[8]], ∀ b : Word[8], list_update(APPEND(out, CONS(u, tail)), LENGTH(out), b) == APPEND(APPEND(out, [b]), tail)",
    rw([thm("list_update_split"), assoc, @lists.thm("APPEND")]),
  )
  let _ = lemma(
    "prefix_untouched_suffix",
    "∀ out : List[Word[8]], ∀ u : Word[8], ∀ tail : List[Word[8]], ∀ b : Word[8], ∀ i : Num, i < LENGTH(tail) → EL(LENGTH(out) + 1 + i, list_update(APPEND(out, CONS(u, tail)), LENGTH(out), b)) == EL(i, tail)",
    seq([
      rw([
        thm("list_update_split"),
        @lists.thm("EL_APPEND"),
        arith("∀ n : Num, ∀ i : Num, !(n + 1 + i < n)"),
        arith("∀ n : Num, ∀ i : Num, n + 1 + i - n == SUC(i)"),
        @lists.thm("EL"),
        @lists.thm("TL"),
      ]),
    ]),
  )
  let r = (xs : String) => {
    "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => star(pts(dst, \{xs}), fp(gs, ms), h)"
  }
  let _ = lemma(
    "st_store_byte_append",
    "∀ v : List[Value], ∀ l : List[Value], ∀ dst : Num, ∀ out : List[Word[8]], ∀ u : Word[8], ∀ tail : List[Word[8]], ∀ fp : \{rty}, ∀ k : Word[32], ∀ al : Num, ∀ off : Num, ∀ b : Word[8], val(k) + off == dst + LENGTH(out) → sl_triple(st(APPEND(v, [V_num(ConstInt32(k)), V_num(ConstInt32(word_zx(b)))]), l, \{r("APPEND(out, CONS(u, tail))")}), [Store(T_i32, SOME(Tp_i8), al, off)], st(v, l, \{r("APPEND(APPEND(out, [b]), tail)")}))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.mp_tac(
        readonly_inst(thm("st_store_byte_split"), [
          "(v : List[Value])",
          "(l : List[Value])",
          "(dst : Num)",
          "(out : List[Word[8]])",
          "(u : Word[8])",
          "(tail : List[Word[8]])",
          "(fp : \{rty})",
          "(k : Word[32])",
          "(al : Num)",
          "(off : Num)",
          "(word_zx((b : Word[8])) : Word[32])",
        ]),
      ),
      rw([assoc, @lists.thm("APPEND"), thm("byte_roundtrip")]),
    ]),
  )
}

///|
/// Focus the nth region of a right-associated separating conjunction,
/// retaining all other regions (including the final frame) in order.
/// Works on any mix of pts and arr, and under binders via once_depth_conv.
pub fn focus_region(index : Int32) -> @equal.Conv {
  t => {
    guard index >= 0 && args_of(t, "star", 2) is Some([_, _]) else {
      raise Failure("focus_region: expected a separating conjunction")
    }
    if index == 0 {
      return @kernel.refl(t)
    }
    let inner = @equal.rand_conv(focus_region(index - 1))(t)
    @kernel.trans(
      inner,
      @simp.rewr_conv(thm("star_left_comm"))(@equal.rhs(@kernel.concl(inner))),
    )
  }
}

// RFC 1950 header, preset-dictionary DICTID, and Adler-32 trailer definitions
// and word/memory helper lemmas for the `#hol.wat` source framing kernels.

///|
fn define_framing() -> Unit raise {
  @logic.def_q(
    "zready",
    @quote.q(
      "zready(input,size) == (!(size < 4096) && zheader_valid(input) && !has_dictionary(input))",
    ),
  )
  @logic.def_q(
    "zhead",
    @quote.q(
      (
        #|zhead(input,size) ==
        #|  (if zready(input,size) {
        #|    word(zwindow(input))
        #|  } else if size < 4096 {
        #|    word(4294967292)
        #|  } else if !zheader_valid(input) {
        #|    word(4294967295)
        #|  } else {
        #|    word(4294967293)
        #|  } : Word[32])
      ),
    ),
  )
  @logic.def_q(
    "zid_ok",
    @quote.q(
      "zid_ok(input,seed,(has : Word[32])) == (!(has == word(0)) && adler_trailer(input,2) == adler32(seed))",
    ),
  )
  @logic.def_q(
    "zid_result",
    @quote.q(
      (
        #|zid_result(input,seed,has) ==
        #|  (if zid_ok(input,seed,has) {
        #|    word(zwindow(input))
        #|  } else if has == word(0) {
        #|    word(4294967291)
        #|  } else {
        #|    word(4294967290)
        #|  } : Word[32])
      ),
    ),
  )
}

///|
fn framing_rules() -> Unit raise {
  let w = @words.thm
  let small = @logic.lemma_q(
    "zval",
    @quote.q("∀ m : Num, m < 4294967296 → val((word(m) : Word[32])) == m"),
    seq([
      strip(),
      rw([w("VAL_WORD"), w("DIMINDEX_32")]),
      calc(),
      asimp([@arith.thm("MOD_LT")]),
    ]),
  )
  let x32 = src_word_var("x")
  for (k_q, m) in [(@quote.q("1"), "1"), (@quote.q("4"), "15")] {
    @logic.record(
      "zmask_" + m,
      @equal.conv_rule(
        @calc_num.num_reduce_conv,
        @bool.gen(
          x32,
          @proofutil.at_q("val_low_mask", [@quote.q("x"), k_q], ctx=[x32]),
        ),
      ),
    )
  }
  for
    (k, k_w) in [
      ("4", @quote.q("(word(4) : Word[32])")),
      ("5", @quote.q("(word(5) : Word[32])")),
    ] {
    let rule = @proofutil.at_q("val_jushr", [@quote.q("x"), k_w], ctx=[x32])
    @logic.record(
      "zshr_" + k,
      @bool.gen_all(
        @simp.rewrite_rule(ths([]))(
          @equal.conv_rule(
            @calc_num.num_reduce_conv,
            @simp.rewrite_rule(ths([w("VAL_WORD"), w("DIMINDEX_32")]))(rule),
          ),
        ),
      ),
    )
  }
  let _ = @logic.lemma_q(
    "zwindow_word",
    @quote.q(
      (
        #|∀ x : Word[8],
        #|  DIV(val(x),16) <= 7 →
        #|    word_jshl(
        #|      (word(1) : Word[32]),
        #|      word_add(word_jushr(word_zx(x),word(4)),word(8))) ==
        #|      word(EXP(2,DIV(val(x),16)+8)) &&
        #|    EXP(2,DIV(val(x),16)+8) <= 32768
      ),
    ),
    seq([
      strip(),
      @logic.have_q(
        @quote.q(
          "DIV(val((x : Word[8])),16)+8 < 32 && DIV(val((x : Word[8])),16)+8 < 4294967296",
        ),
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      @logic.have_q(
        @quote.q("EXP(2,DIV(val((x : Word[8])),16)+8) <= EXP(2,15)"),
        seq([rw([@arith.thm("LE_EXP")]), @int.asm_arith_tac]),
      ),
      @tactics.pop_assum(t => @tactics.mp_tac(t)),
      rw([
        w("word_jushr"),
        w("word_ushr"),
        thm("val_byte_zx"),
        w("VAL_WORD"),
        w("DIMINDEX_32"),
      ]),
      calc(),
      strip(),
      asimp([
        @equal.gsym(w("WORD_ADD")),
        w("word_jshl"),
        w("VAL_WORD"),
        w("DIMINDEX_32"),
        @arith.thm("MOD_LT"),
        w("WORD_SHL_WORD"),
        @arith.thm("MULT_CLAUSES"),
      ]),
      calc(),
      asimp([@arith.thm("MOD_LT"), w("WORD_SHL_WORD"), @arith.thm("MULT_CLAUSES")]),
    ]),
  )
  let _ = @logic.lemma_q(
    "zsub_lt",
    @quote.q(
      (
        #|∀ x : Num, ∀ y : Num, ∀ z : Num,
        #|  y <= x && x < 4294967296 && z < 4294967296 →
        #|    (word_ult((word_sub(word(x),word(y)) : Word[32]),word(z)) == (x < y+z))
      ),
    ),
    seq([
      strip(),
      @logic.have_q(@quote.q("(y : Num) < 4294967296"), @int.asm_arith_tac),
      rw([thm("val_ult"), w("VAL_WORD_SUB_CASES")]),
      asimp([small]),
      @int.asm_arith_tac,
    ]),
  )
  let input = src_bytes_var("input")
  let idx = src_num_var("i")
  let out = src_bytes_var("out")
  let _ = @logic.lemma_q(
    "ztag_equal",
    @quote.q(
      (
        #|∀ input : List[Word[8]], ∀ i : Num, ∀ out : List[Word[8]],
        #|  ((word(adler_trailer(input,i)) : Word[32]) == word(adler32(out))) ==
        #|    (adler_trailer(input,i) == adler32(out))
      ),
    ),
    seq([
      gen(),
      @tactics.mp_tac(
        @proofutil.specialize_q(
          thm("adler_reduced"),
          [@quote.q("out"), @quote.q("1"), @quote.q("0")],
          ctx=[out],
        ),
      ),
      calc(),
      rw([thm("adler32"), thm("adler_trailer"), @equal.gsym(w("VAL_EQ"))]),
      @tactics.mp_tac(
        @proofutil.at_q(
          "store_byte_bound",
          [@quote.q("input"), @quote.q("i")],
          ctx=[input, idx],
        ),
      ),
      @tactics.mp_tac(
        @proofutil.at_q(
          "store_byte_bound",
          [@quote.q("input"), @quote.q("i+1")],
          ctx=[input, idx],
        ),
      ),
      @tactics.mp_tac(
        @proofutil.at_q(
          "store_byte_bound",
          [@quote.q("input"), @quote.q("i+2")],
          ctx=[input, idx],
        ),
      ),
      @tactics.mp_tac(
        @proofutil.at_q(
          "store_byte_bound",
          [@quote.q("input"), @quote.q("i+3")],
          ctx=[input, idx],
        ),
      ),
      strip(),
      val_words_tac(),
      arw([]),
    ]),
  )
  let _ = @logic.lemma_q(
    "zid_or",
    @quote.q(
      "∀ p : Bool, ∀ q : Bool, (word_or(wasm_bool(p),wasm_bool(q)) == word(0)) == (!p && !q)",
    ),
    seq([
      gen(),
      @logic.cases_q(@quote.q("(p : Bool)")),
      @logic.cases_q(@quote.q("(q : Bool)")),
      arw([@wasm.thm("wasm_bool")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
    ]),
  )
  let push = @logic.lemma_q(
    "zpush",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value],
        #|∀ R : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ ys : List[Value],
        #|∀ vs : List[Value], ∀ lc : List[Value], ∀ gs : List[Value],
        #|∀ ms : Num, ∀ h : (Num) -> Option[Word[8]],
        #|  (∃ xs : List[Value], vs == APPEND(xs,ys) && st(v,l,R,xs,lc,gs,ms,h)) ==
        #|    st(APPEND(v,ys),l,R,vs,lc,gs,ms,h)
      ),
    ),
    seq([rw([thm("st")]), @meson.meson_tac(ths([]))]),
  )
  let v = src_value_var("v")
  let l = src_value_var("l")
  let r_var = @kernel.mk_var(
    "R",
    @quote.elab_type(
      @quote.qty("(List[Value], Num, (Num) -> Option[Word[8]]) -> Bool"),
    ),
  )
  let val_ty = @quote.elab_type(@quote.qty("Value"))
  let x_val = @kernel.mk_var("x", val_ty)
  let y_val = @kernel.mk_var("y", val_ty)
  let c_word = src_word_var("c")
  let pick = @proofutil.at_q(
    "sl_select",
    [
      @quote.q("st(v,l,R)"),
      @quote.q("(NONE : Option[Valtype])"),
      @quote.q("x"),
      @quote.q("y"),
      @quote.q("c"),
    ],
    ctx=[v, l, r_var, x_val, y_val, c_word],
  )
  @logic.record("zselect", @bool.gen_all(@simp.rewrite_rule(ths([push]))(pick)))
  let src = src_word_var("src")
  let fp = src_frame_var()
  let read = @proofutil.at_q(
    "st_load_byte_offset",
    [
      @quote.q("v"),
      @quote.q("l"),
      @quote.q("src"),
      @quote.q("input"),
      @quote.q("fp"),
      @quote.q("(word(0) : Word[32])"),
      @quote.q("0"),
      @quote.q("i"),
    ],
    ctx=[v, l, src, input, fp, idx],
  )
  @logic.record(
    "zid_read",
    @bool.gen_all(
      @simp.rewrite_rule(
        ths([
          w("WORD_ADD_0"),
          small,
          @logic.arith_q(@quote.q("0 < 4294967296")),
          @arith.thm("ADD_CLAUSES"),
        ]),
      )(read),
    ),
  )
  let hprop_ty = @quote.elab_type(
    @quote.qty("((Num) -> Option[Word[8]]) -> Bool"),
  )
  let count_cell = @kernel.mk_var("count_cell", hprop_ty)
  let cursor_cell = @kernel.mk_var("cursor_cell", hprop_ty)
  let j_word = src_word_var("j")
  let off_num = src_num_var("off")
  let load = @equal.beta_rule(
    @proofutil.at_q(
      "st_load_byte_offset",
      [
        @quote.q("v"),
        @quote.q("l"),
        @quote.q("src"),
        @quote.q("input"),
        @quote.q(
          (
            #|(gs : List[Value]) => (ms : Num) =>
            #|  star(count_cell,star(cursor_cell,fp(gs,ms)))
          ),
        ),
        @quote.q("j"),
        @quote.q("0"),
        @quote.q("off"),
      ],
      ctx=[v, l, src, input, count_cell, cursor_cell, fp, j_word, off_num],
    ),
  )
  let focus = @equal.once_depth_conv(
    @equal.thenc(
      @logic.focus_region(1),
      @equal.rand_conv(@logic.focus_region(1)),
    ),
  )
  let load = @equal.conv_rule(
    @equal.rand_conv(
      @equal.thenc(@equal.rator_conv(focus), @equal.rand_conv(focus)),
    ),
    load,
  )
  @logic.record(
    "zload",
    @bool.gen_all(@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(load)),
  )
}

///|
fn build_framing() -> Unit raise {
  section("RFC 1950 framing definitions and helper lemmas")
  define_framing()
  framing_rules()
}

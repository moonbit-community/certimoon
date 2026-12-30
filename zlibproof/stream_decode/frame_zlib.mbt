// Verified incremental Zlib header + FDICT verification for function 28 (zlib_header).
// Handles phases 12 (CMF/FLG + CINFO window), 13 (4-byte BE DICTID),
// and 14 (resumable NeedDictionary = 3 / WrongDictionary = -6 / seed_ring -> phase 2).

///|
fn sd_zlib_hdr_defs() -> Unit raise {
  let xs = sd_xs
  let input = "(input : \{bs})"
  let ys = "(ys : \{bs})"
  let off = word("off")
  let len = word("len")
  let has = word("has")
  let eof = word("eof")
  let starv_rc = "(if \{eof} == word(0) { (word(1) : Word[32]) } else { word(4294967295) })"

  // Phase 12: reads CMF (when cnt == 0) and FLG (when cnt == 1).
  // Returns (stopped, rc, xs', consumed) where stopped=false implies transition to phase 13.
  let cnt12 = "sd_at(\{xs},124)"
  let cmf_saved = "(word(sd_at(\{xs},128)) : Word[32])"
  let b0 = "(word_zx(EL(val(\{off}),\{input})) : Word[32])"
  let bad_cmf = "!(word_and(\{b0},word(15)) == word(8)) || word_igt(word_jshr(\{b0},word(4)),word(7))"
  let xs_c1 = "sd_write(\{xs},0,word(1))"
  let xs_c1_save = "sd_write(sd_write(\{xs_c1},124,word(1)),128,\{b0})"
  let c_after0 = "(if \{cnt12} == 0 { 1 } else { 0 })"
  let cmf = "(if \{cnt12} == 0 { \{b0} } else { \{cmf_saved} })"
  let xs_after0 = "(if \{cnt12} == 0 { \{xs_c1_save} } else { \{xs} })"
  let b1 = "(word_zx(EL(val(\{off})+\{c_after0},\{input})) : Word[32])"
  let c_after1 = "(\{c_after0}+1)"
  let xs_c2 = "sd_write(\{xs_after0},0,word(\{c_after1}))"
  let fcheck_bad = "!(word_jrem(word_or(word_jshl(\{cmf},word(8)),\{b1}),word(31)) == word(0))"
  let win_w = "word_jshl((word(1) : Word[32]),word_add(word_jshr(\{cmf},word(4)),word(8)))"
  let xs_hdr_ok = "sd_write(sd_write(sd_write(\{xs_c2},44,\{win_w}),124,word(0)),128,word(0))"
  let no_dict = "word_and(\{b1},word(32)) == word(0)"
  let ph12_starve = "(if \{eof} == word(0) { (word(12) : Word[32]) } else { word(11) })"
  let p12_step1 = "if val(\{len}) == \{c_after0} { (true,\{starv_rc},\{sd_publish(xs_after0, ph12_starve, starv_rc)},\{c_after0}) } " +
    "else if \{fcheck_bad} { (true,word(4294967295),\{sd_publish(xs_c2, "word(11)", "word(4294967295)")},\{c_after1}) } " +
    "else if \{no_dict} { (true,word(0),sd_write(\{xs_hdr_ok},12,word(2)),\{c_after1}) } " +
    "else { (false,word(0),\{xs_hdr_ok},\{c_after1}) }"
  def(
    "sd_zh_12",
    "sd_zh_12(\{xs},\{input},\{off},\{len},\{eof}) == " +
    "(if \{cnt12} == 0 && val(\{len}) == 0 { (true,\{starv_rc},\{sd_publish(xs, ph12_starve, starv_rc)},0) } " +
    "else if \{cnt12} == 0 && (\{bad_cmf}) { (true,word(4294967295),\{sd_publish(xs_c1, "word(11)", "word(4294967295)")},1) } " +
    "else { \{p12_step1} })",
  )

  // Phase 13: reads remaining 4 - cnt bytes of big-endian DICTID from c0.
  // Returns (stopped, rc, xs') where stopped=false implies transition to phase 14.
  let c0 = "(c0 : Num)"
  let cnt13 = "sd_at(\{xs},124)"
  let acc13 = word("word(sd_at(\{xs},128))")
  let rem13 = "4-\{cnt13}"
  let avail13 = "val(\{len})-\{c0}"
  let k13 = "(if \{rem13} <= \{avail13} { \{rem13} } else { \{avail13} })"
  let slice13 = "take(\{k13},drop(val(\{off})+\{c0},\{input}))"
  let acc13_end = "sd_be_shift(\{slice13},\{acc13})"
  let xs13_0 = "sd_write(\{xs},0,word(\{c0}+\{k13}))"
  let xs13_save = "sd_write(sd_write(\{xs13_0},124,word(\{cnt13}+\{k13})),128,\{acc13_end})"
  let ph13_starve = "(if \{eof} == word(0) { (word(13) : Word[32]) } else { word(11) })"
  let xs13_ok = "sd_write(sd_write(sd_write(\{xs13_0},8,\{acc13_end}),124,word(0)),128,word(0))"
  def(
    "sd_zh_13",
    "sd_zh_13(\{xs},\{c0},\{input},\{off},\{len},\{eof}) == " +
    "(if \{cnt13}+\{k13} < 4 { (true,\{starv_rc},\{sd_publish(xs13_save, ph13_starve, starv_rc)}) } " +
    "else { (false,word(0),\{xs13_ok}) })",
  )

  // Phase 14: dictionary presence + Adler-32 check + ring seeding.
  let seeded = "sd_write(sd_write(\{sd_dict_after(xs)},56,\{sd_dict_k}),60,\{sd_dict_pos})"
  let ph14_need = sd_publish(xs, "word(14)", "word(3)")
  let ph14_wrong = sd_publish(xs, "word(14)", "word(4294967290)")
  let ph14_ok = "sd_write(\{seeded},12,word(2))"
  def(
    "sd_zh_14",
    "sd_zh_14(\{xs},\{ys},\{has}) == " +
    "(if \{has} == word(0) { ((word(3) : Word[32]),\{ph14_need}) } " +
    "else if !((word(adler32(\{ys})) : Word[32]) == word(sd_at(\{xs},8))) { (word(4294967290),\{ph14_wrong}) } " +
    "else { (word(0),\{ph14_ok}) })",
  )

  // Full zlib_header pure specification across entry phases 12, 13, 14.
  let r12 = "sd_zh_12(\{xs},\{input},\{off},\{len},\{eof})"
  let xs12 = "FST(SND(SND(\{r12})))"
  let c12 = "SND(SND(SND(\{r12})))"
  let r13_from12 = "sd_zh_13(\{xs12},\{c12},\{input},\{off},\{len},\{eof})"
  let r13_direct = "sd_zh_13(\{xs},0,\{input},\{off},\{len},\{eof})"
  def(
    "sd_zlib_hdr_out",
    "sd_zlib_hdr_out(\{xs},\{input},\{off},\{len},\{ys},\{has},\{eof}) == " +
    "(if sd_at(\{xs},12) == 12 { " +
    "  if FST(\{r12}) { (FST(SND(\{r12})),\{xs12}) } " +
    "  else if FST(\{r13_from12}) { (FST(SND(\{r13_from12})),SND(SND(\{r13_from12}))) } " +
    "  else { sd_zh_14(SND(SND(\{r13_from12})),\{ys},\{has}) } " +
    "} else if sd_at(\{xs},12) == 13 { " +
    "  if FST(\{r13_direct}) { (FST(SND(\{r13_direct})),SND(SND(\{r13_direct}))) } " +
    "  else { sd_zh_14(SND(SND(\{r13_direct})),\{ys},\{has}) } " +
    "} else { sd_zh_14(\{xs},\{ys},\{has}) })",
  )
  def(
    "sd_zh_valid",
    "sd_zh_valid(\{xs}) == " +
    "((sd_at(\{xs},12) == 12 && sd_at(\{xs},124) <= 1 && (sd_at(\{xs},124) == 1 → sd_at(\{xs},128) < 256)) || " +
    "(sd_at(\{xs},12) == 13 && sd_at(\{xs},124) <= 3) || sd_at(\{xs},12) == 14)",
  )
  let _ = lemma(
    "sd_zh_valid_12",
    "∀ xs : \{bs}, sd_zh_valid(xs) → " +
    "(((word(sd_at(xs,12)) : Word[32]) == word(12)) == (sd_at(xs,12) == 12)) && " +
    "(sd_at(xs,12) == 12 → sd_at(xs,124) <= 1 && (sd_at(xs,124) == 1 → sd_at(xs,128) < 256))",
    seq([
      rw([thm("sd_zh_valid")]),
      strip,
      arw([]),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.first_x_assum(@tactics.match_mp_tac),
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_zh_valid_13",
    "∀ xs : \{bs}, sd_zh_valid(xs) → " +
    "(((word(sd_at(xs,12)) : Word[32]) == word(13)) == (sd_at(xs,12) == 13)) && " +
    "(sd_at(xs,12) == 13 → sd_at(xs,124) <= 3)",
    seq([
      rw([thm("sd_zh_valid")]),
      strip,
      arw([]),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_zh_valid_14",
    "∀ xs : \{bs}, sd_zh_valid(xs) && !(sd_at(xs,12) == 12) && !(sd_at(xs,12) == 13) → sd_at(xs,12) == 14",
    seq([rw([thm("sd_zh_valid")]), strip, @int.asm_arith_tac]),
  )
  let _ = lemma(
    "sd_eq_num_0",
    "∀ n : Num, n <= 1 → (((word(n) : Word[32]) == word(0)) == (n == 0))",
    seq([
      strip,
      @logic.have("(n : Num) < 4294967296", @int.asm_arith_tac),
      rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
    ]),
  )
  let mxs = "(mxs : \{bs})"
  let mc = "(mc : Num)"
  let mph = word("mph")
  let r13_m = "sd_zh_13(\{mxs},\{mc},\{input},\{off},\{len},\{eof})"
  def(
    "sd_zh_mid1",
    "sd_zh_mid1(\{xs},\{mxs},\{mc},\{mph},\{input},\{off},\{len},\{ys},\{has},\{eof}) == " +
    "((mph == word(13) && sd_at(mxs,124) <= 3 && " +
    "sd_zlib_hdr_out(xs,input,off,len,ys,has,eof) == " +
    "(if FST(\{r13_m}) { (FST(SND(\{r13_m})),SND(SND(\{r13_m}))) } else { sd_zh_14(SND(SND(\{r13_m})),ys,has) })) || " +
    "(mph == word(14) && sd_zlib_hdr_out(xs,input,off,len,ys,has,eof) == sd_zh_14(mxs,ys,has)))",
  )
  let _ = lemma(
    "sd_zh_mid1_13",
    "∀ xs : \{bs}, ∀ mxs : \{bs}, ∀ mc : Num, ∀ mph : Word[32], ∀ input : \{bs}, ∀ off : Word[32], ∀ len : Word[32], ∀ ys : \{bs}, ∀ has : Word[32], ∀ eof : Word[32], " +
    "sd_zh_mid1(xs,mxs,mc,mph,input,off,len,ys,has,eof) && mph == word(13) → " +
    "sd_at(mxs,124) <= 3 && " +
    "sd_zlib_hdr_out(xs,input,off,len,ys,has,eof) == " +
    "(if FST(\{r13_m}) { (FST(SND(\{r13_m})),SND(SND(\{r13_m}))) } else { sd_zh_14(SND(SND(\{r13_m})),ys,has) })",
    seq([
      rw([thm("sd_zh_mid1")]),
      strip,
      arw([]),
      @tactics.first_x_assum(u => @logic.solve(seq([@tactics.mp_tac(u), arw([]), @tactics.conv_tac(@words.word_reduce_conv), rw([])]))),
    ]),
  )
  let _ = lemma(
    "sd_zh_mid1_14",
    "∀ xs : \{bs}, ∀ mxs : \{bs}, ∀ mc : Num, ∀ mph : Word[32], ∀ input : \{bs}, ∀ off : Word[32], ∀ len : Word[32], ∀ ys : \{bs}, ∀ has : Word[32], ∀ eof : Word[32], " +
    "sd_zh_mid1(xs,mxs,mc,mph,input,off,len,ys,has,eof) && !(mph == word(13)) → " +
    "mph == word(14) && sd_zlib_hdr_out(xs,input,off,len,ys,has,eof) == sd_zh_14(mxs,ys,has)",
    seq([
      rw([thm("sd_zh_mid1")]),
      strip,
      arw([]),
      @tactics.first_x_assum(u => @logic.solve(seq([@tactics.mp_tac(u), arw([])]))),
    ]),
  )
}

///|
fn sd_zlib_hdr_contract() -> Contract {
  let xs = sd_xs
  let input = "(input : \{bs})"
  let ys = "(ys : \{bs})"
  let p = word("p")
  let src = word("src")
  let off = word("off")
  let len = word("len")
  let dict = word("dict")
  let has = word("has")
  let eof = word("eof")
  let out = "sd_zlib_hdr_out(\{xs},\{input},\{off},\{len},\{ys},\{has},\{eof})"
  let mem = (buf : String) => {
    sd_keep_frame(
      "val(\{p})+LENGTH(\{xs}) <= ms && val(\{dict})+LENGTH(\{ys}) <= ms",
      [
        "pts(val(\{p}),\{buf})",
        "pts(val(\{src}),\{input})",
        "pts(val(\{dict}),\{ys})",
        sd_length_cell("dict", "word(LENGTH(\{ys}))"),
      ],
    )
  }
  let req = "40960 <= LENGTH(\{xs}) && val(\{p})+LENGTH(\{xs}) <= 4294967296 && " +
    "LENGTH(\{input}) < 2147483648 && val(\{src})+LENGTH(\{input}) <= 4294967296 && " +
    "val(\{off})+val(\{len}) <= LENGTH(\{input}) && " +
    "LENGTH(\{ys}) < 2147483648 && val(\{dict})+LENGTH(\{ys}) <= 4294967296 && " +
    "val(\{eof}) <= 1 && sd_zh_valid(\{xs})"
  exact_contract(
    32,
    ["p", "src", "off", "len", "dict", "has", "eof"],
    ["xs : " + bs, "input : " + bs, "ys : " + bs],
    ["p", "src", "off", "len", "dict", "has", "eof"],
    ["FST(\{out})"],
    mem(xs),
    mem("SND(\{out})"),
    req~,
    name="zlib_header",
  )
}

///|
/// Shared helper: guard a Piece's precondition by an extra boolean hypothesis
/// (for use inside `branch` arms where the branch condition is known).
fn sd_guard_pre(
  pc : Piece,
  outer_pre : @kernel.Term,
  cond : @kernel.Term,
  rws : Array[@kernel.Thm],
) -> Piece raise {
  let ca = parts(@kernel.concl(pc.safe))
  let entail = @tactics.prove(
    @bool.mk_imp(
      cond,
      tm(
        "\{state_all}(\{@term_syntax.print_term(outer_pre)})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(pc.entry())})(vs,lc,gs,ms,h)",
      ),
    ),
    seq([
      rw(rws),
      @logic.beta_goal(),
      rw(rws),
      @tactics.disch_then(@tactics.strip_assume_tac),
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(@tactics.strip_assume_tac),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
      @tactics.try_tac(@logic.solve(@simp.asm_simp_tac(ths(rws)))),
      @tactics.try_tac(
        @tactics.first_x_assum(u => {
          @logic.solve(seq([@tactics.mp_tac(u), @simp.asm_simp_tac(ths(rws)), strip, @simp.asm_simp_tac(ths(rws))]))
        }),
      ),
      @logic.show_goal("zlib_guard"),
    ]),
  )
  let e = @bool.undisch(entail)
  let safe = @bool.mp(
    @bool.ispecl(
      @list.List(ca[:5].to_owned() + [ca[5], outer_pre, ca[6], ca[7], ca[8]]),
      thm("sl_pre_g"),
    ),
    @bool.conj(e, pc.safe),
  )
  let term = @bool.mp(
    @bool.ispecl(
      @list.List(
        ca[1:4].to_owned() +
        [ca[5], outer_pre, ca[6], parts(@kernel.concl(pc.term))[5]],
      ),
      thm("sl_term_pre"),
    ),
    @bool.conj(e, pc.term),
  )
  Piece::{ safe, term, }
}

///|
/// Forward-rule existential packing for `sl_triple_g` and `sl_term` via `sl_ex_g` / `sd_sl_term_ex`.
fn sd_pack_ex(pc : Piece, ex_vs : Array[@kernel.Term]) -> Piece raise {
  let mut cur_s = normal(pc.safe)
  let mut cur_t = normal(pc.term)
  for i = ex_vs.length() - 1; i >= 0; i = i - 1 {
    let v = ex_vs[i]
    let ca = parts(@kernel.concl(cur_s))
    let pp = @kernel.mk_abs(v, ca[5])
    let s_rule = normal(
      @bool.ispecl(
        @list.List(ca[:5].to_owned() + [pp, ca[6], ca[7], ca[8]]),
        thm("sl_ex_g"),
      ),
    )
    cur_s = @bool.mp(s_rule, @bool.gen(v, cur_s))
    let cost = parts(@kernel.concl(cur_t))[5]
    let t_rule = normal(
      @bool.ispecl(
        @list.List(ca[1:4].to_owned() + [pp, ca[6], cost]),
        thm("sd_sl_term_ex"),
      ),
    )
    cur_t = @bool.mp(t_rule, @bool.gen(v, cur_t))
  }
  Piece::{ safe: cur_s, term: cur_t, }
}

///|
/// Shared helper: terminate a Piece with Wasm `Return`, discharging `sl_return_st_g`
/// using `tac` (optionally under branch hypothesis `hyp`).
fn sd_return_with(
  pc : Piece,
  tac : @tactics.Tactic,
  hyp? : @kernel.Term,
) -> Piece raise {
  let ca = parts(@kernel.concl(pc.safe))
  let ret_base = @bool.ispecl(
    @list.List(ca[:5].to_owned() + [ca[8]]),
    thm("sl_return_g"),
  )
  let ret_pre = parts(@kernel.concl(ret_base))[5]
  let rule = @bool.ispecl(
    @list.List(
      ca[:5].to_owned() +
      [ret_pre, pc.exit_(), tm("[Return]"), tm(@logic.sa_false), ca[8]],
    ),
    thm("sl_pre_g"),
  )
  let need = @basics.dest_conj(@basics.dest_imp(@kernel.concl(rule)).0).0
  let prep_rws = [
    thm("st"),
    thm("star_pure"),
    thm("star_pure_r"),
    @class.thm("ETA_AX"),
    @lists.thm("APPEND"),
  ]
  let proved = match hyp {
    None =>
      @tactics.prove(
        need,
        seq([
          @logic.beta_goal(),
          rw(prep_rws),
          tac,
          @logic.show_goal("sd_return_with"),
        ]),
      )
    Some(h) =>
      @bool.undisch(
        @tactics.prove(
          @bool.mk_imp(h, need),
          seq([
            rw([
              thm("wasm_bool_zero"),
              thm("sd_and_wasm"),
              thm("sd_or_wasm"),
              @class.thm("DE_MORGAN_THM"),
              @class.taut(tm("∀ p : Bool, !(!p) == p")),
            ]),
            @tactics.disch_tac,
            @logic.beta_goal(),
            rw(prep_rws),
            tac,
            @logic.show_goal("sd_return_with"),
          ]),
        ),
      )
  }
  let safe = normal(@bool.mp(rule, @bool.conj(proved, ret_base)))
  pc.then_(Piece::{ safe, term: @logic.term_of_bound(module_ok(), safe), })
}

///|
fn sd_zlib_hdr_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let orig = tm(f.goal())
  let body = arbitrary_labels(orig)
  let (vars, triple) = @basics.strip_forall(body)
  let a = parts(triple)
  let ins = ops(f)
  let xs = sd_xs
  let input = "(input : \{bs})"
  let ys = "(ys : \{bs})"
  let p = word("p")
  let src = word("src")
  let off = word("off")
  let len = word("len")
  let dict = word("dict")
  let has = word("has")
  let eof = word("eof")
  let ms_ok = "val(\{p})+LENGTH(\{xs}) <= ms && val(\{dict})+LENGTH(\{ys}) <= ms"
  let base_req = "40960 <= LENGTH(\{xs}) && val(\{p})+LENGTH(\{xs}) <= 4294967296 && " +
    "LENGTH(\{input}) < 2147483648 && val(\{src})+LENGTH(\{input}) <= 4294967296 && " +
    "val(\{off})+val(\{len}) <= LENGTH(\{input}) && " +
    "LENGTH(\{ys}) < 2147483648 && val(\{dict})+LENGTH(\{ys}) <= 4294967296 && " +
    "val(\{eof}) <= 1 && sd_zh_valid(\{xs})"
  let mem = (buf : String, cond : String) => {
    sd_keep_frame(
      "(\{cond}) && \{ms_ok}",
      [
        "pts(val(\{p}),\{buf})",
        "pts(val(\{src}),\{input})",
        "pts(val(\{dict}),\{ys})",
        sd_length_cell("dict", "word(LENGTH(\{ys}))"),
      ],
    )
  }
  let fp_p = (cond : String) => {
    sd_keep_frame(
      "(\{cond}) && \{ms_ok}",
      [
        "pts(val(\{src}),\{input})",
        "pts(val(\{dict}),\{ys})",
        sd_length_cell("dict", "word(LENGTH(\{ys}))"),
      ],
    )
  }
  let fp_src = (buf : String, cond : String) => {
    sd_keep_frame(
      "(\{cond}) && \{ms_ok}",
      [
        "pts(val(\{p}),\{buf})",
        "pts(val(\{dict}),\{ys})",
        sd_length_cell("dict", "word(LENGTH(\{ys}))"),
      ],
    )
  }
  let fp_dict = (buf : String, cond : String) => {
    sd_keep_frame(
      "(\{cond}) && \{ms_ok}",
      [
        "pts(val(\{p}),\{buf})",
        "pts(val(\{src}),\{input})",
        sd_length_cell("dict", "word(LENGTH(\{ys}))"),
      ],
    )
  }
  let fp_len = (buf : String, cond : String) => {
    sd_keep_frame(
      "(\{cond}) && \{ms_ok}",
      [
        "pts(val(\{p}),\{buf})",
        "pts(val(\{src}),\{input})",
        "pts(val(\{dict}),\{ys})",
      ],
    )
  }
  let fp_seed = (cond : String) => {
    sd_keep_frame(
      "(\{cond}) && \{ms_ok}",
      ["pts(val(\{src}),\{input})"],
    )
  }
  let off_vals = [0, 8, 12, 32, 44, 124, 128].map(k => {
    @words.word_reduce_conv(tm("val(\{word("word(\{k})")})"))
  })
  let base_rws = sd_exp_rws() +
    off_vals +
    [
      thm("wasm_bool_zero"),
      thm("sd_and_wasm"),
      thm("sd_or_wasm"),
      thm("sd_room"),
      @words.thm("VAL_WORD_0"),
      @words.thm("VAL_WORD_1"),
      @words.thm("WORD_VAL"),
      @words.thm("WORD_ADD_0"),
      @words.word_reduce_conv(tm("word_add((word(0) : Word[32]),word(1))")),
      @class.taut(tm("∀ p : Bool, !(!p) == p")),
      arith("∀ n : Num, 0 < SUC(n)"),
      arith("∀ n : Num, 1 < SUC(SUC(n))"),
      arith("∀ n : Num, 2 < SUC(SUC(SUC(n)))"),
      arith("∀ n : Num, 3 < SUC(SUC(SUC(SUC(n))))"),
      arith("∀ n : Num, 4 < SUC(SUC(SUC(SUC(SUC(n)))))"),
    ]
  let wv_tac = (writes : Array[(String, Int32, String)]) => {
    seq(
      writes.map(w => sd_fact("sd_write_view", [w.0, w.1.to_string(), word(w.2)], @int.asm_arith_tac)) +
      [@int.asm_arith_tac],
    )
  }
  let mk_regs = (r7 : String, r8 : String, r9 : String, r10 : String, r11 : String, r12 : String, r13 : String) => {
    [p, src, off, len, dict, has, eof, r7, r8, r9, r10, r11, r12, r13]
  }
  fn read_p(
    name : String,
    cur_buf : String,
    cond : String,
    regs : Array[String],
    at_off : Int32,
    arg_ops : Array[@kernel.Term],
    from : @kernel.Term,
  ) -> Piece raise {
    let call = ctx.call(
      body,
      "header_read",
      [p, word("word(\{at_off})"), cur_buf, fp_p(cond)],
      regs,
    )
    let prep = scalar_piece(
      name,
      body,
      from,
      arg_ops,
      call.entry(),
      rws=base_rws,
      vcs=[wv_tac([])],
    )
    prep.then_(call)
  }
  fn write_pw(
    name : String,
    cur_buf : String,
    cond : String,
    regs : Array[String],
    at_off : Int32,
    val_w : String,
    arg_ops : Array[@kernel.Term],
    from : @kernel.Term,
    writes : Array[(String, Int32, String)],
  ) -> Piece raise {
    let call = ctx.call(
      body,
      "write_at",
      [p, word("word(\{at_off})"), word(val_w), cur_buf, fp_p(cond)],
      regs,
    )
    let prep = scalar_piece(
      name,
      body,
      from,
      arg_ops,
      call.entry(),
      rws=base_rws,
      vcs=[wv_tac(writes)],
    )
    prep.then_(call)
  }
  fn pub_pw(
    name : String,
    cur_buf : String,
    cond : String,
    regs : Array[String],
    ph_w : String,
    rc_w : String,
    arm_ops : Array[@kernel.Term],
    from : @kernel.Term,
    writes : Array[(String, Int32, String)],
  ) -> Piece raise {
    let call = ctx.call(
      body,
      "publish",
      [p, word(ph_w), word(rc_w), cur_buf, fp_p(cond)],
      regs,
    )
    let prep = scalar_piece(
      name,
      body,
      from,
      arm_ops[:3].to_owned(),
      call.entry(),
      rws=base_rws,
      vcs=[wv_tac(writes)],
    )
    prep.then_(call)
  }
  fn eof_starve(
    name : String,
    cur_buf : String,
    cond : String,
    regs : Array[String],
    ph_num : Int32,
    if_op : @kernel.Term,
    get_op : @kernel.Term,
    from : @kernel.Term,
  ) -> (Piece, String) raise {
    let get = scalar_piece(
      name + "_get",
      body,
      from,
      [get_op],
      sd_exp_view(regs, [eof], mem(cur_buf, cond)),
      rws=base_rws,
    )
    let yes = pub_pw(name + "_y", cur_buf, cond, regs, "word(11)", "word(4294967295)", sd_arms(if_op, 1), sd_exp_view(regs, [], mem(cur_buf, cond)), [])
    let no = pub_pw(name + "_n", cur_buf, cond, regs, "word(\{ph_num})", "word(1)", sd_arms(if_op, 2), sd_exp_view(regs, [], mem(cur_buf, cond)), [])
    let rc_w = "if \{eof} == word(0) { word(1) } else { word(4294967295) }"
    let ph_w = "if \{eof} == word(0) { word(\{ph_num}) } else { word(11) }"
    let post = sd_exp_view(regs, [rc_w], mem(sd_publish(cur_buf, ph_w, rc_w), cond))
    (get.then_(branch(if_op, eof, yes, no, post)), rc_w)
  }

  // Prologue: r9 = read(p, 12)
  let regs0 = mk_regs("word(0)", "word(0)", "word(0)", "word(0)", "word(0)", "word(0)", "word(0)")
  let ph0_w = "(word(sd_at(\{xs},12)) : Word[32])"
  let regs1 = mk_regs("word(0)", "word(0)", ph0_w, "word(0)", "word(0)", "word(0)", "word(0)")
  let r_ph = read_p("zh_r12", xs, base_req, regs0, 12, ins[:2].to_owned(), a[5])
  let s_ph = scalar_piece("zh_s12", body, r_ph.exit_(), [ins[3]], sd_exp_view(regs1, [], mem(xs, base_req)), rws=base_rws)
  let t12 = "wasm_bool(\{ph0_w} == word(12))"
  let cmp12 = scalar_piece("zh_cmp12", body, s_ph.exit_(), ins[4:7].to_owned(), sd_exp_view(regs1, [t12], mem(xs, base_req)), rws=base_rws)

  // === Block 1: if (r9 == 12) ===
  let b12 = sd_arms(ins[7], 1)
  let c12_req = "\{base_req} && sd_at(\{xs},12) == 12 && sd_at(\{xs},124) <= 1"
  let cnt12 = "sd_at(\{xs},124)"
  let cmf_saved = word("word(sd_at(\{xs},128))")
  let regs12_0 = mk_regs("word(0)", "word(0)", "word(12)", "word(0)", "word(0)", "word(0)", "word(0)")
  let regs12_1 = mk_regs("word(0)", "word(0)", "word(12)", "word(0)", "word(0)", "word(\{cnt12})", "word(0)")
  let regs12_2 = mk_regs("word(0)", cmf_saved, "word(12)", "word(0)", "word(0)", "word(\{cnt12})", "word(0)")
  let b12_in = sd_exp_view(regs12_0, [], mem(xs, c12_req))
  let r_124 = read_p("zh12_r124", xs, c12_req, regs12_0, 124, b12[:2].to_owned(), b12_in)
  let s_124 = scalar_piece("zh12_s124", body, r_124.exit_(), [b12[3]], sd_exp_view(regs12_1, [], mem(xs, c12_req)), rws=base_rws)
  let r_128 = read_p("zh12_r128", xs, c12_req, regs12_1, 128, b12[4:6].to_owned(), s_124.exit_())
  let s_128 = scalar_piece("zh12_s128", body, r_128.exit_(), [b12[7]], sd_exp_view(regs12_2, [], mem(xs, c12_req)), rws=base_rws)
  let t_cnt0 = "wasm_bool((word(\{cnt12}) : Word[32]) == word(0))"
  let cmp_cnt0 = scalar_piece("zh12_cmp0", body, s_128.exit_(), b12[8:10].to_owned(), sd_exp_view(regs12_2, [t_cnt0], mem(xs, c12_req)), rws=base_rws)

  // Inner `if (r12 == 0)` inside block 12:
  let c0_ops = sd_arms(b12[10], 1)
  let c12_0_req = "\{c12_req} && \{cnt12} == 0"
  let t_len0 = "wasm_bool(\{len} == word(0))"
  let c0_cmp_len = scalar_piece("zh12_c0_len", body, sd_exp_view(regs12_2, [], mem(xs, c12_0_req)), c0_ops[:3].to_owned(), sd_exp_view(regs12_2, [t_len0], mem(xs, c12_0_req)), rws=base_rws)
  let c0_s_ops = sd_arms(c0_ops[3], 1)
  let (c0_starve_pc, c0_starve_rc) = eof_starve("zh12_c0_st", xs, c12_0_req, regs12_2, 12, c0_s_ops[1], c0_s_ops[0], sd_exp_view(regs12_2, [], mem(xs, c12_0_req)))
  let c0_starve_ret = sd_return_with(
    c0_starve_pc,
    seq([
      @logic.beta_goal(),
      strip,
      @logic.have("val(\{len}) == 0", seq([sd_rw_fact("sd_eq_word_num", [len, "0"], @int.arith_tac), arw(base_rws)])),
      sd_witness(["(NIL : List[Value])", values([c0_starve_rc])]),
      arw([thm("st"), @lists.thm("APPEND"), thm("sd_zlib_hdr_out"), thm("sd_zh_12"), @pair.thm("FST"), @pair.thm("SND")] + base_rws),
    ]),
    hyp=tm("!(\{t_len0} == word(0))"),
  )
  let c0_len_no = scalar_piece("zh12_c0_lno", body, sd_exp_view(regs12_2, [], mem(xs, c12_0_req)), [], sd_exp_view(regs12_2, [], mem(xs, c12_0_req)), rws=base_rws)
  let c12_0_has1 = "\{c12_0_req} && \{t_len0} == word(0)"
  let c0_len_if = branch(c0_ops[3], t_len0, c0_starve_ret, c0_len_no, sd_exp_view(regs12_2, [], mem(xs, c12_0_has1)))

  // Read CMF byte b0 = width(src, off + 0)
  let b0 = word("word_zx(EL(val(\{off}),\{input}))")
  let w_b0 = ctx.call(body, "width", [src, "word_add(\{off},word(0))", input, fp_src(xs, c12_0_has1)], regs12_2)
  let w_b0_prep = scalar_piece(
    "zh12_wb0",
    body,
    c0_len_if.exit_(),
    c0_ops[4:8].to_owned(),
    w_b0.entry(),
    rws=base_rws,
    vcs=[
      seq([
        @logic.have("!(val(\{len}) == 0)", seq([sd_rw_fact("sd_eq_word_num", [len, "0"], @int.arith_tac), arw(base_rws)])),
        arw([@words.thm("WORD_ADD_0")]),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let regs12_b0 = mk_regs("word(0)", b0, "word(12)", "word(0)", "word(0)", "word(\{cnt12})", "word(0)")
  let s_b0 = scalar_piece(
    "zh12_sb0",
    body,
    w_b0.exit_(),
    [c0_ops[9]],
    sd_exp_view(regs12_b0, [], mem(xs, c12_0_has1)),
    rws=base_rws + [@words.thm("WORD_ADD_0")],
  )
  // write_at(p, 0, r7 = 1)
  let regs12_c1 = mk_regs("word(1)", b0, "word(12)", "word(0)", "word(0)", "word(\{cnt12})", "word(0)")
  let xs_c1 = "sd_write(\{xs},0,word(1))"
  let w_c1 = write_pw("zh12_wc1", xs, c12_0_has1, regs12_c1, 0, "word(1)", c0_ops[10:16].to_owned(), s_b0.exit_(), [])
  let bad_cmf_w = "word_or(wasm_bool(!(word_and(\{b0},word(15)) == word(8))),wasm_bool(word_igt(word_jshr(\{b0},word(4)),word(7))))"
  let cmp_cmf = scalar_piece("zh12_cmf", body, w_c1.exit_(), c0_ops[17:28].to_owned(), sd_exp_view(regs12_c1, [bad_cmf_w], mem(xs_c1, c12_0_has1)), rws=base_rws)
  let bad_cmf_ops = sd_arms(c0_ops[28], 1)
  let bad_cmf_pub = pub_pw("zh12_badcmf", xs_c1, c12_0_has1, regs12_c1, "word(11)", "word(4294967295)", bad_cmf_ops[:3].to_owned(), sd_exp_view(regs12_c1, [], mem(xs_c1, c12_0_has1)), [(xs, 0, "word(1)")])
  let bad_cmf_ret = sd_return_with(
    bad_cmf_pub,
    seq([
      @logic.beta_goal(),
      strip,
      @logic.have("!(val(\{len}) == 0)", seq([sd_rw_fact("sd_eq_word_num", [len, "0"], @int.arith_tac), arw(base_rws)])),
      @logic.have("!(word_and(\{b0},word(15)) == word(8)) || word_igt(word_jshr(\{b0},word(4)),word(7))", seq([arw(base_rws)])),
      sd_witness(["(NIL : List[Value])", values(["word(4294967295)"])]),
      arw([thm("st"), @lists.thm("APPEND"), thm("sd_zlib_hdr_out"), thm("sd_zh_12"), @pair.thm("FST"), @pair.thm("SND")] + base_rws),
    ]),
    hyp=tm("!(\{bad_cmf_w} == word(0))"),
  )
  let cmf_no = scalar_piece("zh12_cmf_ok", body, sd_exp_view(regs12_c1, [], mem(xs_c1, c12_0_has1)), [], sd_exp_view(regs12_c1, [], mem(xs_c1, c12_0_has1)), rws=base_rws)
  let c12_0_cmfok = "\{c12_0_has1} && \{bad_cmf_w} == word(0)"
  let cmf_if = branch(c0_ops[28], bad_cmf_w, bad_cmf_ret, cmf_no, sd_exp_view(regs12_c1, [], mem(xs_c1, c12_0_cmfok)))

  // r12 = 1; write_at(124, 1); write_at(128, b0)
  let regs12_after0_yes = mk_regs("word(1)", b0, "word(12)", "word(0)", "word(0)", "word(1)", "word(0)")
  let xs_c1_124 = "sd_write(\{xs_c1},124,word(1))"
  let xs_c1_save = "sd_write(\{xs_c1_124},128,\{b0})"
  let s_r12_1 = scalar_piece("zh12_sr12", body, cmf_if.exit_(), c0_ops[29:31].to_owned(), sd_exp_view(regs12_after0_yes, [], mem(xs_c1, c12_0_cmfok)), rws=base_rws)
  let w_124_1 = write_pw("zh12_w124", xs_c1, c12_0_cmfok, regs12_after0_yes, 124, "word(1)", c0_ops[31:34].to_owned(), s_r12_1.exit_(), [(xs, 0, "word(1)")])
  let w_128_b0 = write_pw("zh12_w128", xs_c1_124, c12_0_cmfok, regs12_after0_yes, 128, b0, c0_ops[35:38].to_owned(), w_124_1.exit_(), [(xs, 0, "word(1)"), (xs_c1, 124, "word(1)")])
  let c0_yes = c0_cmp_len.then_(c0_len_if).then_(w_b0_prep).then_(w_b0).then_(s_b0).then_(w_c1).then_(cmp_cmf).then_(cmf_if).then_(s_r12_1).then_(w_124_1).then_(w_128_b0)
  let c0_no = scalar_piece("zh12_c0_skip", body, sd_exp_view(regs12_2, [], mem(xs, "\{c12_req} && !(\{cnt12} == 0)")), [], sd_exp_view(regs12_2, [], mem(xs, "\{c12_req} && !(\{cnt12} == 0)")), rws=base_rws)

  let c_after0 = "(if \{cnt12} == 0 { 1 } else { 0 })"
  let cmf = "(if \{cnt12} == 0 { \{b0} } else { \{cmf_saved} })"
  let xs_after0 = "(if \{cnt12} == 0 { \{xs_c1_save} } else { \{xs} })"
  let regs12_mid = mk_regs("word(\{c_after0})", cmf, "word(12)", "word(0)", "word(0)", "word(1)", "word(0)")
  let c12_mid_req = "\{c12_req} && (\{cnt12} == 0 → !(val(\{len}) == 0) && !( !(word_and(\{b0},word(15)) == word(8)) || word_igt(word_jshr(\{b0},word(4)),word(7)) ))"
  let c0_join_post = sd_exp_view(regs12_mid, [], mem(xs_after0, c12_mid_req))
  let c0_yes_g = sd_guard_pre(c0_yes, sd_exp_view(regs12_2, [], mem(xs, c12_req)), tm("!(\{t_cnt0} == word(0))"), base_rws + [thm("sd_eq_num_0")])
  let c0_no_g = sd_guard_pre(c0_no, sd_exp_view(regs12_2, [], mem(xs, c12_req)), tm("\{t_cnt0} == word(0)"), base_rws + [thm("sd_eq_num_0")])
  let c0_yes_j = c0_yes_g.post_under(
    c0_join_post,
    tm("!(\{t_cnt0} == word(0))"),
    seq([
      rw(base_rws + [@class.thm("ETA_AX"), @lists.thm("APPEND")]),
      strip,
      sd_rw_fact("sd_eq_word_num", [len, "0"], @int.arith_tac),
      arw(base_rws + [thm("sd_eq_num_0"), @class.thm("DE_MORGAN_THM")]),
      @tactics.try_tac(@tactics.first_x_assum(u => @logic.solve(seq([@tactics.mp_tac(u), arw([])])))),
      @logic.show_goal("c0_yes_j"),
    ]),
    tm("true"),
  )
  let c0_no_j = c0_no_g.post_under(
    c0_join_post,
    tm("\{t_cnt0} == word(0)"),
    seq([
      rw(base_rws + [@class.thm("ETA_AX"), @lists.thm("APPEND")]),
      strip,
      @logic.have("\{cnt12} == 1", @int.asm_arith_tac),
      arw(base_rws),
      @tactics.try_tac(@tactics.first_x_assum(u => @logic.solve(seq([@tactics.mp_tac(u), arw([])])))),
      @logic.show_goal("c0_no_j"),
    ]),
    tm("true"),
  )
  let c0_if = branch(b12[10], t_cnt0, c0_yes_j, c0_no_j, c0_join_post)

  // Now read FLG byte (b1 = width(src, off + c_after0)):
  let t_len1 = "wasm_bool(\{len} == word(\{c_after0}))"
  let c1_cmp_len = scalar_piece("zh12_c1_len", body, c0_if.exit_(), b12[11:14].to_owned(), sd_exp_view(regs12_mid, [t_len1], mem(xs_after0, c12_mid_req)), rws=base_rws)
  let c1_s_ops = sd_arms(b12[14], 1)
  let w_after0_tac = seq([
    @class.cond_cases_tac,
    @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
    sd_fact("sd_write_view", [xs, "0", word("word(1)")], @int.asm_arith_tac),
    sd_fact("sd_write_view", [xs_c1, "124", word("word(1)")], @int.asm_arith_tac),
    sd_fact("sd_write_view", [xs_c1_124, "128", b0], @int.asm_arith_tac),
    @int.asm_arith_tac,
  ])
  let (c1_starve_pc, c1_starve_rc) = {
    let get = scalar_piece("zh12_c1_get", body, sd_exp_view(regs12_mid, [], mem(xs_after0, c12_mid_req)), [c1_s_ops[0]], sd_exp_view(regs12_mid, [eof], mem(xs_after0, c12_mid_req)), rws=base_rws)
    let mk_pub = (nm : String, ph_w : String, rc_w : String, arm : Array[@kernel.Term]) => {
      let call = ctx.call(body, "publish", [p, word(ph_w), word(rc_w), xs_after0, fp_p(c12_mid_req)], regs12_mid)
      scalar_piece(nm, body, sd_exp_view(regs12_mid, [], mem(xs_after0, c12_mid_req)), arm[:3].to_owned(), call.entry(), rws=base_rws, vcs=[w_after0_tac]).then_(call)
    }
    let y = mk_pub("zh12_c1_sy", "word(11)", "word(4294967295)", sd_arms(c1_s_ops[1], 1))
    let n = mk_pub("zh12_c1_sn", "word(12)", "word(1)", sd_arms(c1_s_ops[1], 2))
    let rc_w = "if \{eof} == word(0) { word(1) } else { word(4294967295) }"
    let ph_w = "if \{eof} == word(0) { word(12) } else { word(11) }"
    (get.then_(branch(c1_s_ops[1], eof, y, n, sd_exp_view(regs12_mid, [rc_w], mem(sd_publish(xs_after0, ph_w, rc_w), c12_mid_req)))), rc_w)
  }
  let unpack_cond = (c : String) => {
    seq([
      @class.asm_cases_tac(tm(c)),
      @tactics.pop_assum(h => seq([
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([h]))),
        @tactics.assume_tac(h),
      ])),
      @tactics.repeat_tac(
        @tactics.first_x_assum(u => {
          if @basics.is_conj(@kernel.concl(u)) {
            @tactics.strip_assume_tac(u)
          } else {
            @tactics.no_tac
          }
        }),
      ),
    ])
  }
  let unpack_cnt0 = unpack_cond("\{cnt12} == 0")
  let c1_starve_ret = sd_return_with(
    c1_starve_pc,
    seq([
      @logic.beta_goal(),
      strip,
      @logic.have("val(\{len}) == \{c_after0}", seq([sd_rw_fact("sd_eq_word_num", [len, c_after0], @int.arith_tac), arw(base_rws)])),
      unpack_cnt0,
      sd_witness(["(NIL : List[Value])", values([c1_starve_rc])]),
      arw([thm("st"), @lists.thm("APPEND"), thm("sd_zlib_hdr_out"), thm("sd_zh_12"), @pair.thm("FST"), @pair.thm("SND")] + base_rws),
    ]),
    hyp=tm("!(\{t_len1} == word(0))"),
  )
  let c1_len_no = scalar_piece("zh12_c1_lno", body, sd_exp_view(regs12_mid, [], mem(xs_after0, c12_mid_req)), [], sd_exp_view(regs12_mid, [], mem(xs_after0, c12_mid_req)), rws=base_rws)
  let c12_has2 = "\{c12_mid_req} && \{t_len1} == word(0)"
  let c1_len_if = branch(b12[14], t_len1, c1_starve_ret, c1_len_no, sd_exp_view(regs12_mid, [], mem(xs_after0, c12_has2)))

  // width(src, off + c_after0) -> r13 = b1
  let b1 = word("word_zx(EL(val(\{off})+\{c_after0},\{input}))")
  let idx1 = "word_add(\{off},word(\{c_after0}))"
  let w_b1 = ctx.call(body, "width", [src, idx1, input, fp_src(xs_after0, c12_has2)], regs12_mid)
  let idx1_tac = seq([
    @logic.have("!(val(\{len}) == \{c_after0})", seq([sd_rw_fact("sd_eq_word_num", [len, c_after0], @int.arith_tac), arw(base_rws)])),
    sd_rw_fact("sd_val_add_num", [off, c_after0], @int.asm_arith_tac),
    unpack_cnt0,
    @int.asm_arith_tac,
  ])
  let w_b1_prep = scalar_piece("zh12_wb1", body, c1_len_if.exit_(), b12[15:19].to_owned(), w_b1.entry(), rws=base_rws, vcs=[idx1_tac])
  let regs12_b1 = mk_regs("word(\{c_after0})", cmf, "word(12)", "word(0)", "word(0)", "word(1)", b1)
  let s_b1 = scalar_piece(
    "zh12_sb1",
    body,
    w_b1.exit_(),
    [b12[20]],
    sd_exp_view(regs12_b1, [], mem(xs_after0, c12_has2)),
    rws=base_rws,
    vcs=[
      seq([
        @logic.have("val(\{idx1}) == val(\{off})+\{c_after0}", idx1_tac),
        arw(base_rws),
      ]),
    ],
  )
  // write_at(p, 0, r7 = c_after0 + 1)
  let c_after1 = "\{c_after0}+1"
  let xs_c2 = "sd_write(\{xs_after0},0,word(\{c_after1}))"
  let regs12_c2 = mk_regs("word(\{c_after1})", cmf, "word(12)", "word(0)", "word(0)", "word(1)", b1)
  let w_c2_call = ctx.call(body, "write_at", [p, word("word(0)"), word("word(\{c_after1})"), xs_after0, fp_p(c12_has2)], regs12_c2)
  let w_c2 = scalar_piece(
    "zh12_wc2",
    body,
    s_b1.exit_(),
    b12[21:27].to_owned(),
    w_c2_call.entry(),
    rws=base_rws + [@equal.gsym(@words.thm("WORD_ADD"))],
    vcs=[w_after0_tac],
  ).then_(w_c2_call)
  let w_c2_tac = seq([
    @logic.have("40960 <= LENGTH(\{xs_after0}) && val(\{p})+LENGTH(\{xs_after0}) <= 4294967296", w_after0_tac),
    sd_fact("sd_write_view", [xs_after0, "0", word("word(\{c_after1})")], @int.asm_arith_tac),
    @int.asm_arith_tac,
  ])

  // FCHECK: ((cmf << 8) | b1) %s 31 != 0
  let fcheck_lhs = "word_or(word_jshl(\{cmf},word(8)),\{b1})"
  let fcheck_w = "word_jrem(\{fcheck_lhs},word(31))"
  let cmp_fc_pre = scalar_piece(
    "zh12_fc_pre",
    body,
    w_c2.exit_(),
    b12[28:34].to_owned(),
    sd_exp_view(regs12_c2, [fcheck_lhs, "word(31)"], mem(xs_c2, c12_has2)),
    rws=base_rws,
  )
  let cmp_fc_rem = {
    let pre_parts = parts(cmp_fc_pre.exit_())
    let raw_binop = @bool.ispecl(
      @list.List([
        tm("(NIL : List[Value])"),
        pre_parts[1],
        pre_parts[2],
        tm("T_i32"),
        tm("Binop_i(Rem(S))"),
        tm("ConstInt32(\{fcheck_lhs})"),
        tm("ConstInt32(word(31))"),
        tm("ConstInt32(\{fcheck_w})"),
      ]),
      thm("st_binop"),
    )
    let app_ok = @tactics.prove(
      @basics.dest_imp(@kernel.concl(raw_binop)).0,
      seq([
        @tactics.conv_tac(@logic.norm_conv()),
        rw([
          @wasm.thm("int_rem_s"),
          @words.word_reduce_conv(tm("(word(31) : Word[32]) == word(0)")),
          @wasm.thm("map_option"),
        ]),
        @logic.show_goal("app_ok"),
      ]),
    )
    let base_t = @simp.pure_rewrite_rule(ths([@lists.thm("APPEND")]))(normal(@bool.mp(raw_binop, app_ok)))
    let base_parts = parts(@kernel.concl(base_t))
    let l_t = @bool.mp(
      @bool.ispecl(
        @list.List([base_parts[0], base_parts[1], base_parts[2], a[8]]),
        thm("sl_triple_l_of"),
      ),
      base_t,
    )
    let cf_ok = @tactics.prove(
      tm("call_free_b([Binop(T_i32,Binop_i(Rem(S)))])"),
      seq([
        rw([thm("call_free_b"), @lists.thm("ALL")]),
        @logic.beta_goal(),
        @simp.once_rewrite_tac(ths([thm("has_call_b_cases")])),
        rw([@ind_types.distinctness("b_e")]),
        @logic.show_goal("cf_ok"),
      ]),
    )
    let g_t = normal(
      @bool.mp(
        @bool.ispecl(
          @list.List(a[:5].to_owned() + [base_parts[0], base_parts[1], base_parts[2], a[8]]),
          thm("sl_triple_g_of"),
        ),
        @bool.conj(cf_ok, l_t),
      ),
    )
    Piece::{ safe: g_t, term: @logic.term_of_bound(module_ok(), g_t), }
  }
  let cmp_fc = cmp_fc_pre.then_(cmp_fc_rem)
  let fc_bad_pub = {
    let arm = sd_arms(b12[35], 1)
    let call = ctx.call(body, "publish", [p, word("word(11)"), word("word(4294967295)"), xs_c2, fp_p(c12_has2)], regs12_c2)
    scalar_piece("zh12_fc_bad", body, sd_exp_view(regs12_c2, [], mem(xs_c2, c12_has2)), arm[:3].to_owned(), call.entry(), rws=base_rws, vcs=[w_c2_tac]).then_(call)
  }
  let fc_bad_ret = sd_return_with(
    fc_bad_pub,
    seq([
      @logic.beta_goal(),
      strip,
      @logic.have("!(val(\{len}) == \{c_after0})", seq([sd_rw_fact("sd_eq_word_num", [len, c_after0], @int.arith_tac), arw(base_rws)])),
      unpack_cnt0,
      sd_witness(["(NIL : List[Value])", values(["word(4294967295)"])]),
      arw([thm("st"), @lists.thm("APPEND"), thm("sd_zlib_hdr_out"), thm("sd_zh_12"), @pair.thm("FST"), @pair.thm("SND")] + base_rws),
    ]),
    hyp=tm("!(\{fcheck_w} == word(0))"),
  )
  let fc_no = scalar_piece("zh12_fc_ok", body, sd_exp_view(regs12_c2, [], mem(xs_c2, c12_has2)), [], sd_exp_view(regs12_c2, [], mem(xs_c2, c12_has2)), rws=base_rws)
  let c12_fcok = "\{c12_has2} && \{fcheck_w} == word(0)"
  let fc_if = branch(b12[35], fcheck_w, fc_bad_ret, fc_no, sd_exp_view(regs12_c2, [], mem(xs_c2, c12_fcok)))

  // Write window at 44, clear 124 and 128
  let win_w = word("word_jshl(word(1),word_add(word_jshr(\{cmf},word(4)),word(8)))")
  let xs_w44 = "sd_write(\{xs_c2},44,\{win_w})"
  let xs_w124 = "sd_write(\{xs_w44},124,word(0))"
  let xs_hdr_ok = "sd_write(\{xs_w124},128,word(0))"
  let w44_call = ctx.call(body, "write_at", [p, word("word(44)"), win_w, xs_c2, fp_p(c12_fcok)], regs12_c2)
  let w44 = scalar_piece("zh12_w44", body, fc_if.exit_(), b12[36:45].to_owned(), w44_call.entry(), rws=base_rws, vcs=[w_c2_tac]).then_(w44_call)
  let w44_tac = seq([
    @logic.have("40960 <= LENGTH(\{xs_c2}) && val(\{p})+LENGTH(\{xs_c2}) <= 4294967296", w_c2_tac),
    sd_fact("sd_write_view", [xs_c2, "44", win_w], @int.asm_arith_tac),
    @int.asm_arith_tac,
  ])
  let w124_call = ctx.call(body, "write_at", [p, word("word(124)"), word("word(0)"), xs_w44, fp_p(c12_fcok)], regs12_c2)
  let w124 = scalar_piece("zh12_w124_0", body, w44.exit_(), b12[46:49].to_owned(), w124_call.entry(), rws=base_rws, vcs=[w44_tac]).then_(w124_call)
  let w124_tac = seq([
    @logic.have("40960 <= LENGTH(\{xs_w44}) && val(\{p})+LENGTH(\{xs_w44}) <= 4294967296", w44_tac),
    sd_fact("sd_write_view", [xs_w44, "124", word("word(0)")], @int.asm_arith_tac),
    @int.asm_arith_tac,
  ])
  let w128_call = ctx.call(body, "write_at", [p, word("word(128)"), word("word(0)"), xs_w124, fp_p(c12_fcok)], regs12_c2)
  let w128 = scalar_piece("zh12_w128_0", body, w124.exit_(), b12[50:53].to_owned(), w128_call.entry(), rws=base_rws, vcs=[w124_tac]).then_(w128_call)
  let w_ok_tac = seq([
    @logic.have("40960 <= LENGTH(\{xs_w124}) && val(\{p})+LENGTH(\{xs_w124}) <= 4294967296", w124_tac),
    sd_fact("sd_write_view", [xs_w124, "128", word("word(0)")], @int.asm_arith_tac),
    @int.asm_arith_tac,
  ])

  // Check FDICT bit: (b1 & 32) == 0 -> write_at(12, 2); return 0
  let t_nodict = "wasm_bool(word_and(\{b1},word(32)) == word(0))"
  let cmp_fdict = scalar_piece("zh12_fdict", body, w128.exit_(), b12[54:58].to_owned(), sd_exp_view(regs12_c2, [t_nodict], mem(xs_hdr_ok, c12_fcok)), rws=base_rws)
  let nd_ops = sd_arms(b12[58], 1)
  let nd_w12_call = ctx.call(body, "write_at", [p, word("word(12)"), word("word(2)"), xs_hdr_ok, fp_p(c12_fcok)], regs12_c2)
  let nd_w12 = scalar_piece("zh12_nd_w12", body, sd_exp_view(regs12_c2, [], mem(xs_hdr_ok, c12_fcok)), nd_ops[:3].to_owned(), nd_w12_call.entry(), rws=base_rws, vcs=[w_ok_tac]).then_(nd_w12_call)
  let nd_zero = scalar_piece("zh12_nd_z", body, nd_w12.exit_(), [nd_ops[4]], sd_exp_view(regs12_c2, ["word(0)"], mem("sd_write(\{xs_hdr_ok},12,word(2))", c12_fcok)), rws=base_rws)
  let nd_ret = sd_return_with(
    nd_w12.then_(nd_zero),
    seq([
      @logic.beta_goal(),
      strip,
      @logic.have("!(val(\{len}) == \{c_after0})", seq([sd_rw_fact("sd_eq_word_num", [len, c_after0], @int.arith_tac), arw(base_rws)])),
      unpack_cnt0,
      sd_witness(["(NIL : List[Value])", values(["word(0)"])]),
      arw([thm("st"), @lists.thm("APPEND"), thm("sd_zlib_hdr_out"), thm("sd_zh_12"), @pair.thm("FST"), @pair.thm("SND")] + base_rws),
    ]),
    hyp=tm("!(\{t_nodict} == word(0))"),
  )
  let nd_no = scalar_piece("zh12_nd_no", body, sd_exp_view(regs12_c2, [], mem(xs_hdr_ok, c12_fcok)), [], sd_exp_view(regs12_c2, [], mem(xs_hdr_ok, c12_fcok)), rws=base_rws)
  let c12_to13 = "\{c12_fcok} && \{t_nodict} == word(0)"
  let nd_if = branch(b12[58], t_nodict, nd_ret, nd_no, sd_exp_view(regs12_c2, [], mem(xs_hdr_ok, c12_to13)))
  let regs12_to13 = mk_regs("word(\{c_after1})", cmf, "word(13)", "word(0)", "word(0)", "word(1)", b1)
  let set_13 = scalar_piece("zh12_set13", body, nd_if.exit_(), b12[59:61].to_owned(), sd_exp_view(regs12_to13, [], mem(xs_hdr_ok, c12_to13)), rws=base_rws)

  let b12_yes = r_124.then_(s_124).then_(r_128).then_(s_128).then_(cmp_cnt0).then_(c0_if).then_(c1_cmp_len).then_(c1_len_if).then_(w_b1_prep).then_(w_b1).then_(s_b1).then_(w_c2).then_(cmp_fc).then_(fc_if).then_(w44).then_(w124).then_(w128).then_(cmp_fdict).then_(nd_if).then_(set_13)
  let b12_no = scalar_piece("zh12_skip", body, sd_exp_view(regs1, [], mem(xs, "\{base_req} && !(sd_at(\{xs},12) == 12)")), [], sd_exp_view(regs1, [], mem(xs, "\{base_req} && !(sd_at(\{xs},12) == 12)")), rws=base_rws)

  // Join after `if (r9 == 12)` via existential variables (mxs, mc, mph, mr8, mr12, mr13)!
  let mxs = "(mxs : \{bs})"
  let mc = "(mc : Num)"
  let mph = word("mph")
  let mr8 = word("mr8")
  let mr12 = word("mr12")
  let mr13 = word("mr13")
  let regs_m1 = mk_regs("word(\{mc})", mr8, mph, "word(0)", "word(0)", mr12, mr13)
  let mid1_req = "\{base_req} && LENGTH(\{mxs}) == LENGTH(\{xs}) && 40960 <= LENGTH(\{mxs}) && val(\{p})+LENGTH(\{mxs}) <= 4294967296 && \{mc} <= val(\{len}) && " +
    "sd_zh_mid1(\{xs},\{mxs},\{mc},\{mph},\{input},\{off},\{len},\{ys},\{has},\{eof})"
  let mid1_open = sd_exp_view(regs_m1, [], mem(mxs, mid1_req))
  let mid1_post = tm(
    "(\{state_lambda} ∃ mxs : \{bs}, ∃ mc : Num, ∃ mph : Word[32], ∃ mr8 : Word[32], ∃ mr12 : Word[32], ∃ mr13 : Word[32], (\{@term_syntax.print_term(mid1_open)})(vs,lc,gs,ms,h))",
  )
  let b12_yes_g = sd_guard_pre(b12_yes, sd_exp_view(regs1, [], mem(xs, base_req)), tm("!(\{t12} == word(0))"), base_rws + [thm("sd_zh_valid_12")])
  let b12_no_g = sd_guard_pre(b12_no, sd_exp_view(regs1, [], mem(xs, base_req)), tm("\{t12} == word(0)"), base_rws + [thm("sd_zh_valid_12")])
  let b12_yes_j = b12_yes_g.post_under(
    mid1_post,
    tm("!(\{t12} == word(0))"),
    seq([
      rw(base_rws + [@class.thm("ETA_AX"), @lists.thm("APPEND")]),
      strip,
      @tactics.try_tac(@logic.solve(arw([]))),
      sd_witness([xs_hdr_ok, c_after1, word("word(13)"), cmf, word("word(1)"), b1]),
      @logic.have("LENGTH(\{xs_hdr_ok}) == LENGTH(\{xs})", seq([
        @logic.have("LENGTH(\{xs_after0}) == LENGTH(\{xs})", w_after0_tac),
        sd_fact("sd_write_view", [xs_after0, "0", word("word(\{c_after1})")], @int.asm_arith_tac),
        sd_fact("sd_write_view", [xs_c2, "44", win_w], @int.asm_arith_tac),
        sd_fact("sd_write_view", [xs_w44, "124", word("word(0)")], @int.asm_arith_tac),
        sd_fact("sd_write_view", [xs_w124, "128", word("word(0)")], @int.asm_arith_tac),
        @int.asm_arith_tac,
      ])),
      @logic.have("sd_at(\{xs_hdr_ok},124) == 0", seq([
        @logic.have("40960 <= LENGTH(\{xs_w44}) && val(\{p})+LENGTH(\{xs_w44}) <= 4294967296", w44_tac),
        sd_fact("sd_write_view", [xs_w44, "124", word("word(0)")], @int.asm_arith_tac),
        sd_fact("sd_write_other32", [xs_w124, "128", word("word(0)"), "124"], @int.asm_arith_tac),
        arw([@words.thm("VAL_WORD_0")]),
      ])),
      @logic.have("!(val(\{len}) == \{c_after0})", seq([sd_rw_fact("sd_eq_word_num", [len, c_after0], @int.arith_tac), arw(base_rws)])),
      @logic.have("\{c_after1} <= val(\{len})", @int.asm_arith_tac),
      unpack_cnt0,
      arw([thm("st"), thm("sd_zh_mid1"), thm("sd_zlib_hdr_out"), thm("sd_zh_12"), @pair.thm("FST"), @pair.thm("SND")] + base_rws),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @logic.show_goal("b12_yes_j"),
    ]),
    tm("true"),
  )
  let b12_no_j = b12_no_g.post_under(
    mid1_post,
    tm("\{t12} == word(0)"),
    seq([
      rw(base_rws + [@class.thm("ETA_AX"), @lists.thm("APPEND")]),
      strip,
      @tactics.try_tac(@logic.solve(arw([]))),
      sd_witness([xs, "0", ph0_w, word("word(0)"), word("word(0)"), word("word(0)")]),
      @class.asm_cases_tac(tm("sd_at(\{xs},12) == 13")),
      @tactics.try_tac(
        @logic.solve(
          seq([
            sd_fact("sd_zh_valid_13", [xs], arw([])),
            arw([thm("st"), thm("sd_zh_mid1"), thm("sd_zlib_hdr_out")] + base_rws),
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
            @tactics.disj1_tac,
            arw([]),
            @tactics.try_tac(@tactics.first_x_assum(u => @logic.solve(seq([@tactics.mp_tac(u), arw([])])))),
            @int.asm_arith_tac,
          ]),
        ),
      ),
      sd_fact("sd_zh_valid_14", [xs], arw([])),
      arw([thm("st"), thm("sd_zh_mid1"), thm("sd_zlib_hdr_out")] + base_rws),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.disj2_tac,
      arw([]),
      @int.asm_arith_tac,
      @logic.show_goal("b12_no_j"),
    ]),
    tm("true"),
  )
  let if12 = branch(ins[7], t12, b12_yes_j, b12_no_j, mid1_post)

  // === Block 2: if (r9 == 13) on tiny free variables (mxs, mc, mph, mr8, mr12, mr13) ===
  let m1_vs = [tm(mxs), tm(mc), tm(mph), tm(mr8), tm(mr12), tm(mr13)]
  let b13_vars = vars.to_array() + m1_vs
  let mxs2 = "(mxs2 : \{bs})"
  let mr7_2 = word("mr7")
  let mr8_2 = word("mr8b")
  let mr10_2 = word("mr10")
  let mr11_2 = word("mr11")
  let mr12_2 = word("mr12b")
  let mr13_2 = word("mr13b")
  let regs_m2 = mk_regs(mr7_2, mr8_2, "word(14)", mr10_2, mr11_2, mr12_2, mr13_2)
  let mid2_req = "\{base_req} && LENGTH(\{mxs2}) == LENGTH(\{xs}) && 40960 <= LENGTH(\{mxs2}) && val(\{p})+LENGTH(\{mxs2}) <= 4294967296 && " +
    "sd_zlib_hdr_out(\{xs},\{input},\{off},\{len},\{ys},\{has},\{eof}) == sd_zh_14(\{mxs2},\{ys},\{has})"
  let mid2_open = sd_exp_view(regs_m2, [], mem(mxs2, mid2_req))
  let mid2_post = tm(
    "(\{state_lambda} ∃ mxs2 : \{bs}, ∃ mr7 : Word[32], ∃ mr8b : Word[32], ∃ mr10 : Word[32], ∃ mr11 : Word[32], ∃ mr12b : Word[32], ∃ mr13b : Word[32], (\{@term_syntax.print_term(mid2_open)})(vs,lc,gs,ms,h))",
  )
  let b13_body = @bool.list_mk_forall(
    @list.List(b13_vars),
    @basics.list_mk_icomb(
      "sl_triple_g",
      @list.List(a[:5].to_owned() + [mid1_open, @lists.mk_list(@list.List(ins[8:12].to_owned()), @kernel.type_of(tm("Drop"))), mid2_post, a[8]]),
    ),
  )
  let t13 = "wasm_bool(\{mph} == word(13))"
  let cmp13 = scalar_piece("zh_cmp13", b13_body, mid1_open, ins[8:11].to_owned(), sd_exp_view(regs_m1, [t13], mem(mxs, mid1_req)), rws=base_rws)
  let b13 = sd_arms(ins[11], 1)
  let c13_req = "\{mid1_req} && \{mph} == word(13)"
  let cnt13 = "sd_at(\{mxs},124)"
  let acc13 = word("word(sd_at(\{mxs},128))")
  let regs13_1 = mk_regs("word(\{mc})", mr8, "word(13)", "word(\{cnt13})", "word(0)", mr12, mr13)
  let regs13_2 = mk_regs("word(\{mc})", mr8, "word(13)", "word(\{cnt13})", acc13, mr12, mr13)
  let b13_r124_call = ctx.call(b13_body, "header_read", [p, word("word(124)"), mxs, fp_p(c13_req)], regs_m1)
  let b13_r124 = scalar_piece("zh13_r124", b13_body, sd_exp_view(regs_m1, [], mem(mxs, c13_req)), b13[:2].to_owned(), b13_r124_call.entry(), rws=base_rws, vcs=[@int.asm_arith_tac]).then_(b13_r124_call)
  let b13_s124 = scalar_piece("zh13_s124", b13_body, b13_r124.exit_(), [b13[3]], sd_exp_view(regs13_1, [], mem(mxs, c13_req)), rws=base_rws)
  let b13_r128_call = ctx.call(b13_body, "header_read", [p, word("word(128)"), mxs, fp_p(c13_req)], regs13_1)
  let b13_r128 = scalar_piece("zh13_r128", b13_body, b13_s124.exit_(), b13[4:6].to_owned(), b13_r128_call.entry(), rws=base_rws, vcs=[@int.asm_arith_tac]).then_(b13_r128_call)
  let b13_s128 = scalar_piece("zh13_s128", b13_body, b13_r128.exit_(), [b13[7]], sd_exp_view(regs13_2, [], mem(mxs, c13_req)), rws=base_rws)

  // 4-byte BE loop (identical to trailer_zlib, with CONSTANT rank limit 4!)
  let rem13 = "4-\{cnt13}"
  let avail13 = "val(\{len})-\{mc}"
  let k13 = "(if \{rem13} <= \{avail13} { \{rem13} } else { \{avail13} })"
  let r = "(r : Num)"
  let j = "(\{k13}-\{r})"
  let acc13_j = (k_expr : String) => {
    "sd_be_shift(take(\{k_expr},drop(val(\{off})+\{mc},\{input})),\{acc13})"
  }
  let l13_regs = (k_expr : String) => {
    mk_regs("word(\{mc}+\{k_expr})", mr8, "word(13)", "word(\{cnt13}+\{k_expr})", acc13_j(k_expr), mr12, mr13)
  }
  let l13_inv = (rv : String) => {
    sd_exp_view(l13_regs("(\{k13}-\{rv})"), [], mem(mxs, "\{c13_req} && \{rv} <= \{k13}"))
  }
  let ranked13 = l13_inv("(r : Num)")
  let start13 = sd_exp_view(l13_regs("0"), [], mem(mxs, c13_req))
  let done13 = sd_exp_view(l13_regs(k13), [], mem(mxs, c13_req))
  let back13 = tm("(\{state_lambda} vs == NIL && (∃ t : Num, t < (r : Num) && (\{@term_syntax.print_term(l13_inv("(t : Num)"))})(NIL,lc,gs,ms,h)))")
  let l13_op = b13[8]
  let l13_ops = @basics.dest_list(parts(l13_op)[1]).to_array()
  let l13_labs = @basics.list_mk_icomb("CONS", @list.List([back13, a[8]]))
  let l13_goal = @bool.list_mk_forall(
    @list.List(b13_vars + [tm("(r : Num)")]),
    @basics.list_mk_icomb("sl_triple_g", @list.List(a[:5].to_owned() + [ranked13, parts(l13_op)[1], done13, l13_labs])),
  )
  let l13_cond = "word_and(wasm_bool(word_ilt((word(\{cnt13}+\{j}) : Word[32]),word(4))),wasm_bool(word_igt(\{len},word(\{mc}+\{j}))))"
  let l13_test = scalar_piece("zh13_ltest", l13_goal, ranked13, l13_ops[:7].to_owned(), sd_exp_view(l13_regs(j), [l13_cond], mem(mxs, "\{c13_req} && \{r} <= \{k13}")), rws=base_rws)
  let l13_if_op = l13_ops[7]
  let l13_body = sd_arms(l13_if_op, 1)
  let l13_in_labs = @basics.list_mk_icomb("CONS", @list.List([done13, l13_labs]))
  let l13_bgoal = @bool.list_mk_forall(
    @list.List(b13_vars + [tm("(r : Num)")]),
    @basics.list_mk_icomb("sl_triple_g", @list.List(a[:5].to_owned() + [ranked13, parts(l13_if_op)[1], tm(@logic.sa_false), l13_in_labs])),
  )
  let m13_args = [xs, mxs, mc, mph, input, off, len, ys, has, eof]
  let l13_bound_tac = seq([
    sd_fact("sd_zh_mid1_13", m13_args, arw([])),
    sd_rw_fact("sd_ilt_num", ["\{cnt13}+\{j}", "4"], @int.asm_arith_tac),
    sd_rw_fact("sd_igt_word_num", [len, "\{mc}+\{j}"], @int.asm_arith_tac),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_and_wasm"), thm("wasm_bool_zero"), @class.thm("DE_MORGAN_THM")]))),
    @int.asm_arith_tac,
  ])
  let w13_idx = "word_add(\{off},word(\{mc}+\{j}))"
  let w13_call = ctx.call(l13_bgoal, "width", [src, w13_idx, input, fp_src(mxs, "\{c13_req} && \{r} <= \{k13} && 0 < \{r}")], l13_regs(j))
  let w13_prep = scalar_piece(
    "zh13_wprep",
    l13_bgoal,
    sd_exp_view(l13_regs(j), [], mem(mxs, "\{c13_req} && \{r} <= \{k13} && !(\{l13_cond} == word(0))")),
    l13_body[:4].to_owned(),
    w13_call.entry(),
    rws=base_rws,
    vcs=[
      seq([
        @logic.have("0 < (r : Num)", l13_bound_tac),
        sd_rw_fact("sd_val_add_num", [off, "\{mc}+\{j}"], @int.asm_arith_tac),
        rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let l13_step = scalar_piece(
    "zh13_lstep",
    l13_bgoal,
    w13_call.exit_(),
    l13_body[5:].to_owned(),
    tm(@logic.sa_false),
    rws=base_rws,
    vcs=[
      seq([
        sd_witness(["(r : Num)-1"]),
        @tactics.conj_tac,
        @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
        @logic.have("val(\{w13_idx}) == val(\{off})+\{mc}+\{j}", seq([
          sd_rw_fact("sd_val_add_num", [off, "\{mc}+\{j}"], @int.asm_arith_tac),
          rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
          @int.asm_arith_tac,
        ])),
        @logic.have("\{k13}-((r : Num)-1) == SUC(\{j})", @int.asm_arith_tac),
        @logic.have("\{j} < LENGTH(drop(val(\{off})+\{mc},\{input}))", seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
        sd_fact("el_drop", [input, "val(\{off})+\{mc}", j], @int.asm_arith_tac),
        sd_fact("sd_be_shift_take_suc", ["drop(val(\{off})+\{mc},\{input})", j, acc13], arw([])),
        arw([thm("st"), @equal.gsym(@words.thm("WORD_ADD"))]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
        @tactics.try_tac(@logic.solve(seq([@tactics.ap_term_tac, @int.asm_arith_tac]))),
        @tactics.try_tac(@logic.solve(arw([@arith.thm("ADD_ASSOC")]))),
      ]),
    ],
  )
  let l13_yes = w13_prep.then_(w13_call).then_(l13_step)
  let l13_no = scalar_piece(
    "zh13_lno",
    l13_bgoal,
    sd_exp_view(l13_regs(j), [], mem(mxs, "\{c13_req} && \{r} <= \{k13} && \{l13_cond} == word(0)")),
    [],
    done13,
    rws=base_rws,
    vcs=[seq([@logic.have("(r : Num) == 0", l13_bound_tac), arw([thm("st"), @arith.thm("SUB_0")])])],
  )
  let l13_if = branch(
    l13_if_op,
    l13_cond,
    sd_guard_pre(l13_yes, ranked13, tm("!(\{l13_cond} == word(0))"), base_rws),
    sd_guard_pre(l13_no, ranked13, tm("\{l13_cond} == word(0)"), base_rws),
    done13,
  )
  let l13_enter = scalar_piece("zh13_lenter", b13_body, b13_s128.exit_(), [], start13, rws=base_rws + [@wasm.thm("take"), thm("sd_be_shift"), @arith.thm("ADD_CLAUSES")])
  let l13_loop = l13_test.then_(l13_if).ranked(
    "sd_zh13_loop",
    "r",
    "4",
    @term_syntax.print_term(start13),
    rw([]),
    seq([rw([thm("st")]), @logic.beta_goal(), gen, @tactics.disch_then(@tactics.strip_assume_tac), @tactics.thenl(@tactics.conj_tac, @list.List([arw([]), seq([sd_witness([k13]), @tactics.thenl(@tactics.conj_tac, @list.List([@int.asm_arith_tac, seq([arw([@arith.thm("SUB_REFL"), @wasm.thm("take"), thm("sd_be_shift"), @arith.thm("ADD_CLAUSES")]), @int.asm_arith_tac])]))])]))]),
  )

  // Post-loop phase 13: write_at(0, mc+k13), if (cnt13+k13 < 4) save & publish & return
  let regs13_end = l13_regs(k13)
  let xs13_0 = "sd_write(\{mxs},0,word(\{mc}+\{k13}))"
  let b13_w0_call = ctx.call(b13_body, "write_at", [p, word("word(0)"), word("word(\{mc}+\{k13})"), mxs, fp_p(c13_req)], regs13_end)
  let b13_w0 = scalar_piece("zh13_w0", b13_body, done13, b13[9:12].to_owned(), b13_w0_call.entry(), rws=base_rws, vcs=[@int.asm_arith_tac]).then_(b13_w0_call)
  let w13_0_tac = seq([
    sd_fact("sd_write_view", [mxs, "0", word("word(\{mc}+\{k13})")], @int.asm_arith_tac),
    @int.asm_arith_tac,
  ])
  let s13_cond = "wasm_bool(word_ilt((word(\{cnt13}+\{k13}) : Word[32]),word(4)))"
  let b13_cmps = scalar_piece("zh13_cmps", b13_body, b13_w0.exit_(), b13[13:16].to_owned(), sd_exp_view(regs13_end, [s13_cond], mem(xs13_0, c13_req)), rws=base_rws)
  let s13_ops = sd_arms(b13[16], 1)
  let xs13_124 = "sd_write(\{xs13_0},124,word(\{cnt13}+\{k13}))"
  let xs13_save = "sd_write(\{xs13_124},128,\{acc13_j(k13)})"
  let b13_w124_call = ctx.call(b13_body, "write_at", [p, word("word(124)"), word("word(\{cnt13}+\{k13})"), xs13_0, fp_p(c13_req)], regs13_end)
  let b13_w124 = scalar_piece("zh13_w124", b13_body, sd_exp_view(regs13_end, [], mem(xs13_0, c13_req)), s13_ops[:3].to_owned(), b13_w124_call.entry(), rws=base_rws, vcs=[w13_0_tac]).then_(b13_w124_call)
  let w13_124_tac = seq([
    @logic.have("40960 <= LENGTH(\{xs13_0}) && val(\{p})+LENGTH(\{xs13_0}) <= 4294967296", w13_0_tac),
    sd_fact("sd_write_view", [xs13_0, "124", word("word(\{cnt13}+\{k13})")], @int.asm_arith_tac),
    @int.asm_arith_tac,
  ])
  let b13_w128_call = ctx.call(b13_body, "write_at", [p, word("word(128)"), acc13_j(k13), xs13_124, fp_p(c13_req)], regs13_end)
  let b13_w128 = scalar_piece("zh13_w128", b13_body, b13_w124.exit_(), s13_ops[4:7].to_owned(), b13_w128_call.entry(), rws=base_rws, vcs=[w13_124_tac]).then_(b13_w128_call)
  let w13_save_tac = seq([
    @logic.have("40960 <= LENGTH(\{xs13_124}) && val(\{p})+LENGTH(\{xs13_124}) <= 4294967296", w13_124_tac),
    sd_fact("sd_write_view", [xs13_124, "128", acc13_j(k13)], @int.asm_arith_tac),
    @int.asm_arith_tac,
  ])
  let (s13_pub_pc, s13_rc) = {
    let get = scalar_piece("zh13_sget", b13_body, b13_w128.exit_(), [s13_ops[8]], sd_exp_view(regs13_end, [eof], mem(xs13_save, c13_req)), rws=base_rws)
    let mk_p = (nm : String, ph_w : String, rc_w : String, arm : Array[@kernel.Term]) => {
      let call = ctx.call(b13_body, "publish", [p, word(ph_w), word(rc_w), xs13_save, fp_p(c13_req)], regs13_end)
      scalar_piece(nm, b13_body, sd_exp_view(regs13_end, [], mem(xs13_save, c13_req)), arm[:3].to_owned(), call.entry(), rws=base_rws, vcs=[w13_save_tac]).then_(call)
    }
    let y = mk_p("zh13_sy", "word(11)", "word(4294967295)", sd_arms(s13_ops[9], 1))
    let n = mk_p("zh13_sn", "word(13)", "word(1)", sd_arms(s13_ops[9], 2))
    let rc_w = "(if \{eof} == word(0) { word(1) } else { word(4294967295) })"
    let ph_w = "(if \{eof} == word(0) { word(13) } else { word(11) })"
    (get.then_(branch(s13_ops[9], eof, y, n, sd_exp_view(regs13_end, [rc_w], mem(sd_publish(xs13_save, ph_w, rc_w), c13_req)))), rc_w)
  }
  let s13_ret = sd_return_with(
    b13_w124.then_(b13_w128).then_(s13_pub_pc),
    seq([
      @logic.beta_goal(),
      strip,
      sd_fact("sd_zh_mid1_13", m13_args, arw([])),
      @logic.have("\{cnt13}+\{k13} < 4", seq([
        sd_rw_fact("sd_ilt_num", ["\{cnt13}+\{k13}", "4"], @int.asm_arith_tac),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths(base_rws))),
        @int.asm_arith_tac,
      ])),
      sd_witness(["(NIL : List[Value])", values([s13_rc])]),
      arw([thm("st"), @lists.thm("APPEND"), thm("sd_zh_13"), @pair.thm("FST"), @pair.thm("SND")] + base_rws),
    ]),
    hyp=tm("!(\{s13_cond} == word(0))"),
  )
  let s13_no = scalar_piece("zh13_sno", b13_body, sd_exp_view(regs13_end, [], mem(xs13_0, c13_req)), [], sd_exp_view(regs13_end, [], mem(xs13_0, c13_req)), rws=base_rws)
  let c13_done = "\{c13_req} && \{s13_cond} == word(0)"
  let s13_if = branch(b13[16], s13_cond, s13_ret, s13_no, sd_exp_view(regs13_end, [], mem(xs13_0, c13_done)))

  // write_at(8, acc), write_at(124, 0), write_at(128, 0), r9 = 14
  let xs13_8 = "sd_write(\{xs13_0},8,\{acc13_j(k13)})"
  let xs13_c124 = "sd_write(\{xs13_8},124,word(0))"
  let xs13_ok = "sd_write(\{xs13_c124},128,word(0))"
  let b13_w8_call = ctx.call(b13_body, "write_at", [p, word("word(8)"), acc13_j(k13), xs13_0, fp_p(c13_done)], regs13_end)
  let b13_w8 = scalar_piece("zh13_w8", b13_body, s13_if.exit_(), b13[17:20].to_owned(), b13_w8_call.entry(), rws=base_rws, vcs=[w13_0_tac]).then_(b13_w8_call)
  let w13_8_tac = seq([
    @logic.have("40960 <= LENGTH(\{xs13_0}) && val(\{p})+LENGTH(\{xs13_0}) <= 4294967296", w13_0_tac),
    sd_fact("sd_write_view", [xs13_0, "8", acc13_j(k13)], @int.asm_arith_tac),
    @int.asm_arith_tac,
  ])
  let b13_c124_call = ctx.call(b13_body, "write_at", [p, word("word(124)"), word("word(0)"), xs13_8, fp_p(c13_done)], regs13_end)
  let b13_c124 = scalar_piece("zh13_c124", b13_body, b13_w8.exit_(), b13[21:24].to_owned(), b13_c124_call.entry(), rws=base_rws, vcs=[w13_8_tac]).then_(b13_c124_call)
  let w13_c124_tac = seq([
    @logic.have("40960 <= LENGTH(\{xs13_8}) && val(\{p})+LENGTH(\{xs13_8}) <= 4294967296", w13_8_tac),
    sd_fact("sd_write_view", [xs13_8, "124", word("word(0)")], @int.asm_arith_tac),
    @int.asm_arith_tac,
  ])
  let b13_c128_call = ctx.call(b13_body, "write_at", [p, word("word(128)"), word("word(0)"), xs13_c124, fp_p(c13_done)], regs13_end)
  let b13_c128 = scalar_piece("zh13_c128", b13_body, b13_c124.exit_(), b13[25:28].to_owned(), b13_c128_call.entry(), rws=base_rws, vcs=[w13_c124_tac]).then_(b13_c128_call)
  let regs13_to14 = mk_regs("word(\{mc}+\{k13})", mr8, "word(14)", "word(\{cnt13}+\{k13})", acc13_j(k13), mr12, mr13)
  let b13_set14 = scalar_piece("zh13_set14", b13_body, b13_c128.exit_(), b13[29:31].to_owned(), sd_exp_view(regs13_to14, [], mem(xs13_ok, c13_done)), rws=base_rws)
  let b13_yes = b13_r124.then_(b13_s124).then_(b13_r128).then_(b13_s128).then_(l13_enter).then_(l13_loop).then_(b13_w0).then_(b13_cmps).then_(s13_if).then_(b13_w8).then_(b13_c124).then_(b13_c128).then_(b13_set14)
  let b13_no = scalar_piece("zh13_skip", b13_body, sd_exp_view(regs_m1, [], mem(mxs, "\{mid1_req} && !(\{mph} == word(13))")), [], sd_exp_view(regs_m1, [], mem(mxs, "\{mid1_req} && !(\{mph} == word(13))")), rws=base_rws)

  let b13_yes_g = sd_guard_pre(b13_yes, mid1_open, tm("!(\{t13} == word(0))"), base_rws)
  let b13_no_g = sd_guard_pre(b13_no, mid1_open, tm("\{t13} == word(0)"), base_rws)
  let b13_yes_j = b13_yes_g.post_under(
    mid2_post,
    tm("!(\{t13} == word(0))"),
    seq([
      rw(base_rws + [@class.thm("ETA_AX"), @lists.thm("APPEND")]),
      strip,
      @tactics.try_tac(@logic.solve(arw([]))),
      sd_fact("sd_zh_mid1_13", m13_args, arw([])),
      @logic.have("LENGTH(\{xs13_ok}) == LENGTH(\{mxs})", seq([
        sd_fact("sd_write_view", [mxs, "0", word("word(\{mc}+\{k13})")], @int.asm_arith_tac),
        sd_fact("sd_write_view", [xs13_0, "8", acc13_j(k13)], @int.asm_arith_tac),
        sd_fact("sd_write_view", [xs13_8, "124", word("word(0)")], @int.asm_arith_tac),
        sd_fact("sd_write_view", [xs13_c124, "128", word("word(0)")], @int.asm_arith_tac),
        @int.asm_arith_tac,
      ])),
      @logic.have("!(\{cnt13}+\{k13} < 4)", seq([
        sd_rw_fact("sd_ilt_num", ["\{cnt13}+\{k13}", "4"], @int.asm_arith_tac),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths(base_rws))),
        @int.asm_arith_tac,
      ])),
      sd_witness([xs13_ok, word("word(\{mc}+\{k13})"), mr8, word("word(\{cnt13}+\{k13})"), acc13_j(k13), mr12, mr13]),
      arw([thm("st"), thm("sd_zh_13"), @pair.thm("FST"), @pair.thm("SND")] + base_rws),
      @logic.show_goal("b13_yes_j"),
    ]),
    tm("true"),
  )
  let b13_no_j = b13_no_g.post_under(
    mid2_post,
    tm("\{t13} == word(0)"),
    seq([
      rw(base_rws + [@class.thm("ETA_AX"), @lists.thm("APPEND")]),
      strip,
      @tactics.try_tac(@logic.solve(arw([]))),
      sd_fact("sd_zh_mid1_14", m13_args, arw([])),
      sd_witness([mxs, word("word(\{mc})"), mr8, word("word(0)"), word("word(0)"), mr12, mr13]),
      arw([thm("st")] + base_rws),
      @logic.show_goal("b13_no_j"),
    ]),
    tm("true"),
  )
  let if13 = branch(ins[11], t13, b13_yes_j, b13_no_j, mid2_post)
  let b13_packed = sd_pack_ex(cmp13.then_(if13), m1_vs)

  // === Block 3: Phase 14 on tiny free variables (mxs2, mr7, mr8b, mr10, mr11, mr12b, mr13b) ===
  let m2_vs = [tm(mxs2), tm(mr7_2), tm(mr8_2), tm(mr10_2), tm(mr11_2), tm(mr12_2), tm(mr13_2)]
  let b14_vars = vars.to_array() + m2_vs
  let b14_body = @bool.list_mk_forall(
    @list.List(b14_vars),
    @basics.list_mk_icomb(
      "sl_triple_g",
      @list.List(a[:5].to_owned() + [mid2_open, @lists.mk_list(@list.List(ins[12:].to_owned()), @kernel.type_of(tm("Drop"))), a[7], a[8]]),
    ),
  )
  let t_has0 = "wasm_bool(\{has} == word(0))"
  let cmp_has = scalar_piece("zh14_has", b14_body, mid2_open, ins[12:14].to_owned(), sd_exp_view(regs_m2, [t_has0], mem(mxs2, mid2_req)), rws=base_rws)
  let h0_ops = sd_arms(ins[14], 1)
  let h0_pub_call = ctx.call(b14_body, "publish", [p, word("word(14)"), word("word(3)"), mxs2, fp_p(mid2_req)], regs_m2)
  let h0_pub = scalar_piece("zh14_need", b14_body, sd_exp_view(regs_m2, [], mem(mxs2, mid2_req)), h0_ops[:3].to_owned(), h0_pub_call.entry(), rws=base_rws, vcs=[@int.asm_arith_tac]).then_(h0_pub_call)
  let h0_ret = sd_return_with(
    h0_pub,
    seq([
      @logic.beta_goal(),
      strip,
      sd_witness(["(NIL : List[Value])", values(["word(3)"])]),
      arw([thm("st"), @lists.thm("APPEND"), thm("sd_zh_14"), @pair.thm("FST"), @pair.thm("SND")] + base_rws),
    ]),
    hyp=tm("!(\{t_has0} == word(0))"),
  )
  let h0_no = scalar_piece("zh14_has_ok", b14_body, sd_exp_view(regs_m2, [], mem(mxs2, mid2_req)), [], sd_exp_view(regs_m2, [], mem(mxs2, mid2_req)), rws=base_rws)
  let c14_has = "\{mid2_req} && \{t_has0} == word(0)"
  let if_has = branch(ins[14], t_has0, h0_ret, h0_no, sd_exp_view(regs_m2, [], mem(mxs2, c14_has)))

  // Call length(dict) then adler32_update(1, dict, 0, LENGTH(ys)) then header_read(p, 8)
  let dlen_call = ctx.call(b14_body, "length", [dict, word("word(LENGTH(\{ys}))"), fp_len(mxs2, c14_has)], regs_m2, prefix=[word("word(1)"), dict, word("word(0)")])
  let dlen_prep = scalar_piece("zh14_dlen", b14_body, if_has.exit_(), ins[15:19].to_owned(), dlen_call.entry(), rws=base_rws)
  let adl_call = ctx.call(b14_body, "adler32_update", [word("word(1)"), dict, word("word(0)"), dict, ys, "LENGTH(\{ys})", "true", fp_dict(mxs2, c14_has)], regs_m2)
  let adl_prep = scalar_piece(
    "zh14_adl",
    b14_body,
    dlen_call.exit_(),
    [],
    adl_call.entry(),
    rws=base_rws + [@words.thm("WORD_ADD_0"), @arith.thm("LE_REFL")],
    vcs=[@int.asm_arith_tac],
  )
  let adl_w = "(word(adler32(\{ys})) : Word[32])"
  let r8_call = ctx.call(b14_body, "header_read", [p, word("word(8)"), mxs2, fp_p(c14_has)], regs_m2, prefix=[adl_w])
  let r8_prep = scalar_piece(
    "zh14_r8",
    b14_body,
    adl_call.exit_(),
    ins[21:23].to_owned(),
    r8_call.entry(),
    rws=base_rws + [thm("adler32_seed_one")],
    vcs=[@int.asm_arith_tac],
  )
  let t_wrong = "wasm_bool(!(\{adl_w} == word(sd_at(\{mxs2},8))))"
  let cmp_adl = scalar_piece("zh14_cmp", b14_body, r8_call.exit_(), [ins[24]], sd_exp_view(regs_m2, [t_wrong], mem(mxs2, c14_has)), rws=base_rws)
  let wr_ops = sd_arms(ins[25], 1)
  let wr_pub_call = ctx.call(b14_body, "publish", [p, word("word(14)"), word("word(4294967290)"), mxs2, fp_p(c14_has)], regs_m2)
  let wr_pub = scalar_piece("zh14_wrong", b14_body, sd_exp_view(regs_m2, [], mem(mxs2, c14_has)), wr_ops[:3].to_owned(), wr_pub_call.entry(), rws=base_rws, vcs=[@int.asm_arith_tac]).then_(wr_pub_call)
  let wr_ret = sd_return_with(
    wr_pub,
    seq([
      @logic.beta_goal(),
      strip,
      sd_witness(["(NIL : List[Value])", values(["word(4294967290)"])]),
      arw([thm("st"), @lists.thm("APPEND"), thm("sd_zh_14"), @pair.thm("FST"), @pair.thm("SND")] + base_rws),
    ]),
    hyp=tm("!(\{t_wrong} == word(0))"),
  )
  let wr_no = scalar_piece("zh14_adl_ok", b14_body, sd_exp_view(regs_m2, [], mem(mxs2, c14_has)), [], sd_exp_view(regs_m2, [], mem(mxs2, c14_has)), rws=base_rws)
  let c14_ok = "\{c14_has} && \{t_wrong} == word(0)"
  let if_wrong = branch(ins[25], t_wrong, wr_ret, wr_no, sd_exp_view(regs_m2, [], mem(mxs2, c14_ok)))

  // seed_ring(p, dict); write_at(p, 12, 2); return 0
  let seed_call = ctx.call(b14_body, "seed_ring", [p, dict, mxs2, ys, fp_seed(c14_ok)], regs_m2)
  let seed_prep = scalar_piece("zh14_seed", b14_body, if_wrong.exit_(), ins[26:28].to_owned(), seed_call.entry(), rws=base_rws, vcs=[@int.asm_arith_tac])
  let seeded_xs = "sd_write(sd_write(\{sd_dict_after(mxs2)},56,\{sd_dict_k}),60,\{sd_dict_pos})"
  let w12_call = ctx.call(b14_body, "write_at", [p, word("word(12)"), word("word(2)"), seeded_xs, fp_p(c14_ok)], regs_m2)
  let w12_prep = scalar_piece(
    "zh14_w12",
    b14_body,
    seed_call.exit_(),
    ins[29:32].to_owned(),
    w12_call.entry(),
    rws=base_rws,
    vcs=[
      seq([
        @tactics.mp_tac(@simp.rewrite_rule(ths([thm("wasm_bool_zero")]))(at("sd_dict_written", [mxs2, ys]))),
        @tactics.thenl(@tactics.ants_tac, @list.List([@int.asm_arith_tac, @tactics.disch_then(u => @tactics.assume_tac(u))])),
        @tactics.mp_tac(@simp.rewrite_rule(ths([thm("wasm_bool_zero")]))(at("sd_write_view", [sd_dict_after(mxs2), "56", sd_dict_k]))),
        @tactics.thenl(@tactics.ants_tac, @list.List([@int.asm_arith_tac, @tactics.disch_then(@tactics.strip_assume_tac)])),
        @tactics.mp_tac(@simp.rewrite_rule(ths([thm("wasm_bool_zero")]))(at("sd_write_view", ["sd_write(\{sd_dict_after(mxs2)},56,\{sd_dict_k})", "60", word(sd_dict_pos)]))),
        @tactics.thenl(@tactics.ants_tac, @list.List([@int.asm_arith_tac, @tactics.disch_then(@tactics.strip_assume_tac)])),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let fin = scalar_piece(
    "zh14_fin",
    b14_body,
    w12_call.exit_(),
    ins[33:].to_owned(),
    a[7],
    rws=base_rws + [thm("sd_zh_14"), @pair.thm("FST"), @pair.thm("SND")],
  )
  let b14_open = cmp_has
    .then_(if_has)
    .then_(dlen_prep)
    .then_(dlen_call)
    .then_(adl_prep)
    .then_(adl_call)
    .then_(r8_prep)
    .then_(r8_call)
    .then_(cmp_adl)
    .then_(if_wrong)
    .then_(seed_prep)
    .then_(seed_call)
    .then_(w12_prep)
    .then_(w12_call)
    .then_(fin)
  let b14_packed = sd_pack_ex(b14_open, m2_vs)
  let full = r_ph
    .then_(s_ph)
    .then_(cmp12)
    .then_(if12)
    .then_(b13_packed)
    .then_(b14_packed)
  let labels = parts(@basics.strip_forall(orig).1)[8]
  let safe = @kernel.inst_rule(@list.List([(labels, a[8])]), full.safe)
  ctx.finish(f, { ..full, safe, })
}

// Stage 3B (part 1): Active step_body (function 16) proofs and export-14 lifts
// for Zlib (format = 1: header 12..14, body 2..9, trailer 21) and
// Gzip (format = 2: header 15..20, body 2..9, trailer 22).

///|
fn sd_framed_pure_math() -> Unit raise {
  let a = @arith.thm
  let w = @words.thm
  let dst = word("dst")
  let off = word("off")
  let cap = word("cap")
  let dst0 = "(dst0 : \{bs})"
  let y = "(y : \{bs})"
  let img = sd_dst_image(y)
  let _ = lemma(
    "sd_dst_split_pts",
    "∀ dst : Word[32], ∀ off : Word[32], ∀ cap : Word[32], ∀ dst0 : \{bs}, ∀ y : \{bs}, " +
    "val(dst)+LENGTH(dst0) <= 4294967296 && val(off)+val(cap) <= LENGTH(dst0) && 0 < LENGTH(y) && LENGTH(y) <= val(cap) → " +
    "pts(val(dst),\{img}) == star(pts(val(word_add(dst,off)),y),star(pts(val(dst),take(val(off),dst0)),pts(val(dst)+val(off)+LENGTH(y),drop(val(off)+LENGTH(y),dst0))))",
    seq([
      strip,
      @logic.have(
        "val(\{off}) <= LENGTH(\{dst0}) && val(\{dst})+val(\{off}) < 4294967296",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      sd_fact("length_take", [dst0, "val(\{off})"], @int.asm_arith_tac),
      sd_fact("val_add_nowrap", [dst, off], @int.asm_arith_tac),
      arw([thm("pts_split"), a("ADD_ASSOC")] + sd_stars()),
    ]),
  )
  ignore(cap)
  let _ = lemma(
    "sd_dst_slice",
    "∀ dst0 : \{bs}, ∀ off : Word[32], ∀ cap : Word[32], ∀ y : \{bs}, " +
    "val(off)+val(cap) <= LENGTH(dst0) && LENGTH(y) <= val(cap) → " +
    "take(LENGTH(y),drop(val(off),\{img})) == y",
    seq([
      strip,
      sd_fact("length_take", [dst0, "val(\{off})"], @int.asm_arith_tac),
      @tactics.mp_tac(
        at("sd_slice_skip", [
          "take(val(\{off}),\{dst0})",
          "APPEND(\{y},drop(val(\{off})+LENGTH(\{y}),\{dst0}))",
          "0",
        ]),
      ),
      arw([a("ADD_CLAUSES"), @wasm.thm("drop")]),
      strip,
      arw([thm("crc_take_left")]),
    ]),
  )
  let drop_nil = lemma(
    "sd_drop_nil",
    "∀ n : Num, drop(n,(NIL : \{bs})) == NIL",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([rw([@wasm.thm("drop")]), arw([@wasm.thm("drop")])]),
    ),
  )
  let drop_add = lemma(
    "sd_drop_add",
    "∀ m : Num, ∀ n : Num, ∀ xs : \{bs}, drop(m,drop(n,xs)) == drop(n+m,xs)",
    seq([
      @tactics.x_gen_tac(tm("(m : Num)")),
      @tactics.thenl(
        @nums.induct_tac,
        @list.List([
          rw([@wasm.thm("drop"), a("ADD_CLAUSES")]),
          seq([
            @tactics.x_gen_tac(tm("(xs : \{bs})")),
            @tactics.struct_cases_tac(
              @bool.ispec(tm("(xs : \{bs})"), @ind_types.cases("list")),
            ),
            arw([@wasm.thm("drop"), a("ADD_CLAUSES"), drop_nil]),
          ]),
        ]),
      ),
    ]),
  )
  let drop_take = lemma(
    "sd_drop_take",
    "∀ k : Num, ∀ n : Num, ∀ xs : \{bs}, k <= n → drop(k,take(n,xs)) == take(n-k,drop(k,xs))",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([@wasm.thm("drop"), a("SUB_0")]),
        seq([
          @tactics.x_gen_tac(tm("(n : Num)")),
          @tactics.x_gen_tac(tm("(xs : \{bs})")),
          @tactics.struct_cases_tac(
            @bool.ispec(tm("(n : Num)"), @ind_types.cases("num")),
          ),
          rw([arith("∀ m : Num, !(SUC(m) <= 0)")]),
          @tactics.struct_cases_tac(
            @bool.ispec(tm("(xs : \{bs})"), @ind_types.cases("list")),
          ),
          rw([@wasm.thm("take"), @wasm.thm("drop"), thm("sd_take_nil"), a("SUB_SUC")]),
          strip,
          @tactics.first_x_assum(@tactics.match_mp_tac),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "sd_val_add_sub_pre",
    "∀ i : Word[32], ∀ n : Word[32], ∀ pre : Word[32], ∀ input : \{bs}, " +
    "LENGTH(input) < 2147483648 && val(i)+val(n) <= LENGTH(input) && val(pre) <= val(n) → " +
    "val(word_add(i,pre)) == val(i)+val(pre) && val(word_sub(n,pre)) == val(n)-val(pre) && " +
    "take(val(word_sub(n,pre)),drop(val(word_add(i,pre)),input)) == drop(val(pre),take(val(n),drop(val(i),input)))",
    seq([
      strip,
      sd_fact("val_add_nowrap", [word("i"), word("pre")], @int.asm_arith_tac),
      sd_fact("val_sub_nowrap", [word("n"), word("pre")], @int.asm_arith_tac),
      arw([@equal.gsym(drop_add)]),
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List([
            tm("val(\{word("pre")})"),
            tm("val(\{word("n")})"),
            tm("drop(val(\{word("i")}),(input : \{bs}))"),
          ]),
          drop_take,
        ),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([arw([]), @tactics.disch_then(u => arw([u]))]),
      ),
    ]),
  )

  // Pure closed-form post-raw_body transition functions for Zlib (format=1) and Gzip (format=2)
  let next = "(next : \{bs})"
  let pre = word("pre")
  let input = "(input : \{bs})"
  let wi = word("i")
  let wn = word("n")
  let eof = word("eof")
  let code = word("code")
  let next0 = "sd_write(\{next},0,word_add(\{pre},word(sd_at(\{next},0))))"
  let z_csum_w = "word(adler32_seed_update(sd_at(\{next0},36),\{y}))"
  let z_xsc = "(if \{y} == NIL { \{next0} } else { sd_write(\{next0},36,\{z_csum_w}) })"
  let z_xst = "sd_write(sd_write(sd_write(sd_write(\{z_xsc},124,word(0)),128,word(0)),132,word(0)),12,word(21))"
  def(
    "sd_zlib_post_raw",
    "sd_zlib_post_raw(\{next},\{pre},\{y},\{input},\{wi},\{wn},\{eof},\{code}) == " +
    "(if \{code} == word(0) { sd_trailer_zlib_out(\{z_xst},\{input},\{wi},\{wn},\{eof}) } else { (\{code},\{z_xsc}) })",
  )
  let g_csum_w = "crc32_public(word(sd_at(\{next0},36)),\{y})"
  let g_xsc = "(if \{y} == NIL { \{next0} } else { sd_write(\{next0},36,\{g_csum_w}) })"
  let g_xst = "sd_write(sd_write(sd_write(sd_write(\{g_xsc},124,word(0)),128,word(0)),132,word(0)),12,word(22))"
  def(
    "sd_gzip_post_raw",
    "sd_gzip_post_raw(\{next},\{pre},\{y},\{input},\{wi},\{wn},\{eof},\{code}) == " +
    "(if \{code} == word(0) { sd_trailer_gzip_out(\{g_xst},\{input},\{wi},\{wn},\{eof}) } else { (\{code},\{g_xsc}) })",
  )

  // Length and cell preservation for next0, z_xsc/g_xsc, z_xst/g_xst
  let post_offs = [0, 12, 36, 40, 124, 128, 132]
  let (_, post_n0_tac) = sd_header_stores(
    next,
    [(0, "word_add(\{pre},word(sd_at(\{next},0)))")],
    post_offs,
  )
  let (_, post_t_tac) = sd_header_stores(
    next0,
    [
      (124, word("word(0)")),
      (128, word("word(0)")),
      (132, word("word(0)")),
      (12, word("ph")),
    ],
    post_offs,
  )
  let (_, post_f_tac) = sd_header_stores(
    next0,
    [
      (36, word("w36")),
      (124, word("word(0)")),
      (128, word("word(0)")),
      (132, word("word(0)")),
      (12, word("ph")),
    ],
    post_offs,
  )
  let n0_s = next0
  let xc_s = "(if (b : Bool) { \{n0_s} } else { sd_write(\{n0_s},36,(w36 : Word[32])) })"
  let xt_s = "sd_write(sd_write(sd_write(sd_write(\{xc_s},124,word(0)),128,word(0)),132,word(0)),12,(ph : Word[32]))"
  let _ = lemma(
    "sd_post_raw_cells",
    "∀ next : \{bs}, ∀ pre : Word[32], ∀ w36 : Word[32], ∀ ph : Word[32], ∀ b : Bool, " +
    "140 <= LENGTH(next) → " +
    "LENGTH(\{n0_s}) == LENGTH(next) && sd_at(\{n0_s},0) == val(word_add(pre,word(sd_at(next,0)))) && " +
    "sd_at(\{n0_s},36) == sd_at(next,36) && sd_at(\{n0_s},40) == sd_at(next,40) && " +
    "LENGTH(\{xc_s}) == LENGTH(next) && sd_at(\{xc_s},0) == val(word_add(pre,word(sd_at(next,0)))) && " +
    "sd_at(\{xc_s},36) == (if b { sd_at(next,36) } else { val(w36) }) && sd_at(\{xc_s},40) == sd_at(next,40) && " +
    "LENGTH(\{xt_s}) == LENGTH(next) && sd_at(\{xt_s},0) == val(word_add(pre,word(sd_at(next,0)))) && " +
    "sd_at(\{xt_s},12) == val(ph) && sd_at(\{xt_s},36) == (if b { sd_at(next,36) } else { val(w36) }) && " +
    "sd_at(\{xt_s},40) == sd_at(next,40) && sd_at(\{xt_s},124) == 0 && sd_at(\{xt_s},128) == 0 && sd_at(\{xt_s},132) == 0",
    seq([
      strip,
      post_n0_tac,
      @tactics.thenl(
        @class.cond_cases_tac,
        @list.List([
          seq([post_t_tac, arw([w("VAL_WORD_0")])]),
          seq([post_f_tac, arw([w("VAL_WORD_0")])]),
        ]),
      ),
    ]),
  )

  // Zlib/Gzip pre-header preservation across sd_cleared + write(20, eof)
  let xs = sd_xs
  let xs_eof = "sd_write(\{sd_cleared(xs)},20,\{eof})"
  let (_, eof_hdr_tac) = sd_header_stores(
    xs,
    [(0, word("word(0)")), (4, word("word(0)")), (20, eof)],
    [0, 4, 8, 12, 24, 36, 40, 44, 120, 124, 128, 132, 136],
  )
  let _ = lemma(
    "sd_eof_preserves_hdr",
    "∀ xs : \{bs}, ∀ eof : Word[32], 140 <= LENGTH(xs) → " +
    "LENGTH(\{xs_eof}) == LENGTH(xs) && sd_at(\{xs_eof},0) == 0 && sd_at(\{xs_eof},4) == 0 && " +
    "sd_at(\{xs_eof},8) == sd_at(xs,8) && sd_at(\{xs_eof},12) == sd_at(xs,12) && " +
    "sd_at(\{xs_eof},24) == sd_at(xs,24) && sd_at(\{xs_eof},36) == sd_at(xs,36) && " +
    "sd_at(\{xs_eof},40) == sd_at(xs,40) && sd_at(\{xs_eof},44) == sd_at(xs,44) && " +
    "sd_at(\{xs_eof},120) == sd_at(xs,120) && sd_at(\{xs_eof},124) == sd_at(xs,124) && " +
    "sd_at(\{xs_eof},128) == sd_at(xs,128) && sd_at(\{xs_eof},132) == sd_at(xs,132) && " +
    "sd_at(\{xs_eof},136) == sd_at(xs,136)",
    seq([strip, eof_hdr_tac, arw([w("VAL_WORD_0")])]),
  )
  let _ = lemma(
    "sd_eof_zh_valid",
    "∀ xs : \{bs}, ∀ eof : Word[32], 140 <= LENGTH(xs) && sd_valid(xs) && 12 <= sd_at(xs,12) && sd_at(xs,12) <= 14 → sd_zh_valid(\{xs_eof})",
    seq([
      strip,
      sd_fact("sd_eof_preserves_hdr", [xs, eof], @int.asm_arith_tac),
      @logic.have(
        "!(sd_at(\{xs},12) == 1) && !(sd_at(xs,12) == 10) && !(sd_at(xs,12) == 11) && !(sd_at(xs,12) <= 9) && !(sd_at(xs,12) == 21) && !(sd_at(xs,12) == 22) && sd_at(xs,12) <= 14",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      @tactics.undisch_tac(tm("sd_valid(\{xs})")),
      arw([thm("sd_valid"), thm("sd_zh_valid")]),
      @tactics.thenl(
        @class.asm_cases_tac(tm("sd_at(\{xs},12) == 12")),
        @list.List([
          seq([arw([]), @tactics.conv_tac(@calc_num.num_reduce_conv), rw([]), strip, @int.asm_arith_tac]),
          @tactics.thenl(
            @class.asm_cases_tac(tm("sd_at(\{xs},12) == 13")),
            @list.List([
              seq([arw([]), @tactics.conv_tac(@calc_num.num_reduce_conv), rw([]), strip, @int.asm_arith_tac]),
              seq([
                @logic.have("sd_at(\{xs},12) == 14", @int.asm_arith_tac),
                arw([]),
              ]),
            ]),
          ),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_eof_gh_valid",
    "∀ xs : \{bs}, ∀ eof : Word[32], ∀ n : Word[32], " +
    "140 <= LENGTH(xs) && sd_gh_valid(xs,0,word(sd_at(xs,12)),word(sd_at(xs,120)),n) → " +
    "sd_gh_valid(\{xs_eof},0,word(sd_at(\{xs_eof},12)),word(sd_at(\{xs_eof},120)),n)",
    seq([
      strip,
      sd_fact("sd_eof_preserves_hdr", [xs, eof], @int.asm_arith_tac),
      @tactics.undisch_tac(tm("sd_gh_valid(\{xs},0,word(sd_at(\{xs},12)),word(sd_at(\{xs},120)),\{wn})")),
      arw([thm("sd_gh_valid")]),
    ]),
  )

  // Resumed running rep for ANY format (1 or 2, preserving fmt instead of forcing 0)
}

///|
fn sd_framed_active_math() -> Unit raise {
  sd_framed_pure_math()
  let l = @lists.thm
  let xs = sd_xs
  let eof = word("eof")
  let xs_eof = "sd_write(\{sd_cleared(xs)},20,\{eof})"
  let v = "(v : StreamDecState)"
  let _ = lemma(
    "sd_resumed_any_rep",
    "∀ state : \{bs}, ∀ v : StreamDecState, ∀ eof : Word[32], " +
    "40960 <= LENGTH(state) && sd_valid(state) && 2 <= sd_at(state,12) && sd_at(state,12) <= 9 && sd_rep(state,v) && val(eof) <= 1 → " +
    "sd_running_rep(\{xs_eof.replace_all(old=xs, new=sd_state)},v) && LENGTH(\{xs_eof.replace_all(old=xs, new=sd_state)}) == LENGTH(state) && " +
    "drop(40960,\{xs_eof.replace_all(old=xs, new=sd_state)}) == drop(40960,state)",
    seq([
      strip,
      sd_fact("sd_rep_running", [sd_state, v], arw([])),
      sd_fact("sd_started_resume", [sd_state, v, eof], arw([])),
      sd_fact("sd_raw_entry_phase", [sd_state, eof], @int.asm_arith_tac),
      @logic.have(
        "sd_write(\{xs_eof.replace_all(old=xs, new=sd_state)},12,word(sd_at(\{sd_state},12))) == \{xs_eof.replace_all(old=xs, new=sd_state)}",
        seq([
          @tactics.mp_tac(at("sd_write_same32", [xs_eof.replace_all(old=xs, new=sd_state), "12"])),
          arw([]),
          @tactics.thenl(@tactics.ants_tac, @list.List([@int.asm_arith_tac, rw([])])),
        ]),
      ),
      @tactics.undisch_tac(
        tm("sd_started(\{sd_state},\{v},sd_write(\{xs_eof.replace_all(old=xs, new=sd_state)},12,word(sd_at(\{sd_state},12))),\{eof})"),
      ),
      arw([thm("sd_started"), thm("sd_frame_same")]),
      strip,
      arw([thm("sd_running_rep")]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.undisch_tac(
        tm("sd_account(\{xs_eof.replace_all(old=xs, new=sd_state)},\{v},NIL,NIL,\{v},(seed : \{bs}),(c : \{bs}),(out : \{bs}))"),
      ),
      rw([thm("sd_account"), l("APPEND_NIL")]),
      strip,
      sd_witness(["(seed : \{bs})", "(c : \{bs})", "(out : \{bs})"]),
      arw([]),
    ]),
  )
}

///|
/// Shared fast compact suffix for Zlib (is_zlib=true, 3 cells + f_suf) and
/// Gzip (is_zlib=false, 4 cells + f_suf). Returns `(suf_in_58, trl_after_58)`
/// covering `raw_ops[13:]` and `ins[59:]` (`trailer_zlib` / `trailer_gzip`).
fn sd_build_framed_suffix(
  ctx : Calls,
  is_zlib : Bool,
) -> (Piece, Piece) raise {
  let tag = if is_zlib { "zsuf" } else { "gsuf" }
  let fmt_k = if is_zlib { 1 } else { 2 }
  let trl_ph = if is_zlib { 21 } else { 22 }
  let ins = @basics.dest_list(@wasm.code_of_wat(decoder_manifest.functions[16].wat)).to_array()
  let raw_ops = sd_arms(ins[58], 1)
  let p = word("p")
  let src = word("src")
  let wi = word("i")
  let wn = word("n")
  let dst = word("dst")
  let off = word("off")
  let cap = word("cap")
  let table = word("table")
  let eof = word("eof")
  let pre_w = word("pre_w")
  let code_v = word("code")
  let next_v = "(next : \{bs})"
  let y_v = "(y : \{bs})"
  let input = "(input : \{bs})"
  let dst0 = "(dst0 : \{bs})"
  let f_suf = "(f_suf : \{rty})"
  let dst_y = sd_dst_image(y_v)
  let post_fn = if is_zlib { "sd_zlib_post_raw" } else { "sd_gzip_post_raw" }
  let post_out = "\{post_fn}(\{next_v},\{pre_w},\{y_v},\{input},\{wi},\{wn},\{eof},\{code_v})"

  let next0 = "sd_write(\{next_v},0,word_add(\{pre_w},word(sd_at(\{next_v},0))))"
  let csum_w = if is_zlib {
    word("word(adler32_seed_update(sd_at(\{next0},36),\{y_v}))")
  } else {
    "crc32_public(word(sd_at(\{next0},36)),\{y_v})"
  }
  let y_nil = "\{y_v} == NIL"
  let xs_c = "(if \{y_nil} { \{next0} } else { sd_write(\{next0},36,\{csum_w}) })"
  let xs_t = "sd_write(sd_write(sd_write(sd_write(\{xs_c},124,word(0)),128,word(0)),132,word(0)),12,word(\{trl_ph}))"

  let suf_cond = "40960 <= LENGTH(\{next_v}) && val(\{p})+LENGTH(\{next_v}) <= 4294967296 && " +
    "LENGTH(\{input}) < 2147483648 && val(\{src})+LENGTH(\{input}) <= 4294967296 && val(\{wi})+val(\{wn}) <= LENGTH(\{input}) && " +
    "LENGTH(\{dst0}) < 2147483648 && val(\{dst})+LENGTH(\{dst0}) <= 4294967296 && val(\{off})+val(\{cap}) <= LENGTH(\{dst0}) && " +
    "val(\{eof}) <= 1 && sd_at(\{next_v},4) == LENGTH(\{y_v}) && LENGTH(\{y_v}) <= val(\{cap}) && " +
    "val(\{pre_w})+sd_at(\{next_v},0) <= val(\{wn})" +
    (if is_zlib { "" } else { " && val(\{table})+8192 <= 4294967296" }) +
    " && (ans_ok : Bool)"
  let suf_cells = (s_buf : String) => {
    let cs = [
      "pts(val(\{p}),\{s_buf})",
      "pts(val(\{src}),\{input})",
      "pts(val(\{dst}),\{dst_y})",
    ] + (if is_zlib { [] } else { ["arr(val(\{table}),crc_slices)"] })
    region(cs).replace_all(old="(fp : \{rty})", new=f_suf)
  }
  let suf_mem = (s_buf : String, cond : String) => {
    "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{cond}) && (\{suf_cells(s_buf)})(gs,ms,h)"
  }
  let fp_omit_p = (cond : String) => {
    let cs = ["pts(val(\{src}),\{input})", "pts(val(\{dst}),\{dst_y})"] +
      (if is_zlib { [] } else { ["arr(val(\{table}),crc_slices)"] })
    let r = region(cs).replace_all(old="(fp : \{rty})", new=f_suf)
    "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{cond}) && (\{r})(gs,ms,h)"
  }
  let fp_omit_ps = (cond : String) => {
    let cs = ["pts(val(\{dst}),\{dst_y})"] +
      (if is_zlib { [] } else { ["arr(val(\{table}),crc_slices)"] })
    let r = region(cs).replace_all(old="(fp : \{rty})", new=f_suf)
    "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{cond}) && (\{r})(gs,ms,h)"
  }
  let rp_prop = "(res : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "res == \{values(["FST(\{post_out})"])} && (ans_ok : Bool) && (\{suf_cells("SND(\{post_out})")})(gs,ms,h)"
  let rp_sassn = @logic.body_post("(\{rp_prop})")
  let suf_vars = mod_vars +
    sd_regs.map(r => "∀ \{r} : Word[32], ").join("") +
    "∀ ph_cur : Word[32], ∀ pre_w : Word[32], ∀ code : Word[32], ∀ next : \{bs}, ∀ y : \{bs}, ∀ input : \{bs}, ∀ dst0 : \{bs}, ∀ f_suf : \{rty}, ∀ ans_ok : Bool, ∀ labs : List[\{@logic.sassn}], "
  let suf_body = tm(
    suf_vars +
    "sl_triple_g(sd_spec(\{inst}),fs,tabs,inst,\{rp_sassn},\{@logic.sa_false},NIL,\{rp_sassn},labs)",
  )

  let zeros = Array::make(decoder_manifest.functions[16].locals.length(), "word(0)")
  let regs0 = sd_regs.map(word) + zeros.map(word)
  regs0[11] = word("ph_cur")
  regs0[12] = word("word(\{fmt_k})")
  regs0[13] = pre_w
  let regs_r15 = regs0.copy()
  regs_r15[15] = code_v
  let regs_r18 = regs_r15.copy()
  regs_r18[18] = word("word(sd_at(\{next_v},0))")
  let regs_r14 = regs_r18.copy()
  regs_r14[14] = word("word(sd_at(\{next_v},4))")
  let regs_t = regs_r14.copy()
  regs_t[11] = word("word(\{trl_ph})")

  let off_vals = [0, 4, 12, 36, 124, 128, 132].map(k => {
    @words.word_reduce_conv(tm("val(\{word("word(\{k})")})"))
  })
  let fmt_eqs = [
    @words.word_reduce_conv(tm("((word(\{fmt_k}) : Word[32]) == word(1))")),
    @words.word_reduce_conv(tm("((word(\{fmt_k}) : Word[32]) == word(2))")),
    @words.word_reduce_conv(tm("((word(\{fmt_k}) : Word[32]) == word(0))")),
    @words.word_reduce_conv(tm("((word(1) : Word[32]) == word(0))")),
    @words.word_reduce_conv(tm("((word(2) : Word[32]) == word(0))")),
  ]
  let suf_rws = [
      thm("st"),
      thm("star_pure"),
      thm("star_pure_r"),
      thm("sd_room"),
      thm("sd_cell_val"),
      @words.thm("VAL_WORD_0"),
      @words.thm("WORD_ADD_0"),
      @class.thm("COND_ID"),
      @class.taut(tm("∀ p : Bool, !(!p) == p")),
    ] +
    off_vals +
    fmt_eqs
  let guard_rws = suf_rws + [thm("wasm_bool_zero")]

  // Ops 13..27: r15=code, r18=read(0), r14=read(4), write(0, pre_w + r18) -> next0
  let s13 = scalar_piece(tag + "_s15", suf_body, sd_exp_view(regs0, [code_v], suf_mem(next_v, suf_cond)), [raw_ops[13]], sd_exp_view(regs_r15, [], suf_mem(next_v, suf_cond)), rws=suf_rws)
  let r0_c = ctx.call(suf_body, "header_read", [p, word("word(0)"), next_v, fp_omit_p(suf_cond)], regs_r15)
  let p_r0 = scalar_piece(tag + "_r0", suf_body, s13.exit_(), raw_ops[14:16].to_owned(), r0_c.entry(), rws=suf_rws, vcs=[@int.asm_arith_tac]).then_(r0_c)
  let s18 = scalar_piece(tag + "_s18", suf_body, p_r0.exit_(), [raw_ops[17]], sd_exp_view(regs_r18, [], suf_mem(next_v, suf_cond)), rws=suf_rws)
  let r4_c = ctx.call(suf_body, "header_read", [p, word("word(4)"), next_v, fp_omit_p(suf_cond)], regs_r18)
  let p_r4 = scalar_piece(tag + "_r4", suf_body, s18.exit_(), raw_ops[18:20].to_owned(), r4_c.entry(), rws=suf_rws, vcs=[@int.asm_arith_tac]).then_(r4_c)
  let s14 = scalar_piece(tag + "_s14", suf_body, p_r4.exit_(), [raw_ops[21]], sd_exp_view(regs_r14, [], suf_mem(next_v, suf_cond)), rws=suf_rws)
  let w0_c = ctx.call(suf_body, "write_at", [p, word("word(0)"), "word_add(\{pre_w},word(sd_at(\{next_v},0)))", next_v, fp_omit_p(suf_cond)], regs_r14)
  let p_w0 = scalar_piece(tag + "_w0", suf_body, s14.exit_(), raw_ops[22:27].to_owned(), w0_c.entry(), rws=suf_rws, vcs=[@int.asm_arith_tac]).then_(w0_c)

  let n0_len_tac = seq([
    sd_fact("sd_write_view", [next_v, "0", "word_add(\{pre_w},word(sd_at(\{next_v},0)))"], @int.asm_arith_tac),
    @int.asm_arith_tac,
  ])

  // Ops 28..31: if (r14 > 0) { update adler32 (fmt=1) or crc32 (fmt=2) at offset 36 }
  let star_match_tac = seq([
    @tactics.first_x_assum(u => {
      let hd = @basics.strip_comb(@kernel.concl(u)).0
      if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "star" {
        @tactics.assume_tac(@simp.rewrite_rule(ths(sd_stars()))(u))
      } else {
        @tactics.no_tac
      }
    }),
    rw(sd_stars()),
    @tactics.first_assum(u => @tactics.accept_tac(u)),
  ])
  let pull_pure_star_tac = seq([
    @tactics.try_tac(
      @tactics.first_x_assum(u => {
        let hd = @basics.strip_comb(@kernel.concl(u)).0
        if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "star" {
          @tactics.strip_assume_tac(
            @simp.rewrite_rule(
              ths([thm("sd_star_frame_pure"), thm("star_pure"), thm("star_pure_r"), @class.thm("ETA_AX")]),
            )(u),
          )
        } else {
          @tactics.no_tac
        }
      }),
    ),
    rw([thm("sd_star_frame_pure"), thm("star_pure"), thm("star_pure_r"), @class.thm("ETA_AX")]),
  ])
  let suf_cond_pos = "\{suf_cond} && 0 < LENGTH(\{y_v})"
  let t_gt0 = "wasm_bool(word_igt(\{regs_r14[14]},word(0)))"
  let cmp_gt0 = scalar_piece(tag + "_gt0", suf_body, p_w0.exit_(), raw_ops[28:31].to_owned(), sd_exp_view(regs_r14, [t_gt0], suf_mem(next0, suf_cond)), rws=suf_rws)
  let csum_ops = sd_arms(raw_ops[31], 1)
  let csum_in = sd_exp_view(regs_r14, [], suf_mem(next0, suf_cond))
  let csum_in_pos = sd_exp_view(regs_r14, [], suf_mem(next0, suf_cond_pos))
  let csum_done = sd_exp_view(regs_r14, [], suf_mem("sd_write(\{next0},36,\{csum_w})", suf_cond_pos))
  let dead_false = (label : String, ops_d : Array[@kernel.Term]) => {
    let d = sd_dead_to(suf_body, ops_d, csum_done)
    let ca = parts(@kernel.concl(d.safe))
    let ent = sd_step_prove(
      label,
      @bool.mk_imp(
        tm("!(wasm_bool(false) == word(0))"),
        tm("\{state_all}(\{@term_syntax.print_term(csum_in_pos)})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(d.entry())})(vs,lc,gs,ms,h)"),
      ),
      rw(guard_rws),
    )
    let e = @bool.undisch(ent)
    Piece::{
      safe: @bool.mp(@bool.ispecl(@list.List(ca[:5].to_owned() + [ca[5], csum_in_pos, ca[6], ca[7], ca[8]]), thm("sl_pre_g")), @bool.conj(e, d.safe)),
      term: @bool.mp(@bool.ispecl(@list.List(ca[1:4].to_owned() + [ca[5], csum_in_pos, ca[6], parts(@kernel.concl(d.term))[5]]), thm("sl_term_pre")), @bool.conj(e, d.term)),
    }
  }
  let dead_true = (label : String, ops_d : Array[@kernel.Term]) => {
    let d = sd_dead_to(suf_body, ops_d, csum_done)
    let ca = parts(@kernel.concl(d.safe))
    let ent = sd_step_prove(
      label,
      @bool.mk_imp(
        tm("wasm_bool(true) == word(0)"),
        tm("\{state_all}(\{@term_syntax.print_term(csum_in_pos)})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(d.entry())})(vs,lc,gs,ms,h)"),
      ),
      rw(guard_rws),
    )
    let e = @bool.undisch(ent)
    Piece::{
      safe: @bool.mp(@bool.ispecl(@list.List(ca[:5].to_owned() + [ca[5], csum_in_pos, ca[6], ca[7], ca[8]]), thm("sl_pre_g")), @bool.conj(e, d.safe)),
      term: @bool.mp(@bool.ispecl(@list.List(ca[1:4].to_owned() + [ca[5], csum_in_pos, ca[6], parts(@kernel.concl(d.term))[5]]), thm("sl_term_pre")), @bool.conj(e, d.term)),
    }
  }
  let csum_arm = if is_zlib {
    let z_ops = sd_arms(csum_ops[3], 1)
    let r36_c = ctx.call(suf_body, "header_read", [p, word("word(36)"), next0, fp_omit_p(suf_cond_pos)], regs_r14, prefix=[p, word("word(36)")])
    let p_r36 = scalar_piece(tag + "_r36", suf_body, csum_in_pos, z_ops[:4].to_owned(), r36_c.entry(), rws=suf_rws, vcs=[n0_len_tac]).then_(r36_c)
    let adler_fp = {
      let cs = [
        "pts(val(\{p}),\{next0})",
        "pts(val(\{src}),\{input})",
        "pts(val(\{dst}),take(val(\{off}),\{dst0}))",
        "pts(val(\{dst})+val(\{off})+LENGTH(\{y_v}),drop(val(\{off})+LENGTH(\{y_v}),\{dst0}))",
      ]
      let r = region(cs).replace_all(old="(fp : \{rty})", new=f_suf)
      "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{suf_cond_pos}) && (\{r})(gs,ms,h)"
    }
    let adl_c = ctx.call(
      suf_body,
      "adler32_update",
      [
        word("word(sd_at(\{next0},36))"),
        dst,
        off,
        "word_add(\{dst},\{off})",
        y_v,
        "val(\{cap})",
        "true",
        adler_fp,
      ],
      regs_r14,
      prefix=[p, word("word(36)")],
    )
    let p_adl = scalar_piece(
      tag + "_adl",
      suf_body,
      p_r36.exit_(),
      z_ops[5:8].to_owned(),
      adl_c.entry(),
      rws=suf_rws,
      vcs=[
        seq([
          pull_pure_star_tac,
          sd_rw_fact("sd_dst_split_pts", [dst, off, cap, dst0, y_v], @int.asm_arith_tac),
          sd_fact("val_add_nowrap", [dst, off], @int.asm_arith_tac),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
          @tactics.try_tac(@logic.solve(arw([@class.thm("ETA_AX")]))),
          @tactics.try_tac(@logic.solve(star_match_tac)),
          @int.asm_arith_tac,
        ]),
      ],
    ).then_(adl_c)
    let w36_c = ctx.call(suf_body, "write_at", [p, word("word(36)"), csum_w, next0, fp_omit_p(suf_cond_pos)], regs_r14)
    let p_w36 = scalar_piece(
      tag + "_w36",
      suf_body,
      p_adl.exit_(),
      [],
      w36_c.entry(),
      rws=suf_rws,
      vcs=[
        seq([
          pull_pure_star_tac,
          sd_rw_fact("sd_dst_split_pts", [dst, off, cap, dst0, y_v], @int.asm_arith_tac),
          sd_fact("sd_write_view", [next_v, "0", "word_add(\{pre_w},word(sd_at(\{next_v},0)))"], @int.asm_arith_tac),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
          @tactics.try_tac(@logic.solve(arw([@class.thm("ETA_AX")]))),
          @tactics.try_tac(@logic.solve(star_match_tac)),
          @int.asm_arith_tac,
        ]),
      ],
    ).then_(w36_c)
    let z_yes = p_r36.then_(p_adl).then_(p_w36)
    let cmp1 = scalar_piece(tag + "_f1", suf_body, csum_in_pos, csum_ops[:3].to_owned(), sd_exp_view(regs_r14, ["wasm_bool(true)"], suf_mem(next0, suf_cond_pos)), rws=suf_rws)
    cmp1.then_(branch(csum_ops[3], "wasm_bool(true)", z_yes, dead_true(tag + "_df1n", sd_arms(csum_ops[3], 2)), csum_done))
  } else {
    let else_f1 = sd_arms(csum_ops[3], 2)
    let g_ops = sd_arms(else_f1[3], 1)
    let r36_c = ctx.call(suf_body, "header_read", [p, word("word(36)"), next0, fp_omit_p(suf_cond_pos)], regs_r14, prefix=[p, word("word(36)")])
    let p_r36 = scalar_piece(tag + "_r36", suf_body, csum_in_pos, g_ops[:4].to_owned(), r36_c.entry(), rws=suf_rws, vcs=[n0_len_tac]).then_(r36_c)
    let crc_fp = {
      let cs = ["pts(val(\{p}),\{next0})", "pts(val(\{src}),\{input})"]
      let r = region(cs).replace_all(old="(fp : \{rty})", new=f_suf)
      "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{suf_cond_pos}) && (\{r})(gs,ms,h)"
    }
    let crc_c = ctx.call(
      suf_body,
      "crc32_update",
      [
        word("word(sd_at(\{next0},36))"),
        dst,
        off,
        word("word(LENGTH(\{y_v}))"),
        table,
        dst_y,
        crc_fp,
      ],
      regs_r14,
      prefix=[p, word("word(36)")],
    )
    let p_crc = scalar_piece(
      tag + "_crc",
      suf_body,
      p_r36.exit_(),
      g_ops[5:9].to_owned(),
      crc_c.entry(),
      rws=suf_rws,
      vcs=[
        seq([
          pull_pure_star_tac,
          sd_fact("sd_dst_length", [dst0, off, cap, y_v], @int.asm_arith_tac),
          sd_fact("zval", ["LENGTH(\{y_v})"], @int.asm_arith_tac),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
          @tactics.try_tac(@logic.solve(arw([@class.thm("ETA_AX")]))),
          @tactics.try_tac(@logic.solve(star_match_tac)),
          @int.asm_arith_tac,
        ]),
      ],
    ).then_(crc_c)
    let w36_c = ctx.call(suf_body, "write_at", [p, word("word(36)"), csum_w, next0, fp_omit_p(suf_cond_pos)], regs_r14)
    let p_w36 = scalar_piece(
      tag + "_w36",
      suf_body,
      p_crc.exit_(),
      [],
      w36_c.entry(),
      rws=suf_rws,
      vcs=[
        seq([
          pull_pure_star_tac,
          sd_fact("sd_write_view", [next_v, "0", "word_add(\{pre_w},word(sd_at(\{next_v},0)))"], @int.asm_arith_tac),
          sd_fact("zval", ["LENGTH(\{y_v})"], @int.asm_arith_tac),
          sd_fact("sd_dst_slice", [dst0, off, cap, y_v], @int.asm_arith_tac),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
          @tactics.try_tac(@logic.solve(arw([@class.thm("ETA_AX")]))),
          @tactics.try_tac(@logic.solve(star_match_tac)),
          @int.asm_arith_tac,
        ]),
      ],
    ).then_(w36_c)
    let g_yes = p_r36.then_(p_crc).then_(p_w36)
    let cmp1 = scalar_piece(tag + "_f1", suf_body, csum_in_pos, csum_ops[:3].to_owned(), sd_exp_view(regs_r14, ["wasm_bool(false)"], suf_mem(next0, suf_cond_pos)), rws=suf_rws)
    let cmp2 = scalar_piece(tag + "_f2", suf_body, csum_in_pos, else_f1[:3].to_owned(), sd_exp_view(regs_r14, ["wasm_bool(true)"], suf_mem(next0, suf_cond_pos)), rws=suf_rws)
    let if_f2 = branch(else_f1[3], "wasm_bool(true)", g_yes, dead_true(tag + "_df2n", sd_arms(else_f1[3], 2)), csum_done)
    cmp1.then_(branch(csum_ops[3], "wasm_bool(false)", dead_false(tag + "_df1y", sd_arms(csum_ops[3], 1)), cmp2.then_(if_f2), csum_done))
  }
  let csum_arm_guarded = {
    let ca = parts(@kernel.concl(csum_arm.safe))
    let ent = sd_step_prove(
      tag + "_gt0_ent",
      @bool.mk_imp(
        tm("!(\{t_gt0} == word(0))"),
        tm("\{state_all}(\{@term_syntax.print_term(csum_in)})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(csum_in_pos)})(vs,lc,gs,ms,h)"),
      ),
      seq([
        @logic.beta_goal(),
        rw(guard_rws),
        strip,
        @logic.have(
          "0 < LENGTH(\{y_v})",
          seq([
            sd_fact("sd_igt_num", ["sd_at(\{next_v},4)", "0"], @int.asm_arith_tac),
            @tactics.undisch_tac(tm("word_igt(\{regs_r14[14]},word(0))")),
            arw([]),
            @int.asm_arith_tac,
          ]),
        ),
        arw([]),
      ]),
    )
    let e = @bool.undisch(ent)
    Piece::{
      safe: @bool.mp(@bool.ispecl(@list.List(ca[:5].to_owned() + [ca[5], csum_in, ca[6], ca[7], ca[8]]), thm("sl_pre_g")), @bool.conj(e, csum_arm.safe)),
      term: @bool.mp(@bool.ispecl(@list.List(ca[1:4].to_owned() + [ca[5], csum_in, ca[6], parts(@kernel.concl(csum_arm.term))[5]]), thm("sl_term_pre")), @bool.conj(e, csum_arm.term)),
    }
  }
  let csum_post = sd_exp_view(regs_r14, [], suf_mem(xs_c, suf_cond))
  let gt0_yes = csum_arm_guarded.post_under(
    csum_post,
    tm("!(\{t_gt0} == word(0))"),
    seq([
      rw(guard_rws),
      strip,
      @logic.have(
        "!(\{y_nil})",
        seq([rw([@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))]), @int.asm_arith_tac]),
      ),
      arw([]),
    ]),
    tm("true"),
  )
  let gt0_no = scalar_piece(tag + "_gt0n", suf_body, csum_in, sd_arms(raw_ops[31], 2), csum_in, rws=suf_rws).post_under(
    csum_post,
    tm("\{t_gt0} == word(0)"),
    seq([
      rw(guard_rws),
      strip,
      @logic.have(
        y_nil,
        seq([
          rw([@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))]),
          sd_fact("sd_igt_num", ["sd_at(\{next_v},4)", "0"], @int.asm_arith_tac),
          @tactics.undisch_tac(tm("\{t_gt0} == word(0)")),
          arw(guard_rws),
          @int.asm_arith_tac,
        ]),
      ),
      @tactics.pop_assum(h => {
        seq([
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
          @tactics.try_tac(
            @logic.solve(
              seq([
                @tactics.rule_assum_tac(@simp.rewrite_rule(ths([h]))),
                rw([h]),
                @tactics.first_assum(u => @tactics.accept_tac(u)),
              ]),
            ),
          ),
        ])
      }),
    ]),
    tm("true"),
  )
  let csum_if = branch(raw_ops[31], t_gt0, gt0_yes, gt0_no, csum_post)

  // Ops 32..37: select(0, fmt, code) == 0 -> return code when code != 0; else continue with code == 0!
  let sel_w = "(if \{code_v} == word(0) { (word(\{fmt_k}) : Word[32]) } else { word(0) })"
  let t_ret = "wasm_bool(\{sel_w} == word(0))"
  let cmp_ret = scalar_piece(tag + "_sel", suf_body, csum_if.exit_(), raw_ops[32:37].to_owned(), sd_exp_view(regs_r14, [t_ret], suf_mem(xs_c, suf_cond)), rws=suf_rws)
  let ret_get = scalar_piece(tag + "_rget", suf_body, csum_post, [sd_arms(raw_ops[37], 1)[0]], sd_exp_view(regs_r14, [code_v], suf_mem(xs_c, suf_cond)), rws=suf_rws)
  let ret_done = sd_return_with(
    ret_get,
    seq([
      @logic.beta_goal(),
      rw(guard_rws),
      strip,
      @logic.have(
        "!(\{code_v} == word(0))",
        seq([
          @tactics.undisch_tac(tm("\{sel_w} == word(0)")),
          @class.cond_cases_tac,
          rw(fmt_eqs),
        ]),
      ),
      sd_witness(["(NIL : List[Value])", values([code_v])]),
      arw([@lists.thm("APPEND"), thm(post_fn), @pair.thm("FST"), @pair.thm("SND"), @class.thm("ETA_AX")]),
    ]),
    hyp=tm("!(\{t_ret} == word(0))"),
  )
  let fall_cond = "\{suf_cond} && \{code_v} == word(0)"
  let fall_post = sd_exp_view(regs_r14, [], suf_mem(xs_c, fall_cond))
  let fall_no = scalar_piece(tag + "_fall", suf_body, csum_post, sd_arms(raw_ops[37], 2), csum_post, rws=suf_rws).post_under(
    fall_post,
    tm("\{t_ret} == word(0)"),
    seq([
      rw(guard_rws),
      strip,
      @logic.have(
        "\{code_v} == word(0)",
        seq([
          @tactics.undisch_tac(tm("\{t_ret} == word(0)")),
          rw(guard_rws),
          @class.cond_cases_tac,
          rw([]),
        ]),
      ),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first_assum(u => @tactics.accept_tac(u)),
    ]),
    tm("true"),
  )
  let br_ret = branch(raw_ops[37], t_ret, ret_done, fall_no, fall_post)

  // Ops 38..59: clear 124, 128, 132 to 0, set 12 to 21 (Zlib) or 22 (Gzip) -> xs_t, r11 = word(21/22)
  let xsc_len_tac = seq([
    sd_fact("sd_post_raw_cells", [next_v, pre_w, csum_w, word("word(\{trl_ph})"), y_nil], @int.asm_arith_tac),
    @int.asm_arith_tac,
  ])
  let xs124 = "sd_write(\{xs_c},124,word(0))"
  let xs128 = "sd_write(\{xs124},128,word(0))"
  let xs132 = "sd_write(\{xs128},132,word(0))"
  let w124_c = ctx.call(suf_body, "write_at", [p, word("word(124)"), word("word(0)"), xs_c, fp_omit_p(fall_cond)], regs_r14)
  let p_w124 = scalar_piece(tag + "_w124", suf_body, br_ret.exit_(), raw_ops[38:41].to_owned(), w124_c.entry(), rws=suf_rws, vcs=[xsc_len_tac]).then_(w124_c)
  let w128_c = ctx.call(suf_body, "write_at", [p, word("word(128)"), word("word(0)"), xs124, fp_omit_p(fall_cond)], regs_r14)
  let p_w128 = scalar_piece(tag + "_w128", suf_body, p_w124.exit_(), raw_ops[42:45].to_owned(), w128_c.entry(), rws=suf_rws, vcs=[seq([sd_fact("sd_post_raw_cells", [next_v, pre_w, csum_w, word("word(\{trl_ph})"), y_nil], @int.asm_arith_tac), sd_fact("sd_write_view", [xs_c, "124", word("word(0)")], @int.asm_arith_tac), @int.asm_arith_tac])]).then_(w128_c)
  let w132_c = ctx.call(suf_body, "write_at", [p, word("word(132)"), word("word(0)"), xs128, fp_omit_p(fall_cond)], regs_r14)
  let p_w132 = scalar_piece(tag + "_w132", suf_body, p_w128.exit_(), raw_ops[46:49].to_owned(), w132_c.entry(), rws=suf_rws, vcs=[seq([sd_fact("sd_post_raw_cells", [next_v, pre_w, csum_w, word("word(\{trl_ph})"), y_nil], @int.asm_arith_tac), sd_fact("sd_write_view", [xs_c, "124", word("word(0)")], @int.asm_arith_tac), sd_fact("sd_write_view", [xs124, "128", word("word(0)")], @int.asm_arith_tac), @int.asm_arith_tac])]).then_(w132_c)
  let w12_c = ctx.call(suf_body, "write_at", [p, word("word(12)"), word("word(\{trl_ph})"), xs132, fp_omit_p(fall_cond)], regs_t)
  let p_w12 = scalar_piece(
    tag + "_w12",
    suf_body,
    p_w132.exit_(),
    raw_ops[50:59].to_owned(),
    w12_c.entry(),
    rws=suf_rws + [@wasm.thm("wasm_bool")],
    vcs=[
      seq([
        sd_fact("sd_post_raw_cells", [next_v, pre_w, csum_w, word("word(\{trl_ph})"), y_nil], @int.asm_arith_tac),
        sd_fact("sd_write_view", [xs_c, "124", word("word(0)")], @int.asm_arith_tac),
        sd_fact("sd_write_view", [xs124, "128", word("word(0)")], @int.asm_arith_tac),
        sd_fact("sd_write_view", [xs128, "132", word("word(0)")], @int.asm_arith_tac),
        @int.asm_arith_tac,
      ]),
    ],
  ).then_(w12_c)

  let suf_in_58 = s13
    .then_(p_r0)
    .then_(s18)
    .then_(p_r4)
    .then_(s14)
    .then_(p_w0)
    .then_(cmp_gt0)
    .then_(csum_if)
    .then_(cmp_ret)
    .then_(br_ret)
    .then_(p_w124)
    .then_(p_w128)
    .then_(p_w132)
    .then_(p_w12)
  let trl_entry = sd_exp_view(regs_t, [], suf_mem(xs_t, fall_cond))
  let suf_in_58_norm = suf_in_58.then_(
    scalar_piece(tag + "_norm", suf_body, suf_in_58.exit_(), [], trl_entry, rws=suf_rws),
  )

  // Ins 59..65: local.get 0, 1, 2, 3, 11, 10; call 25 (trailer_zlib / trailer_gzip)
  let trl_name = if is_zlib { "trailer_zlib" } else { "trailer_gzip" }
  let trl_c = ctx.call(suf_body, trl_name, [p, src, wi, wn, word("word(\{trl_ph})"), eof, xs_t, input, fp_omit_ps(fall_cond)], regs_t)
  let p_trl_args = scalar_piece(
    tag + "_trl_args",
    suf_body,
    trl_entry,
    ins[59:65].to_owned(),
    trl_c.entry(),
    rws=suf_rws,
    vcs=[
      seq([
        pull_pure_star_tac,
        sd_fact("sd_post_raw_cells", [next_v, pre_w, csum_w, word("word(\{trl_ph})"), y_nil], @int.asm_arith_tac),
        sd_fact("val_add_nowrap", [pre_w, word("word(sd_at(\{next_v},0))")], seq([rw([thm("sd_cell_val")]), @int.asm_arith_tac])),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_cell_val")]))),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
        @tactics.try_tac(@logic.solve(star_match_tac)),
        @tactics.try_tac(@logic.solve(arw([@class.thm("ETA_AX"), thm("sd_cell_val")]))),
        @int.asm_arith_tac,
      ]),
    ],
  ).then_(trl_c)
  let trl_end = scalar_piece(
    tag + "_trl_end",
    suf_body,
    p_trl_args.exit_(),
    [],
    parts(@basics.strip_forall(suf_body).1)[7],
    rws=suf_rws + [thm(post_fn), @pair.thm("FST"), @pair.thm("SND")],
    vcs=[
      seq([
        pull_pure_star_tac,
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
        @tactics.try_tac(@logic.solve(arw([@class.thm("ETA_AX")]))),
        @tactics.try_tac(@logic.solve(seq([arw([@class.thm("ETA_AX")]), star_match_tac]))),
      ]),
    ],
  )
  let trl_full = p_trl_args.then_(trl_end)
  let replace_subterm = (root : @kernel.Term, pat : @kernel.Term, repl : @kernel.Term) => {
    fn go(t : @kernel.Term) -> @kernel.Term raise {
      if @basics.aconv(t, pat) {
        repl
      } else if @kernel.is_comb(t) {
        let (f, x) = @kernel.dest_comb(t)
        @kernel.mk_comb(go(f), go(x))
      } else if @kernel.is_abs(t) {
        let (v, b) = @kernel.dest_abs(t)
        @kernel.mk_abs(v, go(b))
      } else {
        t
      }
    }
    go(root)
  }
  let weaken_cost = (
    pc : Piece,
    reps : Array[(@kernel.Term, @kernel.Term)],
    extra_tac : @tactics.Tactic,
  ) => {
    let ta = parts(@kernel.concl(pc.term))
    let mut b2 = ta[5]
    for pair in reps {
      b2 = replace_subterm(b2, pair.0, pair.1)
    }
    if @basics.aconv(ta[5], b2) {
      pc
    } else {
      let rule = @bool.ispecl(@list.List(ta[:5].to_owned() + [ta[5], b2]), thm("sd_sl_term_le"))
      let need = @basics.dest_conj(@basics.dest_imp(@kernel.concl(rule)).0).0
      let ok = @tactics.prove(
        need,
        seq([
          rw(suf_rws),
          @logic.beta_goal(),
          rw(suf_rws),
          strip,
          extra_tac,
          @tactics.repeat_tac(@class.cond_cases_tac),
          @int.asm_arith_tac,
        ]),
      )
      Piece::{ safe: pc.safe, term: @bool.mp(rule, @bool.conj(ok, pc.term)), }
    }
  }
  let suf_clean = weaken_cost(
    suf_in_58_norm,
    [
      (tm("val((word(LENGTH(\{y_v})) : Word[32]))"), tm("val(\{cap})")),
      (tm("LENGTH(\{y_v})"), tm("val(\{cap})")),
    ],
    sd_fact("zval", ["LENGTH(\{y_v})"], @int.asm_arith_tac),
  )
  let trl_lim = if is_zlib { "4" } else { "8" }
  let trl_k_tm = tm(
    "if \{trl_lim}-sd_at(\{xs_t},124) <= val(\{wn})-sd_at(\{xs_t},0) { \{trl_lim}-sd_at(\{xs_t},124) } else { val(\{wn})-sd_at(\{xs_t},0) }",
  )
  let trl_clean = weaken_cost(
    trl_full,
    [
      (trl_k_tm, tm(trl_lim)),
      (tm("sd_at(\{xs_t},124)"), tm("0")),
      (tm("sd_at(\{xs_t},0)"), tm("0")),
    ],
    @tactics.all_tac,
  )
  for v_chk in [tm(code_v), tm(next_v), tm(y_v)] {
    assert_true(!@kernel.vfree_in(v_chk, parts(@kernel.concl(suf_clean.term))[5]), msg=tag + "_suf_free")
    assert_true(!@kernel.vfree_in(v_chk, parts(@kernel.concl(trl_clean.term))[5]), msg=tag + "_trl_free")
  }
  (suf_clean, trl_clean)
}

///|
/// Prove step_body (func 16) for Zlib trailer (phase == 21) or Gzip trailer (phase == 22).
/// Entirely under sd_spec(inst) (never enters raw_body).
fn sd_step_trailer_body(
  ctx : Calls,
  raw_reset : Piece,
  is_zlib : Bool,
) -> Unit raise {
  let tag = if is_zlib { "zlib_trailer" } else { "gzip_trailer" }
  let fmt_k = if is_zlib { 1 } else { 2 }
  let trl_ph = if is_zlib { 21 } else { 22 }
  let trl_name = if is_zlib { "trailer_zlib" } else { "trailer_gzip" }
  let trl_fn = if is_zlib { "sd_trailer_zlib_out" } else { "sd_trailer_gzip_out" }
  let xs = sd_xs
  let input = "(input : \{bs})"
  let dst0 = "(dst0 : \{bs})"
  let ys = "(ys : \{bs})"
  let crc = "(crc : \{bs})"
  let p = word("p")
  let src = word("src")
  let wi = word("i")
  let wn = word("n")
  let dst = word("dst")
  let off = word("off")
  let cap = word("cap")
  let dict = word("dict")
  let table = word("table")
  let eof = word("eof")
  let ms0 = "(ms0 : Num)"
  let xs_cl = sd_cleared(xs)
  let xs_eof = "sd_write(\{xs_cl},20,\{eof})"
  let trl_out = "\{trl_fn}(\{xs_eof},\{input},\{wi},\{wn},\{eof})"

  let all_cells = (s_buf : String) => [
    "pts(val(\{p}),\{s_buf})",
    sd_length_cell("p", "word(LENGTH(\{xs}))"),
    "pts(val(\{src}),\{input})",
    sd_length_cell("src", "word(LENGTH(\{input}))"),
    "pts(val(\{dst}),\{dst0})",
    sd_length_cell("dst", "word(LENGTH(\{dst0}))"),
    "pts(val(\{dict}),\{ys})",
    sd_length_cell("dict", "word(LENGTH(\{ys}))"),
    "pts(val(\{table}),\{crc})",
    sd_length_cell("table", "word(LENGTH(\{crc}))"),
  ]
  let rest_for_checked = (s_buf : String) => {
    let cs = all_cells(s_buf)
    let r = [2, 4, 6, 7, 8].map(k => cs[k])
    region(r).replace_all(old="(fp : \{rty})", new="(" + sd_raw_frame + ")")
  }
  let all_mem = (s_buf : String, cond : String) => {
    let cs = all_cells(s_buf)
    let checked = [0, 1, 3, 5, 9].map(k => cs[k])
    let r = rest_for_checked(s_buf)
    sd_keep_frame(cond, checked).replace_all(old="(fp : \{rty})", new="(" + r + ")")
  }
  let fp_omit_p = (cond : String) => {
    let cs = all_cells(xs)
    let r = [1, 2, 3, 4, 5, 6, 7, 8, 9].map(k => cs[k])
    "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{cond}) && (\{region(r).replace_all(old="(fp : \{rty})", new="(" + sd_raw_frame + ")")})(gs,ms,h)"
  }
  let fp_omit_ps = (cond : String) => {
    let cs = all_cells(xs)
    let r = [1, 3, 4, 5, 6, 7, 8, 9].map(k => cs[k])
    "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{cond}) && (\{region(r).replace_all(old="(fp : \{rty})", new="(" + sd_raw_frame + ")")})(gs,ms,h)"
  }

  let base_req = "40960 <= LENGTH(\{xs}) && sd_valid(\{xs}) && sd_at(\{xs},24) == \{fmt_k} && sd_at(\{xs},12) == \{trl_ph} && " +
    (if is_zlib { "" } else { "8192 <= LENGTH(\{crc}) && " }) +
    "LENGTH(\{xs}) < 2147483648 && val(\{p})+LENGTH(\{xs}) <= 4294967296 && val(\{p})+LENGTH(\{xs}) <= \{ms0} && " +
    "LENGTH(\{input}) < 2147483648 && val(\{src})+LENGTH(\{input}) <= 4294967296 && val(\{src})+LENGTH(\{input}) <= \{ms0} && val(\{wi})+val(\{wn}) <= LENGTH(\{input}) && " +
    "LENGTH(\{dst0}) < 2147483648 && val(\{dst})+LENGTH(\{dst0}) <= 4294967296 && val(\{dst})+LENGTH(\{dst0}) <= \{ms0} && val(\{off})+val(\{cap}) <= LENGTH(\{dst0}) && " +
    "LENGTH(\{ys}) < 2147483648 && val(\{dict})+LENGTH(\{ys}) <= 4294967296 && val(\{dict})+LENGTH(\{ys}) <= \{ms0} && " +
    "LENGTH(\{crc}) < 2147483648 && val(\{table})+LENGTH(\{crc}) <= 4294967296 && val(\{eof}) <= 1"
  let post_prop = "(res : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "res == \{values(["FST(\{trl_out})"])} && (\{all_mem("SND(\{trl_out})", "true")})(gs,ms,h)"
  let pre_prop = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "args == \{values(sd_regs)} && (\{all_mem(xs, base_req)})(gs,ms,h)"
  let zeros = Array::make(decoder_manifest.functions[16].locals.length(), "word(0)")
  let pre_sassn = @logic.body_pre("(\{pre_prop})", "args", values(zeros))
  let post_sassn = @logic.body_post("(\{post_prop})")
  let extra_vars = ["xs : " + bs, "input : " + bs, "dst0 : " + bs, "ys : " + bs, "crc : " + bs, "ms0 : Num", "fp : " + rty]
  let all_vars = mod_vars +
    sd_regs.map(r => "∀ \{r} : Word[32], ").join("") +
    extra_vars.map(ev => "∀ \{ev}, ").join("") +
    "∀ args : List[Value], "
  let goal_str = all_vars +
    "sl_triple_g(sd_spec(\{inst}),fs,tabs,inst,\{post_sassn},\{pre_sassn},sd_step_body_code,\{post_sassn},[\{post_sassn}])"
  let orig = tm(goal_str)
  let body = arbitrary_labels(orig)
  let a = parts(@basics.strip_forall(body).1)
  let ins = @basics.dest_list(@wasm.code_of_wat(decoder_manifest.functions[16].wat)).to_array()

  let regs_p = sd_regs.map(word) + zeros.map(word)
  regs_p[11] = sd_phase_word
  regs_p[12] = sd_fmt_word
  let sl_t = word("word(LENGTH(\{input}))")
  let dl_t = word("word(LENGTH(\{dst0}))")
  let cl_t = word("word(LENGTH(\{crc}))")
  let outer_r = rest_for_checked(xs)
  let keep_act = "\{sd_slice_result(1)} == word(0) && !(\{sd_phase_word} == word(10)) && !(\{sd_phase_word} == word(11)) && (\{base_req})"
  let full_req = sd_after_crc_fact
    .replace_all(old="(keep_ : Bool)", new="(\{keep_act})")
    .replace_all(old=word("sl"), new=sl_t)
    .replace_all(old=word("dl"), new=dl_t)
    .replace_all(old=word("cl"), new=cl_t)

  let reset_spec = {
    let sub_r = @list.List([
      (tm(base_req), tm("(keep_ : Bool)")),
      (tm(sl_t), tm(word("sl"))),
      (tm(dl_t), tm(word("dl"))),
      (tm(cl_t), tm(word("cl"))),
      (tm(outer_r), tm("(fp : \{rty})")),
    ])
    let sub_rp = @list.List([
      (a[4], tm("(rp : \{@logic.sassn})")),
      (a[8], tm("(labs : List[\{@logic.sassn}])")),
    ])
    Piece::{
      safe: normal(@kernel.inst_rule(sub_rp, @kernel.inst_rule(sub_r, raw_reset.safe))),
      term: normal(@kernel.inst_rule(sub_rp, @kernel.inst_rule(sub_r, raw_reset.term))),
    }
  }
  let entry_rws = [
    thm("sd_room"),
    thm("sd_gate_size"),
    thm("sd_verdict_correct"),
    thm("sd_verdict_zero"),
    thm("sd_crc_at_call"),
    thm("sd_slices_at_call"),
    thm("sd_cell_val"),
    @lists.thm("APPEND"),
    @words.thm("VAL_WORD_0"),
    @class.taut(tm("∀ p : Bool, !(!p) == p")),
  ]
  let entry_entail = sd_step_prove(
    tag + "_entry",
    tm("\{state_all}(\{@term_syntax.print_term(a[5])})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(reset_spec.entry())})(vs,lc,gs,ms,h)"),
    seq([
      @logic.beta_goal(),
      rw([thm("st"), thm("star_pure_r"), @class.thm("ETA_AX")]),
      strip,
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
      @tactics.try_tac(@logic.solve(arw([@lists.thm("APPEND")]))),
      @simp.asm_simp_tac(ths(entry_rws)),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.try_tac(
        @logic.solve(
          @tactics.pop_assum(u => {
            seq([
              @tactics.mp_tac(u),
              @simp.asm_simp_tac(ths(entry_rws)),
              @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
              rw([@equal.gsym(@words.thm("VAL_EQ")), thm("sd_cell_val")]),
              @tactics.conv_tac(@words.word_reduce_conv),
              @int.asm_arith_tac,
            ])
          }),
        ),
      ),
    ]),
  )
  let p0_42 = {
    let sa = parts(@kernel.concl(reset_spec.safe))
    Piece::{
      safe: @bool.mp(@bool.ispecl(@list.List(sa[:5].to_owned() + [sa[5], a[5], sa[6], sa[7], sa[8]]), thm("sl_pre_g")), @bool.conj(entry_entail, reset_spec.safe)),
      term: @bool.mp(@bool.ispecl(@list.List(sa[1:4].to_owned() + [sa[5], a[5], sa[6], parts(@kernel.concl(reset_spec.term))[5]]), thm("sl_term_pre")), @bool.conj(entry_entail, reset_spec.term)),
    }
  }
  let off_vals = [0, 4, 12, 20, 24].map(k => @words.word_reduce_conv(tm("val(\{word("word(\{k})")})")))
  let base_rws = [thm("st"), thm("star_pure"), thm("star_pure_r"), thm("sd_room"), thm("sd_and_wasm"), thm("sd_cell_val"), @words.thm("VAL_WORD_0"), @class.taut(tm("∀ p : Bool, !(!p) == p"))] + off_vals
  let guard_rws = base_rws + [thm("sd_star_frame_pure"), thm("wasm_bool_zero")]

  let w20_call = ctx.call(body, "write_at", [p, word("word(20)"), eof, xs_cl, fp_omit_p(full_req)], regs_p)
  let p43_46 = scalar_piece(tag + "_w20", body, p0_42.exit_(), ins[43:46].to_owned(), w20_call.entry(), rws=base_rws, vcs=[seq([@tactics.mp_tac(at("sd_clear_length", [xs])), @int.asm_arith_tac])]).then_(w20_call)

  // Skip phase == 1, 12..14, 15..20, and 2..9 (all dead because phase == 21/22!)
  let st_eof = sd_exp_view(regs_p, [], all_mem(xs_eof, full_req))
  let res_ph = sd_exp_view(regs_p, [sd_phase_word], all_mem(xs_eof, full_req))
  let dead_arm = (label : String, ops_d : Array[@kernel.Term], guard_hyp : String, target : @kernel.Term) => {
    let d = sd_dead_to(body, ops_d, target)
    let ca = parts(@kernel.concl(d.safe))
    let ent = sd_step_prove(
      label,
      @bool.mk_imp(
        tm(guard_hyp),
        tm("\{state_all}(\{@term_syntax.print_term(st_eof)})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(d.entry())})(vs,lc,gs,ms,h)"),
      ),
      seq([
        @tactics.disch_then(u => {
          let u1 = @simp.rewrite_rule(
            ths(
              guard_rws +
              [
                @words.thm("WORD_ILE"),
                @words.thm("WORD_IGE"),
                @words.thm("ival"),
                @words.thm("DIMINDEX_32"),
                thm("sd_cell_val"),
              ],
            ),
          )(u)
          seq([
            @logic.beta_goal(),
            rw(guard_rws),
            strip,
            @tactics.mp_tac(u1),
            rw([@equal.gsym(@words.thm("VAL_EQ")), thm("sd_cell_val")]),
            @tactics.conv_tac(@words.word_reduce_conv),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.repeat_tac(seq([@class.cond_cases_tac, @tactics.try_tac(@logic.solve(@int.asm_arith_tac))])),
            @int.asm_arith_tac,
          ])
        }),
      ]),
    )
    let e = @bool.undisch(ent)
    Piece::{
      safe: @bool.mp(@bool.ispecl(@list.List(ca[:5].to_owned() + [ca[5], st_eof, ca[6], ca[7], ca[8]]), thm("sl_pre_g")), @bool.conj(e, d.safe)),
      term: @bool.mp(@bool.ispecl(@list.List(ca[1:4].to_owned() + [ca[5], st_eof, ca[6], parts(@kernel.concl(d.term))[5]]), thm("sl_term_pre")), @bool.conj(e, d.term)),
    }
  }

  let t_ph1 = "wasm_bool(\{sd_phase_word} == word(1))"
  let cmp_ph1 = scalar_piece(tag + "_cmp1", body, p43_46.exit_(), ins[47:50].to_owned(), sd_exp_view(regs_p, [t_ph1], all_mem(xs_eof, full_req)), rws=base_rws)
  let no50_ops = sd_arms(ins[50], 2)
  let t_1214 = "word_and(wasm_bool(word_ile(\{sd_phase_word},word(14))),wasm_bool(word_ige(\{sd_phase_word},word(12))))"
  let cmp_1214 = scalar_piece(tag + "_c1214", body, st_eof, no50_ops[:7].to_owned(), sd_exp_view(regs_p, [t_1214], all_mem(xs_eof, full_req)), rws=base_rws)
  let no_1214_ops = sd_arms(no50_ops[7], 2)
  let t_1520 = "word_and(wasm_bool(word_ile(\{sd_phase_word},word(20))),wasm_bool(word_ige(\{sd_phase_word},word(15))))"
  let cmp_1520 = scalar_piece(tag + "_c1520", body, st_eof, no_1214_ops[:7].to_owned(), sd_exp_view(regs_p, [t_1520], all_mem(xs_eof, full_req)), rws=base_rws)
  let if1520 = cmp_1520.then_(branch(no_1214_ops[7], t_1520, dead_arm(tag + "_d1520", sd_arms(no_1214_ops[7], 1), "!(\{t_1520} == word(0))", res_ph), scalar_piece(tag + "_g11", body, st_eof, sd_arms(no_1214_ops[7], 2), res_ph, rws=base_rws), res_ph))
  let if1214 = cmp_1214.then_(branch(no50_ops[7], t_1214, dead_arm(tag + "_d1214", sd_arms(no50_ops[7], 1), "!(\{t_1214} == word(0))", res_ph), if1520, res_ph))
  let no50 = if1214.then_(scalar_piece(tag + "_s11", body, if1214.exit_(), [no50_ops[8]], st_eof, rws=base_rws))
  let p50 = branch(ins[50], t_ph1, dead_arm(tag + "_d1", sd_arms(ins[50], 1), "!(\{t_ph1} == word(0))", st_eof), no50, st_eof)

  let t_29 = "word_and(wasm_bool(word_ile(\{sd_phase_word},word(9))),wasm_bool(word_ige(\{sd_phase_word},word(2))))"
  let cmp_29 = scalar_piece(tag + "_c29", body, p50.exit_(), ins[51:58].to_owned(), sd_exp_view(regs_p, [t_29], all_mem(xs_eof, full_req)), rws=base_rws)
  let p58 = branch(ins[58], t_29, dead_arm(tag + "_d29", sd_arms(ins[58], 1), "!(\{t_29} == word(0))", st_eof), scalar_piece(tag + "_n29", body, st_eof, sd_arms(ins[58], 2), st_eof, rws=base_rws), st_eof)

  // Ins 59..65: call 25 (trailer_zlib / trailer_gzip)
  let trl_c = ctx.call(body, trl_name, [p, src, wi, wn, sd_phase_word, eof, xs_eof, input, fp_omit_ps(full_req)], regs_p)
  let p_trl = scalar_piece(
    tag + "_trl",
    body,
    p58.exit_(),
    ins[59:65].to_owned(),
    trl_c.entry(),
    rws=base_rws,
    vcs=[
      seq([
        @tactics.try_tac(
          @tactics.first_x_assum(u => {
            let hd = @basics.strip_comb(@kernel.concl(u)).0
            if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "star" {
              @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("sd_star_frame_pure"), thm("star_pure"), thm("star_pure_r"), @class.thm("ETA_AX")]))(u))
            } else {
              @tactics.no_tac
            }
          }),
        ),
        rw([thm("sd_star_frame_pure"), thm("star_pure"), thm("star_pure_r"), @class.thm("ETA_AX")]),
        sd_fact("sd_eof_preserves_hdr", [xs, eof], @int.asm_arith_tac),
        @logic.have(
          "sd_at(\{xs},124) <= \{if is_zlib { 3 } else { 7 }}",
          seq([
            @tactics.undisch_tac(tm("sd_valid(\{xs})")),
            arw([thm("sd_valid")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            rw([]),
            strip,
            arw([]),
          ]),
        ),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
        @tactics.try_tac(@logic.solve(arw([@class.thm("ETA_AX")]))),
        @tactics.try_tac(
          @logic.solve(
            seq([
              @tactics.first_x_assum(u => {
                let hd = @basics.strip_comb(@kernel.concl(u)).0
                if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "star" {
                  @tactics.assume_tac(@simp.rewrite_rule(ths(sd_stars()))(u))
                } else {
                  @tactics.no_tac
                }
              }),
              rw(sd_stars()),
              @tactics.first_assum(u => @tactics.accept_tac(u)),
            ]),
          ),
        ),
        @int.asm_arith_tac,
      ]),
    ],
  ).then_(trl_c)
  let p_end = scalar_piece(
    tag + "_end",
    body,
    p_trl.exit_(),
    [],
    a[7],
    rws=base_rws,
    vcs=[
      seq([
        @tactics.try_tac(
          @tactics.first_x_assum(u => {
            let hd = @basics.strip_comb(@kernel.concl(u)).0
            if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "star" {
              @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("sd_star_frame_pure"), thm("star_pure"), thm("star_pure_r"), @class.thm("ETA_AX")]))(u))
            } else {
              @tactics.no_tac
            }
          }),
        ),
        rw([thm("sd_star_frame_pure"), thm("star_pure"), thm("star_pure_r"), @class.thm("ETA_AX")]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
        @tactics.try_tac(@logic.solve(arw([@class.thm("ETA_AX")]))),
        @tactics.try_tac(
          @logic.solve(
            seq([
              @tactics.first_x_assum(u => {
                let hd = @basics.strip_comb(@kernel.concl(u)).0
                if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "star" {
                  @tactics.assume_tac(@simp.rewrite_rule(ths(sd_stars()))(u))
                } else {
                  @tactics.no_tac
                }
              }),
              rw(sd_stars()),
              @tactics.first_assum(u => @tactics.accept_tac(u)),
            ]),
          ),
        ),
      ]),
    ],
  )
  let full = p0_42.then_(p43_46).then_(cmp_ph1).then_(p50).then_(cmp_29).then_(p58).then_(p_trl).then_(p_end)
  let orig_a = parts(@basics.strip_forall(orig).1)
  let safe_closed = @kernel.inst_rule(@list.List([(orig_a[8], a[8])]), full.safe)
  let safe_th = lemma(
    "sd_step_" + tag + "_native",
    goal_str,
    seq([
      gen,
      @simp.pure_rewrite_tac(ths([thm("sd_step_body_code")])),
      @logic.beta_goal(),
      @tactics.accept_tac(normal(safe_closed)),
    ]),
    kind="lemma",
  )
  let t = parts(@kernel.concl(full.term))
  t[3] = orig_a[5]
  t[4] = orig_a[6]
  let folded = @equal.conv_rule(@equal.rator_conv(@equal.rand_conv(_ => @equal.sym(thm("sd_step_body_code")))), full.term)
  let exact = @kernel.eq_mp(@equal.sym(sd_beta()(@basics.list_mk_icomb("sl_term", @list.List(t)))), normal(folded))
  let (vars, _) = @basics.strip_forall(orig)
  let table = @kernel.assume_rule(tm(native_fact))
  let ok_proved = @bool.mp(@bool.spec_all(thm("sd_module_specs")), table)
  let exact_clean = @bool.prove_hyp(ok_proved, exact)
  let tot = @logic.total_g(@bool.specl(vars, safe_th), exact_clean)
  let claim = @bool.genl(vars, @bool.disch(@kernel.concl(table), tot))
  assert_true(@kernel.hyp(claim).is_empty(), msg=tag + "_body_total")
  @logic.record("sd_step_" + tag + "_body_total", claim, kind="lemma")
}

///|
/// Shared proof of step_body (func 16) for the 4 active framed paths that reach
/// raw_body (func 17) + checksum + trailer:
/// - is_zlib=true,  from_header=true:  Zlib header (12..14) -> optional raw + adler32 + trailer
/// - is_zlib=true,  from_header=false: Zlib body   (2..9)   -> raw + adler32 + trailer
/// - is_zlib=false, from_header=true:  Gzip header (15..20) -> optional raw + crc32 + trailer
/// - is_zlib=false, from_header=false: Gzip body   (2..9)   -> raw + crc32 + trailer
fn sd_step_framed_body(
  ctx : Calls,
  raw_reset : Piece,
  suf_in_58 : Piece,
  trl_after_58 : Piece,
  is_zlib : Bool,
  from_header : Bool,
) -> Unit raise {
  let tag = (if is_zlib { "zlib_" } else { "gzip_" }) +
    (if from_header { "header" } else { "body" })
  let fmt_k = if is_zlib { 1 } else { 2 }
  let trl_ph = if is_zlib { 21 } else { 22 }
  let post_fn = if is_zlib { "sd_zlib_post_raw" } else { "sd_gzip_post_raw" }
  let xs = sd_xs
  let input = "(input : \{bs})"
  let dst0 = "(dst0 : \{bs})"
  let ys = "(ys : \{bs})"
  let crc = "(crc : \{bs})"
  let p = word("p")
  let src = word("src")
  let wi = word("i")
  let wn = word("n")
  let dst = word("dst")
  let off = word("off")
  let cap = word("cap")
  let dict = word("dict")
  let has = word("has")
  let table = word("table")
  let eof = word("eof")
  let v = "(v : StreamDecState)"
  let ms0 = "(ms0 : Num)"
  let chunk = "take(val(\{wn}),drop(val(\{wi}),\{input}))"
  let xs_cl = sd_cleared(xs)
  let xs_eof = "sd_write(\{xs_cl},20,\{eof})"
  let hdr_out = if is_zlib {
    "sd_zlib_hdr_out(\{xs_eof},\{input},\{wi},\{wn},\{ys},\{has},\{eof})"
  } else {
    "sd_gzip_hdr_out(\{xs_eof},\{input},\{wi},\{wn},\{eof})"
  }
  let hdr_rc = "FST(\{hdr_out})"
  let xs_hdr = "SND(\{hdr_out})"
  let cur_xs = if from_header { xs_hdr } else { xs_eof }
  let pre_w = if from_header {
    word("word(sd_at(\{xs_hdr},0))")
  } else {
    word("word(0)")
  }
  let raw_chunk = if from_header {
    "drop(sd_at(\{xs_hdr},0),\{chunk})"
  } else {
    chunk
  }
  let code_v = word("code")
  let next_v = "(next : \{bs})"
  let x_v = "(x : \{bs})"
  let y_v = "(y : \{bs})"
  let dst_y = sd_dst_image(y_v)
  let post_out = "\{post_fn}(\{next_v},\{pre_w},\{y_v},\{input},\{wi},\{wn},\{eof},\{code_v})"

  let all_cells = (s_buf : String, d_buf : String) => {
    let base = [
      "pts(val(\{p}),\{s_buf})",
      sd_length_cell("p", "word(LENGTH(\{xs}))"),
      "pts(val(\{src}),\{input})",
      sd_length_cell("src", "word(LENGTH(\{input}))"),
      "pts(val(\{dst}),\{d_buf})",
      sd_length_cell("dst", "word(LENGTH(\{dst0}))"),
      "pts(val(\{dict}),\{ys})",
      sd_length_cell("dict", "word(LENGTH(\{ys}))"),
      sd_length_cell("table", "word(LENGTH(\{crc}))"),
    ]
    if is_zlib {
      base + ["pts(val(\{table}),\{crc})"]
    } else {
      base + ["arr(val(\{table}),crc_slices)", "pts(val(\{table})+8192,drop(8192,\{crc}))"]
    }
  }
  let rest_for_checked = (s_buf : String, d_buf : String) => {
    let cs = all_cells(s_buf, d_buf)
    let idxs = if is_zlib { [2, 4, 6, 7, 9] } else { [2, 4, 6, 7, 9, 10] }
    let r = idxs.map(k => cs[k])
    region(r).replace_all(old="(fp : \{rty})", new="(" + sd_raw_frame + ")")
  }
  let all_mem = (s_buf : String, d_buf : String, cond : String) => {
    let cs = all_cells(s_buf, d_buf)
    let checked = [0, 1, 3, 5, 8].map(k => cs[k])
    let r = rest_for_checked(s_buf, d_buf)
    sd_keep_frame(cond, checked).replace_all(old="(fp : \{rty})", new="(" + r + ")")
  }
  let fp_omit = (d_buf : String, cond : String, omit : Array[Int]) => {
    let cs = all_cells(xs, d_buf)
    let keep_c = []
    for k = 0; k < cs.length(); k = k + 1 {
      if !omit.contains(k) {
        keep_c.push(cs[k])
      }
    }
    let r = region(keep_c).replace_all(old="(fp : \{rty})", new="(" + sd_raw_frame + ")")
    "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{cond}) && (\{r})(gs,ms,h)"
  }
  let rest_for_suf = {
    let cs = all_cells(xs, dst_y)
    let idxs = if is_zlib { [1, 3, 5, 6, 7, 8, 9] } else { [1, 3, 5, 6, 7, 8, 10] }
    region(idxs.map(k => cs[k])).replace_all(old="(fp : \{rty})", new="(" + sd_raw_frame + ")")
  }

  let phase_req = if !from_header {
    "2 <= sd_at(\{xs},12) && sd_at(\{xs},12) <= 9 && sd_rep(\{xs},\{v})"
  } else if is_zlib {
    "12 <= sd_at(\{xs},12) && sd_at(\{xs},12) <= 14 && " +
    "(\{hdr_rc} == word(0) → sd_running_rep(\{xs_hdr},\{v}) && sd_at(\{xs_hdr},0) <= val(\{wn}) && LENGTH(\{xs_hdr}) == LENGTH(\{xs}))"
  } else {
    "15 <= sd_at(\{xs},12) && sd_at(\{xs},12) <= 20 && sd_gh_valid(\{xs},0,word(sd_at(\{xs},12)),word(sd_at(\{xs},120)),\{wn}) && " +
    "(\{hdr_rc} == word(0) → sd_running_rep(\{xs_hdr},\{v}) && sd_at(\{xs_hdr},0) <= val(\{wn}) && LENGTH(\{xs_hdr}) == LENGTH(\{xs}))"
  }
  let common_req = "40960 <= LENGTH(\{xs}) && sd_valid(\{xs}) && sd_at(\{xs},24) == \{fmt_k} && " +
    (if is_zlib { "" } else { "8192 <= LENGTH(\{crc}) && " }) +
    "LENGTH(\{xs}) < 2147483648 && val(\{p})+LENGTH(\{xs}) <= 4294967296 && val(\{p})+LENGTH(\{xs}) <= \{ms0} && " +
    "LENGTH(\{input}) < 2147483648 && val(\{src})+LENGTH(\{input}) <= 4294967296 && val(\{src})+LENGTH(\{input}) <= \{ms0} && val(\{wi})+val(\{wn}) <= LENGTH(\{input}) && " +
    "LENGTH(\{dst0}) < 2147483648 && val(\{dst})+LENGTH(\{dst0}) <= 4294967296 && val(\{dst})+LENGTH(\{dst0}) <= \{ms0} && val(\{off})+val(\{cap}) <= LENGTH(\{dst0}) && " +
    "LENGTH(\{ys}) < 2147483648 && val(\{dict})+LENGTH(\{ys}) <= 4294967296 && val(\{dict})+LENGTH(\{ys}) <= \{ms0} && " +
    "LENGTH(\{crc}) < 2147483648 && val(\{table})+LENGTH(\{crc}) <= 4294967296 && val(\{eof}) <= 1"
  let base_req = "\{phase_req} && \{common_req}"

  let raw_post_branch = "∃ code : Word[32], ∃ next : \{bs}, ∃ x : \{bs}, ∃ y : \{bs}, " +
    "res == \{values(["FST(\{post_out})"])} && " +
    "sd_raw_answer(sd_rep,\{cur_xs},\{v},\{raw_chunk},val(\{cap}),val(\{eof}) == 1,val(code),next,x,y) && " +
    "(\{all_mem("SND(\{post_out})", dst_y, "true")})(gs,ms,h)"
  let post_body_expr = if from_header {
    "if \{hdr_rc} == word(0) { \{raw_post_branch} } else { res == \{values([hdr_rc])} && (\{all_mem(xs_hdr, dst0, "true")})(gs,ms,h) }"
  } else {
    raw_post_branch
  }
  let post_prop = "(res : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{post_body_expr})"
  let pre_prop = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "args == \{values(sd_regs)} && (\{all_mem(xs, dst0, base_req)})(gs,ms,h)"
  let zeros = Array::make(decoder_manifest.functions[16].locals.length(), "word(0)")
  let pre_sassn = @logic.body_pre("(\{pre_prop})", "args", values(zeros))
  let post_sassn = @logic.body_post("(\{post_prop})")
  let extra_vars = ["xs : " + bs, "input : " + bs, "dst0 : " + bs, "ys : " + bs, "crc : " + bs, "v : StreamDecState", "ms0 : Num", "fp : " + rty]
  let all_vars = mod_vars +
    sd_regs.map(r => "∀ \{r} : Word[32], ").join("") +
    extra_vars.map(ev => "∀ \{ev}, ").join("") +
    "∀ args : List[Value], "
  let goal_str = all_vars +
    "sl_triple_g(sd_step_spec(\{inst}),fs,tabs,inst,\{post_sassn},\{pre_sassn},sd_step_body_code,\{post_sassn},[\{post_sassn}])"
  let orig = tm(goal_str)
  let body = arbitrary_labels(orig)
  let a = parts(@basics.strip_forall(body).1)
  let ins = @basics.dest_list(@wasm.code_of_wat(decoder_manifest.functions[16].wat)).to_array()
  let spec_body = {
    let (vs_b, tr_b) = @basics.strip_forall(body)
    let ab = parts(tr_b)
    ab[0] = tm("sd_spec(\{inst})")
    @bool.list_mk_forall(vs_b, @basics.list_mk_icomb("sl_triple_g", @list.List(ab)))
  }

  let regs_p = sd_regs.map(word) + zeros.map(word)
  regs_p[11] = sd_phase_word
  regs_p[12] = sd_fmt_word
  let sl_t = word("word(LENGTH(\{input}))")
  let dl_t = word("word(LENGTH(\{dst0}))")
  let cl_t = word("word(LENGTH(\{crc}))")
  let outer_r = rest_for_checked(xs, dst0)
  let keep_act = "\{sd_slice_result(1)} == word(0) && !(\{sd_phase_word} == word(10)) && !(\{sd_phase_word} == word(11)) && (\{base_req})"
  let full_req = sd_after_crc_fact
    .replace_all(old="(keep_ : Bool)", new="(\{keep_act})")
    .replace_all(old=word("sl"), new=sl_t)
    .replace_all(old=word("dl"), new=dl_t)
    .replace_all(old=word("cl"), new=cl_t)

  // Ops 0..42: instantiate shared raw_reset
  let reset_spec = {
    let sub_r = @list.List([
      (tm(base_req), tm("(keep_ : Bool)")),
      (tm(sl_t), tm(word("sl"))),
      (tm(dl_t), tm(word("dl"))),
      (tm(cl_t), tm(word("cl"))),
      (tm(outer_r), tm("(fp : \{rty})")),
    ])
    let sub_rp = @list.List([
      (a[4], tm("(rp : \{@logic.sassn})")),
      (a[8], tm("(labs : List[\{@logic.sassn}])")),
    ])
    Piece::{
      safe: normal(@kernel.inst_rule(sub_rp, @kernel.inst_rule(sub_r, raw_reset.safe))),
      term: normal(@kernel.inst_rule(sub_rp, @kernel.inst_rule(sub_r, raw_reset.term))),
    }
  }
  let entry_rws = [
    thm("sd_room"),
    thm("sd_gate_size"),
    thm("sd_verdict_correct"),
    thm("sd_verdict_zero"),
    thm("sd_crc_at_call"),
    thm("sd_slices_at_call"),
    thm("sd_cell_val"),
    @lists.thm("APPEND"),
    @words.thm("VAL_WORD_0"),
    @class.taut(tm("∀ p : Bool, !(!p) == p")),
  ]
  let num_ty = @kernel.type_of(tm("0"))
  fn is_num_atom(t : @kernel.Term) -> Bool raise {
    let h = @logic.head_name(t)
    if h == "<=" || h == "<" || h == ">=" || h == ">" {
      true
    } else if h == "=" {
      @kernel.type_of(@equal.lhs(t)) == num_ty
    } else if h == "~" {
      is_num_atom(@kernel.rand(t))
    } else {
      false
    }
  }
  let num_arith : @tactics.Tactic = g => {
    let clean = @tactics.repeat_tac(
      @tactics.first_x_assum(u => {
        if !is_num_atom(@kernel.concl(u)) {
          @tactics.all_tac
        } else {
          @tactics.no_tac
        }
      }),
    )
    seq([clean, @int.asm_arith_tac])(g)
  }
  let entry_entail = sd_step_prove(
    tag + "_entry",
    tm("\{state_all}(\{@term_syntax.print_term(a[5])})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(reset_spec.entry())})(vs,lc,gs,ms,h)"),
    seq([
      @logic.beta_goal(),
      rw([thm("st"), thm("star_pure_r"), @class.thm("ETA_AX")]),
      strip,
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
      @tactics.try_tac(@logic.solve(arw([@lists.thm("APPEND")]))),
      @simp.asm_simp_tac(ths(entry_rws)),
      @tactics.try_tac(@logic.solve(num_arith)),
      @tactics.try_tac(
        @logic.solve(
          @tactics.pop_assum(u => {
            seq([
              @tactics.mp_tac(u),
              @simp.asm_simp_tac(ths(entry_rws)),
              @tactics.try_tac(@logic.solve(num_arith)),
              rw([@equal.gsym(@words.thm("VAL_EQ")), thm("sd_cell_val")]),
              @tactics.conv_tac(@words.word_reduce_conv),
              num_arith,
            ])
          }),
        ),
      ),
    ]),
  )
  let p0_42 = {
    let sa = parts(@kernel.concl(reset_spec.safe))
    Piece::{
      safe: @bool.mp(@bool.ispecl(@list.List(sa[:5].to_owned() + [sa[5], a[5], sa[6], sa[7], sa[8]]), thm("sl_pre_g")), @bool.conj(entry_entail, reset_spec.safe)),
      term: @bool.mp(@bool.ispecl(@list.List(sa[1:4].to_owned() + [sa[5], a[5], sa[6], parts(@kernel.concl(reset_spec.term))[5]]), thm("sl_term_pre")), @bool.conj(entry_entail, reset_spec.term)),
    }
  }

  let off_vals = [0, 4, 12, 20, 24].map(k => @words.word_reduce_conv(tm("val(\{word("word(\{k})")})")))
  let word_sub_0_r = @tactics.prove(
    tm("∀ x : Word[32], word_sub(x,word(0)) == x"),
    seq([gen, rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_SUB_CASES"), @words.thm("VAL_WORD_0")]), @int.asm_arith_tac]),
  )
  let base_rws = [
      thm("st"),
      thm("star_pure"),
      thm("star_pure_r"),
      thm("sd_room"),
      thm("sd_and_wasm"),
      thm("sd_cell_val"),
      @words.thm("VAL_WORD_0"),
      @words.thm("WORD_ADD_0"),
      word_sub_0_r,
      @class.taut(tm("∀ p : Bool, !(!p) == p")),
    ] + off_vals
  let guard_rws = base_rws + [thm("sd_star_frame_pure"), thm("wasm_bool_zero")]

  // Ops 43..46: write_at(p, 20, eof) -> xs_eof
  let w20_call = ctx.call(spec_body, "write_at", [p, word("word(20)"), eof, xs_cl, fp_omit(dst0, full_req, [0])], regs_p)
  let p43_46 = scalar_piece(tag + "_w20", spec_body, p0_42.exit_(), ins[43:46].to_owned(), w20_call.entry(), rws=base_rws, vcs=[seq([@tactics.mp_tac(at("sd_clear_length", [xs])), num_arith])]).then_(w20_call)

  // Ops 47..50: phase dispatch (1 dead; 12..14 live iff Z1; 15..20 live iff G1; else keep phase for Z2/G2)
  let st_eof = sd_exp_view(regs_p, [], all_mem(xs_eof, dst0, full_req))
  let dead_at = (label : String, ops_d : Array[@kernel.Term], guard_hyp : String, target : @kernel.Term) => {
    let d = sd_dead_to(spec_body, ops_d, target)
    let ca = parts(@kernel.concl(d.safe))
    let ent = sd_step_prove(
      label,
      @bool.mk_imp(
        tm(guard_hyp),
        tm("\{state_all}(\{@term_syntax.print_term(st_eof)})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(d.entry())})(vs,lc,gs,ms,h)"),
      ),
      seq([
        @tactics.disch_then(u => {
          let u1 = @simp.rewrite_rule(
            ths(
              guard_rws +
              [
                @words.thm("WORD_ILE"),
                @words.thm("WORD_IGE"),
                @words.thm("ival"),
                @words.thm("DIMINDEX_32"),
                thm("sd_cell_val"),
              ],
            ),
          )(u)
          seq([
            @logic.beta_goal(),
            rw(guard_rws),
            strip,
            @tactics.mp_tac(u1),
            rw([@equal.gsym(@words.thm("VAL_EQ")), thm("sd_cell_val")]),
            @tactics.conv_tac(@words.word_reduce_conv),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.repeat_tac(seq([@class.cond_cases_tac, @tactics.try_tac(@logic.solve(num_arith))])),
            num_arith,
          ])
        }),
      ]),
    )
    let e = @bool.undisch(ent)
    Piece::{
      safe: @bool.mp(@bool.ispecl(@list.List(ca[:5].to_owned() + [ca[5], st_eof, ca[6], ca[7], ca[8]]), thm("sl_pre_g")), @bool.conj(e, d.safe)),
      term: @bool.mp(@bool.ispecl(@list.List(ca[1:4].to_owned() + [ca[5], st_eof, ca[6], parts(@kernel.concl(d.term))[5]]), thm("sl_term_pre")), @bool.conj(e, d.term)),
    }
  }

  let t_ph1 = "wasm_bool(\{sd_phase_word} == word(1))"
  let cmp_ph1 = scalar_piece(tag + "_cmp1", spec_body, p43_46.exit_(), ins[47:50].to_owned(), sd_exp_view(regs_p, [t_ph1], all_mem(xs_eof, dst0, full_req)), rws=base_rws)
  let no50_ops = sd_arms(ins[50], 2)
  let t_1214 = "word_and(wasm_bool(word_ile(\{sd_phase_word},word(14))),wasm_bool(word_ige(\{sd_phase_word},word(12))))"
  let cmp_1214 = scalar_piece(tag + "_c1214", spec_body, st_eof, no50_ops[:7].to_owned(), sd_exp_view(regs_p, [t_1214], all_mem(xs_eof, dst0, full_req)), rws=base_rws)

  let post_hdr_req = if from_header { "\{full_req} && \{hdr_rc} == word(0)" } else { full_req }
  let cur_ph = if from_header { word("word(2)") } else { sd_phase_word }
  let regs_after50 = regs_p.copy()
  regs_after50[11] = cur_ph
  regs_after50[13] = pre_w
  if from_header {
    if is_zlib {
      regs_after50[16] = hdr_rc
    } else {
      regs_after50[17] = hdr_rc
    }
  }
  let post50 = sd_exp_view(regs_after50, [], all_mem(cur_xs, dst0, post_hdr_req))

  let p50 = if !from_header {
    let no_1214_ops = sd_arms(no50_ops[7], 2)
    let t_1520 = "word_and(wasm_bool(word_ile(\{sd_phase_word},word(20))),wasm_bool(word_ige(\{sd_phase_word},word(15))))"
    let cmp_1520 = scalar_piece(tag + "_c1520", spec_body, st_eof, no_1214_ops[:7].to_owned(), sd_exp_view(regs_p, [t_1520], all_mem(xs_eof, dst0, full_req)), rws=base_rws)
    let res_ph = sd_exp_view(regs_p, [sd_phase_word], all_mem(xs_eof, dst0, full_req))
    let if1520 = cmp_1520.then_(branch(no_1214_ops[7], t_1520, dead_at(tag + "_d1520", sd_arms(no_1214_ops[7], 1), "!(\{t_1520} == word(0))", res_ph), scalar_piece(tag + "_g11", spec_body, st_eof, sd_arms(no_1214_ops[7], 2), res_ph, rws=base_rws), res_ph))
    let if1214 = cmp_1214.then_(branch(no50_ops[7], t_1214, dead_at(tag + "_d1214", sd_arms(no50_ops[7], 1), "!(\{t_1214} == word(0))", res_ph), if1520, res_ph))
    let no50 = if1214.then_(scalar_piece(tag + "_s11", spec_body, if1214.exit_(), [no50_ops[8]], post50, rws=base_rws))
    branch(ins[50], t_ph1, dead_at(tag + "_d1", sd_arms(ins[50], 1), "!(\{t_ph1} == word(0))", post50), no50, post50)
  } else if is_zlib {
    // Z1: enter 12..14 arm, call zlib_header(28)
    let z_arm = sd_arms(no50_ops[7], 1)
    let zh_c = ctx.call(spec_body, "zlib_header", [p, src, wi, wn, dict, has, eof, xs_eof, input, ys, fp_omit(dst0, full_req, [0, 2, 6, 7])], regs_p)
    let p_zh = scalar_piece(
      tag + "_zh",
      spec_body,
      st_eof,
      z_arm[:7].to_owned(),
      zh_c.entry(),
      rws=base_rws,
      vcs=[
        seq([
          @tactics.try_tac(
            @tactics.first_x_assum(u => {
              let hd = @basics.strip_comb(@kernel.concl(u)).0
              if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "star" {
                @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("sd_star_frame_pure"), thm("star_pure"), thm("star_pure_r"), @class.thm("ETA_AX")]))(u))
              } else {
                @tactics.no_tac
              }
            }),
          ),
          rw([thm("sd_star_frame_pure"), thm("star_pure"), thm("star_pure_r"), @class.thm("ETA_AX")]),
          sd_fact("sd_eof_preserves_hdr", [xs, eof], num_arith),
          sd_fact("sd_eof_zh_valid", [xs, eof], seq([@tactics.repeat_tac(@tactics.conj_tac), @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))), num_arith])),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
          @tactics.try_tac(
            @logic.solve(
              seq([
                @tactics.first_x_assum(u => {
                  let hd = @basics.strip_comb(@kernel.concl(u)).0
                  if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "star" {
                    @tactics.assume_tac(@simp.rewrite_rule(ths(sd_stars()))(u))
                  } else {
                    @tactics.no_tac
                  }
                }),
                rw(sd_stars()),
                @tactics.first_assum(u => @tactics.accept_tac(u)),
              ]),
            ),
          ),
          @tactics.try_tac(@logic.solve(num_arith)),
          arw([@class.thm("ETA_AX")]),
        ]),
      ],
    ).then_(zh_c)
    let regs_r16 = regs_p.copy()
    regs_r16[16] = hdr_rc
    let p_tee16 = scalar_piece(
      tag + "_t16",
      spec_body,
      p_zh.exit_(),
      [z_arm[8]],
      sd_exp_view(regs_r16, [hdr_rc], all_mem(xs_hdr, dst0, full_req)),
      rws=base_rws,
      vcs=[
        seq([
          @tactics.try_tac(
            @tactics.first_x_assum(u => {
              let hd = @basics.strip_comb(@kernel.concl(u)).0
              if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "star" {
                @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("sd_star_frame_pure"), thm("star_pure"), thm("star_pure_r"), @class.thm("ETA_AX")]))(u))
              } else {
                @tactics.no_tac
              }
            }),
          ),
          rw([thm("sd_star_frame_pure"), thm("star_pure"), thm("star_pure_r"), @class.thm("ETA_AX")]),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
          @tactics.try_tac(@logic.solve(arw([@class.thm("ETA_AX")]))),
          @tactics.try_tac(
            @logic.solve(
              seq([
                @tactics.first_x_assum(u => {
                  let hd = @basics.strip_comb(@kernel.concl(u)).0
                  if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "star" {
                    @tactics.assume_tac(@simp.rewrite_rule(ths(sd_stars()))(u))
                  } else {
                    @tactics.no_tac
                  }
                }),
                rw(sd_stars()),
                @tactics.first_assum(u => @tactics.accept_tac(u)),
              ]),
            ),
          ),
        ]),
      ],
    )
    let st_zh = sd_exp_view(regs_r16, [], all_mem(xs_hdr, dst0, full_req))
    let st_zh_ok = sd_exp_view(regs_r16, [], all_mem(xs_hdr, dst0, post_hdr_req))
    let zh_ret_get = scalar_piece(tag + "_zrg", spec_body, st_zh, [sd_arms(z_arm[9], 1)[0]], sd_exp_view(regs_r16, [hdr_rc], all_mem(xs_hdr, dst0, full_req)), rws=base_rws)
    let zh_ret = sd_return_with(
      zh_ret_get,
      seq([
        @logic.beta_goal(),
        strip,
        sd_witness(["(NIL : List[Value])", values([hdr_rc])]),
        arw([@lists.thm("APPEND"), @class.thm("ETA_AX")]),
        @tactics.first_x_assum(u => {
          let hd = @basics.strip_comb(@kernel.concl(u)).0
          if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "star" {
            @tactics.assume_tac(@simp.rewrite_rule(ths(sd_stars()))(u))
          } else {
            @tactics.no_tac
          }
        }),
        rw(sd_stars()),
        @tactics.first_assum(u => @tactics.accept_tac(u)),
      ]),
      hyp=tm("!(\{hdr_rc} == word(0))"),
    )
    let zh_cont = scalar_piece(tag + "_zcn", spec_body, st_zh, sd_arms(z_arm[9], 2), st_zh, rws=base_rws).post_under(st_zh_ok, tm("\{hdr_rc} == word(0)"), seq([rw(base_rws), @tactics.repeat_tac(@tactics.gen_tac), @tactics.disch_then(@tactics.strip_assume_tac), @tactics.repeat_tac(@tactics.conj_tac), @tactics.try_tac(@tactics.first_assum(u => @tactics.accept_tac(u)))]), tm("true"))
    let br_zh = branch(z_arm[9], hdr_rc, zh_ret, zh_cont, st_zh_ok)
    let r0_zh = ctx.call(spec_body, "header_read", [p, word("word(0)"), xs_hdr, fp_omit(dst0, post_hdr_req, [0])], regs_r16)
    let p_r0_zh = scalar_piece(
      tag + "_zr0",
      spec_body,
      br_zh.exit_(),
      z_arm[10:12].to_owned(),
      r0_zh.entry(),
      rws=base_rws,
      vcs=[
        seq([
          @logic.have(
            "sd_running_rep(\{xs_hdr},\{v}) && sd_at(\{xs_hdr},0) <= val(\{wn}) && LENGTH(\{xs_hdr}) == LENGTH(\{xs})",
            seq([@tactics.first_assum(u => @tactics.match_mp_tac(u)), arw([])]),
          ),
          @logic.split_conjs(),
          num_arith,
        ]),
      ],
    ).then_(r0_zh)
    let regs_res = regs_r16.copy()
    regs_res[13] = pre_w
    let res_2 = sd_exp_view(regs_res, [word("word(2)")], all_mem(xs_hdr, dst0, post_hdr_req))
    let p_s13 = scalar_piece(tag + "_zs13", spec_body, p_r0_zh.exit_(), z_arm[13:15].to_owned(), res_2, rws=base_rws)
    let z_yes = p_zh.then_(p_tee16).then_(br_zh).then_(p_r0_zh).then_(p_s13)
    let if1214 = cmp_1214.then_(branch(no50_ops[7], t_1214, z_yes, dead_at(tag + "_dn1214", sd_arms(no50_ops[7], 2), "\{t_1214} == word(0)", res_2), res_2))
    let no50 = if1214.then_(scalar_piece(tag + "_s11", spec_body, if1214.exit_(), [no50_ops[8]], post50, rws=base_rws))
    branch(ins[50], t_ph1, dead_at(tag + "_d1", sd_arms(ins[50], 1), "!(\{t_ph1} == word(0))", post50), no50, post50)
  } else {
    // G1: skip 12..14, enter 15..20 arm, call gzip_header(26)
    let no_1214_ops = sd_arms(no50_ops[7], 2)
    let t_1520 = "word_and(wasm_bool(word_ile(\{sd_phase_word},word(20))),wasm_bool(word_ige(\{sd_phase_word},word(15))))"
    let cmp_1520 = scalar_piece(tag + "_c1520", spec_body, st_eof, no_1214_ops[:7].to_owned(), sd_exp_view(regs_p, [t_1520], all_mem(xs_eof, dst0, full_req)), rws=base_rws)
    let g_arm = sd_arms(no_1214_ops[7], 1)
    let gh_c = ctx.call(spec_body, "gzip_header", [p, src, wi, wn, table, eof, xs_eof, input, fp_omit(dst0, full_req, [0, 2, 9])], regs_p)
    let p_gh = scalar_piece(
      tag + "_gh",
      spec_body,
      st_eof,
      g_arm[:6].to_owned(),
      gh_c.entry(),
      rws=base_rws,
      vcs=[
        seq([
          @tactics.try_tac(
            @tactics.first_x_assum(u => {
              let hd = @basics.strip_comb(@kernel.concl(u)).0
              if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "star" {
                @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("sd_star_frame_pure"), thm("star_pure"), thm("star_pure_r"), @class.thm("ETA_AX")]))(u))
              } else {
                @tactics.no_tac
              }
            }),
          ),
          rw([thm("sd_star_frame_pure"), thm("star_pure"), thm("star_pure_r"), @class.thm("ETA_AX")]),
          sd_fact("sd_eof_preserves_hdr", [xs, eof], num_arith),
          sd_fact("sd_eof_gh_valid", [xs, eof, wn], seq([@tactics.repeat_tac(@tactics.conj_tac), @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))), num_arith])),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
          @tactics.try_tac(
            @logic.solve(
              seq([
                @tactics.first_x_assum(u => {
                  let hd = @basics.strip_comb(@kernel.concl(u)).0
                  if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "star" {
                    @tactics.assume_tac(@simp.rewrite_rule(ths(sd_stars()))(u))
                  } else {
                    @tactics.no_tac
                  }
                }),
                rw(sd_stars()),
                @tactics.first_assum(u => @tactics.accept_tac(u)),
              ]),
            ),
          ),
          @tactics.try_tac(@logic.solve(num_arith)),
          arw([@class.thm("ETA_AX")]),
        ]),
      ],
    ).then_(gh_c)
    let regs_r17 = regs_p.copy()
    regs_r17[17] = hdr_rc
    let p_tee17 = scalar_piece(
      tag + "_t17",
      spec_body,
      p_gh.exit_(),
      [g_arm[7]],
      sd_exp_view(regs_r17, [hdr_rc], all_mem(xs_hdr, dst0, full_req)),
      rws=base_rws,
      vcs=[
        seq([
          @tactics.try_tac(
            @tactics.first_x_assum(u => {
              let hd = @basics.strip_comb(@kernel.concl(u)).0
              if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "star" {
                @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("sd_star_frame_pure"), thm("star_pure"), thm("star_pure_r"), @class.thm("ETA_AX")]))(u))
              } else {
                @tactics.no_tac
              }
            }),
          ),
          rw([thm("sd_star_frame_pure"), thm("star_pure"), thm("star_pure_r"), @class.thm("ETA_AX")]),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
          @tactics.try_tac(@logic.solve(arw([@class.thm("ETA_AX")]))),
          @tactics.try_tac(
            @logic.solve(
              seq([
                @tactics.first_x_assum(u => {
                  let hd = @basics.strip_comb(@kernel.concl(u)).0
                  if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "star" {
                    @tactics.assume_tac(@simp.rewrite_rule(ths(sd_stars()))(u))
                  } else {
                    @tactics.no_tac
                  }
                }),
                rw(sd_stars()),
                @tactics.first_assum(u => @tactics.accept_tac(u)),
              ]),
            ),
          ),
        ]),
      ],
    )
    let st_gh = sd_exp_view(regs_r17, [], all_mem(xs_hdr, dst0, full_req))
    let st_gh_ok = sd_exp_view(regs_r17, [], all_mem(xs_hdr, dst0, post_hdr_req))
    let gh_ret_get = scalar_piece(tag + "_grg", spec_body, st_gh, [sd_arms(g_arm[8], 1)[0]], sd_exp_view(regs_r17, [hdr_rc], all_mem(xs_hdr, dst0, full_req)), rws=base_rws)
    let gh_ret = sd_return_with(
      gh_ret_get,
      seq([
        @logic.beta_goal(),
        strip,
        sd_witness(["(NIL : List[Value])", values([hdr_rc])]),
        arw([@lists.thm("APPEND"), @class.thm("ETA_AX")]),
        @tactics.first_x_assum(u => {
          let hd = @basics.strip_comb(@kernel.concl(u)).0
          if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "star" {
            @tactics.assume_tac(@simp.rewrite_rule(ths(sd_stars()))(u))
          } else {
            @tactics.no_tac
          }
        }),
        rw(sd_stars()),
        @tactics.first_assum(u => @tactics.accept_tac(u)),
      ]),
      hyp=tm("!(\{hdr_rc} == word(0))"),
    )
    let gh_cont = scalar_piece(tag + "_gcn", spec_body, st_gh, sd_arms(g_arm[8], 2), st_gh, rws=base_rws).post_under(st_gh_ok, tm("\{hdr_rc} == word(0)"), seq([rw(base_rws), @tactics.repeat_tac(@tactics.gen_tac), @tactics.disch_then(@tactics.strip_assume_tac), @tactics.repeat_tac(@tactics.conj_tac), @tactics.try_tac(@tactics.first_assum(u => @tactics.accept_tac(u)))]), tm("true"))
    let br_gh = branch(g_arm[8], hdr_rc, gh_ret, gh_cont, st_gh_ok)
    let r0_gh = ctx.call(spec_body, "header_read", [p, word("word(0)"), xs_hdr, fp_omit(dst0, post_hdr_req, [0])], regs_r17)
    let p_r0_gh = scalar_piece(
      tag + "_gr0",
      spec_body,
      br_gh.exit_(),
      g_arm[9:11].to_owned(),
      r0_gh.entry(),
      rws=base_rws,
      vcs=[
        seq([
          @logic.have(
            "sd_running_rep(\{xs_hdr},\{v}) && sd_at(\{xs_hdr},0) <= val(\{wn}) && LENGTH(\{xs_hdr}) == LENGTH(\{xs})",
            seq([@tactics.first_assum(u => @tactics.match_mp_tac(u)), arw([])]),
          ),
          @logic.split_conjs(),
          num_arith,
        ]),
      ],
    ).then_(r0_gh)
    let regs_res = regs_r17.copy()
    regs_res[13] = pre_w
    let res_2 = sd_exp_view(regs_res, [word("word(2)")], all_mem(xs_hdr, dst0, post_hdr_req))
    let p_s13 = scalar_piece(tag + "_gs13", spec_body, p_r0_gh.exit_(), g_arm[12:14].to_owned(), res_2, rws=base_rws)
    let g_yes = p_gh.then_(p_tee17).then_(br_gh).then_(p_r0_gh).then_(p_s13)
    let if1520 = cmp_1520.then_(branch(no_1214_ops[7], t_1520, g_yes, dead_at(tag + "_dn1520", sd_arms(no_1214_ops[7], 2), "\{t_1520} == word(0)", res_2), res_2))
    let if1214 = cmp_1214.then_(branch(no50_ops[7], t_1214, dead_at(tag + "_d1214", sd_arms(no50_ops[7], 1), "!(\{t_1214} == word(0))", res_2), if1520, res_2))
    let no50 = if1214.then_(scalar_piece(tag + "_s11", spec_body, if1214.exit_(), [no50_ops[8]], post50, rws=base_rws))
    branch(ins[50], t_ph1, dead_at(tag + "_d1", sd_arms(ins[50], 1), "!(\{t_ph1} == word(0))", post50), no50, post50)
  }

  let p0_50 = sd_lift_piece(p0_42.then_(p43_46).then_(cmp_ph1).then_(p50))

  // === Under sd_step_spec(inst): ops 51..58 (raw_body + shared suffix) + ops 59..65 (trailer) ===
  let t_29 = "word_and(wasm_bool(word_ile(\{cur_ph},word(9))),wasm_bool(word_ige(\{cur_ph},word(2))))"
  let cmp_29 = sd_step_scalar(tag + "_cmp29", body, p0_50.exit_(), ins[51:58].to_owned(), sd_exp_view(regs_after50, [t_29], all_mem(cur_xs, dst0, post_hdr_req)), rws=base_rws)
  let raw_ops = sd_arms(ins[58], 1)
  let i_raw = if from_header { "word_add(\{wi},\{pre_w})" } else { wi }
  let n_raw = if from_header { "word_sub(\{wn},\{pre_w})" } else { wn }
  let raw_arg_vals = [p, src, i_raw, n_raw, dst, off, cap, eof]
  let fp_raw = {
    let cs = all_cells(cur_xs, dst0)
    let idxs = if is_zlib { [1, 3, 5, 6, 7, 8, 9] } else { [1, 3, 5, 6, 7, 8, 9, 10] }
    sd_keep_frame(post_hdr_req, idxs.map(k => cs[k]))
  }
  let raw_call = sd_call_raw(
    body,
    [p, src, i_raw, n_raw, dst, off, cap, eof, cur_xs, input, dst0, v, ms0, fp_raw],
    regs_after50,
  )
  let raw_prep = sd_step_scalar(
    tag + "_raw_prep",
    body,
    sd_exp_view(regs_after50, [], all_mem(cur_xs, dst0, post_hdr_req)),
    raw_ops[:12].to_owned(),
    raw_call.entry(),
    rws=base_rws + [thm("sd_raw_pre"), @lists.thm("LENGTH"), @lists.thm("APPEND"), @arith.thm("ADD_CLAUSES"), thm("bulk_join")],
    vcs=[
      seq([
        @tactics.first_x_assum(u => {
          let hd = @basics.strip_comb(@kernel.concl(u)).0
          if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "star" {
            @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("sd_star_frame_pure"), thm("star_pure"), thm("star_pure_r"), @class.thm("ETA_AX")]))(u))
          } else {
            @tactics.no_tac
          }
        }),
        @tactics.try_tac(@tactics.exists_tac(tm(values(raw_arg_vals)))),
        rw([thm("sd_star_frame_pure"), thm("star_pure"), thm("star_pure_r"), @class.thm("ETA_AX")]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
        @tactics.try_tac(@logic.solve(arw([@class.thm("ETA_AX")]))),
        @tactics.try_tac(
          @logic.solve(
            seq([
              @tactics.first_x_assum(u => {
                let hd = @basics.strip_comb(@kernel.concl(u)).0
                if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "star" {
                  @tactics.assume_tac(@simp.rewrite_rule(ths(sd_stars()))(u))
                } else {
                  @tactics.no_tac
                }
              }),
              rw(sd_stars()),
              @tactics.first_assum(u => @tactics.accept_tac(u)),
            ]),
          ),
        ),
        if from_header {
          seq([
            @logic.have(
              "sd_running_rep(\{xs_hdr},\{v}) && sd_at(\{xs_hdr},0) <= val(\{wn}) && LENGTH(\{xs_hdr}) == LENGTH(\{xs})",
              seq([@tactics.first_assum(u => @tactics.match_mp_tac(u)), arw([])]),
            ),
            @logic.split_conjs(),
            sd_fact("sd_val_add_sub_pre", [wi, wn, pre_w, input], seq([rw([thm("sd_cell_val")]), num_arith])),
            @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_cell_val")]))),
            @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
            num_arith,
          ])
        } else {
          seq([
            sd_fact("sd_resumed_any_rep", [xs, v, eof], arw([])),
            @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
            num_arith,
          ])
        },
      ]),
    ],
  )
  let raw_called = sd_step_then(raw_prep, raw_call)

  // Instantiate shared framed suffix (suf_in_58 + trl_after_58)!
  let ans_ok_str = "sd_raw_answer(sd_rep,\{cur_xs},\{v},\{raw_chunk},val(\{cap}),val(\{eof}) == 1,val(\{code_v}),\{next_v},\{x_v},\{y_v})" +
    (if from_header { " && \{hdr_rc} == word(0)" } else { "" })
  let sub_s = @list.List([
    (tm(cur_ph), tm(word("ph_cur"))),
    (tm(pre_w), tm(word("pre_w"))),
    (tm(ans_ok_str), tm("(ans_ok : Bool)")),
    (tm(rest_for_suf), tm("(f_suf : \{rty})")),
  ])
  let suf_inst = Piece::{
    safe: normal(@kernel.inst_rule(sub_s, suf_in_58.safe)),
    term: normal(@kernel.inst_rule(sub_s, suf_in_58.term)),
  }
  let trl_inst = Piece::{
    safe: normal(@kernel.inst_rule(sub_s, trl_after_58.safe)),
    term: normal(@kernel.inst_rule(sub_s, trl_after_58.term)),
  }
  // Note: for Z1/G1, regs_after50 has r16/r17 == hdr_rc == word(0), matching suf_inst's r16/r17 == word(0)!
  // Upgrade rp -> a[4] on suf_inst, and post -> a[7] on trl_inst!
  let upgrade_rp_tac = seq([
    @logic.beta_goal(),
    rw([thm("sd_star_frame_pure"), thm("star_pure"), thm("star_pure_r"), @class.thm("ETA_AX")]),
    strip,
    if from_header {
      @tactics.first_assum(u => {
        if @basics.is_eq(@kernel.concl(u)) &&
          @basics.aconv(@equal.lhs(@kernel.concl(u)), tm(hdr_rc)) {
          rw([u])
        } else {
          @tactics.no_tac
        }
      })
    } else {
      @tactics.all_tac
    },
    sd_witness([code_v, next_v, x_v, y_v]),
    @tactics.repeat_tac(@tactics.conj_tac),
    @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
    @tactics.try_tac(
      @logic.solve(
        seq([
          @tactics.first_x_assum(u => {
            let hd = @basics.strip_comb(@kernel.concl(u)).0
            if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "star" {
              @tactics.assume_tac(@simp.rewrite_rule(ths(sd_stars()))(u))
            } else {
              @tactics.no_tac
            }
          }),
          rw(sd_stars()),
          @tactics.first_assum(u => @tactics.accept_tac(u)),
        ]),
      ),
    ),
    @tactics.try_tac(@logic.solve(arw([]))),
  ])
  let upgrade_rp = (pc : Piece, lbl : String) => {
    let sa = parts(@kernel.concl(pc.safe))
    let ent = sd_step_prove(
      lbl,
      tm("\{state_all}(\{@term_syntax.print_term(sa[4])})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(a[4])})(vs,lc,gs,ms,h)"),
      upgrade_rp_tac,
    )
    Piece::{
      safe: normal(@bool.mp(@bool.ispecl(@list.List(sa[:4].to_owned() + [sa[4], a[4], sa[5], sa[6], sa[7], sa[8]]), thm("sl_conseq_ret_g")), @bool.conj(ent, pc.safe))),
      term: pc.term,
    }
  }
  let suf_rp = upgrade_rp(suf_inst, tag + "_suf_rp")
  let trl_rp = upgrade_rp(trl_inst, tag + "_trl_rp")
  let trl_post = trl_rp.post_under(a[7], tm("true"), upgrade_rp_tac, tm("true"))

  // Pack (code, next, x, y) on trl_post -> its entry IS post58!
  let trl_packed = sd_lift_piece(
    sd_pack_ex(trl_post, [tm(code_v), tm(next_v), tm(x_v), tm(y_v)]),
  )
  let post58 = trl_packed.entry()
  // Lift suf_rp's exit to post58 (closing code, next, x, y), then pack!
  let suf_to_58 = suf_rp.post_under(
    post58,
    tm("true"),
    seq([@logic.beta_goal(), strip, sd_witness([code_v, next_v, x_v, y_v]), @tactics.first_assum(u => @tactics.accept_tac(u))]),
    tm("true"),
  )
  let suf_packed = sd_lift_piece(
    sd_pack_ex(suf_to_58, [tm(code_v), tm(next_v), tm(x_v), tm(y_v)]),
  )

  // Bridge raw_called.exit_() -> suf_packed.entry()!
  let bridge_entail = sd_step_prove(
    tag + "_bridge",
    tm("\{state_all}(\{@term_syntax.print_term(raw_called.exit_())})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(suf_packed.entry())})(vs,lc,gs,ms,h)"),
    seq([
      @logic.beta_goal(),
      rw([thm("sd_raw_post"), thm("st"), thm("sd_star_frame_pure"), thm("star_pure"), thm("star_pure_r"), @lists.thm("APPEND"), @class.thm("ETA_AX")]),
      strip,
      sd_witness([code_v, next_v, x_v, y_v]),
      if from_header {
        seq([
          @logic.have(
            "sd_running_rep(\{xs_hdr},\{v}) && sd_at(\{xs_hdr},0) <= val(\{wn}) && LENGTH(\{xs_hdr}) == LENGTH(\{xs})",
            seq([@tactics.first_assum(u => @tactics.match_mp_tac(u)), arw([])]),
          ),
          @logic.split_conjs(),
          sd_rw_fact("sd_val_add_sub_pre", [wi, wn, pre_w, input], seq([rw([thm("sd_cell_val")]), num_arith])),
          @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_cell_val")]))),
        ])
      } else {
        sd_fact("sd_resumed_any_rep", [xs, v, eof], arw([]))
      },
      @logic.have(
        "LENGTH(\{next_v}) == LENGTH(\{cur_xs}) && sd_at(\{next_v},0) == LENGTH(\{x_v}) && sd_at(\{next_v},4) == LENGTH(\{y_v}) && LENGTH(\{x_v}) <= LENGTH(\{raw_chunk}) && LENGTH(\{y_v}) <= val(\{cap})",
        seq([
          @tactics.first_x_assum(u => {
            let hd = @basics.strip_comb(@kernel.concl(u)).0
            if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "sd_raw_answer" {
              @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("sd_raw_answer")]))(u))
            } else {
              @tactics.no_tac
            }
          }),
          arw([thm("sd_cell_val")]),
        ]),
      ),
      @logic.split_conjs(),
      @logic.have(
        "LENGTH(\{raw_chunk}) <= val(\{wn})-\{if from_header { "sd_at(\{xs_hdr},0)" } else { "0" }}",
        seq([
          @logic.have("val(\{wi}) <= LENGTH(\{input})", num_arith),
          @logic.have("val(\{wn}) <= LENGTH(drop(val(\{wi}),\{input}))", seq([rw([thm("length_drop")]), num_arith])),
          sd_fact("length_take", ["drop(val(\{wi}),\{input})", "val(\{wn})"], num_arith),
          rw([thm("length_drop"), thm("sd_cell_val"), @words.thm("VAL_WORD_0")]),
          num_arith,
        ]),
      ),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
      @tactics.try_tac(
        @logic.solve(
          seq([
            @tactics.first_x_assum(u => {
              let hd = @basics.strip_comb(@kernel.concl(u)).0
              if @kernel.is_const(hd) && @kernel.dest_const(hd).0 == "star" {
                @tactics.assume_tac(@simp.rewrite_rule(ths(sd_stars()))(u))
              } else {
                @tactics.no_tac
              }
            }),
            rw(sd_stars()),
            @tactics.first_assum(u => @tactics.accept_tac(u)),
          ]),
        ),
      ),
      @tactics.try_tac(@logic.solve(arw([thm("sd_cell_val"), @words.thm("VAL_WORD_0")]))),
      @tactics.try_tac(
        @logic.solve(
          seq([
            rw([thm("sd_cell_val"), @words.thm("VAL_WORD_0")]),
            num_arith,
          ]),
        ),
      ),
    ]),
  )
  let suf_from_raw = {
    let sa = parts(@kernel.concl(suf_packed.safe))
    Piece::{
      safe: @bool.mp(@bool.ispecl(@list.List(sa[:5].to_owned() + [sa[5], raw_called.exit_(), sa[6], sa[7], sa[8]]), thm("sl_pre_g")), @bool.conj(bridge_entail, suf_packed.safe)),
      term: @bool.mp(@bool.ispecl(@list.List(sa[1:4].to_owned() + [sa[5], raw_called.exit_(), sa[6], parts(@kernel.concl(suf_packed.term))[5]]), thm("sl_term_pre")), @bool.conj(bridge_entail, suf_packed.term)),
    }
  }
  let yes58 = sd_step_then(raw_called, suf_from_raw)
  let no58_dead = {
    let d = sd_dead_to(body, sd_arms(ins[58], 2), post58)
    let ca = parts(@kernel.concl(d.safe))
    let pre58 = sd_exp_view(regs_after50, [], all_mem(cur_xs, dst0, post_hdr_req))
    let ent = sd_step_prove(
      tag + "_no58_dead",
      @bool.mk_imp(
        tm("\{t_29} == word(0)"),
        tm("\{state_all}(\{@term_syntax.print_term(pre58)})(vs,lc,gs,ms,h) → (\{@term_syntax.print_term(d.entry())})(vs,lc,gs,ms,h)"),
      ),
      seq([
        @logic.beta_goal(),
        rw(guard_rws),
        strip,
        @tactics.undisch_tac(tm("!(word_ile(\{cur_ph},word(9)) && word_ige(\{cur_ph},word(2)))")),
        rw([@words.thm("WORD_ILE"), @words.thm("WORD_IGE"), @words.thm("ival"), @words.thm("DIMINDEX_32"), thm("sd_cell_val")]),
        @tactics.conv_tac(@words.word_reduce_conv),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @tactics.repeat_tac(seq([@class.cond_cases_tac, @tactics.try_tac(@logic.solve(num_arith))])),
        num_arith,
      ]),
    )
    let e = @bool.undisch(ent)
    Piece::{
      safe: @bool.mp(@bool.ispecl(@list.List(ca[:5].to_owned() + [ca[5], pre58, ca[6], ca[7], ca[8]]), thm("sl_pre_g")), @bool.conj(e, d.safe)),
      term: @bool.mp(@bool.ispecl(@list.List(ca[1:4].to_owned() + [ca[5], pre58, ca[6], parts(@kernel.concl(d.term))[5]]), thm("sl_term_pre")), @bool.conj(e, d.term)),
    }
  }
  let br58 = sd_step_branch(ins[58], t_29, yes58, no58_dead, post58)
  let full = sd_step_then(sd_step_then(p0_50, cmp_29), sd_step_then(br58, trl_packed))

  let orig_a = parts(@basics.strip_forall(orig).1)
  let safe_closed = @kernel.inst_rule(@list.List([(orig_a[8], a[8])]), full.safe)
  let safe_th = lemma(
    "sd_step_" + tag + "_native",
    goal_str,
    seq([
      gen,
      @simp.pure_rewrite_tac(ths([thm("sd_step_body_code")])),
      @logic.beta_goal(),
      @tactics.accept_tac(normal(safe_closed)),
    ]),
    kind="lemma",
  )
  let t = parts(@kernel.concl(full.term))
  t[3] = orig_a[5]
  t[4] = orig_a[6]
  let folded = @equal.conv_rule(@equal.rator_conv(@equal.rand_conv(_ => @equal.sym(thm("sd_step_body_code")))), full.term)
  let exact = @kernel.eq_mp(@equal.sym(sd_beta()(@basics.list_mk_icomb("sl_term", @list.List(t)))), normal(folded))
  let (vars, _) = @basics.strip_forall(orig)
  let table = @kernel.assume_rule(tm(native_fact))
  let ok_proved = @bool.mp(@bool.spec_all(thm("sd_step_specs_ok")), table)
  let exact_clean = @bool.prove_hyp(ok_proved, exact)
  let tot = @logic.total_g(@bool.specl(vars, safe_th), exact_clean)
  let claim = @bool.genl(vars, @bool.disch(@kernel.concl(table), tot))
  assert_true(@kernel.hyp(claim).is_empty(), msg=tag + "_body_total")
  @logic.record("sd_step_" + tag + "_body_total", claim, kind="lemma")
  ignore(trl_ph)
}

///|
/// Build all 6 framed step_body totals (Zlib header/body/trailer, Gzip header/body/trailer).
fn sd_prove_framed_active(ctx : Calls, raw_reset : Piece) -> Unit raise {
  sd_framed_active_math()
  let (z_suf, z_trl) = sd_build_framed_suffix(ctx, true)
  let (g_suf, g_trl) = sd_build_framed_suffix(ctx, false)
  sd_step_trailer_body(ctx, raw_reset, true)
  sd_step_trailer_body(ctx, raw_reset, false)
  sd_step_framed_body(ctx, raw_reset, z_suf, z_trl, true, false)
  sd_step_framed_body(ctx, raw_reset, z_suf, z_trl, true, true)
  sd_step_framed_body(ctx, raw_reset, g_suf, g_trl, false, false)
  sd_step_framed_body(ctx, raw_reset, g_suf, g_trl, false, true)
  sd_prove_framed_drivers()
}

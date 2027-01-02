// Separation-logic memory, bitmask, and copy lemmas for fast_loop.

///|
/// Derived memory.copy rules for in-ring disjoint doubling copy and ring->dst copy.
fn sd_fl_copy_rules() -> Unit raise {
  let a = @arith.thm
  let l = @lists.thm
  let ring = "(ring : \{bs})"
  let buf = "(buf : \{bs})"
  let base = word("base")
  let cur = word("cur")
  let rpos = word("rpos")
  let k = word("k")
  let v = "(v : List[Value])"
  let lc = "(lc : List[Value])"
  // 1. Disjoint self-copy inside `ring`: copy `val(k)` bytes from `src_off` to `dst_off`
  //    where `src_off + val(k) <= dst_off` and `dst_off + val(k) <= LENGTH(ring)`.
  let src_off = "(so : Num)"
  let dst_off = "(do_ : Num)"
  let spliced = "APPEND(take(\{dst_off},\{ring}),APPEND(take(val(\{k}),drop(\{src_off},\{ring})),drop(val(k),drop(do_,ring))))"
  let pre_m = region(["pts(val(\{base}),\{ring})"])
  let post_m = region(["pts(val(\{base}),\{spliced})"])
  let mid = "take(\{dst_off}-(\{src_off}+val(\{k})),drop(\{src_off}+val(k),\{ring}))"
  let sdata = "take(val(\{k}),drop(\{src_off},\{ring}))"
  let ddata = "take(val(\{k}),drop(\{dst_off},\{ring}))"
  let head = "take(\{src_off},\{ring})"
  let tail = "drop(val(\{k}),drop(\{dst_off},\{ring}))"
  let side = region([
    "pts(val(\{base}),\{head})",
    "pts(val(\{base})+\{src_off}+val(\{k}),\{mid})",
    "pts(val(\{base})+\{dst_off}+val(\{k}),\{tail})",
  ])
  let _ = lemma(
    "sd_fl_ring_copy",
    "∀ v : List[Value], ∀ lc : List[Value], ∀ base : Word[32], ∀ cur : Word[32], ∀ rpos : Word[32], ∀ k : Word[32], ∀ ring : \{bs}, ∀ so : Num, ∀ do_ : Num, ∀ fp : \{rty}, " +
    "0 < val(k) && so+val(k) <= do_ && do_+val(k) <= LENGTH(ring) && val(base)+LENGTH(ring) <= 4294967296 && " +
    "val(rpos) == val(base)+so && val(cur) == val(base)+do_ → " +
    "sl_triple(st(APPEND(v,\{values(["cur","rpos","k"])}),lc,\{pre_m}),[Memory_copy],st(v,lc,\{post_m}))",
    seq([
      strip,
      @tactics.mp_tac(
        at("st_memory_copy_nonempty", [cur, rpos, k, v, lc, ddata, sdata, side]),
      ),
      @logic.have(
        "LENGTH(\{sdata}) == val(\{k}) && LENGTH(\{ddata}) == val(k) && LENGTH(\{head}) == \{src_off} && LENGTH(\{mid}) == \{dst_off}-(so+val(k))",
        seq([
          sd_fact("length_take", ["drop(\{src_off},\{ring})", "val(\{k})"], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
          sd_fact("length_take", ["drop(\{dst_off},\{ring})", "val(\{k})"], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
          sd_fact("length_take", [ring, src_off], @int.asm_arith_tac),
          sd_fact("length_take", ["drop(\{src_off}+val(\{k}),\{ring})", "\{dst_off}-(\{src_off}+val(\{k}))"], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
          arw([]),
        ]),
      ),
      @logic.have(
        "\{ring} == APPEND(\{head},APPEND(\{sdata},APPEND(\{mid},APPEND(\{ddata},\{tail})))) && " +
        "\{spliced} == APPEND(\{head},APPEND(\{sdata},APPEND(\{mid},APPEND(\{sdata},\{tail}))))",
        seq([
          sd_fact("length_take", [ring, dst_off], @int.asm_arith_tac),
          @logic.have(
            "take(\{src_off},take(\{dst_off},\{ring})) == \{head}",
            seq([
              rw([l("LIST_EQ")]),
              @tactics.thenl(
                @tactics.conj_tac,
                @list.List([
                  seq([
                    sd_fact("length_take", ["take(\{dst_off},\{ring})", src_off], @int.asm_arith_tac),
                    arw([]),
                  ]),
                  seq([
                    @tactics.x_gen_tac(tm("(i : Num)")),
                    @tactics.disch_tac,
                    sd_fact("el_take", ["take(\{dst_off},\{ring})", src_off, "(i : Num)"], @int.asm_arith_tac),
                    sd_fact("el_take", [ring, dst_off, "(i : Num)"], @int.asm_arith_tac),
                    sd_fact("el_take", [ring, src_off, "(i : Num)"], @int.asm_arith_tac),
                    arw([]),
                  ]),
                ]),
              ),
            ]),
          ),
          @logic.have(
            "take(val(\{k}),drop(\{src_off},take(\{dst_off},\{ring}))) == \{sdata}",
            seq([
              rw([l("LIST_EQ")]),
              @tactics.thenl(
                @tactics.conj_tac,
                @list.List([
                  seq([
                    sd_fact("length_take", ["drop(\{src_off},take(\{dst_off},\{ring}))", "val(\{k})"], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
                    arw([]),
                  ]),
                  seq([
                    @tactics.x_gen_tac(tm("(i : Num)")),
                    @tactics.disch_tac,
                    sd_fact("el_take", ["drop(\{src_off},take(\{dst_off},\{ring}))", "val(\{k})", "(i : Num)"], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
                    sd_fact("el_drop", ["take(\{dst_off},\{ring})", src_off, "(i : Num)"], @int.asm_arith_tac),
                    sd_fact("el_take", [ring, dst_off, "\{src_off}+(i : Num)"], @int.asm_arith_tac),
                    sd_fact("el_take", ["drop(\{src_off},\{ring})", "val(\{k})", "(i : Num)"], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
                    sd_fact("el_drop", [ring, src_off, "(i : Num)"], @int.asm_arith_tac),
                    arw([]),
                  ]),
                ]),
              ),
            ]),
          ),
          @logic.have(
            "drop(val(\{k}),drop(\{src_off},take(\{dst_off},\{ring}))) == \{mid}",
            seq([
              rw([l("LIST_EQ")]),
              @tactics.thenl(
                @tactics.conj_tac,
                @list.List([
                  seq([rw([thm("length_drop")]), @int.asm_arith_tac]),
                  seq([
                    @tactics.x_gen_tac(tm("(i : Num)")),
                    @tactics.disch_tac,
                    sd_fact("el_drop", ["drop(\{src_off},take(\{dst_off},\{ring}))", "val(\{k})", "(i : Num)"], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
                    sd_fact("el_drop", ["take(\{dst_off},\{ring})", src_off, "val(\{k})+(i : Num)"], @int.asm_arith_tac),
                    sd_fact("el_take", [ring, dst_off, "\{src_off}+(val(\{k})+(i : Num))"], @int.asm_arith_tac),
                    sd_fact("el_take", ["drop(\{src_off}+val(\{k}),\{ring})", "\{dst_off}-(\{src_off}+val(\{k}))", "(i : Num)"], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
                    sd_fact("el_drop", [ring, "\{src_off}+val(\{k})", "(i : Num)"], @int.asm_arith_tac),
                    @logic.have("\{src_off}+(val(\{k})+(i : Num)) == (\{src_off}+val(k))+i", @int.arith_tac),
                    arw([]),
                  ]),
                ]),
              ),
            ]),
          ),
          @logic.have(
            "take(\{dst_off},\{ring}) == APPEND(\{head},APPEND(\{sdata},\{mid}))",
            seq([
              @tactics.mp_tac(at("bulk_join", ["take(\{dst_off},\{ring})", src_off])),
              @tactics.mp_tac(at("bulk_join", ["drop(\{src_off},take(\{dst_off},\{ring}))", "val(\{k})"])),
              @tactics.disch_then(j4 => {
                @tactics.disch_then(j3 => {
                  seq([
                    @tactics.conv_tac(@equal.land_conv(@simp.pure_once_rewrite_conv(ths([@equal.sym(j3)])))),
                    @tactics.conv_tac(@equal.land_conv(@equal.rand_conv(@simp.pure_once_rewrite_conv(ths([@equal.sym(j4)]))))),
                    arw([]),
                  ])
                })
              }),
            ]),
          ),
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([
              seq([
                @tactics.mp_tac(at("bulk_join", [ring, dst_off])),
                @tactics.mp_tac(at("bulk_join", ["drop(\{dst_off},\{ring})", "val(\{k})"])),
                @tactics.disch_then(j2 => {
                  @tactics.disch_then(j1 => {
                    seq([
                      @tactics.conv_tac(@equal.land_conv(@simp.pure_once_rewrite_conv(ths([@equal.sym(j1)])))),
                      @tactics.conv_tac(@equal.land_conv(@equal.rand_conv(@simp.pure_once_rewrite_conv(ths([@equal.sym(j2)]))))),
                      arw([l("APPEND_ASSOC")]),
                    ])
                  })
                }),
              ]),
              arw([l("APPEND_ASSOC")]),
            ]),
          ),
        ]),
      ),
      @logic.split_conjs(),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
      ),
      @logic.have(
        "val(\{base})+\{src_off}+val(\{k})+(\{dst_off}-(so+val(k))) == val(base)+do_ && " +
        "val(base)+so+val(k)+(do_-(so+val(k)))+val(k) == val(base)+do_+val(k)",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      @logic.have(
        "(\{pre_m}) == ((gs : List[Value]) => (ms : Num) => star(pts(val(\{cur}),\{ddata}),star(pts(val(\{rpos}),\{sdata}),(\{side})(gs,ms)))) && " +
        "(\{post_m}) == ((gs : List[Value]) => (ms : Num) => star(pts(val(\{cur}),\{sdata}),star(pts(val(\{rpos}),\{sdata}),(\{side})(gs,ms))))",
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            seq([
              @tactics.undisch_tac(
                tm("\{ring} == APPEND(\{head},APPEND(\{sdata},APPEND(\{mid},APPEND(\{ddata},\{tail}))))"),
              ),
              @tactics.disch_then(req => {
                seq([
                  rw([@class.thm("FUN_EQ_THM")]),
                  gen,
                  @tactics.conv_tac(sd_beta()),
                  @tactics.conv_tac(@equal.land_conv(@simp.pure_once_rewrite_conv(ths([req])))),
                  arw([thm("pts_split"), a("ADD_ASSOC")]),
                  @simp.simp_tac(ths(sd_stars())),
                ])
              }),
            ]),
            seq([
              @tactics.undisch_tac(
                tm("\{spliced} == APPEND(\{head},APPEND(\{sdata},APPEND(\{mid},APPEND(\{sdata},\{tail}))))"),
              ),
              @tactics.disch_then(seq_ => {
                seq([
                  rw([@class.thm("FUN_EQ_THM")]),
                  gen,
                  @tactics.conv_tac(sd_beta()),
                  @tactics.conv_tac(@equal.land_conv(@simp.pure_once_rewrite_conv(ths([seq_])))),
                  arw([thm("pts_split"), a("ADD_ASSOC")]),
                  @simp.simp_tac(ths(sd_stars())),
                ])
              }),
            ]),
          ]),
        ),
      ),
      @tactics.pop_assum(eqs => seq([
        @simp.pure_once_rewrite_tac(ths([@bool.conjunct1(eqs), @bool.conjunct2(eqs)])),
        @tactics.first_assum(t => @tactics.accept_tac(t)),
      ])),
    ]),
  )
  // 2. Ring -> dst slice copy: copy `val(k)` bytes from `ring + pos` to `dbase + out`.
  let dbase = word("dbase")
  let dp = word("dp")
  let sp = word("sp")
  let pos = "(pos : Num)"
  let out = "(out : Num)"
  let buf_next = "APPEND(take(\{out},\{buf}),APPEND(take(val(\{k}),drop(\{pos},\{ring})),drop(val(k),drop(out,buf))))"
  let pre2 = region(["pts(val(\{base}),\{ring})", "pts(val(\{dbase}),\{buf})"])
  let post2 = region(["pts(val(\{base}),\{ring})", "pts(val(\{dbase}),\{buf_next})"])
  let sdata2 = "take(val(\{k}),drop(\{pos},\{ring}))"
  let ddata2 = "take(val(\{k}),drop(\{out},\{buf}))"
  let r_side = region([
    "pts(val(\{base}),take(\{pos},\{ring}))",
    "pts(val(\{base})+\{pos}+val(\{k}),drop(val(k),drop(pos,ring)))",
    "pts(val(\{dbase}),take(\{out},\{buf}))",
    "pts(val(\{dbase})+\{out}+val(\{k}),drop(val(k),drop(out,buf)))",
  ])
  let _ = lemma(
    "sd_fl_dst_copy",
    "∀ v : List[Value], ∀ lc : List[Value], ∀ base : Word[32], ∀ dbase : Word[32], ∀ dp : Word[32], ∀ sp : Word[32], ∀ k : Word[32], ∀ ring : \{bs}, ∀ buf : \{bs}, ∀ pos : Num, ∀ out : Num, ∀ fp : \{rty}, " +
    "0 < val(k) && pos+val(k) <= LENGTH(ring) && out+val(k) <= LENGTH(buf) && " +
    "val(base)+LENGTH(ring) <= 4294967296 && val(dbase)+LENGTH(buf) <= 4294967296 && " +
    "val(sp) == val(base)+pos && val(dp) == val(dbase)+out → " +
    "sl_triple(st(APPEND(v,\{values(["dp","sp","k"])}),lc,\{pre2}),[Memory_copy],st(v,lc,\{post2}))",
    seq([
      strip,
      @tactics.mp_tac(
        at("st_memory_copy_nonempty", [dp, sp, k, v, lc, ddata2, sdata2, r_side]),
      ),
      @logic.have(
        "LENGTH(\{sdata2}) == val(\{k}) && LENGTH(\{ddata2}) == val(k)",
        seq([
          @tactics.conj_tac,
          @tactics.match_mp_tac(thm("length_take")),
          rw([thm("length_drop")]),
          @int.asm_arith_tac,
        ]),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
      ),
      sd_fact("bulk_focus", ["val(\{base})", ring, pos, "val(\{k})"], @int.asm_arith_tac),
      sd_fact("bulk_focus", ["val(\{dbase})", buf, out, "val(\{k})"], @int.asm_arith_tac),
      sd_fact("bulk_splice", ["val(\{dbase})", buf, out, "val(\{k})", sdata2], @int.asm_arith_tac),
      @logic.have(
        "(\{pre2}) == ((gs : List[Value]) => (ms : Num) => star(pts(val(\{dp}),\{ddata2}),star(pts(val(\{sp}),\{sdata2}),(\{r_side})(gs,ms)))) && " +
        "(\{post2}) == ((gs : List[Value]) => (ms : Num) => star(pts(val(\{dp}),\{sdata2}),star(pts(val(\{sp}),\{sdata2}),(\{r_side})(gs,ms))))",
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            seq([
              @tactics.undisch_tac(tm("pts(val(\{base}),\{ring}) == star(pts(val(\{base})+\{pos},\{sdata2}),star(pts(val(\{base}),take(\{pos},\{ring})),pts(val(\{base})+\{pos}+val(\{k}),drop(val(\{k}),drop(\{pos},\{ring})))))")),
              @tactics.undisch_tac(tm("pts(val(\{dbase}),\{buf}) == star(pts(val(\{dbase})+\{out},\{ddata2}),star(pts(val(\{dbase}),take(\{out},\{buf})),pts(val(\{dbase})+\{out}+val(\{k}),drop(val(\{k}),drop(\{out},\{buf})))))")),
              @tactics.disch_then(bf2 => {
                @tactics.disch_then(bf1 => {
                  seq([
                    rw([@class.thm("FUN_EQ_THM")]),
                    gen,
                    @tactics.conv_tac(sd_beta()),
                    @tactics.conv_tac(@equal.land_conv(@simp.pure_once_rewrite_conv(ths([bf1])))),
                    @tactics.conv_tac(@equal.land_conv(@simp.pure_once_rewrite_conv(ths([bf2])))),
                    arw([a("ADD_ASSOC")]),
                    @simp.simp_tac(ths(sd_stars())),
                  ])
                })
              }),
            ]),
            seq([
              @tactics.undisch_tac(tm("pts(val(\{base}),\{ring}) == star(pts(val(\{base})+\{pos},\{sdata2}),star(pts(val(\{base}),take(\{pos},\{ring})),pts(val(\{base})+\{pos}+val(\{k}),drop(val(\{k}),drop(\{pos},\{ring})))))")),
              @tactics.undisch_tac(tm("pts(val(\{dbase}),\{buf_next}) == star(pts(val(\{dbase})+\{out},\{sdata2}),star(pts(val(\{dbase}),take(\{out},\{buf})),pts(val(\{dbase})+\{out}+val(\{k}),drop(val(\{k}),drop(\{out},\{buf})))))")),
              @tactics.disch_then(bs2 => {
                @tactics.disch_then(bf1 => {
                  seq([
                    rw([@class.thm("FUN_EQ_THM")]),
                    gen,
                    @tactics.conv_tac(sd_beta()),
                    @tactics.conv_tac(@equal.land_conv(@simp.pure_once_rewrite_conv(ths([bf1])))),
                    @tactics.conv_tac(@equal.land_conv(@simp.pure_once_rewrite_conv(ths([bs2])))),
                    arw([a("ADD_ASSOC")]),
                    @simp.simp_tac(ths(sd_stars())),
                  ])
                })
              }),
            ]),
          ]),
        ),
      ),
      @tactics.pop_assum(eqs => seq([
        @simp.pure_once_rewrite_tac(ths([@bool.conjunct1(eqs), @bool.conjunct2(eqs)])),
        @tactics.first_assum(t => @tactics.accept_tac(t)),
      ])),
    ]),
  )
  // General left-frame wrapper for positioning extra_rules at arbitrary `star` slots.
  let _ = lemma(
    "sd_wrap_star",
    "∀ v : List[Value], ∀ l : List[Value], ∀ v1 : List[Value], ∀ l1 : List[Value], ∀ bs : List[B_e], ∀ m : \{rty}, ∀ m1 : \{rty}, ∀ q : (\{heap}) -> Bool, " +
    "sl_triple(st(v,l,m),bs,st(v1,l1,m1)) → " +
    "sl_triple(st(v,l,(gs : List[Value]) => (ms : Num) => star(q,m(gs,ms))),bs,st(v1,l1,(gs : List[Value]) => (ms : Num) => star(q,m1(gs,ms))))",
    seq([
      strip,
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List([
            tm("st((v : List[Value]),(l : List[Value]),(m : \{rty}))"),
            tm("(bs : List[B_e])"),
            tm("st((v1 : List[Value]),(l1 : List[Value]),(m1 : \{rty}))"),
            tm("(q : (\{heap}) -> Bool)"),
          ]),
          thm("sl_frame"),
        ),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@tactics.first_assum(t => @tactics.accept_tac(t)), @tactics.disch_tac]),
      ),
      @logic.have(
        "st((v : List[Value]),(l : List[Value]),(gs : List[Value]) => (ms : Num) => star((q : (\{heap}) -> Bool),(m : \{rty})(gs,ms))) == " +
        "((vs : List[Value]) => (ls : List[Value]) => (gs : List[Value]) => (ms : Num) => star(st(v,l,m,vs,ls,gs,ms),q)) && " +
        "st((v1 : List[Value]),(l1 : List[Value]),(gs : List[Value]) => (ms : Num) => star(q,(m1 : \{rty})(gs,ms))) == " +
        "((vs : List[Value]) => (ls : List[Value]) => (gs : List[Value]) => (ms : Num) => star(st(v1,l1,m1,vs,ls,gs,ms),q))",
        seq([
          @tactics.conj_tac,
          rw([@class.thm("FUN_EQ_THM")]),
          @tactics.x_gen_tac(tm("(vs : List[Value])")),
          @tactics.x_gen_tac(tm("(ls : List[Value])")),
          @tactics.x_gen_tac(tm("(gs : List[Value])")),
          @tactics.x_gen_tac(tm("(ms : Num)")),
          @tactics.x_gen_tac(tm("(h : \{heap})")),
          @tactics.conv_tac(sd_beta()),
          @logic.have(
            "∀ vv : List[Value], ∀ ll : List[Value], ∀ mm : \{rty}, st(vv,ll,mm,vs,ls,gs,ms) == ((h1 : \{heap}) => vs == vv && ls == ll && mm(gs,ms,h1))",
            rw([@class.thm("FUN_EQ_THM"), thm("st")]),
          ),
          arw([thm("st"), thm("star_pure"), @class.thm("ETA_AX")]),
          @simp.simp_tac(ths([thm("star_comm")])),
        ]),
      ),
      arw([]),
    ]),
  )
  let wrap_slot = (name : String, n : Int, base_rule : @kernel.Thm) => {
    let th0 = @bool.spec_all(base_rule)
    let c = @kernel.concl(th0)
    let (has_hyp, hyp_t, body0) = if @basics.is_imp(c) {
      let (h, _) = @basics.dest_imp(c)
      (true, h, @bool.undisch(th0))
    } else {
      (false, tm("true"), th0)
    }
    let mut body_th = body0
    for idx = 0; idx < n; idx = idx + 1 {
      let q = tm("(q_sl_\{idx} : (\{heap}) -> Bool)")
      let pa = parts(@kernel.concl(body_th))
      let pre_a = parts(pa[0])
      let post_a = parts(pa[2])
      let step = @bool.ispecl(
        @list.List([pre_a[0], pre_a[1], post_a[0], post_a[1], pa[1], pre_a[2], post_a[2], q]),
        thm("sd_wrap_star"),
      )
      body_th = normal(@bool.mp(step, body_th))
    }
    let wrapped = if has_hyp { @bool.disch(hyp_t, body_th) } else { body_th }
    @logic.record(name, @bool.gen_all(wrapped))
  }
  for pair in [(32767, 15, "sd_fl_and32767"), (511, 9, "sd_fl_and511"), (63, 6, "sd_fl_and63"), (15, 4, "sd_fl_and15"), (7, 3, "sd_fl_and7")] {
    let (m, k_, nm) = pair
    let _ = lemma(
      nm,
      "∀ x : Word[32], val(word_and(x,word(\{m}))) == MOD(val(x),EXP(2,\{k_}))",
      seq([
        gen,
        @tactics.conv_tac(@equal.land_conv(@equal.rand_conv(@equal.rand_conv(@simp.pure_once_rewrite_conv(ths([@equal.sym(arith("EXP(2,\{k_})-1 == \{m}"))])))))),
        rw([thm("val_low_mask")]),
      ]),
    )
  }
  let _ = lemma(
    "sd_fl_zx8",
    "∀ b : Word[8], (word_zx((word_zx(b) : Word[32])) : Word[8]) == b",
    seq([
      gen,
      @tactics.accept_tac(
        @words.bitblast_rule(
          tm("(word_zx((word_zx((b : Word[8])) : Word[32])) : Word[8]) == b"),
        ),
      ),
    ]),
  )
  let _ = lemma(
    "sd_fl_ring_copy_u",
    "∀ v : List[Value], ∀ lc : List[Value], ∀ base : Word[32], ∀ cur : Word[32], ∀ rpos : Word[32], ∀ k : Word[32], ∀ ring : \{bs}, ∀ fp : \{rty}, " +
    "0 < val(k) && val(base) <= val(rpos) && val(rpos)+val(k) <= val(cur) && val(cur)+val(k) <= val(base)+LENGTH(ring) && val(base)+LENGTH(ring) <= 4294967296 → " +
    "sl_triple(st(APPEND(v,\{values(["cur","rpos","k"])}),lc,\{pre_m}),[Memory_copy],st(v,lc,\{region(["pts(val(\{base}),APPEND(take(val(\{cur})-val(\{base}),\{ring}),APPEND(take(val(\{k}),drop(val(\{rpos})-val(\{base}),\{ring})),drop(val(k),drop(val(cur)-val(base),ring)))))"])}))",
    seq([
      strip,
      @tactics.mp_tac(
        at("sd_fl_ring_copy", [
          v, lc, base, cur, rpos, k, ring,
          "val(\{rpos})-val(\{base})", "val(\{cur})-val(\{base})", "(fp : \{rty})",
        ]),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, @tactics.disch_then(t => @tactics.accept_tac(t))]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_fl_dst_copy_u",
    "∀ v : List[Value], ∀ lc : List[Value], ∀ base : Word[32], ∀ dbase : Word[32], ∀ dp : Word[32], ∀ sp : Word[32], ∀ k : Word[32], ∀ ring : \{bs}, ∀ buf : \{bs}, ∀ fp : \{rty}, " +
    "0 < val(k) && val(base) <= val(sp) && val(sp)+val(k) <= val(base)+LENGTH(ring) && val(dbase) <= val(dp) && val(dp)+val(k) <= val(dbase)+LENGTH(buf) && val(base)+LENGTH(ring) <= 4294967296 && val(dbase)+LENGTH(buf) <= 4294967296 → " +
    "sl_triple(st(APPEND(v,\{values(["dp","sp","k"])}),lc,\{pre2}),[Memory_copy],st(v,lc,\{region(["pts(val(\{base}),\{ring})", "pts(val(\{dbase}),APPEND(take(val(\{dp})-val(\{dbase}),\{buf}),APPEND(take(val(\{k}),drop(val(\{sp})-val(\{base}),\{ring})),drop(val(k),drop(val(dp)-val(dbase),buf)))))"])}))",
    seq([
      strip,
      @tactics.mp_tac(
        at("sd_fl_dst_copy", [
          v, lc, base, dbase, dp, sp, k, ring, buf,
          "val(\{sp})-val(\{base})", "val(\{dp})-val(\{dbase})", "(fp : \{rty})",
        ]),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, @tactics.disch_then(t => @tactics.accept_tac(t))]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_fl_ring_mod",
    "∀ p : Num, p < 32768 → ring_next(p) == MOD(p+1,32768)",
    seq([
      strip,
      rw([thm("ring_next")]),
      @class.cond_cases_tac,
      @tactics.first(
        @list.List([
          @logic.solve(seq([@tactics.mp_tac(@bool.ispecl(@list.List([tm("(p : Num)+1"), tm("32768")]), @arith.thm("MOD_LT"))), @int.asm_arith_tac])),
          @logic.solve(seq([@logic.have("(p : Num)+1 == 32768", @int.asm_arith_tac), arw([]), @tactics.conv_tac(@calc_num.num_reduce_conv), rw([])])),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_fl_emit1",
    "∀ o : Word[32], ∀ p : Word[32], ∀ x : Word[32], ∀ r : \{bs}, ∀ b : \{bs}, " +
    "sd_emit_run(1,o,p,word(0),x,r,b) == (list_update(r,val(p),word_zx(x)),list_update(b,val(o),word_zx(x)))",
    seq([
      gen,
      @tactics.conv_tac(@equal.land_conv(@simp.pure_once_rewrite_conv(ths([arith("1 == SUC(0)")])))),
      rw([thm("sd_emit_run"), thm("sd_emit_byte")]),
    ]),
  )
  let _ = lemma(
    "sd_fl_emit_run_x",
    "∀ k : Num, ∀ o : Word[32], ∀ p : Word[32], ∀ d : Word[32], ∀ x : Word[32], ∀ y : Word[32], ∀ r : \{bs}, ∀ b : \{bs}, " +
    "!(d == word(0)) → sd_emit_run(k,o,p,d,x,r,b) == sd_emit_run(k,o,p,d,y,r,b)",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([strip, rw([thm("sd_emit_run")])]),
        seq([strip, arw([thm("sd_emit_run"), thm("sd_emit_byte")])]),
      ]),
    ),
  )
  let swap_add = (rule : @kernel.Thm) => {
    let swap = @words.word_rule(
      tm("word_add((p : Word[32]),(j : Word[32])) == word_add(j,p)"),
    )
    @equal.conv_rule(@equal.once_depth_conv(@simp.rewr_conv(swap)), rule)
  }
  @logic.record("sd_fl_in_load16_c", swap_add(thm("sd_table_load16")))
  @logic.record("sd_fl_in_load32_c", swap_add(thm("sd_table_load32")))
  wrap_slot("sd_fl_ll_load16", 1, thm("sd_table_load16"))
  wrap_slot("sd_fl_dd_load16", 2, thm("sd_table_load16"))
  wrap_slot("sd_fl_ring_load8", 3, thm("st_load_byte_at"))
  wrap_slot("sd_fl_ring_store8", 3, thm("st_store_byte_at"))
  wrap_slot("sd_fl_ring_store8_c", 3, swap_add(thm("st_store_byte_at")))
  wrap_slot("sd_fl_ring_copy3", 3, thm("sd_fl_ring_copy_u"))
  wrap_slot("sd_fl_dst_copy3", 3, thm("sd_fl_dst_copy_u"))
  wrap_slot("sd_fl_dst_store8", 4, thm("st_store_byte_at"))
  wrap_slot("sd_fl_dst_store8_c", 4, swap_add(thm("st_store_byte_at")))
}

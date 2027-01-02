// Total-correctness proof for the `#hol.wat` source inline-WAT streaming
// fast-token decoder `fast_loop` in `zlib.wasm/raw/stream_decode/fast.wasm.mbt`,
// plus the `sd_prove_source_kernels` entry point registering all 14 source
// inline-WAT kernel proofs.
//
// Pure typed `@wasm.WasmFunc` and `@quote` elaboration; reuses `sd_fast_trace`,
// `sd_fast_step`, `sd_fast_trace_progress`, `sd_fl_*`, `sd_dup_*`, and
// `sd_emit_run` from `fast_math.mbt` and `fast_loop.mbt`.

///|
fn fl_pack_sc(xs : Array[@kernel.Term]) -> @kernel.Term raise {
  if xs.length() == 1 {
    xs[0]
  } else {
    let m = xs.length() / 2
    @pair.mk_pair(
      (fl_pack_sc(xs[:m].to_owned()), fl_pack_sc(xs[m:].to_owned())),
    )
  }
}

///|
fn fl_proj_sc(root : @kernel.Term, n : Int, idx : Int) -> @kernel.Term raise {
  if n == 1 {
    root
  } else {
    let m = n / 2
    if idx < m {
      fl_proj_sc(@basics.list_mk_icomb("FST", @list.List([root])), m, idx)
    } else {
      fl_proj_sc(@basics.list_mk_icomb("SND", @list.List([root])), n - m, idx - m)
    }
  }
}

///|
fn src_fact_tm(
  name : String,
  args : Array[@kernel.Term],
  ant_tac : @tactics.Tactic,
) -> @tactics.Tactic raise {
  let th = @proofutil.at_term(name, args)
  if @basics.is_imp(@kernel.concl(th)) {
    seq([
      @tactics.mp_tac(th),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          ant_tac,
          @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
        ]),
      ),
    ])
  } else {
    @tactics.strip_assume_tac(th)
  }
}

///|
fn src_fact_q(
  name : String,
  args : Array[@quote.Quote],
  ctx : Array[@kernel.Term],
  ant_tac : @tactics.Tactic,
) -> @tactics.Tactic raise {
  let th = @proofutil.at_q(name, args, ctx~)
  if @basics.is_imp(@kernel.concl(th)) {
    seq([
      @tactics.mp_tac(th),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          ant_tac,
          @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
        ]),
      ),
    ])
  } else {
    @tactics.strip_assume_tac(th)
  }
}

///|
fn sd_fl_source_math_lemmas() -> Unit raise {
  let l = @lists.thm
  let bit_ctx = [src_word_var("x"), src_word_var("y")]
  let or_sym = @tactics.prove(
    @quote.elab_term(
      @quote.q("∀ x : Word[32], ∀ y : Word[32], word_or(x,y) == word_or(y,x)"),
    ),
    seq([
      gen,
      @tactics.accept_tac(
        @words.bitblast_rule(
          @quote.elab_term(
            @quote.q("word_or(x,y) == word_or(y,x)"),
            ctx=bit_ctx,
          ),
        ),
      ),
    ]),
  )
  let _ = @logic.lemma_q(
    "sd_fl_src_peek32",
    @quote.q(
      (
        #|∀ base : List[Word[8]], ∀ input : List[Word[8]], ∀ q : Num,
        #|∀ bitbuf : Word[32], ∀ nbits : Word[32], ∀ w1 : Word[32],
        #|∀ used : Word[32], ∀ nextw : Word[32],
        #|  16 <= val(nbits) && val(nbits) <= 31 && 1 <= val(w1) && val(w1) <= 14 &&
        #|  val(bitbuf) == le_bits(APPEND(base,input),q,val(nbits)) &&
        #|  q+val(nbits) == 8*(LENGTH(base)+val(used)) && val(used)+4 <= LENGTH(input) &&
        #|  val(nextw) == le_bits(input,8*val(used),32) →
        #|  val(word_or(word_jushr(bitbuf,w1),word_jshl(nextw,word_sub(nbits,w1)))) ==
        #|    le_bits(APPEND(base,input),q+val(w1),32)
      ),
    ),
    seq([
      strip,
      @tactics.conv_tac(@equal.land_conv(@equal.rand_conv(@simp.rewr_conv(or_sym)))),
      @tactics.match_mp_tac(thm("sd_fl_peek32")),
      arw([]),
      @tactics.exists_tac(src_word_var("used")),
      arw([]),
    ]),
  )
  let _ = @logic.lemma_q(
    "sd_fl_src_len_decode",
    @quote.q(
      (
        #|∀ i : Num,
        #|  i < 29 →
        #|  (if word_or(wasm_bool(word_ult((word(i) : Word[32]),word(8))),wasm_bool((word(i) : Word[32]) == word(28))) == word(0) {
        #|     word_sub(word_jushr((word(i) : Word[32]),word(2)),word(1))
        #|   } else { word(0) }) == word(EL(i,len_extra)) &&
        #|  (if !((word(i) : Word[32]) == word(28)) {
        #|     if !(word_ult((word(i) : Word[32]),word(8))) {
        #|       word_add(word(3),word_jshl(word_add(word(4),word_and((word(i) : Word[32]),word(3))),word(EL(i,len_extra))))
        #|     } else { word_add((word(i) : Word[32]),word(3)) }
        #|   } else { word(258) }) == word(EL(i,len_base)) &&
        #|  EL(i,len_extra) <= 5 && 3 <= EL(i,len_base) && EL(i,len_base)+EXP(2,EL(i,len_extra)) <= 259
      ),
    ),
    seq([
      @tactics.conv_tac(@calc_num.expand_cases_conv),
      rw([thm("len_extra"), thm("len_base"), @wasm.thm("wasm_bool")]),
      @tactics.conv_tac(
        @equal.repeatc(
          @equal.changed_conv(
            @equal.thenc(
              @simp.rewrite_conv(ths([l("EL_CONS")])),
              @equal.thenc(@words.word_reduce_conv, @calc_num.num_reduce_conv),
            ),
          ),
        ),
      ),
      rw([]),
    ]),
  )
  let _ = @logic.lemma_q(
    "sd_fl_src_dist_decode",
    @quote.q(
      (
        #|∀ i : Num,
        #|  i < 30 →
        #|  (if !(word_ult((word(i) : Word[32]),word(4))) {
        #|     word_sub(word_jushr((word(i) : Word[32]),word(1)),word(1))
        #|   } else { word(0) }) == word(EL(i,dist_extra)) &&
        #|  (if !(word_ult((word(i) : Word[32]),word(4))) {
        #|     word_add(word(1),word_jshl(word_add(word(2),word_and((word(i) : Word[32]),word(1))),word(EL(i,dist_extra))))
        #|   } else { word_add((word(i) : Word[32]),word(1)) }) == word(EL(i,dist_base)) &&
        #|  EL(i,dist_extra) <= 13 && 1 <= EL(i,dist_base) && EL(i,dist_base)+EXP(2,EL(i,dist_extra)) <= 32769
      ),
    ),
    seq([
      @tactics.conv_tac(@calc_num.expand_cases_conv),
      rw([thm("dist_extra"), thm("dist_base"), @wasm.thm("wasm_bool")]),
      @tactics.conv_tac(
        @equal.repeatc(
          @equal.changed_conv(
            @equal.thenc(
              @simp.rewrite_conv(ths([l("EL_CONS")])),
              @equal.thenc(@words.word_reduce_conv, @calc_num.num_reduce_conv),
            ),
          ),
        ),
      ),
      rw([]),
    ]),
  )
}

///|
fn prove_fast_loop_source() -> Unit raise {
  sd_fl_source_math_lemmas()
  let s = src_state_vars()
  let p = src_word_var("p")
  let src = src_word_var("src")
  let i = src_word_var("i")
  let n = src_word_var("n")
  let dst = src_word_var("dst")
  let off = src_word_var("off")
  let cap = src_word_var("cap")
  let c0 = src_word_var("c0")
  let c4 = src_word_var("c4")
  let c40 = src_word_var("c40")
  let c44 = src_word_var("c44")
  let c48 = src_word_var("c48")
  let c52 = src_word_var("c52")
  let c56 = src_word_var("c56")
  let c60 = src_word_var("c60")
  let base = src_bytes_var("base")
  let input = src_bytes_var("input")
  let buf = src_bytes_var("buf")
  let llroot = src_bytes_var("llroot")
  let droot = src_bytes_var("droot")
  let ring = src_bytes_var("ring")
  let ll = src_nums_var("ll")
  let dd = src_nums_var("dd")
  let q0 = src_num_var("q0")
  let fp = src_frame_var()
  let args = src_value_var("args")

  let trank = src_num_var("trank")
  let duprank = src_num_var("duprank")
  let copyrank = src_num_var("copyrank")
  let k = src_num_var("k")
  let q1 = src_num_var("q1")
  let r1 = src_bytes_var("r1")
  let b1 = src_bytes_var("b1")
  let nbits = src_word_var("nbits")
  let pos = src_word_var("pos")
  let out = src_word_var("out")
  let hist = src_word_var("hist")
  let bitbuf = src_word_var("bitbuf")
  let used = src_word_var("used")

  let mult = src_num_var("mult")
  let done_ = src_num_var("done_")
  let rem_ = src_word_var("rem_")
  let avail_ = src_word_var("avail_")
  let cur_ = src_word_var("cur_")
  let chunk_ = src_word_var("chunk_")
  let out_ = src_word_var("out_")
  let pos_ = src_word_var("pos_")
  let bbyte = src_word_var("bbyte")
  let rd = src_bytes_var("rd")
  let rc = src_bytes_var("rc")
  let bc = src_bytes_var("bc")
  let z_var = src_bytes_var("z")

  let w0 = @proofutil.word32(@proofutil.nat(0))
  let w1 = @proofutil.word32(@proofutil.nat(1))
  let z31 = src_zeros_term(31)
  let zero_sc = fl_pack_sc(Array::make(18, w0))
  let sc_var = @kernel.mk_var("sc", @kernel.type_of(zero_sc))

  let sc_at = (idx : Int) => fl_proj_sc(sc_var, 18, idx)
  // Locals 20..37 in `fast_loop_func`:
  // 20:ent 21:sym 22:w 23:mlen 24:mdist 25:lk 26:dk 27:dsym 28:d_
  // 29:peek 30:nextw 31:remb 32:tot 33:rpos 34:cur 35:avail 36:rem 37:chunk
  let s_ent = sc_at(0)
  let s_sym = sc_at(1)
  let s_w = sc_at(2)
  let s_mlen = sc_at(3)
  let s_mdist = sc_at(4)
  let s_lk = sc_at(5)
  let s_dk = sc_at(6)
  let s_dsym = sc_at(7)
  let s_d_ = sc_at(8)
  let s_peek = sc_at(9)
  let s_nextw = sc_at(10)
  let sc_all = Array::makei(18, sc_at)
  let sc_with = (updates : Array[(Int, @kernel.Term)]) => {
    let arr = sc_all.copy()
    for u in updates {
      arr[u.0] = u.1
    }
    fl_pack_sc(arr)
  }

  let s_ent_v = src_word_var("s_ent_v")
  let s_sym_v = src_word_var("s_sym_v")
  let s_w_v = src_word_var("s_w_v")
  let s_mlen_v = src_word_var("s_mlen_v")
  let s_mdist_v = src_word_var("s_mdist_v")
  let s_lk_v = src_word_var("s_lk_v")
  let s_dk_v = src_word_var("s_dk_v")
  let s_dsym_v = src_word_var("s_dsym_v")
  let s_d_v = src_word_var("s_d_v")
  let s_peek_v = src_word_var("s_peek_v")
  let s_nextw_v = src_word_var("s_nextw_v")
  let sc_subst = @list.List([
    (s_ent, s_ent_v),
    (s_sym, s_sym_v),
    (s_w, s_w_v),
    (s_mlen, s_mlen_v),
    (s_mdist, s_mdist_v),
    (s_lk, s_lk_v),
    (s_dk, s_dk_v),
    (s_dsym, s_dsym_v),
    (s_d_, s_d_v),
    (s_peek, s_peek_v),
    (s_nextw, s_nextw_v),
  ])

  let ctx = s.args() +
    [
      p, src, i, n, dst, off, cap, c0, c4, c40, c44, c48, c52, c56, c60, base,
      input, buf, llroot, droot, ring, ll, dd, q0, fp, args, trank, duprank,
      copyrank, k, q1, r1, b1, nbits, pos, out, hist, bitbuf, used, sc_var,
      mult, done_, rem_, avail_, cur_, chunk_, out_, pos_, bbyte, rd, rc, bc,
      z_var, s_ent_v, s_sym_v, s_w_v, s_mlen_v, s_mdist_v, s_lk_v, s_dk_v,
      s_dsym_v, s_d_v, s_peek_v, s_nextw_v,
    ]
  let elab_sc_ex = (q : @quote.Quote, extra : Array[@kernel.Term]) => {
    @kernel.vsubst(sc_subst, @quote.elab_term(q, ctx=ctx + extra))
  }
  let elab_sc = (q : @quote.Quote) => elab_sc_ex(q, [])

  let sbase_tm = @quote.elab_term(@quote.q("word_add(src,i)"), ctx~)
  let dbase_tm = @quote.elab_term(@quote.q("word_add(dst,off)"), ctx~)
  let ring_ptr_tm = @quote.elab_term(@quote.q("word_add(p,word(8192))"), ctx~)
  let llroot_ptr_tm = @quote.elab_term(@quote.q("word_add(p,word(2048))"), ctx~)
  let droot_ptr_tm = @quote.elab_term(@quote.q("word_add(p,word(3072))"), ctx~)

  let fl_guard = @quote.elab_term(
    @quote.q(
      (
        #|val(c0) <= val(n) && val(c4) <= val(cap) &&
        #|val(c52) < 8 && val(c56) <= 32768 && val(c60) < 32768 && val(c44) <= 32768 &&
        #|LENGTH(input) == val(n) && LENGTH(buf) == val(cap) && LENGTH(ring) == 32768 &&
        #|val(p)+40960 <= 4294967296 && val(src)+val(i)+val(n) <= 4294967296 &&
        #|val(dst)+val(off)+val(cap) <= 4294967296 &&
        #|q0+val(c52) == 8*(LENGTH(base)+val(c0)) &&
        #|val(c48) == le_bits(APPEND(base,input),q0,val(c52)) &&
        #|sd_root_valid(llroot,ll,9) && sd_root_valid(droot,dd,6)
      ),
    ),
    ctx~,
  )

  let mk_fl_mem = (
    cs : Array[@kernel.Term],
    r_tm : @kernel.Term,
    b_tm : @kernel.Term,
  ) => {
    let cv = [
      src_word_var("m_c0"),
      src_word_var("m_c4"),
      src_word_var("m_c40"),
      src_word_var("m_c44"),
      src_word_var("m_c48"),
      src_word_var("m_c52"),
      src_word_var("m_c56"),
      src_word_var("m_c60"),
    ]
    let rv = src_bytes_var("m_r")
    let bv = src_bytes_var("m_b")
    let t0 = @quote.elab_term(
      @quote.q(
        (
          #|(gs1 : List[Value]) => (ms1 : Num) =>
          #|  star(pts(val(word_add(src,i)),input),
          #|    star(pts(val(word_add(p,word(2048))),llroot),
          #|      star(pts(val(word_add(p,word(3072))),droot),
          #|        star(pts(val(word_add(p,word(8192))),m_r),
          #|          star(pts(val(word_add(dst,off)),m_b),
          #|            star(sd_fl_cells_only(p,m_c0,m_c4,m_c40,m_c44,m_c48,m_c52,m_c56,m_c60),
          #|              fp(gs1,ms1)))))))
        ),
      ),
      ctx=ctx + cv + [rv, bv],
    )
    let pairs = cv.mapi((idx, v) => (cs[idx], v)) + [(r_tm, rv), (b_tm, bv)]
    @kernel.vsubst(@list.List(pairs), t0)
  }

  let mk_fl_cells_front = (
    cs : Array[@kernel.Term],
    r_tm : @kernel.Term,
    b_tm : @kernel.Term,
  ) => {
    let cv = [
      src_word_var("m_c0"),
      src_word_var("m_c4"),
      src_word_var("m_c40"),
      src_word_var("m_c44"),
      src_word_var("m_c48"),
      src_word_var("m_c52"),
      src_word_var("m_c56"),
      src_word_var("m_c60"),
    ]
    let rv = src_bytes_var("m_r")
    let bv = src_bytes_var("m_b")
    let t0 = @quote.elab_term(
      @quote.q(
        (
          #|(gs1 : List[Value]) => (ms1 : Num) =>
          #|  star(pts(val(p)+0,serialise_i32(m_c0)),
          #|    star(pts(val(p)+4,serialise_i32(m_c4)),
          #|      star(pts(val(p)+40,serialise_i32(m_c40)),
          #|        star(pts(val(p)+44,serialise_i32(m_c44)),
          #|          star(pts(val(p)+48,serialise_i32(m_c48)),
          #|            star(pts(val(p)+52,serialise_i32(m_c52)),
          #|              star(pts(val(p)+56,serialise_i32(m_c56)),
          #|                star(pts(val(p)+60,serialise_i32(m_c60)),
          #|                  star(sd_fl_bufs_only(p,src,i,dst,off,input,llroot,droot,m_r,m_b),
          #|                    fp(gs1,ms1))))))))))
        ),
      ),
      ctx=ctx + cv + [rv, bv],
    )
    let pairs = cv.mapi((idx, v) => (cs[idx], v)) + [(r_tm, rv), (b_tm, bv)]
    @kernel.vsubst(@list.List(pairs), t0)
  }

  let c_init = [c0, c4, c40, c44, c48, c52, c56, c60]
  let mem_init = mk_fl_mem(c_init, ring, buf)
  let fg_v = @kernel.mk_var("fg_v", @kernel.bool_ty)
  let z31_v = src_value_var("z31_v")
  let mem_v = @kernel.mk_var("mem_v", @kernel.type_of(mem_init))
  let pre0 = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,z31_v) &&
          #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(src)),V_num(ConstInt32(i)),V_num(ConstInt32(n)),
          #|         V_num(ConstInt32(dst)),V_num(ConstInt32(off)),V_num(ConstInt32(cap))] &&
          #|fg_v &&
          #|mem_v(gs,ms,h)
        ),
      ),
      ctx=ctx + [z31_v, fg_v, mem_v],
    ),
  )
  let pre = @kernel.vsubst(
    @list.List([(z31, z31_v), (fl_guard, fg_v), (mem_init, mem_v)]),
    pre0,
  )

  let u1 = src_word_var("u1")
  let o1 = src_word_var("o1")
  let h1 = src_word_var("h1")
  let n1 = src_word_var("n1")
  let hi1 = src_word_var("hi1")
  let p1 = src_word_var("p1")
  let c40_next = @quote.elab_term(
    @quote.q("word_add(c40,word_sub(o1,c4))"),
    ctx=ctx + [o1],
  )
  let mem_one = mk_fl_mem([u1, o1, c40_next, c44, h1, n1, hi1, p1], r1, b1)
  let mem1_v = @kernel.mk_var("mem1_v", @kernel.type_of(mem_one))
  let post_one_body = @kernel.vsubst(
    @list.List([(mem_one, mem1_v)]),
    @quote.elab_term(
      @quote.q(
        (
          #|0 < k && val(c0) <= val(u1) && val(u1) <= val(n) &&
          #|val(c4) < val(o1) && val(o1) <= val(cap) &&
          #|val(n1) < 8 && val(hi1) <= 32768 && val(p1) < 32768 && q0 < q1 &&
          #|q1+val(n1) == 8*(LENGTH(base)+val(u1)) &&
          #|val(h1) == le_bits(APPEND(base,input),q1,val(n1)) &&
          #|sd_fast_trace(k,ll,dd,APPEND(base,input),val(c44),q0,val(c56),val(c60),val(c4),ring,buf,q1,val(hi1),val(p1),val(o1),r1,b1) &&
          #|mem1_v(gs,ms,h)
        ),
      ),
      ctx=ctx + [u1, o1, h1, n1, hi1, p1, mem1_v],
    ),
  )
  let post_one_ex = @bool.list_mk_exists(
    @list.List([k, u1, o1, h1, n1, hi1, p1, q1, r1, b1]),
    post_one_body,
  )
  let p1_ex_v = @kernel.mk_var("p1_ex_v", @kernel.bool_ty)
  let post = s.bind(
    @kernel.vsubst(
      @list.List([(mem_init, mem_v), (post_one_ex, p1_ex_v)]),
      @quote.elab_term(
        @quote.q(
          (
            #|(vs == [V_num(ConstInt32(word(0)))] && mem_v(gs,ms,h)) ||
            #|(vs == [V_num(ConstInt32(word(1)))] && p1_ex_v)
          ),
        ),
        ctx=ctx + [mem_v, p1_ex_v],
      ),
    ),
  )
  let rp = post
  let rp_ls = src_labels_term(rp, [rp])

  let fl_state_vars = [k, q1, r1, b1, nbits, pos, out, hist, bitbuf, used, sc_var]
  let mk_locs = (
    used_t : @kernel.Term,
    out_t : @kernel.Term,
    pos_t : @kernel.Term,
    hist_t : @kernel.Term,
    bitbuf_t : @kernel.Term,
    nbits_t : @kernel.Term,
    sc_overrides : Array[(Int, @kernel.Term)],
  ) => {
    let sc_slots = sc_all.copy()
    for ov in sc_overrides {
      sc_slots[ov.0] = ov.1
    }
    @proofutil.values_term(
      [
        p, src, i, n, dst, off, cap, used_t, out_t, c4, pos_t, hist_t, c44,
        bitbuf_t, nbits_t, sbase_tm, dbase_tm, ring_ptr_tm, llroot_ptr_tm,
        droot_ptr_tm,
      ] +
      sc_slots,
    )
  }
  let std_locs = mk_locs(used, out, pos, hist, bitbuf, nbits, [])

  let fl_view_rb = (
    locs_tm : @kernel.Term,
    fact_tm : @kernel.Term,
    r_tm : @kernel.Term,
    b_tm : @kernel.Term,
    front : Bool,
  ) => {
    let mem_tm = if front {
      mk_fl_cells_front(c_init, r_tm, b_tm)
    } else {
      mk_fl_mem(c_init, r_tm, b_tm)
    }
    let lc_v = src_value_var("lc_v")
    let fc_v = @kernel.mk_var("fc_v", @kernel.bool_ty)
    let m_v = @kernel.mk_var("m_v", @kernel.type_of(mem_tm))
    let body0 = @quote.elab_term(
      @quote.q("(fg_v && fc_v) && st(NIL,lc_v,m_v,vs,lc,gs,ms,h)"),
      ctx=ctx + [fg_v, fc_v, lc_v, m_v],
    )
    s.bind(
      @kernel.vsubst(
        @list.List([
          (fl_guard, fg_v),
          (fact_tm, fc_v),
          (locs_tm, lc_v),
          (mem_tm, m_v),
        ]),
        body0,
      ),
    )
  }
  let fl_view = (locs_tm : @kernel.Term, fact_tm : @kernel.Term) => {
    fl_view_rb(locs_tm, fact_tm, r1, b1, false)
  }

  let fl_ex_vars = (
    vars : Array[@kernel.Term],
    locs_tm : @kernel.Term,
    fact_tm : @kernel.Term,
    r_tm : @kernel.Term,
    b_tm : @kernel.Term,
    front : Bool,
  ) => {
    let v = fl_view_rb(locs_tm, fact_tm, r_tm, b_tm, front)
    let (_, body) = @basics.strip_abs(v)
    s.bind(@bool.list_mk_exists(@list.List(vars), body))
  }
  let fl_ex = (fact_tm : @kernel.Term) => {
    fl_ex_vars(fl_state_vars, std_locs, fact_tm, r1, b1, false)
  }

  let fl_inv_fact = @quote.elab_term(
    @quote.q(
      (
        #|val(used) <= val(n) && val(c4) <= val(out) && val(out) <= val(cap) &&
        #|val(nbits) <= 31 && val(hist) <= 32768 && val(pos) < 32768 &&
        #|q1+val(nbits) == 8*(LENGTH(base)+val(used)) &&
        #|val(bitbuf) == le_bits(APPEND(base,input),q1,val(nbits)) &&
        #|LENGTH(r1) == 32768 && LENGTH(b1) == val(cap) &&
        #|sd_fast_trace(k,ll,dd,APPEND(base,input),val(c44),q0,val(c56),val(c60),val(c4),ring,buf,q1,val(hist),val(pos),val(out),r1,b1)
      ),
    ),
    ctx~,
  )
  let inv_v = @kernel.mk_var("inv_v", @kernel.bool_ty)
  let with_inv = (q : @quote.Quote) => {
    @kernel.vsubst(
      @list.List([(fl_inv_fact, inv_v)]),
      elab_sc_ex(q, [inv_v]),
    )
  }

  let fl_rws = [
    thm("sd_shl1_val"),
    thm("sd_shl_1"),
    thm("wasm_bool_zero"),
    thm("val_add_nowrap"),
    thm("val_sub_nowrap"),
    @words.thm("WORD_VAL"),
    @words.thm("VAL_WORD_0"),
    @words.thm("VAL_WORD_1"),
    @arith.thm("ADD_CLAUSES"),
    @arith.thm("MULT_CLAUSES"),
  ]
  let fl_rules = [
    "sd_select",
    "sd_table_load32",
    "sd_fl_in_load32_c",
    "sd_table_load16",
    "sd_fl_in_load16_c",
    "sd_fl_ll_load16",
    "sd_fl_dd_load16",
    "sd_fl_ring_load8",
    "sd_fl_ring_store8",
    "sd_fl_ring_store8_c",
    "sd_fl_dst_store8",
    "sd_fl_dst_store8_c",
    "sd_fl_ring_copy3",
    "sd_fl_dst_copy3",
  ] +
  @logic.step_rules

  let top_ops = @basics.dest_list(fast_loop_func.code_term()).to_array()
  let blk_idx = top_ops
    .search_by(op => @logic.head_name(op) == "Block")
    .unwrap()
  let tok_loop = @basics.dest_list(parts(top_ops[blk_idx])[1]).to_array()[0]
  assert_eq(@logic.head_name(tok_loop), "Loop")
  let tok_ops = @basics.dest_list(@kernel.rand(tok_loop)).to_array()

  // A. Prologue `top_ops[:blk_idx]`
  let loop_enter = fl_ex(fl_inv_fact)
  let loop_back = fl_ex(
    with_inv(@quote.q("inv_v && val(cap)-val(out) < trank")),
  )
  let loop_exit = fl_ex(fl_inv_fact)

  let pro_pre_locs = @proofutil.values_term(
    [p, src, i, n, dst, off, cap] + Array::make(31, w0),
  )
  let pro_pre = fl_view_rb(
    pro_pre_locs,
    @quote.elab_term(@quote.q("true")),
    ring,
    buf,
    true,
  )
  let pro_post_front = fl_ex_vars(
    fl_state_vars,
    std_locs,
    fl_inv_fact,
    r1,
    b1,
    true,
  )
  let prologue = src_fragment(
    "sd_fl_source_prologue",
    rp,
    pro_pre,
    top_ops[:blk_idx].to_owned(),
    pro_post_front,
    rp_ls,
    rules=fl_rules,
    rws=fl_rws,
    vcs=[
      seq([
        @proofutil.exs_term([
          @proofutil.nat(0),
          q0,
          ring,
          buf,
          zero_sc,
        ]),
        arw([@pair.thm("FST"), @pair.thm("SND"), thm("sd_fast_trace")]),
        @int.asm_arith_tac,
      ]),
    ],
  )
    .with_pre(
      pre,
      seq([
        rw([thm("st")]),
        strip,
        arw([@lists.thm("APPEND"), @equal.gsym(thm("sd_fl_mem_swap"))]),
      ]),
    )
    .with_post(loop_enter, rw([thm("sd_fl_mem_swap")]))

  // B. Outer token loop `Block(Empty, [Loop(Empty, tok_ops)])`
  let tok_ls = [loop_back, loop_exit, rp]
  let tok_ls_tm = src_labels_term(rp, tok_ls)

  let fl_pack_sc_tac = (g : @tactics.Goal) => {
    let (sc_v, body_t) = @basics.dest_exists(g.1)
    let conjs = @basics.conjuncts(body_t).to_array()
    let by_rhs : Map[String, @kernel.Term] = Map([])
    for c in conjs {
      if @basics.is_eq(c) {
        let (lhs, rhs) = @basics.dest_binary("=", c)
        if @kernel.vfree_in(sc_v, rhs) && !@kernel.vfree_in(sc_v, lhs) {
          by_rhs[@logic.show(rhs)] = lhs
        }
      }
    }
    let slots : Array[@kernel.Term] = []
    for idx = 0; idx < 18; idx = idx + 1 {
      let key = @logic.show(fl_proj_sc(sc_v, 18, idx))
      match by_rhs.get(key) {
        Some(v) => slots.push(v)
        None => slots.push(w0)
      }
    }
    @tactics.exists_tac(fl_pack_sc(slots))(g)
  }
  let nil_val = @proofutil.value_list([])
  let fl_exit_vc = seq([
    @proofutil.exs_term([nil_val, nil_val]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        rw([@lists.thm("APPEND")]),
        seq([
          @proofutil.exs_term([k, q1, r1, b1]),
          fl_pack_sc_tac,
          arw([@pair.thm("FST"), @pair.thm("SND")]),
        ]),
      ]),
    ),
  ])

  // Fragment 1: Headroom checks (`tok_ops[:12]`) + 2-byte refill (`tok_ops[12:16]`)
  let refill_if_idx = tok_ops
    .search_by(op => @logic.head_name(op) == "If")
    .unwrap()
  assert_eq(refill_if_idx, 15)
  let headroom_ok_fact = with_inv(
    @quote.q(
      "inv_v && val(cap)-val(out) == trank && val(used)+8 <= val(n) && val(out)+258 <= val(cap)",
    ),
  )
  let after_refill_fact = with_inv(
    @quote.q(
      "inv_v && val(cap)-val(out) == trank && val(used)+6 <= val(n) && val(out)+258 <= val(cap) && 16 <= val(nbits)",
    ),
  )
  let after_refill = fl_ex(after_refill_fact)
  let ar_v = @kernel.mk_var("ar_v", @kernel.bool_ty)
  let with_ar = (q : @quote.Quote) => {
    @kernel.vsubst(
      @list.List([(after_refill_fact, ar_v)]),
      elab_sc_ex(q, [ar_v]),
    )
  }

  let frag_head = src_fragment(
    "sd_fl_source_headroom",
    rp,
    fl_view(std_locs, with_inv(@quote.q("inv_v && val(cap)-val(out) == trank"))),
    tok_ops[:12].to_owned(),
    fl_view(std_locs, headroom_ok_fact),
    tok_ls_tm,
    rules=fl_rules,
    rws=fl_rws,
    vcs=[
      fl_exit_vc,
      fl_exit_vc,
      seq([
        src_fact_q("val_sub_nowrap", [@quote.q("n"), @quote.q("used")], ctx, @int.asm_arith_tac),
        src_fact_q("val_sub_nowrap", [@quote.q("cap"), @quote.q("out")], ctx, @int.asm_arith_tac),
        @tactics.rule_assum_tac(
          @simp.rewrite_rule(
            ths([
              thm("val_ult"),
              @words.thm("VAL_WORD"),
              @words.thm("DIMINDEX_32"),
            ]),
          ),
        ),
        @tactics.rule_assum_tac(t => {
          @equal.conv_rule(@calc_num.num_reduce_conv, t)
        }),
        @int.asm_arith_tac,
      ]),
    ],
  )

  let frag_refill = src_fragment(
    "sd_fl_source_refill",
    rp,
    fl_view(std_locs, headroom_ok_fact),
    tok_ops[12:refill_if_idx + 1].to_owned(),
    after_refill,
    tok_ls_tm,
    rules=fl_rules,
    rws=fl_rws,
    vcs=[
      // VC 1: `sd_table_load16` side-condition on `input`
      seq([
        src_fact_q("val_add_nowrap", [@quote.q("src"), @quote.q("i")], ctx, @int.asm_arith_tac),
        @int.asm_arith_tac,
      ]),
      // VC 2: `nbits < 16` refill arm -> `after_refill`
      seq([
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("val(nbits) < 16"), ctx~),
          seq([
            @tactics.first_x_assum(t => {
              guard @logic.show(@kernel.concl(t)).contains("word_ult") else {
                return @tactics.no_tac
              }
              @tactics.mp_tac(t)
            }),
            rw([
              thm("wasm_bool_zero"),
              thm("val_ult"),
              @words.thm("VAL_WORD"),
              @words.thm("DIMINDEX_32"),
            ]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.asm_arith_tac,
          ]),
        ),
        @proofutil.have_tm(
          @quote.elab_term(
            @quote.q(
              "val((word(le_bits(input,8*val(used),16)) : Word[32])) == le_bits(input,8*val(used),16)",
            ),
            ctx~,
          ),
          seq([
            rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.match_mp_tac(@arith.thm("MOD_LT")),
            @tactics.mp_tac(
              @proofutil.at_q(
                "le_bits_bound",
                [@quote.q("16"), @quote.q("input"), @quote.q("8*val(used)")],
                ctx~,
              ),
            ),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.asm_arith_tac,
          ]),
        ),
        src_fact_q(
          "sd_fl_refill",
          [
            @quote.q("base"),
            @quote.q("input"),
            @quote.q("q1"),
            @quote.q("bitbuf"),
            @quote.q("nbits"),
            @quote.q("used"),
            @quote.q("(word(le_bits(input,8*val(used),16)) : Word[32])"),
          ],
          ctx,
          @int.asm_arith_tac,
        ),
        src_fact_q(
          "val_add_nowrap",
          [@quote.q("nbits"), @quote.q("word(16)")],
          ctx,
          seq([
            rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.asm_arith_tac,
          ]),
        ),
        src_fact_q(
          "val_add_nowrap",
          [@quote.q("used"), @quote.q("word(2)")],
          ctx,
          seq([
            rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.asm_arith_tac,
          ]),
        ),
        @tactics.rule_assum_tac(
          @simp.rewrite_rule(
            ths([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
          ),
        ),
        @tactics.rule_assum_tac(t => {
          @equal.conv_rule(@calc_num.num_reduce_conv, t)
        }),
        @proofutil.exs_term([k, q1, r1, b1, sc_var]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(seq([arw([]), @int.asm_arith_tac])),
            @logic.solve(@int.asm_arith_tac),
          ]),
        ),
      ]),
      // VC 3: `16 <= nbits` empty else arm -> `after_refill`
      seq([
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("16 <= val(nbits)"), ctx~),
          seq([
            @tactics.first_x_assum(t => {
              guard @logic.show(@kernel.concl(t)).contains("word_ult") else {
                return @tactics.no_tac
              }
              @tactics.mp_tac(t)
            }),
            rw([
              thm("wasm_bool_zero"),
              thm("val_ult"),
              @words.thm("VAL_WORD"),
              @words.thm("DIMINDEX_32"),
            ]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.asm_arith_tac,
          ]),
        ),
        @proofutil.exs_term([k, q1, r1, b1, sc_var]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(arw([@lists.thm("APPEND_ASSOC")])),
            @logic.solve(@int.asm_arith_tac),
          ]),
        ),
      ]),
    ],
  )
  let frag_head_refill = frag_head.then_(frag_refill).hide_vars(fl_state_vars)

  // Fragment 2+3: LL root lookup (`tok_ops[16:36]`) + literal `If` (`tok_ops[36:40]`)
  let lit_if_idx = 39
  assert_eq(@logic.head_name(tok_ops[lit_if_idx]), "If")
  let lit_cmp_idx = 36
  let ll_hit_fact = with_ar(
    @quote.q(
      (
        #|ar_v && 1 <= val(s_w_v) && val(s_w_v) <= 9 && val(s_sym_v) < LENGTH(ll) &&
        #|(∀ z : List[Word[8]],
        #|  decode_symbol(APPEND(APPEND(base,input),z),q1,ll,15) == (val(s_sym_v),q1+val(s_w_v)))
      ),
    ),
  )
  let lh_v = @kernel.mk_var("lh_v", @kernel.bool_ty)
  let with_lh = (q : @quote.Quote) => {
    @kernel.vsubst(
      @list.List([(ll_hit_fact, lh_v)]),
      elab_sc_ex(q, [lh_v]),
    )
  }
  let after_lit_fact = with_lh(@quote.q("lh_v && 256 <= val(s_sym_v)"))
  let after_lit = fl_ex(after_lit_fact)

  let ll_ent_e = @quote.elab_term(
    @quote.q(
      "(word(le_bits(llroot,8*val(word_jshl(word_and(bitbuf,word(511)),word(1))),16)) : Word[32])",
    ),
    ctx~,
  )
  let ll_ent_v = src_word_var("ll_ent_v")
  let ll_w_e = @kernel.vsubst(
    @list.List([(ll_ent_e, ll_ent_v)]),
    @quote.elab_term(@quote.q("word_and(ll_ent_v,word(15))"), ctx=[ll_ent_v]),
  )
  let ll_sym_e = @kernel.vsubst(
    @list.List([(ll_ent_e, ll_ent_v)]),
    @quote.elab_term(@quote.q("word_jushr(ll_ent_v,word(4))"), ctx=[ll_ent_v]),
  )
  let mul16_rw = @logic.arith_q(@quote.q("∀ x : Num, 8*(2*x) == 16*x"))
  let nz_32768 = @logic.arith_q(@quote.q("!(32768 == 0)"))
  let nz_8 = @logic.arith_q(@quote.q("!(8 == 0)"))

  let frag_ll = src_fragment(
    "sd_fl_source_ll_lookup",
    rp,
    fl_view(std_locs, after_refill_fact),
    tok_ops[refill_if_idx + 1:lit_cmp_idx].to_owned(),
    fl_ex(ll_hit_fact),
    tok_ls_tm,
    rules=fl_rules,
    rws=fl_rws,
    vcs=[
      // VC 1: `sd_fl_ll_load16` side-condition
      seq([
        src_fact_q(
          "val_add_nowrap",
          [@quote.q("p"), @quote.q("word(2048)")],
          ctx,
          seq([
            rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.asm_arith_tac,
          ]),
        ),
        @tactics.undisch_tac(
          @quote.elab_term(@quote.q("sd_root_valid(llroot,ll,9)"), ctx~),
        ),
        @tactics.disch_then(t => {
          @tactics.strip_assume_tac(
            @simp.pure_once_rewrite_rule(ths([thm("sd_root_valid")]))(t),
          )
        }),
        @proofutil.have_tm(
          @quote.elab_term(
            @quote.q("val(word_and(bitbuf,word(511))) < 512"),
            ctx~,
          ),
          seq([
            rw([thm("sd_fl_and511")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.mp_tac(
              @bool.ispecl(
                @list.List([
                  @proofutil.app("val", [bitbuf]),
                  @proofutil.nat(512),
                ]),
                @arith.thm("DIVISION"),
              ),
            ),
            @int.arith_tac,
          ]),
        ),
        src_fact_q(
          "sd_shl_1",
          [@quote.q("word_and(bitbuf,word(511))")],
          ctx,
          @int.asm_arith_tac,
        ),
        arw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @int.asm_arith_tac,
      ]),
      // VC 2: `BrIf(1)` when `ent == 0`
      fl_exit_vc,
      // VC 3: fall-through into `fl_ex(ll_hit_fact)`
      seq([
        @proofutil.have_tm(
          @quote.elab_term(
            @quote.q("val(word_and(bitbuf,word(511))) < 512"),
            ctx~,
          ),
          seq([
            rw([thm("sd_fl_and511")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.mp_tac(
              @bool.ispecl(
                @list.List([
                  @proofutil.app("val", [bitbuf]),
                  @proofutil.nat(512),
                ]),
                @arith.thm("DIVISION"),
              ),
            ),
            @int.arith_tac,
          ]),
        ),
        src_fact_q(
          "sd_shl_1",
          [@quote.q("word_and(bitbuf,word(511))")],
          ctx,
          @int.asm_arith_tac,
        ),
        @tactics.undisch_tac(
          @quote.elab_term(@quote.q("sd_root_valid(llroot,ll,9)"), ctx~),
        ),
        @tactics.disch_then(t => {
          @tactics.strip_assume_tac(
            @simp.pure_once_rewrite_rule(ths([thm("sd_root_valid")]))(t),
          )
        }),
        @tactics.first_x_assum(t => {
          guard @basics.is_forall(@kernel.concl(t)) else {
            return @tactics.no_tac
          }
          @tactics.mp_tac(
            @bool.spec(
              @quote.elab_term(
                @quote.q("val(word_and(bitbuf,word(511)))"),
                ctx~,
              ),
              t,
            ),
          )
        }),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        arw([mul16_rw]),
        @tactics.disch_tac,
        @tactics.mp_tac(
          @proofutil.at_q(
            "le_bits_bound",
            [
              @quote.q("16"),
              @quote.q("llroot"),
              @quote.q("16*val(word_and(bitbuf,word(511)))"),
            ],
            ctx~,
          ),
        ),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @tactics.disch_tac,
        @proofutil.have_tm(
          @quote.elab_term(
            @quote.q(
              "MOD(le_bits(llroot,16*val(word_and(bitbuf,word(511))),16),4294967296) == le_bits(llroot,16*val(word_and(bitbuf,word(511))),16)",
            ),
            ctx~,
          ),
          seq([@tactics.match_mp_tac(@arith.thm("MOD_LT")), @int.asm_arith_tac]),
        ),
        @proofutil.have_tm(
          @quote.elab_term(
            @quote.q(
              "!(le_bits(llroot,16*val(word_and(bitbuf,word(511))),16) == 0)",
            ),
            ctx~,
          ),
          seq([
            @tactics.first_x_assum(t => {
              guard @basics.is_neg(@kernel.concl(t)) &&
                @logic.show(@kernel.concl(t)).contains("le_bits") else {
                return @tactics.no_tac
              }
              @tactics.mp_tac(t)
            }),
            arw([
              mul16_rw,
              @arith.thm("ADD_CLAUSES"),
              @equal.gsym(@words.thm("VAL_EQ")),
              @words.thm("VAL_WORD"),
              @words.thm("VAL_WORD_0"),
              @words.thm("DIMINDEX_32"),
            ]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            arw([]),
          ]),
        ),
        @proofutil.have_tm(
          @kernel.vsubst(
            @list.List([(ll_ent_e, ll_ent_v)]),
            @quote.elab_term(
              @quote.q(
                (
                  #|val(word_and(ll_ent_v,word(15))) == MOD(le_bits(llroot,16*val(word_and(bitbuf,word(511))),16),16) &&
                  #|val(word_jushr(ll_ent_v,word(4))) == DIV(le_bits(llroot,16*val(word_and(bitbuf,word(511))),16),16)
                ),
              ),
              ctx=ctx + [ll_ent_v],
            ),
          ),
          seq([
            arw([
              mul16_rw,
              thm("sd_fl_and15"),
              @words.thm("word_jushr"),
              @words.thm("VAL_WORD_USHR"),
              @words.thm("VAL_WORD"),
              @words.thm("DIMINDEX_32"),
            ]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            arw([]),
          ]),
        ),
        @tactics.first_x_assum(t => {
          guard @basics.is_disj(@kernel.concl(t)) else { return @tactics.no_tac }
          @tactics.thenl(
            @tactics.disj_cases_tac(t),
            @list.List([@int.asm_arith_tac, @logic.split_conjs()]),
          )
        }),
        @proofutil.have_tm(
          @quote.elab_term(
            @quote.q(
              "val(word_and(bitbuf,word(511))) == le_bits(APPEND(base,input),q1,9)",
            ),
            ctx~,
          ),
          seq([
            rw([thm("sd_fl_and511")]),
            @tactics.mp_tac(
              @proofutil.at_q(
                "sd_le_cut",
                [
                  @quote.q("APPEND(base,input)"),
                  @quote.q("q1"),
                  @quote.q("val(nbits)"),
                  @quote.q("9"),
                ],
                ctx~,
              ),
            ),
            arw([]),
            @int.asm_arith_tac,
          ]),
        ),
        @proofutil.exs_term([
          k,
          q1,
          r1,
          b1,
          sc_with([(0, ll_ent_e), (1, ll_sym_e), (2, ll_w_e)]),
        ]),
        rw([@pair.thm("FST"), @pair.thm("SND"), @arith.thm("ADD_CLAUSES")]),
        @tactics.repeat_tac(@tactics.conj_tac),
        g => {
          if @basics.is_forall(g.1) {
            seq([
              gen,
              src_fact_q(
                "dec_prefix_bits",
                [
                  @quote.q("9"),
                  @quote.q("APPEND(base,input)"),
                  @quote.q("z"),
                  @quote.q("q1"),
                ],
                ctx,
                seq([rw([@lists.thm("LENGTH_APPEND")]), @int.asm_arith_tac]),
              ),
              @tactics.first_assum(t => {
                guard @basics.is_forall(@kernel.concl(t)) &&
                  @logic.show(@kernel.concl(t)).contains("decode_symbol") else {
                  return @tactics.no_tac
                }
                @tactics.mp_tac(
                  @bool.ispecl(
                    @list.List([
                      @quote.elab_term(
                        @quote.q("APPEND(APPEND(base,input),z)"),
                        ctx~,
                      ),
                      q1,
                    ]),
                    t,
                  ),
                )
              }),
              @tactics.thenl(
                @tactics.ants_tac,
                @list.List([
                  seq([arw([@lists.thm("LENGTH_APPEND")]), @int.asm_arith_tac]),
                  seq([@tactics.disch_tac, arw([@lists.thm("APPEND_ASSOC")])]),
                ]),
              ),
            ])(g)
          } else {
            @tactics.first(
              @list.List([
                @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                @logic.solve(arw([@lists.thm("APPEND_ASSOC"), mul16_rw])),
                @logic.solve(@int.asm_arith_tac),
              ]),
            )(g)
          }
        },
      ]),
    ],
  ).hide_vars(fl_state_vars)

  // Literal branch `tok_ops[36..40]`
  let lit_yes_ops = @basics.dest_list(parts(tok_ops[lit_if_idx])[1]).to_array()
  let lit_last = lit_yes_ops.length() - 1
  assert_eq(@logic.head_name(lit_yes_ops[lit_last]), "Br")
  let lit_in_ls = src_labels_term(rp, [after_lit] + tok_ls)
  let lit_cond_tm = elab_sc(@quote.q("wasm_bool(word_ult(s_sym_v,word(256)))"))

  let lit_yes_arm_vc = seq([
    @proofutil.have_tm(
      elab_sc(@quote.q("val(s_sym_v) < 256")),
      seq([
        @tactics.first_x_assum(t => {
          guard @logic.show(@kernel.concl(t)).contains("word_ult") else {
            return @tactics.no_tac
          }
          @tactics.mp_tac(t)
        }),
        rw([
          thm("wasm_bool_zero"),
          thm("val_ult"),
          @words.thm("VAL_WORD"),
          @words.thm("DIMINDEX_32"),
        ]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @int.asm_arith_tac,
      ]),
    ),
    src_fact_tm(
      "sd_fl_shift",
      [
        @quote.elab_term(@quote.q("APPEND(base,input)"), ctx~),
        q1,
        bitbuf,
        @proofutil.app("val", [nbits]),
        s_w,
      ],
      @int.asm_arith_tac,
    ),
    src_fact_tm("sd_ring_advance", [pos], @int.asm_arith_tac),
    src_fact_tm(
      "sd_fl_ring_mod",
      [@proofutil.app("val", [pos])],
      @int.asm_arith_tac,
    ),
    @tactics.assume_tac(
      @bool.conjunct2(
        @bool.mp(
          @bool.ispecl(
            @list.List([
              @quote.elab_term(@quote.q("val(pos)+1"), ctx~),
              @proofutil.nat(32768),
            ]),
            @arith.thm("DIVISION"),
          ),
          nz_32768,
        ),
      ),
    ),
    src_fact_tm("val_sub_nowrap", [nbits, s_w], @int.asm_arith_tac),
    src_fact_tm(
      "val_add_nowrap",
      [out, w1],
      seq([rw([@words.thm("VAL_WORD_1")]), @int.asm_arith_tac]),
    ),
    src_fact_tm(
      "val_add_nowrap",
      [hist, w1],
      seq([rw([@words.thm("VAL_WORD_1")]), @int.asm_arith_tac]),
    ),
    @tactics.rule_assum_tac(
      @simp.rewrite_rule(
        ths([
          thm("wasm_bool_zero"),
          thm("val_ugt"),
          @words.thm("VAL_WORD_1"),
          @words.thm("VAL_WORD"),
          @words.thm("DIMINDEX_32"),
        ]),
      ),
    ),
    @tactics.rule_assum_tac(t => @equal.conv_rule(@calc_num.num_reduce_conv, t)),
    @proofutil.exs_term([
      @proofutil.app("SUC", [k]),
      elab_sc(@quote.q("q1+val(s_w_v)")),
      elab_sc(@quote.q("list_update(r1,val(pos),word_zx(s_sym_v))")),
      elab_sc(@quote.q("list_update(b1,val(out),word_zx(s_sym_v))")),
      sc_var,
    ]),
    @tactics.repeat_tac(@tactics.conj_tac),
    g => {
      if @logic.head_name(g.1) == "sd_fast_trace" {
        seq([
          rw([thm("sd_fast_trace")]),
          @proofutil.exs_term([
            q1,
            @proofutil.app("val", [hist]),
            @proofutil.app("val", [pos]),
            @proofutil.app("val", [out]),
            r1,
            b1,
          ]),
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([
              @tactics.first_assum(t => @tactics.accept_tac(t)),
              seq([
                rw([thm("sd_fast_step")]),
                @proofutil.exs_term([
                  @proofutil.app("val", [s_sym]),
                  @proofutil.app("val", [s_w]),
                ]),
                @tactics.repeat_tac(@tactics.conj_tac),
                g2 => {
                  if @basics.is_disj(g2.1) {
                    seq([
                      @tactics.disj1_tac,
                      rw([@words.thm("WORD_VAL")]),
                      arw([
                        thm("sd_fl_emit1"),
                        @pair.thm("PAIR_EQ"),
                        @words.thm("VAL_WORD_1"),
                        @words.thm("VAL_WORD"),
                        @words.thm("DIMINDEX_32"),
                      ]),
                      @tactics.conv_tac(@calc_num.num_reduce_conv),
                      @tactics.repeat_tac(@tactics.conj_tac),
                      @tactics.try_tac(@class.cond_cases_tac),
                      @int.asm_arith_tac,
                    ])(g2)
                  } else {
                    @tactics.first(
                      @list.List([
                        @logic.solve(
                          @tactics.first_assum(t => @tactics.accept_tac(t)),
                        ),
                        @logic.solve(
                          seq([
                            rw([@lists.thm("LENGTH_APPEND")]),
                            @int.asm_arith_tac,
                          ]),
                        ),
                      ]),
                    )(g2)
                  }
                },
              ]),
            ]),
          ),
        ])(g)
      } else {
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(
              seq([
                arw([
                  thm("ring_next"),
                  thm("length_list_update"),
                  @words.thm("VAL_WORD_1"),
                  @words.thm("VAL_WORD"),
                  @words.thm("DIMINDEX_32"),
                ]),
                @tactics.conv_tac(@calc_num.num_reduce_conv),
                @int.asm_arith_tac,
              ]),
            ),
          ]),
        )(g)
      }
    },
  ])

  let lit_yes_body = src_fragment(
    "sd_fl_source_lit_yes_body",
    rp,
    fl_view(std_locs, with_lh(@quote.q("lh_v && word_ult(s_sym_v,word(256))"))),
    lit_yes_ops[:lit_last].to_owned(),
    loop_back,
    lit_in_ls,
    rules=fl_rules,
    rws=fl_rws,
    vcs=[
      seq([
        src_fact_q("val_add_nowrap", [@quote.q("dst"), @quote.q("off")], ctx, @int.asm_arith_tac),
        @int.asm_arith_tac,
      ]),
      seq([
        src_fact_q(
          "val_add_nowrap",
          [@quote.q("p"), @quote.q("word(8192)")],
          ctx,
          seq([
            rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.asm_arith_tac,
          ]),
        ),
        arw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @int.asm_arith_tac,
      ]),
      lit_yes_arm_vc,
      lit_yes_arm_vc,
    ],
  )
  let lit_yes_br = src_fragment(
    "sd_fl_source_lit_yes_br",
    rp,
    fl_view(std_locs, with_inv(@quote.q("inv_v && val(cap)-val(out) < trank"))),
    lit_yes_ops[lit_last:].to_owned(),
    after_lit,
    lit_in_ls,
    rules=fl_rules,
    rws=fl_rws,
    vcs=[fl_exit_vc],
  ).hide_vars(fl_state_vars)
  let lit_yes = lit_yes_body.then_(lit_yes_br)

  let lit_no = src_fragment(
    "sd_fl_source_lit_no",
    rp,
    fl_view(
      std_locs,
      with_lh(@quote.q("lh_v && !(word_ult(s_sym_v,word(256)))")),
    ),
    [],
    after_lit,
    lit_in_ls,
    rules=fl_rules,
    rws=fl_rws,
    vcs=[
      seq([
        @proofutil.have_tm(
          elab_sc(@quote.q("256 <= val(s_sym_v)")),
          seq([
            @tactics.first_x_assum(t => {
              guard @logic.show(@kernel.concl(t)).contains("word_ult") else {
                return @tactics.no_tac
              }
              @tactics.mp_tac(t)
            }),
            rw([
              thm("val_ult"),
              @words.thm("VAL_WORD"),
              @words.thm("DIMINDEX_32"),
            ]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.asm_arith_tac,
          ]),
        ),
        @proofutil.exs_term([k, q1, r1, b1, sc_var]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(arw([@lists.thm("APPEND_ASSOC")])),
            @logic.solve(@int.asm_arith_tac),
          ]),
        ),
      ]),
    ],
  )
  let (lit_if_pre, lit_br) = src_if_empty(lit_yes, lit_no)
  let frag_lit_cmp = src_fragment(
    "sd_fl_source_lit_cmp",
    rp,
    fl_view(std_locs, ll_hit_fact),
    tok_ops[lit_cmp_idx:lit_if_idx].to_owned(),
    lit_if_pre,
    tok_ls_tm,
    rules=fl_rules,
    rws=fl_rws,
    vcs=[
      seq([
        @tactics.try_tac(@tactics.exists_tac(lit_cond_tm)),
        rw([]),
        @class.cond_cases_tac,
        @tactics.rule_assum_tac(
          @simp.rewrite_rule(ths([thm("wasm_bool_zero")])),
        ),
        arw([thm("st"), @lists.thm("APPEND_ASSOC")]),
      ]),
    ],
  )
  let frag_lit = frag_lit_cmp.then_(lit_br).hide_vars(fl_state_vars)

  // Fragment 4: Match length decode (`tok_ops[40:103]`)
  let dist_start_idx = 103
  assert_true(
    @basics.aconv(
      tok_ops[dist_start_idx - 1],
      @quote.elab_term(@quote.q("Local_set(23)")),
    ),
  )
  assert_true(
    @basics.aconv(
      tok_ops[dist_start_idx],
      @quote.elab_term(@quote.q("Local_get(22)")),
    ),
  )

  let mlen_ok_fact = with_ar(
    @quote.q(
      (
        #|ar_v && val(s_sym_v) < 29 && 1 <= val(s_w_v) && val(s_w_v) <= 9 &&
        #|val(s_lk_v) == EL(val(s_sym_v),len_extra) && val(s_lk_v) <= 5 &&
        #|(∀ z : List[Word[8]],
        #|  decode_symbol(APPEND(APPEND(base,input),z),q1,ll,15) == (257+val(s_sym_v),q1+val(s_w_v))) &&
        #|val(s_mlen_v) == EL(val(s_sym_v),len_base)+le_bits(APPEND(base,input),q1+val(s_w_v),val(s_lk_v)) &&
        #|3 <= val(s_mlen_v) && val(s_mlen_v) <= 258
      ),
    ),
  )
  let after_mlen = fl_ex(mlen_ok_fact)
  let mlen_sym1 = elab_sc(@quote.q("word_sub(s_sym_v,word(257))"))
  let mlen_peek1 = elab_sc(@quote.q("word_jushr(bitbuf,s_w_v)"))
  let mlen_lk1 = elab_sc(
    @quote.q("(word(EL(val(s_sym_v)-257,len_extra)) : Word[32])"),
  )
  let mlen_lb1 = elab_sc(
    @quote.q("(word(EL(val(s_sym_v)-257,len_base)) : Word[32])"),
  )
  let mlen_mask1 = @kernel.vsubst(
    @list.List([(mlen_peek1, s_peek_v), (mlen_lk1, s_lk_v)]),
    @quote.elab_term(
      @quote.q("word_and(s_peek_v,word_sub(word_jshl(word(1),s_lk_v),word(1)))"),
      ctx=[s_peek_v, s_lk_v],
    ),
  )
  let mlen_val1 = @proofutil.app("word_add", [mlen_lb1, mlen_mask1])

  let frag_mlen = src_fragment(
    "sd_fl_source_mlen",
    rp,
    fl_view(std_locs, after_lit_fact),
    tok_ops[lit_if_idx + 1:dist_start_idx].to_owned(),
    after_mlen,
    tok_ls_tm,
    rules=fl_rules,
    rws=fl_rws,
    vcs=[
      fl_exit_vc,
      fl_exit_vc,
      seq([
        @proofutil.have_tm(
          elab_sc(
            @quote.q(
              "257 <= val(s_sym_v) && val(s_sym_v) <= 285 && val(s_sym_v)-257 < 29",
            ),
          ),
          seq([
            @tactics.rule_assum_tac(
              @simp.rewrite_rule(
                ths([
                  thm("wasm_bool_zero"),
                  thm("val_ugt"),
                  @equal.gsym(@words.thm("VAL_EQ")),
                  @words.thm("VAL_WORD"),
                  @words.thm("DIMINDEX_32"),
                ]),
              ),
            ),
            @tactics.rule_assum_tac(t => {
              @equal.conv_rule(@calc_num.num_reduce_conv, t)
            }),
            @int.asm_arith_tac,
          ]),
        ),
        @proofutil.have_tm(
          elab_sc(
            @quote.q(
              "val(word_sub(s_sym_v,word(257))) == val(s_sym_v)-257 && word_sub(s_sym_v,word(257)) == (word(val(s_sym_v)-257) : Word[32])",
            ),
          ),
          seq([
            src_fact_tm(
              "val_sub_nowrap",
              [s_sym, @proofutil.word32(@proofutil.nat(257))],
              seq([
                rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
                @tactics.conv_tac(@calc_num.num_reduce_conv),
                @int.asm_arith_tac,
              ]),
            ),
            @tactics.conj_tac,
            @tactics.first(
              @list.List([
                @logic.solve(
                  seq([
                    arw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
                    @tactics.conv_tac(@calc_num.num_reduce_conv),
                    @int.asm_arith_tac,
                  ]),
                ),
                @logic.solve(
                  seq([
                    rw([
                      @equal.gsym(@words.thm("VAL_EQ")),
                      @words.thm("VAL_WORD"),
                      @words.thm("DIMINDEX_32"),
                    ]),
                    arw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
                    @tactics.conv_tac(@calc_num.num_reduce_conv),
                    @tactics.match_mp_tac(@equal.gsym(@arith.thm("MOD_LT"))),
                    @int.asm_arith_tac,
                  ]),
                ),
              ]),
            ),
          ]),
        ),
        src_fact_tm(
          "sd_fl_src_len_decode",
          [elab_sc(@quote.q("val(s_sym_v)-257"))],
          @int.asm_arith_tac,
        ),
        src_fact_tm(
          "sd_fl_shift",
          [
            @quote.elab_term(@quote.q("APPEND(base,input)"), ctx~),
            q1,
            bitbuf,
            @proofutil.app("val", [nbits]),
            s_w,
          ],
          @int.asm_arith_tac,
        ),
        @proofutil.have_tm(
          elab_sc(
            @quote.q(
              "val((word(EL(val(s_sym_v)-257,len_extra)) : Word[32])) == EL(val(s_sym_v)-257,len_extra)",
            ),
          ),
          seq([
            rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.match_mp_tac(@arith.thm("MOD_LT")),
            @int.asm_arith_tac,
          ]),
        ),
        src_fact_tm(
          "sd_fl_mask_bits",
          [
            @quote.elab_term(@quote.q("APPEND(base,input)"), ctx~),
            elab_sc(@quote.q("q1+val(s_w_v)")),
            mlen_peek1,
            elab_sc(@quote.q("val(nbits)-val(s_w_v)")),
            mlen_lk1,
          ],
          @int.asm_arith_tac,
        ),
        @tactics.mp_tac(
          @proofutil.at_term(
            "le_bits_bound",
            [
              elab_sc(@quote.q("EL(val(s_sym_v)-257,len_extra)")),
              @quote.elab_term(@quote.q("APPEND(base,input)"), ctx~),
              elab_sc(@quote.q("q1+val(s_w_v)")),
            ],
          ),
        ),
        @tactics.disch_tac,
        @proofutil.have_tm(
          elab_sc(
            @quote.q(
              "val((word(EL(val(s_sym_v)-257,len_base)) : Word[32])) == EL(val(s_sym_v)-257,len_base)",
            ),
          ),
          seq([
            rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.match_mp_tac(@arith.thm("MOD_LT")),
            @int.asm_arith_tac,
          ]),
        ),
        src_fact_tm(
          "val_add_nowrap",
          [mlen_lb1, mlen_mask1],
          seq([arw([]), @int.asm_arith_tac]),
        ),
        @proofutil.exs_term([
          k,
          q1,
          r1,
          b1,
          sc_with([
            (1, mlen_sym1),
            (3, mlen_val1),
            (5, mlen_lk1),
            (9, mlen_peek1),
          ]),
        ]),
        rw([@pair.thm("FST"), @pair.thm("SND")]),
        @tactics.repeat_tac(@tactics.conj_tac),
        g => {
          if @basics.is_forall(g.1) {
            seq([
              gen,
              @tactics.first_assum(t => {
                guard @basics.is_forall(@kernel.concl(t)) &&
                  @logic.show(@kernel.concl(t)).contains("decode_symbol") else {
                  return @tactics.no_tac
                }
                @tactics.mp_tac(@bool.spec(z_var, t))
              }),
              arw([@lists.thm("APPEND_ASSOC"), @pair.thm("PAIR_EQ")]),
              @int.asm_arith_tac,
            ])(g)
          } else {
            @tactics.first(
              @list.List([
                @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                @logic.solve(arw([@lists.thm("APPEND_ASSOC")])),
                @logic.solve(
                  seq([
                    arw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
                    @tactics.conv_tac(@calc_num.num_reduce_conv),
                    @int.asm_arith_tac,
                  ]),
                ),
                @logic.solve(@int.asm_arith_tac),
              ]),
            )(g)
          }
        },
      ]),
    ],
  ).hide_vars(fl_state_vars)

  // Fragment 5: 32-bit peek + distance root lookup + distance decode (`tok_ops[103:198]`)
  let commit_start_idx = 198
  assert_eq(@logic.head_name(tok_ops[commit_start_idx - 1]), "Br_if")
  assert_true(
    @basics.aconv(
      tok_ops[commit_start_idx],
      @quote.elab_term(@quote.q("Local_get(22)")),
    ),
  )

  let match_ok_fact = with_ar(
    @quote.q(
      (
        #|ar_v && val(s_sym_v) < 29 && 1 <= val(s_w_v) && val(s_w_v) <= 14 &&
        #|val(s_lk_v) == EL(val(s_sym_v),len_extra) && val(s_lk_v) <= 5 &&
        #|val(s_lk_v) <= val(s_w_v) && 1 <= val(s_w_v)-val(s_lk_v) && val(s_w_v)-val(s_lk_v) <= 9 &&
        #|(∀ z : List[Word[8]],
        #|  decode_symbol(APPEND(APPEND(base,input),z),q1,ll,15) == (257+val(s_sym_v),q1+(val(s_w_v)-val(s_lk_v)))) &&
        #|val(s_mlen_v) == EL(val(s_sym_v),len_base)+le_bits(APPEND(base,input),q1+(val(s_w_v)-val(s_lk_v)),val(s_lk_v)) &&
        #|3 <= val(s_mlen_v) && val(s_mlen_v) <= 258 &&
        #|val(s_nextw_v) == le_bits(input,8*val(used),32) &&
        #|val(s_dsym_v) < 30 && 1 <= val(s_d_v) && val(s_d_v) <= 6 &&
        #|(∀ z : List[Word[8]],
        #|  decode_symbol(APPEND(APPEND(base,input),z),q1+val(s_w_v),dd,15) == (val(s_dsym_v),q1+val(s_w_v)+val(s_d_v))) &&
        #|val(s_dk_v) == EL(val(s_dsym_v),dist_extra) && val(s_dk_v) <= 13 &&
        #|val(s_mdist_v) == EL(val(s_dsym_v),dist_base)+le_bits(APPEND(base,input),q1+val(s_w_v)+val(s_d_v),val(s_dk_v)) &&
        #|1 <= val(s_mdist_v) && val(s_mdist_v) <= val(hist) && val(s_mdist_v) <= val(c44)
      ),
    ),
  )
  let after_match_dec = fl_ex(match_ok_fact)

  let d_nextw1 = @quote.elab_term(
    @quote.q("(word(sd_at(input,val(used))) : Word[32])"),
    ctx~,
  )
  let d_w1 = elab_sc(@quote.q("word_add(s_w_v,s_lk_v)"))
  let d_remb1 = @proofutil.app("word_sub", [nbits, d_w1])
  let d_peek1 = @kernel.vsubst(
    @list.List([(d_nextw1, s_nextw_v), (d_w1, s_w_v)]),
    @quote.elab_term(
      @quote.q("word_or(word_jushr(bitbuf,s_w_v),word_jshl(s_nextw_v,word_sub(nbits,s_w_v)))"),
      ctx=ctx,
    ),
  )
  let d_ent1 = @kernel.vsubst(
    @list.List([(d_peek1, s_peek_v)]),
    @quote.elab_term(
      @quote.q("(word(le_bits(droot,8*val(word_jshl(word_and(s_peek_v,word(63)),word(1))),16)) : Word[32])"),
      ctx~,
    ),
  )
  let d_dsym1 = @kernel.vsubst(
    @list.List([(d_ent1, s_ent_v)]),
    @quote.elab_term(@quote.q("word_jushr(s_ent_v,word(4))"), ctx~),
  )
  let d_d1 = @kernel.vsubst(
    @list.List([(d_ent1, s_ent_v)]),
    @quote.elab_term(@quote.q("word_and(s_ent_v,word(15))"), ctx~),
  )
  let d_peek2 = @proofutil.app("word_jushr", [d_peek1, d_d1])
  let d_dk1 = @kernel.vsubst(
    @list.List([(d_dsym1, s_dsym_v)]),
    @quote.elab_term(
      @quote.q("(word(EL(val(s_dsym_v),dist_extra)) : Word[32])"),
      ctx~,
    ),
  )
  let d_db1 = @kernel.vsubst(
    @list.List([(d_dsym1, s_dsym_v)]),
    @quote.elab_term(
      @quote.q("(word(EL(val(s_dsym_v),dist_base)) : Word[32])"),
      ctx~,
    ),
  )
  let d_mask1 = @kernel.vsubst(
    @list.List([(d_peek2, s_peek_v), (d_dk1, s_dk_v)]),
    @quote.elab_term(
      @quote.q("word_and(s_peek_v,word_sub(word_jshl(word(1),s_dk_v),word(1)))"),
      ctx~,
    ),
  )
  let d_mdist1 = @proofutil.app("word_add", [d_db1, d_mask1])
  let elab_d = (q : @quote.Quote) => {
    @kernel.vsubst(
      @list.List([
        (d_nextw1, s_nextw_v),
        (d_w1, s_w_v),
        (d_peek1, s_peek_v),
        (d_ent1, s_ent_v),
        (d_dsym1, s_dsym_v),
        (d_d1, s_d_v),
        (d_dk1, s_dk_v),
        (d_mdist1, s_mdist_v),
      ]),
      @quote.elab_term(q, ctx~),
    )
  }

  let frag_dist = src_fragment(
    "sd_fl_source_dist",
    rp,
    fl_view(std_locs, mlen_ok_fact),
    tok_ops[dist_start_idx:commit_start_idx].to_owned(),
    after_match_dec,
    tok_ls_tm,
    rules=fl_rules,
    rws=fl_rws,
    vcs=[
      // VC 1: `sd_table_load32` side-condition on `input`
      seq([
        src_fact_q("val_add_nowrap", [@quote.q("src"), @quote.q("i")], ctx, @int.asm_arith_tac),
        @int.asm_arith_tac,
      ]),
      // VC 2: `sd_fl_dd_load16` side-condition
      seq([
        src_fact_q(
          "val_add_nowrap",
          [@quote.q("p"), @quote.q("word(3072)")],
          ctx,
          seq([
            rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.asm_arith_tac,
          ]),
        ),
        @tactics.undisch_tac(
          @quote.elab_term(@quote.q("sd_root_valid(droot,dd,6)"), ctx~),
        ),
        @tactics.disch_then(t => {
          @tactics.strip_assume_tac(
            @simp.pure_once_rewrite_rule(ths([thm("sd_root_valid")]))(t),
          )
        }),
        @proofutil.have_tm(
          elab_d(@quote.q("val(word_and(s_peek_v,word(63))) < 64")),
          seq([
            rw([thm("sd_fl_and63")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.mp_tac(
              @bool.ispecl(
                @list.List([
                  @proofutil.app("val", [d_peek1]),
                  @proofutil.nat(64),
                ]),
                @arith.thm("DIVISION"),
              ),
            ),
            @int.arith_tac,
          ]),
        ),
        src_fact_tm(
          "sd_shl_1",
          [elab_d(@quote.q("word_and(s_peek_v,word(63))"))],
          @int.asm_arith_tac,
        ),
        arw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @int.asm_arith_tac,
      ]),
      // VC 3..6: 4 `BrIf(1)` exits (`ent == 0`, `dsym >= 30`, `mdist > hist`, `mdist > c44`)
      fl_exit_vc,
      fl_exit_vc,
      fl_exit_vc,
      fl_exit_vc,
      // VC 7: fall-through into `after_match_dec`
      seq([
        @tactics.rule_assum_tac(
          @simp.rewrite_rule(ths([@arith.thm("ADD_CLAUSES")])),
        ),
        src_fact_tm("val_add_nowrap", [s_w, s_lk], @int.asm_arith_tac),
        @proofutil.have_tm(
          elab_d(@quote.q("val(s_nextw_v) == le_bits(input,8*val(used),32)")),
          seq([
            rw([
              thm("sd_at"),
              @words.thm("VAL_WORD"),
              @words.thm("DIMINDEX_32"),
            ]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.match_mp_tac(@arith.thm("MOD_LT")),
            @tactics.mp_tac(
              @proofutil.at_q(
                "le_bits_bound",
                [@quote.q("32"), @quote.q("input"), @quote.q("8*val(used)")],
                ctx~,
              ),
            ),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.asm_arith_tac,
          ]),
        ),
        src_fact_tm(
          "sd_fl_src_peek32",
          [base, input, q1, bitbuf, nbits, d_w1, used, d_nextw1],
          @int.asm_arith_tac,
        ),
        @proofutil.have_tm(
          elab_d(@quote.q("val(word_and(s_peek_v,word(63))) < 64")),
          seq([
            rw([thm("sd_fl_and63")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.mp_tac(
              @bool.ispecl(
                @list.List([
                  @proofutil.app("val", [d_peek1]),
                  @proofutil.nat(64),
                ]),
                @arith.thm("DIVISION"),
              ),
            ),
            @int.arith_tac,
          ]),
        ),
        src_fact_tm(
          "sd_shl_1",
          [elab_d(@quote.q("word_and(s_peek_v,word(63))"))],
          @int.asm_arith_tac,
        ),
        @tactics.undisch_tac(
          @quote.elab_term(@quote.q("sd_root_valid(droot,dd,6)"), ctx~),
        ),
        @tactics.disch_then(t => {
          @tactics.strip_assume_tac(
            @simp.pure_once_rewrite_rule(ths([thm("sd_root_valid")]))(t),
          )
        }),
        @tactics.first_x_assum(t => {
          guard @basics.is_forall(@kernel.concl(t)) &&
            @logic.show(@kernel.concl(t)).contains("droot") else {
            return @tactics.no_tac
          }
          @tactics.mp_tac(
            @bool.spec(elab_d(@quote.q("val(word_and(s_peek_v,word(63)))")), t),
          )
        }),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            seq([@tactics.conv_tac(@calc_num.num_reduce_conv), @int.asm_arith_tac]),
            @tactics.disch_tac,
          ]),
        ),
        @tactics.mp_tac(
          @proofutil.at_term(
            "le_bits_bound",
            [
              @proofutil.nat(16),
              droot,
              elab_d(@quote.q("16*val(word_and(s_peek_v,word(63)))")),
            ],
          ),
        ),
        @tactics.disch_then(t => {
          @tactics.assume_tac(@equal.conv_rule(@calc_num.num_reduce_conv, t))
        }),
        @proofutil.have_tm(
          elab_d(
            @quote.q(
              "MOD(le_bits(droot,16*val(word_and(s_peek_v,word(63))),16),4294967296) == le_bits(droot,16*val(word_and(s_peek_v,word(63))),16)",
            ),
          ),
          seq([@tactics.match_mp_tac(@arith.thm("MOD_LT")), @int.asm_arith_tac]),
        ),
        @proofutil.have_tm(
          elab_d(
            @quote.q(
              "!(le_bits(droot,16*val(word_and(s_peek_v,word(63))),16) == 0)",
            ),
          ),
          seq([
            @tactics.first_x_assum(t => {
              let c = @kernel.concl(t)
              guard @basics.is_neg(c) &&
                @basics.is_eq(@basics.dest_neg(c)) &&
                @logic.show(c).contains("droot") else {
                return @tactics.no_tac
              }
              @tactics.mp_tac(t)
            }),
            arw([
              mul16_rw,
              @arith.thm("ADD_CLAUSES"),
              @equal.gsym(@words.thm("VAL_EQ")),
              @words.thm("VAL_WORD"),
              @words.thm("VAL_WORD_0"),
              @words.thm("DIMINDEX_32"),
            ]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            arw([]),
          ]),
        ),
        @tactics.first_x_assum(t => {
          guard @basics.is_disj(@kernel.concl(t)) else { return @tactics.no_tac }
          @tactics.thenl(
            @tactics.disj_cases_tac(t),
            @list.List([@int.asm_arith_tac, @logic.split_conjs()]),
          )
        }),
        @proofutil.have_tm(
          elab_d(
            @quote.q(
              "val(s_d_v) == MOD(le_bits(droot,16*val(word_and(s_peek_v,word(63))),16),16)",
            ),
          ),
          seq([
            arw([
              mul16_rw,
              thm("sd_fl_and15"),
              @words.thm("VAL_WORD"),
              @words.thm("DIMINDEX_32"),
            ]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            arw([]),
          ]),
        ),
        @proofutil.have_tm(
          elab_d(
            @quote.q(
              "val(s_dsym_v) == DIV(le_bits(droot,16*val(word_and(s_peek_v,word(63))),16),16)",
            ),
          ),
          @logic.solve(
            seq([
              @tactics.conv_tac(
                @equal.land_conv(
                  @equal.rand_conv(@simp.rewr_conv(@words.thm("word_jushr"))),
                ),
              ),
              arw([
                mul16_rw,
                @words.thm("VAL_WORD_USHR"),
                @words.thm("VAL_WORD"),
                @words.thm("DIMINDEX_32"),
              ]),
              @tactics.conv_tac(@calc_num.num_reduce_conv),
              arw([]),
            ]),
          ),
        ),
        @proofutil.have_tm(
          elab_d(@quote.q("val(s_dsym_v) < 30")),
          seq([
            @tactics.first_x_assum(t => {
              let c = @kernel.concl(t)
              guard @basics.is_neg(c) &&
                @logic.head_name(@basics.dest_neg(c)) == "word_uge" else {
                return @tactics.no_tac
              }
              @tactics.mp_tac(t)
            }),
            arw([
              thm("val_uge"),
              @arith.thm("ADD_CLAUSES"),
              @words.thm("VAL_WORD"),
              @words.thm("DIMINDEX_32"),
            ]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.asm_arith_tac,
          ]),
        ),
        @tactics.mp_tac(
          @proofutil.at_term(
            "sd_fl_src_dist_decode",
            [@proofutil.app("val", [d_dsym1])],
          ),
        ),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            @int.asm_arith_tac,
            @tactics.disch_then(t => {
              let t1 = @simp.rewrite_rule(
                ths([@words.thm("WORD_VAL"), @arith.thm("ADD_CLAUSES")]),
              )(t)
              let fs = sd_fields(t1)
              let (eq_dk, eq_db) = (fs[0], fs[1])
              seq([
                @tactics.rule_assum_tac(@simp.pure_rewrite_rule(ths([eq_dk]))),
                @tactics.rule_assum_tac(@simp.pure_rewrite_rule(ths([eq_db]))),
                @simp.pure_rewrite_tac(ths([eq_dk])),
                @simp.pure_rewrite_tac(ths([eq_db])),
                @tactics.map_every(f => @tactics.assume_tac(f), @list.List(fs)),
              ])
            }),
          ]),
        ),
        src_fact_tm(
          "sd_fl_shift",
          [
            @quote.elab_term(@quote.q("APPEND(base,input)"), ctx~),
            elab_d(@quote.q("q1+val(s_w_v)")),
            d_peek1,
            @proofutil.nat(32),
            d_d1,
          ],
          @int.asm_arith_tac,
        ),
        @proofutil.have_tm(
          elab_d(@quote.q("val(s_dk_v) == EL(val(s_dsym_v),dist_extra)")),
          seq([
            rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.match_mp_tac(@arith.thm("MOD_LT")),
            @int.asm_arith_tac,
          ]),
        ),
        @proofutil.have_tm(
          @kernel.vsubst(
            @list.List([(d_db1, s_mdist_v), (d_dsym1, s_dsym_v)]),
            @quote.elab_term(
              @quote.q("val(s_mdist_v) == EL(val(s_dsym_v),dist_base)"),
              ctx~,
            ),
          ),
          seq([
            rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.match_mp_tac(@arith.thm("MOD_LT")),
            @int.asm_arith_tac,
          ]),
        ),
        src_fact_tm(
          "sd_fl_mask_bits",
          [
            @quote.elab_term(@quote.q("APPEND(base,input)"), ctx~),
            elab_d(@quote.q("q1+val(s_w_v)+val(s_d_v)")),
            d_peek2,
            elab_d(@quote.q("32-val(s_d_v)")),
            d_dk1,
          ],
          @int.asm_arith_tac,
        ),
        @proofutil.have_tm(
          elab_d(
            @quote.q(
              "le_bits(APPEND(base,input),q1+val(s_w_v)+val(s_d_v),val(s_dk_v)) < EXP(2,EL(val(s_dsym_v),dist_extra))",
            ),
          ),
          seq([
            @tactics.undisch_tac(
              elab_d(@quote.q("val(s_dk_v) == EL(val(s_dsym_v),dist_extra)")),
            ),
            @tactics.disch_then(e => {
              seq([
                rw([e]),
                @tactics.mp_tac(
                  @proofutil.at_term(
                    "le_bits_bound",
                    [
                      elab_d(@quote.q("EL(val(s_dsym_v),dist_extra)")),
                      @quote.elab_term(@quote.q("APPEND(base,input)"), ctx~),
                      elab_d(@quote.q("q1+val(s_w_v)+val(s_d_v)")),
                    ],
                  ),
                ),
                @int.arith_tac,
              ])
            }),
          ]),
        ),
        src_fact_tm("val_add_nowrap", [d_db1, d_mask1], @int.asm_arith_tac),
        @proofutil.have_tm(
          elab_d(
            @quote.q(
              "val(s_mdist_v) <= val(hist) && val(s_mdist_v) <= val(c44)",
            ),
          ),
          seq([
            @tactics.first_x_assum(t => {
              let c = @kernel.concl(t)
              guard @basics.is_neg(c) &&
                @logic.head_name(@basics.dest_neg(c)) == "word_ugt" &&
                @basics.aconv(@kernel.rand(@basics.dest_neg(c)), hist) else {
                return @tactics.no_tac
              }
              @tactics.mp_tac(t)
            }),
            @tactics.first_x_assum(t => {
              let c = @kernel.concl(t)
              guard @basics.is_neg(c) &&
                @logic.head_name(@basics.dest_neg(c)) == "word_ugt" &&
                @basics.aconv(@kernel.rand(@basics.dest_neg(c)), c44) else {
                return @tactics.no_tac
              }
              @tactics.mp_tac(t)
            }),
            rw([thm("val_ugt")]),
            @int.arith_tac,
          ]),
        ),
        @proofutil.have_tm(
          elab_d(
            @quote.q(
              "val(word_and(s_peek_v,word(63))) == le_bits(APPEND(base,input),q1+val(s_w_v),6)",
            ),
          ),
          seq([
            rw([thm("sd_fl_and63")]),
            @tactics.mp_tac(
              @proofutil.at_term(
                "sd_le_cut",
                [
                  @quote.elab_term(@quote.q("APPEND(base,input)"), ctx~),
                  elab_d(@quote.q("q1+val(s_w_v)")),
                  @proofutil.nat(32),
                  @proofutil.nat(6),
                ],
              ),
            ),
            arw([]),
            @int.asm_arith_tac,
          ]),
        ),
        @proofutil.exs_term([
          k,
          q1,
          r1,
          b1,
          sc_with([
            (0, d_ent1),
            (2, d_w1),
            (4, d_mdist1),
            (6, d_dk1),
            (7, d_dsym1),
            (8, d_d1),
            (9, d_peek2),
            (10, d_nextw1),
            (11, d_remb1),
          ]),
        ]),
        rw([@pair.thm("FST"), @pair.thm("SND"), @arith.thm("ADD_CLAUSES")]),
        @tactics.repeat_tac(@tactics.conj_tac),
        g => {
          if @basics.is_forall(g.1) {
            if @logic.show(g.1).contains("ll") {
              seq([
                gen,
                @tactics.first_assum(t => {
                  guard @basics.is_forall(@kernel.concl(t)) &&
                    @logic.show(@kernel.concl(t)).contains("ll") else {
                    return @tactics.no_tac
                  }
                  @tactics.mp_tac(@bool.spec(z_var, t))
                }),
                arw([
                  @lists.thm("APPEND_ASSOC"),
                  @pair.thm("PAIR_EQ"),
                  @arith.thm("ADD_SUB"),
                ]),
                @int.asm_arith_tac,
              ])(g)
            } else {
              seq([
                gen,
                src_fact_tm(
                  "dec_prefix_bits",
                  [
                    @proofutil.nat(6),
                    @quote.elab_term(@quote.q("APPEND(base,input)"), ctx~),
                    z_var,
                    elab_d(@quote.q("q1+val(s_w_v)")),
                  ],
                  seq([rw([@lists.thm("LENGTH_APPEND")]), @int.asm_arith_tac]),
                ),
                @tactics.first_assum(t => {
                  guard @basics.is_forall(@kernel.concl(t)) &&
                    @logic.show(@kernel.concl(t)).contains("dd") else {
                    return @tactics.no_tac
                  }
                  @tactics.mp_tac(
                    @bool.ispecl(
                      @list.List([
                        @quote.elab_term(
                          @quote.q("APPEND(APPEND(base,input),z)"),
                          ctx~,
                        ),
                        elab_d(@quote.q("q1+val(s_w_v)")),
                      ]),
                      t,
                    ),
                  )
                }),
                @tactics.thenl(
                  @tactics.ants_tac,
                  @list.List([
                    seq([
                      arw([
                        @lists.thm("APPEND_ASSOC"),
                        @lists.thm("LENGTH_APPEND"),
                      ]),
                      @int.asm_arith_tac,
                    ]),
                    seq([
                      arw([@lists.thm("APPEND_ASSOC"), @pair.thm("PAIR_EQ")]),
                      @int.asm_arith_tac,
                    ]),
                  ]),
                ),
              ])(g)
            }
          } else {
            @tactics.first(
              @list.List([
                @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                @logic.solve(
                  arw([
                    @lists.thm("APPEND_ASSOC"),
                    mul16_rw,
                    @arith.thm("ADD_SUB"),
                  ]),
                ),
                @logic.solve(@int.asm_arith_tac),
              ]),
            )(g)
          }
        },
      ]),
    ],
  ).hide_vars(fl_state_vars)

  // Fragment 6: Commit bitbuf consumption (`tok_ops[198:208]`, ends right at `commit_if`)
  let commit_if_idx = 207
  assert_eq(@logic.head_name(tok_ops[commit_if_idx]), "If")
  let after_commit_fact = elab_sc(
    @quote.q(
      (
        #|val(used) <= val(n) && val(c4) <= val(out) && val(out)+258 <= val(cap) &&
        #|val(cap)-val(out) == trank && val(nbits) <= 31 && val(hist) <= 32768 && val(pos) < 32768 &&
        #|val(s_sym_v) < 29 && 1 <= val(s_w_v) && val(s_w_v) <= 14 &&
        #|val(s_lk_v) == EL(val(s_sym_v),len_extra) && val(s_lk_v) <= 5 &&
        #|val(s_lk_v) <= val(s_w_v) && 1 <= val(s_w_v)-val(s_lk_v) && val(s_w_v)-val(s_lk_v) <= 9 &&
        #|(∀ z : List[Word[8]],
        #|  decode_symbol(APPEND(APPEND(base,input),z),q1,ll,15) == (257+val(s_sym_v),q1+(val(s_w_v)-val(s_lk_v)))) &&
        #|val(s_mlen_v) == EL(val(s_sym_v),len_base)+le_bits(APPEND(base,input),q1+(val(s_w_v)-val(s_lk_v)),val(s_lk_v)) &&
        #|3 <= val(s_mlen_v) && val(s_mlen_v) <= 258 &&
        #|val(s_dsym_v) < 30 && 1 <= val(s_d_v) && val(s_d_v) <= 6 &&
        #|(∀ z : List[Word[8]],
        #|  decode_symbol(APPEND(APPEND(base,input),z),q1+val(s_w_v),dd,15) == (val(s_dsym_v),q1+val(s_w_v)+val(s_d_v))) &&
        #|val(s_dk_v) == EL(val(s_dsym_v),dist_extra) && val(s_dk_v) <= 13 &&
        #|val(s_mdist_v) == EL(val(s_dsym_v),dist_base)+le_bits(APPEND(base,input),q1+val(s_w_v)+val(s_d_v),val(s_dk_v)) &&
        #|1 <= val(s_mdist_v) && val(s_mdist_v) <= val(hist) && val(s_mdist_v) <= val(c44) &&
        #|(q1+val(s_w_v)+val(s_d_v)+val(s_dk_v))+val(nbits) == 8*(LENGTH(base)+val(used)) &&
        #|val(bitbuf) == le_bits(APPEND(base,input),q1+val(s_w_v)+val(s_d_v)+val(s_dk_v),val(nbits)) &&
        #|LENGTH(r1) == 32768 && LENGTH(b1) == val(cap) &&
        #|sd_fast_trace(k,ll,dd,APPEND(base,input),val(c44),q0,val(c56),val(c60),val(c4),ring,buf,q1,val(hist),val(pos),val(out),r1,b1)
      ),
    ),
  )
  let after_commit = fl_ex(after_commit_fact)
  let ac_v = @kernel.mk_var("ac_v", @kernel.bool_ty)
  let with_ac = (q : @quote.Quote) => {
    @kernel.vsubst(
      @list.List([(after_commit_fact, ac_v)]),
      elab_sc_ex(q, [ac_v]),
    )
  }

  let commit_d_dk = elab_sc(@quote.q("word_add(s_d_v,s_dk_v)"))
  let commit_tot = elab_sc(@quote.q("word_add(s_w_v,word_add(s_d_v,s_dk_v))"))
  let commit_sub = @proofutil.app("word_sub", [commit_tot, nbits])
  let fl_forall_tac = @tactics.first(
    @list.List([
      @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
      @logic.solve(arw([@lists.thm("APPEND_ASSOC")])),
    ]),
  )

  let frag_commit = src_fragment(
    "sd_fl_source_commit",
    rp,
    fl_view(std_locs, match_ok_fact),
    tok_ops[commit_start_idx:commit_if_idx + 1].to_owned(),
    after_commit,
    tok_ls_tm,
    rules=fl_rules,
    rws=fl_rws,
    vcs=[
      // VC 1: `tot <= nbits`
      seq([
        src_fact_tm("val_add_nowrap", [s_d_, s_dk], @int.asm_arith_tac),
        src_fact_tm("val_add_nowrap", [s_w, commit_d_dk], @int.asm_arith_tac),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("val_ule")]))),
        src_fact_tm("val_sub_nowrap", [nbits, commit_tot], @int.asm_arith_tac),
        src_fact_tm(
          "sd_fl_shift",
          [
            @quote.elab_term(@quote.q("APPEND(base,input)"), ctx~),
            q1,
            bitbuf,
            @proofutil.app("val", [nbits]),
            commit_tot,
          ],
          @int.asm_arith_tac,
        ),
        @proofutil.exs_term([k, q1, r1, b1, sc_with([(12, commit_tot)])]),
        rw([@pair.thm("FST"), @pair.thm("SND")]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(arw([@lists.thm("APPEND_ASSOC")])),
            @logic.solve(
              seq([
                @proofutil.have_tm(
                  elab_sc(
                    @quote.q(
                      "q1+val(word_add(s_w_v,word_add(s_d_v,s_dk_v))) == q1+val(s_w_v)+val(s_d_v)+val(s_dk_v)",
                    ),
                  ),
                  @int.asm_arith_tac,
                ),
                arw([]),
                @int.asm_arith_tac,
              ]),
            ),
            @logic.solve(@int.asm_arith_tac),
          ]),
        ),
      ]),
      // VC 2: `tot > nbits`
      seq([
        src_fact_tm("val_add_nowrap", [s_d_, s_dk], @int.asm_arith_tac),
        src_fact_tm("val_add_nowrap", [s_w, commit_d_dk], @int.asm_arith_tac),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("val_ule")]))),
        src_fact_tm("val_sub_nowrap", [commit_tot, nbits], @int.asm_arith_tac),
        src_fact_tm(
          "val_sub_nowrap",
          [@proofutil.word32(@proofutil.nat(32)), commit_sub],
          seq([
            rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.asm_arith_tac,
          ]),
        ),
        src_fact_tm(
          "val_add_nowrap",
          [used, @proofutil.word32(@proofutil.nat(4))],
          seq([
            rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.asm_arith_tac,
          ]),
        ),
        @tactics.rule_assum_tac(
          @simp.rewrite_rule(
            ths([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
          ),
        ),
        @tactics.rule_assum_tac(t => {
          @equal.conv_rule(@calc_num.num_reduce_conv, t)
        }),
        @proofutil.have_tm(
          elab_sc(
            @quote.q(
              "val(s_nextw_v) == le_bits(APPEND(base,input),q1+val(nbits),32)",
            ),
          ),
          arw([
            @arith.thm("LEFT_ADD_DISTRIB"),
            @proofutil.at_q(
              "dec_shift_bits",
              [
                @quote.q("32"),
                @quote.q("base"),
                @quote.q("input"),
                @quote.q("8*val(used)"),
              ],
              ctx~,
            ),
          ]),
        ),
        src_fact_tm(
          "sd_fl_shift",
          [
            @quote.elab_term(@quote.q("APPEND(base,input)"), ctx~),
            @quote.elab_term(@quote.q("q1+val(nbits)"), ctx~),
            s_nextw,
            @proofutil.nat(32),
            commit_sub,
          ],
          @int.asm_arith_tac,
        ),
        @proofutil.exs_term([k, q1, r1, b1, sc_with([(12, commit_sub)])]),
        rw([@pair.thm("FST"), @pair.thm("SND")]),
        @tactics.repeat_tac(@tactics.conj_tac),
        g => {
          if @basics.is_forall(g.1) {
            fl_forall_tac(g)
          } else {
            @tactics.first(
              @list.List([
                @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                @logic.solve(arw([@lists.thm("APPEND_ASSOC")])),
                @logic.solve(
                  seq([
                    @proofutil.have_tm(
                      elab_sc(
                        @quote.q(
                          "q1+val(nbits)+val(word_sub(word_add(s_w_v,word_add(s_d_v,s_dk_v)),nbits)) == q1+val(s_w_v)+val(s_d_v)+val(s_dk_v)",
                        ),
                      ),
                      @int.asm_arith_tac,
                    ),
                    arw([]),
                    @int.asm_arith_tac,
                  ]),
                ),
                @logic.solve(@int.asm_arith_tac),
              ]),
            )(g)
          }
        },
      ]),
    ],
  ).hide_vars(fl_state_vars)

  // Fragment 7: Match emit (`tok_ops[208..219]` = `emit_cmp` + `emit_if` + `Br(0)`)
  let emit_if_idx = 217
  assert_eq(@logic.head_name(tok_ops[emit_if_idx]), "If")
  assert_eq(tok_ops.length(), 219)
  assert_eq(@logic.head_name(tok_ops[218]), "Br")
  let emit_then = @basics.dest_list(parts(tok_ops[emit_if_idx])[1]).to_array()
  let emit_else = @basics.dest_list(parts(tok_ops[emit_if_idx])[2]).to_array()
  let dup_loop = emit_then[14]
  let copy_loop = emit_else[2]
  assert_eq(@logic.head_name(dup_loop), "Loop")
  assert_eq(@logic.head_name(copy_loop), "Loop")

  let emit_cond_tm = elab_sc(
    @quote.q(
      "word_and(wasm_bool(word_ule(s_mdist_v,pos)),wasm_bool(word_ule(word_add(pos,s_mlen_v),word(32768))))",
    ),
  )
  let emit_in_ls = [loop_back] + tok_ls
  let emit_in_ls_tm = src_labels_term(rp, emit_in_ls)

  let ring_base_fact = @proofutil.have_tm(
    @quote.elab_term(@quote.q("val(word_add(p,word(8192))) == val(p)+8192"), ctx~),
    seq([
      src_fact_q(
        "val_add_nowrap",
        [@quote.q("p"), @quote.q("word(8192)")],
        ctx,
        seq([
          rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          @int.asm_arith_tac,
        ]),
      ),
      arw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
  let cap_lt_2p32 = @proofutil.have_tm(
    @quote.elab_term(@quote.q("val(cap) < 4294967296"), ctx~),
    seq([
      @tactics.mp_tac(@bool.ispec(cap, @words.thm("VAL_BOUND"))),
      rw([@words.thm("DIMINDEX_32")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @int.arith_tac,
    ]),
  )
  let match_trace_tac = seq([
    rw([thm("sd_fast_trace")]),
    @proofutil.exs_term([
      q1,
      @proofutil.app("val", [hist]),
      @proofutil.app("val", [pos]),
      @proofutil.app("val", [out]),
      r1,
      b1,
    ]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @tactics.first_assum(t => @tactics.accept_tac(t)),
        seq([
          rw([thm("sd_fast_step")]),
          @proofutil.exs_term([
            elab_sc(@quote.q("257+val(s_sym_v)")),
            elab_sc(@quote.q("val(s_w_v)-val(s_lk_v)")),
          ]),
          @tactics.repeat_tac(@tactics.conj_tac),
          g => {
            if @basics.is_forall(g.1) {
              seq([
                gen,
                @tactics.first_assum(t => {
                  guard @basics.is_forall(@kernel.concl(t)) &&
                    @logic.show(@kernel.concl(t)).contains("ll") else {
                    return @tactics.no_tac
                  }
                  @tactics.mp_tac(@bool.spec(z_var, t))
                }),
                arw([@lists.thm("APPEND_ASSOC")]),
              ])(g)
            } else if @basics.is_disj(g.1) {
              seq([
                @tactics.disj2_tac,
                @proofutil.exs_term([
                  @proofutil.app("val", [s_sym]),
                  @proofutil.app("val", [s_lk]),
                  @proofutil.app("val", [s_mlen]),
                  @proofutil.app("val", [s_dsym]),
                  @proofutil.app("val", [s_d_]),
                  @proofutil.app("val", [s_dk]),
                  @proofutil.app("val", [s_mdist]),
                ]),
                @proofutil.have_tm(
                  elab_sc(
                    @quote.q(
                      "q1+(val(s_w_v)-val(s_lk_v))+val(s_lk_v) == q1+val(s_w_v)",
                    ),
                  ),
                  @int.asm_arith_tac,
                ),
                @tactics.pop_assum(eq_w => @simp.pure_rewrite_tac(ths([eq_w]))),
                @tactics.repeat_tac(@tactics.conj_tac),
                g2 => {
                  if @basics.is_forall(g2.1) {
                    seq([
                      gen,
                      @tactics.first_assum(t => {
                        guard @basics.is_forall(@kernel.concl(t)) &&
                          @logic.show(@kernel.concl(t)).contains("dd") else {
                          return @tactics.no_tac
                        }
                        @tactics.mp_tac(@bool.spec(z_var, t))
                      }),
                      arw([@lists.thm("APPEND_ASSOC")]),
                    ])(g2)
                  } else {
                    @tactics.first(
                      @list.List([
                        @logic.solve(
                          @tactics.first_assum(t => @tactics.accept_tac(t)),
                        ),
                        @logic.solve(
                          seq([
                            rw([
                              @words.thm("VAL_WORD"),
                              @words.thm("DIMINDEX_32"),
                            ]),
                            @tactics.conv_tac(@calc_num.num_reduce_conv),
                            @class.cond_cases_tac,
                            @int.asm_arith_tac,
                          ]),
                        ),
                        @logic.solve(
                          seq([
                            rw([
                              @lists.thm("LENGTH_APPEND"),
                              @words.thm("WORD_VAL"),
                              @pair.thm("PAIR"),
                            ]),
                            arw([
                              @lists.thm("LENGTH_APPEND"),
                              @lists.thm("APPEND_ASSOC"),
                              @pair.thm("PAIR_EQ"),
                              @pair.thm("PAIR"),
                              @words.thm("VAL_WORD"),
                              @words.thm("DIMINDEX_32"),
                            ]),
                            @tactics.conv_tac(@calc_num.num_reduce_conv),
                            @int.asm_arith_tac,
                          ]),
                        ),
                        @logic.solve(
                          seq([
                            arw([
                              @lists.thm("LENGTH_APPEND"),
                              @lists.thm("APPEND_ASSOC"),
                              @pair.thm("PAIR_EQ"),
                              @pair.thm("PAIR"),
                              @words.thm("WORD_VAL"),
                            ]),
                            @int.asm_arith_tac,
                          ]),
                        ),
                        @logic.solve(
                          seq([
                            rw([@lists.thm("LENGTH_APPEND")]),
                            @int.asm_arith_tac,
                          ]),
                        ),
                      ]),
                    )(g2)
                  }
                },
              ])(g)
            } else {
              seq([rw([@lists.thm("LENGTH_APPEND")]), @int.asm_arith_tac])(g)
            }
          },
        ]),
      ]),
    ),
  ])

  let fl_ranked_tac = (rank_tm : @kernel.Term, wits : Array[@kernel.Term]) => {
    seq([
      rw([thm("st")]),
      strip,
      g => {
        if @basics.is_eq(g.1) {
          @tactics.first_assum(t => @tactics.accept_tac(t))(g)
        } else {
          seq([
            @proofutil.exs_term([rank_tm]),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                @int.asm_arith_tac,
                seq([
                  @proofutil.exs_term(wits),
                  @tactics.repeat_tac(@tactics.conj_tac),
                  g2 => {
                    if @basics.is_forall(g2.1) {
                      fl_forall_tac(g2)
                    } else {
                      @tactics.first(
                        @list.List([
                          @logic.solve(
                            @tactics.first_assum(t => @tactics.accept_tac(t)),
                          ),
                          @logic.solve(rw([])),
                          @logic.solve(@int.asm_arith_tac),
                        ]),
                      )(g2)
                    }
                  },
                ]),
              ]),
            ),
          ])(g)
        }
      },
    ])
  }

  let fl_norm_len_dist = @tactics.first_assum(h_md => {
    guard @basics.is_eq(@kernel.concl(h_md)) &&
      @basics.aconv(@equal.lhs(@kernel.concl(h_md)), @proofutil.app("val", [s_mdist])) else {
      return @tactics.no_tac
    }
    @tactics.first_assum(h_dk => {
      guard @basics.is_eq(@kernel.concl(h_dk)) &&
        @basics.aconv(@equal.lhs(@kernel.concl(h_dk)), @proofutil.app("val", [s_dk])) else {
        return @tactics.no_tac
      }
      @tactics.first_assum(h_mlen => {
        guard @basics.is_eq(@kernel.concl(h_mlen)) &&
          @basics.aconv(@equal.lhs(@kernel.concl(h_mlen)), @proofutil.app("val", [s_mlen])) else {
          return @tactics.no_tac
        }
        @tactics.first_assum(h_lk => {
          guard @basics.is_eq(@kernel.concl(h_lk)) &&
            @basics.aconv(@equal.lhs(@kernel.concl(h_lk)), @proofutil.app("val", [s_lk])) else {
            return @tactics.no_tac
          }
          @tactics.rule_assum_tac(
            @simp.pure_rewrite_rule(ths([h_md, h_dk, h_mlen, h_lk])),
          )
        })
      })
    })
  })

  // 7a. `$dup` loop inside `emit_then`
  let dup_vars = [mult, rem_, avail_, cur_, chunk_, rd]
  let dup_rpos = elab_sc(@quote.q("word_add(word_add(p,word(8192)),word_sub(pos,s_mdist_v))"))
  let dup_locs = mk_locs(
    used,
    out,
    pos,
    hist,
    bitbuf,
    nbits,
    [(13, dup_rpos), (14, cur_), (15, avail_), (16, rem_), (17, chunk_)],
  )
  let dup_base = with_ac(
    @quote.q("ac_v && val(s_mdist_v) <= val(pos) && val(pos)+val(s_mlen_v) <= 32768"),
  )
  let db_v = @kernel.mk_var("db_v", @kernel.bool_ty)
  let with_db = (q : @quote.Quote) => {
    @kernel.vsubst(
      @list.List([(dup_base, db_v)]),
      elab_sc_ex(q, [db_v]),
    )
  }
  let dup_inv_fact = with_db(
    @quote.q(
      (
        #|db_v && 0 < val(rem_) && mult*val(s_mdist_v)+val(rem_) == val(s_mlen_v) &&
        #|val(avail_) == (mult+1)*val(s_mdist_v) &&
        #|val(cur_) == val(word_add(p,word(8192)))+val(pos)+mult*val(s_mdist_v) &&
        #|LENGTH(rd) == 32768 &&
        #|rd == FST(sd_emit_run(mult*val(s_mdist_v),out,pos,s_mdist_v,word(0),r1,b1))
      ),
    ),
  )
  let di_v = @kernel.mk_var("di_v", @kernel.bool_ty)
  let with_di = (q : @quote.Quote) => {
    @kernel.vsubst(
      @list.List([(dup_inv_fact, di_v)]),
      elab_sc_ex(q, [di_v]),
    )
  }
  let dup_ex = (fact_tm : @kernel.Term) => {
    fl_ex_vars(dup_vars, dup_locs, fact_tm, rd, b1, false)
  }
  let dup_enter = dup_ex(with_di(@quote.q("di_v && mult == 0")))
  let dup_back = dup_ex(with_di(@quote.q("di_v && val(rem_) < duprank")))
  let dup_done_fact = with_db(
    @quote.q(
      "db_v && LENGTH(rd) == 32768 && rd == FST(sd_emit_run(val(s_mlen_v),out,pos,s_mdist_v,word(0),r1,b1))",
    ),
  )
  let dup_done = dup_ex(dup_done_fact)
  let dup_chunk_tm = @quote.elab_term(
    @quote.q("if !(word_ult(rem_,avail_)) { avail_ } else { rem_ }"),
    ctx~,
  )
  let two_m_rw = @logic.arith_q(@quote.q("∀ m : Num, 2*m == m+m"))
  let dup_setup = seq([
    ring_base_fact,
    src_fact_tm("val_sub_nowrap", [pos, s_mdist], @int.asm_arith_tac),
    src_fact_tm(
      "val_add_nowrap",
      [ring_ptr_tm, @proofutil.app("word_sub", [pos, s_mdist])],
      @int.asm_arith_tac,
    ),
    @proofutil.have_tm(
      elab_sc(@quote.q("val(avail_) == mult*val(s_mdist_v)+val(s_mdist_v)")),
      arw([@arith.thm("RIGHT_ADD_DISTRIB"), @arith.thm("MULT_CLAUSES")]),
    ),
    cap_lt_2p32,
  ])
  let dup_arith = (order_tm : @kernel.Term, extra_qs : Array[@quote.Quote]) => {
    let base_tms = [
      order_tm,
      elab_sc(@quote.q("mult*val(s_mdist_v)+val(rem_) == val(s_mlen_v)")),
      elab_sc(@quote.q("val(pos)+val(s_mlen_v) <= 32768")),
      elab_sc(@quote.q("val(s_mlen_v) <= 258")),
    ] +
    extra_qs.map(elab_sc)
    seq(base_tms.map(t => @tactics.undisch_tac(t)) + [@int.arith_tac])
  }
  let avail_le_tm = @quote.elab_term(@quote.q("val(avail_) <= val(rem_)"), ctx~)
  let rem_le_tm = @quote.elab_term(@quote.q("val(rem_) <= val(avail_)"), ctx~)
  let dup_splice = (chunk_tm : @kernel.Term, order_tm : @kernel.Term) => {
    src_fact_tm(
      "sd_dup_splice",
      [
        mult,
        @proofutil.app("val", [chunk_tm]),
        @proofutil.app("val", [out]),
        @proofutil.app("val", [pos]),
        @proofutil.app("val", [s_mdist]),
        r1,
        b1,
      ],
      dup_arith(order_tm, [
        @quote.q("1 <= val(s_mdist_v)"),
        @quote.q("val(s_mdist_v) <= val(pos)"),
        @quote.q("val(avail_) == (mult+1)*val(s_mdist_v)"),
        @quote.q("LENGTH(r1) == 32768"),
        @quote.q("val(out)+258 <= val(cap)"),
        @quote.q("LENGTH(b1) == val(cap)"),
        @quote.q("val(cap) < 4294967296"),
      ]),
    )
  }

  let dup_raw = src_fragment(
    "sd_fl_source_dup_body",
    rp,
    fl_view_rb(dup_locs, with_di(@quote.q("di_v && val(rem_) == duprank")), rd, b1, false),
    @basics.dest_list(@kernel.rand(dup_loop)).to_array(),
    dup_done,
    src_labels_term(rp, [dup_back] + emit_in_ls),
    rules=["sd_select", "sd_fl_ring_copy3"] + @logic.step_rules,
    rws=fl_rws,
    vcs=[
      // VC 1: `sd_fl_ring_copy3` side-condition
      seq([
        dup_setup,
        @class.cond_cases_tac,
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("val_ult")]))),
        @tactics.first_assum(h_md => {
          guard @basics.is_eq(@kernel.concl(h_md)) &&
            @basics.aconv(
              @equal.lhs(@kernel.concl(h_md)),
              @proofutil.app("val", [s_mdist]),
            ) else {
            return @tactics.no_tac
          }
          @tactics.first_assum(h_dk => {
            guard @basics.is_eq(@kernel.concl(h_dk)) &&
              @basics.aconv(
                @equal.lhs(@kernel.concl(h_dk)),
                @proofutil.app("val", [s_dk]),
              ) else {
              return @tactics.no_tac
            }
            @tactics.rule_assum_tac(@simp.pure_rewrite_rule(ths([h_md, h_dk])))
          })
        }),
        @int.asm_arith_tac,
      ]),
      // VC 2: `BrIf(0)` taken -> `dup_back`
      seq([
        dup_setup,
        @tactics.thenl(
          @class.asm_cases_tac(
            @quote.elab_term(@quote.q("word_ult(rem_,avail_)"), ctx~),
          ),
          @list.List([
            seq([
              @proofutil.have_tm(
                @quote.elab_term(@quote.q("false")),
                seq([
                  @tactics.first_x_assum(t => {
                    let c = @kernel.concl(t)
                    guard @basics.is_neg(c) &&
                      @basics.is_eq(@basics.dest_neg(c)) &&
                      @basics.aconv(@equal.rhs(@basics.dest_neg(c)), w0) else {
                      return @tactics.no_tac
                    }
                    @tactics.mp_tac(t)
                  }),
                  arw([@words.thm("WORD_SUB_REFL")]),
                ]),
              ),
              @tactics.first_assum(t => @tactics.contr_tac(t)),
            ]),
            seq([
              @proofutil.have_tm(
                @quote.elab_term(
                  @quote.q(
                    "!(val(rem_) == val(avail_)) && val(avail_) <= val(rem_)",
                  ),
                  ctx~,
                ),
                seq([
                  @tactics.first_x_assum(t => {
                    let c = @kernel.concl(t)
                    guard @basics.is_neg(c) &&
                      @basics.is_eq(@basics.dest_neg(c)) &&
                      @basics.aconv(@equal.rhs(@basics.dest_neg(c)), w0) else {
                      return @tactics.no_tac
                    }
                    @tactics.mp_tac(t)
                  }),
                  @tactics.first_assum(t => {
                    guard @basics.is_neg(@kernel.concl(t)) &&
                      @logic.head_name(@basics.dest_neg(@kernel.concl(t))) ==
                        "word_ult" else {
                      return @tactics.no_tac
                    }
                    rw([t])
                  }),
                  @tactics.rule_assum_tac(
                    @simp.rewrite_rule(ths([thm("val_ult")])),
                  ),
                  src_fact_tm(
                    "val_sub_nowrap",
                    [rem_, avail_],
                    @int.asm_arith_tac,
                  ),
                  rw([
                    @equal.gsym(@words.thm("VAL_EQ")),
                    @words.thm("VAL_WORD_0"),
                  ]),
                  @int.asm_arith_tac,
                ]),
              ),
              @logic.split_conjs(),
              src_fact_tm("val_sub_nowrap", [rem_, avail_], @int.asm_arith_tac),
              src_fact_tm(
                "val_add_nowrap",
                [avail_, avail_],
                dup_arith(avail_le_tm, []),
              ),
              src_fact_tm(
                "val_add_nowrap",
                [cur_, avail_],
                dup_arith(avail_le_tm, [
                  @quote.q("!(val(rem_) == val(avail_))"),
                  @quote.q(
                    "val(cur_) == val(word_add(p,word(8192)))+val(pos)+mult*val(s_mdist_v)",
                  ),
                  @quote.q("val(word_add(p,word(8192))) == val(p)+8192"),
                  @quote.q("val(p)+40960 <= 4294967296"),
                ]),
              ),
              @proofutil.have_tm(
                @basics.mk_eq(dup_chunk_tm, avail_),
                @tactics.first_assum(t => {
                  guard @basics.is_neg(@kernel.concl(t)) &&
                    @logic.head_name(@basics.dest_neg(@kernel.concl(t))) ==
                      "word_ult" else {
                    return @tactics.no_tac
                  }
                  rw([t])
                }),
              ),
              @proofutil.have_tm(
                elab_sc(
                  @quote.q(
                    "(2*mult+1)*val(s_mdist_v) == mult*val(s_mdist_v)+val(avail_)",
                  ),
                ),
                @logic.solve(
                  seq([
                    rw([
                      two_m_rw,
                      @arith.thm("RIGHT_ADD_DISTRIB"),
                      @arith.thm("MULT_CLAUSES"),
                    ]),
                    @int.asm_arith_tac,
                  ]),
                ),
              ),
              @proofutil.have_tm(
                elab_sc(
                  @quote.q(
                    "((2*mult+1)+1)*val(s_mdist_v) == val(avail_)+val(avail_)",
                  ),
                ),
                @logic.solve(
                  seq([
                    rw([
                      two_m_rw,
                      @arith.thm("RIGHT_ADD_DISTRIB"),
                      @arith.thm("MULT_CLAUSES"),
                    ]),
                    @int.asm_arith_tac,
                  ]),
                ),
              ),
              dup_splice(avail_, avail_le_tm),
              @tactics.rule_assum_tac(
                @simp.rewrite_rule(ths([@words.thm("WORD_VAL")])),
              ),
              @proofutil.exs_term([nil_val, nil_val]),
              @tactics.thenl(
                @tactics.conj_tac,
                @list.List([
                  rw([@lists.thm("APPEND")]),
                  seq([
                    @proofutil.exs_term([
                      @quote.elab_term(@quote.q("2*mult+1"), ctx~),
                    ]),
                    @tactics.repeat_tac(@tactics.conj_tac),
                    g => {
                      if @basics.is_forall(g.1) {
                        fl_forall_tac(g)
                      } else if @logic.head_name(g.1) == "star" {
                        seq([
                          @proofutil.have_tm(
                            elab_sc(
                              @quote.q(
                                (
                                  #|val(cur_)-val(word_add(p,word(8192))) == val(pos)+mult*val(s_mdist_v) &&
                                  #|val(word_add(word_add(p,word(8192)),word_sub(pos,s_mdist_v)))-val(word_add(p,word(8192))) == val(pos)-val(s_mdist_v)
                                ),
                              ),
                            ),
                            @int.asm_arith_tac,
                          ),
                          @tactics.pop_assum(e_pos => {
                            let (e_cur, e_rpos) = (
                              @bool.conjunct1(e_pos),
                              @bool.conjunct2(e_pos),
                            )
                            @tactics.first_assum(h_star => {
                              guard @logic.head_name(@kernel.concl(h_star)) ==
                                "star" else {
                                return @tactics.no_tac
                              }
                              @tactics.first_assum(h_ch => {
                                guard @basics.is_eq(@kernel.concl(h_ch)) &&
                                  @basics.aconv(
                                    @equal.lhs(@kernel.concl(h_ch)),
                                    dup_chunk_tm,
                                  ) else {
                                  return @tactics.no_tac
                                }
                                @tactics.first_assum(h_spl => {
                                  guard @basics.is_eq(@kernel.concl(h_spl)) &&
                                    @logic.head_name(
                                      @equal.lhs(@kernel.concl(h_spl)),
                                    ) ==
                                      "APPEND" else {
                                    return @tactics.no_tac
                                  }
                                  @tactics.first_assum(h_sum => {
                                    guard @basics.is_eq(@kernel.concl(h_sum)) &&
                                      @basics.aconv(
                                        @equal.lhs(@kernel.concl(h_sum)),
                                        elab_sc(
                                          @quote.q("(2*mult+1)*val(s_mdist_v)"),
                                        ),
                                      ) else {
                                      return @tactics.no_tac
                                    }
                                    @tactics.first_assum(h_md => {
                                      guard @basics.is_eq(@kernel.concl(h_md)) &&
                                        @basics.aconv(
                                          @equal.lhs(@kernel.concl(h_md)),
                                          @proofutil.app("val", [s_mdist]),
                                        ) else {
                                        return @tactics.no_tac
                                      }
                                      @tactics.first_assum(h_dk => {
                                        guard @basics.is_eq(@kernel.concl(h_dk)) &&
                                          @basics.aconv(
                                            @equal.lhs(@kernel.concl(h_dk)),
                                            @proofutil.app("val", [s_dk]),
                                          ) else {
                                          return @tactics.no_tac
                                        }
                                        let h1 = @simp.pure_rewrite_rule(
                                          ths([h_ch, e_cur, e_rpos]),
                                        )(h_star)
                                        let h2 = @simp.pure_rewrite_rule(
                                          ths([
                                            h_spl,
                                            @equal.sym(h_sum),
                                            h_md,
                                            h_dk,
                                          ]),
                                        )(h1)
                                        @tactics.accept_tac(h2)
                                      })
                                    })
                                  })
                                })
                              })
                            })
                          }),
                        ])(g)
                      } else if @basics.is_eq(g.1) &&
                        @logic.head_name(@equal.lhs(g.1)) == "LENGTH" {
                        seq([
                          @tactics.mp_tac(
                            @proofutil.at_term(
                              "sd_dup_emit_spec",
                              [
                                elab_sc(@quote.q("(2*mult+1)*val(s_mdist_v)")),
                                @proofutil.app("val", [out]),
                                @proofutil.app("val", [pos]),
                                @proofutil.app("val", [s_mdist]),
                                w0,
                                r1,
                                b1,
                              ],
                            ),
                          ),
                          @tactics.thenl(
                            @tactics.ants_tac,
                            @list.List([
                              @int.asm_arith_tac,
                              @tactics.disch_then(t => {
                                @tactics.first_assum(h_md => {
                                  guard @basics.is_eq(@kernel.concl(h_md)) &&
                                    @basics.aconv(
                                      @equal.lhs(@kernel.concl(h_md)),
                                      @proofutil.app("val", [s_mdist]),
                                    ) else {
                                    return @tactics.no_tac
                                  }
                                  @tactics.first_assum(h_dk => {
                                    guard @basics.is_eq(@kernel.concl(h_dk)) &&
                                      @basics.aconv(
                                        @equal.lhs(@kernel.concl(h_dk)),
                                        @proofutil.app("val", [s_dk]),
                                      ) else {
                                      return @tactics.no_tac
                                    }
                                    @tactics.accept_tac(
                                      @simp.pure_rewrite_rule(
                                        ths([@words.thm("WORD_VAL"), h_md, h_dk]),
                                      )(@bool.conjunct1(t)),
                                    )
                                  })
                                })
                              }),
                            ]),
                          ),
                        ])(g)
                      } else {
                        @tactics.first(
                          @list.List([
                            @logic.solve(
                              @tactics.first_assum(t => @tactics.accept_tac(t)),
                            ),
                            @logic.solve(rw([])),
                            @logic.solve(
                              seq([
                                @tactics.first_assum(h_ch => {
                                  guard @basics.is_eq(@kernel.concl(h_ch)) &&
                                    @basics.aconv(
                                      @equal.lhs(@kernel.concl(h_ch)),
                                      dup_chunk_tm,
                                    ) else {
                                    return @tactics.no_tac
                                  }
                                  @simp.pure_rewrite_tac(ths([h_ch]))
                                }),
                                fl_norm_len_dist,
                                @int.asm_arith_tac,
                              ]),
                            ),
                          ]),
                        )(g)
                      }
                    },
                  ]),
                ]),
              ),
            ]),
          ]),
        ),
      ]),
      // VC 3: fall-through -> `dup_done`
      seq([
        dup_setup,
        @proofutil.have_tm(
          @bool.mk_conj(
            @basics.mk_eq(
              @proofutil.app("val", [dup_chunk_tm]),
              @proofutil.app("val", [rem_]),
            ),
            rem_le_tm,
          ),
          seq([
            @tactics.first_x_assum(t => {
              let c = @kernel.concl(t)
              guard @basics.is_eq(c) && @basics.aconv(@equal.rhs(c), w0) else {
                return @tactics.no_tac
              }
              @tactics.mp_tac(t)
            }),
            @class.cond_cases_tac,
            @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("val_ult")]))),
            @tactics.try_tac(
              @logic.solve(
                seq([
                  src_fact_tm(
                    "val_sub_nowrap",
                    [rem_, avail_],
                    @int.asm_arith_tac,
                  ),
                  rw([
                    @equal.gsym(@words.thm("VAL_EQ")),
                    @words.thm("VAL_WORD_0"),
                  ]),
                  @int.asm_arith_tac,
                ]),
              ),
            ),
            @int.asm_arith_tac,
          ]),
        ),
        @logic.split_conjs(),
        dup_splice(rem_, rem_le_tm),
        @tactics.rule_assum_tac(
          @simp.rewrite_rule(ths([@words.thm("WORD_VAL")])),
        ),
        @tactics.repeat_tac(@tactics.conj_tac),
        g => {
          if @basics.is_forall(g.1) {
            fl_forall_tac(g)
          } else if @logic.head_name(g.1) == "star" {
            seq([
              @proofutil.have_tm(
                elab_sc(
                  @quote.q(
                    (
                      #|val(cur_)-val(word_add(p,word(8192))) == val(pos)+mult*val(s_mdist_v) &&
                      #|val(word_add(word_add(p,word(8192)),word_sub(pos,s_mdist_v)))-val(word_add(p,word(8192))) == val(pos)-val(s_mdist_v)
                    ),
                  ),
                ),
                @int.asm_arith_tac,
              ),
              @tactics.pop_assum(e_pos => {
                let (e_cur, e_rpos) = (
                  @bool.conjunct1(e_pos),
                  @bool.conjunct2(e_pos),
                )
                @tactics.first_assum(h_star => {
                  guard @logic.head_name(@kernel.concl(h_star)) == "star" else {
                    return @tactics.no_tac
                  }
                  @tactics.first_assum(h_ch => {
                    guard @basics.is_eq(@kernel.concl(h_ch)) &&
                      @basics.aconv(
                        @equal.lhs(@kernel.concl(h_ch)),
                        @proofutil.app("val", [dup_chunk_tm]),
                      ) else {
                      return @tactics.no_tac
                    }
                    @tactics.first_assum(h_spl => {
                      guard @basics.is_eq(@kernel.concl(h_spl)) &&
                        @logic.head_name(@equal.lhs(@kernel.concl(h_spl))) ==
                          "APPEND" else {
                        return @tactics.no_tac
                      }
                      @tactics.first_assum(h_sum => {
                        guard @basics.is_eq(@kernel.concl(h_sum)) &&
                          @basics.aconv(
                            @equal.rhs(@kernel.concl(h_sum)),
                            @proofutil.app("val", [s_mlen]),
                          ) else {
                          return @tactics.no_tac
                        }
                        @tactics.first_assum(h_mlen => {
                          guard @basics.is_eq(@kernel.concl(h_mlen)) &&
                            @basics.aconv(
                              @equal.lhs(@kernel.concl(h_mlen)),
                              @proofutil.app("val", [s_mlen]),
                            ) else {
                            return @tactics.no_tac
                          }
                          @tactics.first_assum(h_lk => {
                            guard @basics.is_eq(@kernel.concl(h_lk)) &&
                              @basics.aconv(
                                @equal.lhs(@kernel.concl(h_lk)),
                                @proofutil.app("val", [s_lk]),
                              ) else {
                              return @tactics.no_tac
                            }
                            let h1 = @simp.pure_rewrite_rule(
                              ths([h_ch, e_cur, e_rpos]),
                            )(h_star)
                            let h2 = @simp.pure_rewrite_rule(
                              ths([h_spl, h_sum, h_mlen, h_lk]),
                            )(h1)
                            @tactics.accept_tac(h2)
                          })
                        })
                      })
                    })
                  })
                })
              }),
            ])(g)
          } else if @basics.is_eq(g.1) &&
            @logic.head_name(@equal.lhs(g.1)) == "LENGTH" {
            seq([
              @tactics.mp_tac(
                @proofutil.at_term(
                  "sd_dup_emit_spec",
                  [
                    @proofutil.app("val", [s_mlen]),
                    @proofutil.app("val", [out]),
                    @proofutil.app("val", [pos]),
                    @proofutil.app("val", [s_mdist]),
                    w0,
                    r1,
                    b1,
                  ],
                ),
              ),
              @tactics.thenl(
                @tactics.ants_tac,
                @list.List([
                  @int.asm_arith_tac,
                  @tactics.disch_then(t => {
                    @tactics.first_assum(h_mlen => {
                      guard @basics.is_eq(@kernel.concl(h_mlen)) &&
                        @basics.aconv(
                          @equal.lhs(@kernel.concl(h_mlen)),
                          @proofutil.app("val", [s_mlen]),
                        ) else {
                        return @tactics.no_tac
                      }
                      @tactics.first_assum(h_lk => {
                        guard @basics.is_eq(@kernel.concl(h_lk)) &&
                          @basics.aconv(
                            @equal.lhs(@kernel.concl(h_lk)),
                            @proofutil.app("val", [s_lk]),
                          ) else {
                          return @tactics.no_tac
                        }
                        @tactics.accept_tac(
                          @simp.pure_rewrite_rule(
                            ths([@words.thm("WORD_VAL"), h_mlen, h_lk]),
                          )(@bool.conjunct1(t)),
                        )
                      })
                    })
                  }),
                ]),
              ),
            ])(g)
          } else {
            @tactics.first(
              @list.List([
                @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                @logic.solve(@int.asm_arith_tac),
              ]),
            )(g)
          }
        },
      ]),
    ],
  )
  let dup_piece = dup_raw.hide_vars(dup_vars).ranked(
    "sd_fl_source_dup_loop",
    duprank,
    @proofutil.nat(259),
    dup_enter,
    fl_ranked_tac(@proofutil.app("val", [rem_]), dup_vars),
    fl_ranked_tac(@proofutil.app("val", [rem_]), dup_vars),
  )

  // 7b. `$copy` byte loop inside `emit_else`
  let copy_vars = [done_, rem_, out_, pos_, bbyte, rc, bc]
  let copy_locs = mk_locs(
    used,
    out_,
    pos_,
    hist,
    bitbuf,
    nbits,
    [(1, bbyte), (16, rem_)],
  )
  let copy_inv_fact = with_ac(
    @quote.q(
      (
        #|ac_v && 0 < val(rem_) && done_+val(rem_) == val(s_mlen_v) &&
        #|val(out_) == val(out)+done_ && val(pos_) == MOD(val(pos)+done_,32768) && val(pos_) < 32768 &&
        #|LENGTH(rc) == 32768 && LENGTH(bc) == val(cap) &&
        #|sd_emit_run(val(rem_),out_,pos_,s_mdist_v,bbyte,rc,bc) ==
        #|  sd_emit_run(val(s_mlen_v),out,pos,s_mdist_v,word(0),r1,b1)
      ),
    ),
  )
  let ci_v = @kernel.mk_var("ci_v", @kernel.bool_ty)
  let with_ci = (q : @quote.Quote) => {
    @kernel.vsubst(
      @list.List([(copy_inv_fact, ci_v)]),
      elab_sc_ex(q, [ci_v]),
    )
  }
  let copy_ex = (fact_tm : @kernel.Term) => {
    fl_ex_vars(copy_vars, copy_locs, fact_tm, rc, bc, false)
  }
  let copy_enter = copy_ex(with_ci(@quote.q("ci_v && done_ == 0")))
  let copy_back = copy_ex(with_ci(@quote.q("ci_v && val(rem_) < copyrank")))
  let copy_done_fact = with_ac(
    @quote.q(
      (
        #|ac_v && val(out_) == val(out)+val(s_mlen_v) &&
        #|val(pos_) == MOD(val(pos)+val(s_mlen_v),32768) && val(pos_) < 32768 &&
        #|LENGTH(rc) == 32768 && LENGTH(bc) == val(cap) &&
        #|(rc,bc) == sd_emit_run(val(s_mlen_v),out,pos,s_mdist_v,word(0),r1,b1)
      ),
    ),
  )
  let copy_done = copy_ex(copy_done_fact)
  let copy_b = elab_sc(
    @quote.q("EL(val(word_and(word_sub(pos_,s_mdist_v),word(32767))),rc)"),
  )
  let copy_b_v = @kernel.mk_var("copy_b_v", @kernel.type_of(copy_b))
  let elab_cb = (q : @quote.Quote) => {
    @kernel.vsubst(
      @list.List([(copy_b, copy_b_v)]),
      elab_sc_ex(q, [copy_b_v]),
    )
  }
  let copy_step_facts = seq([
    cap_lt_2p32,
    src_fact_tm("sd_ring_advance", [pos_], @int.asm_arith_tac),
    src_fact_tm(
      "sd_fl_ring_mod",
      [@proofutil.app("val", [pos_])],
      @int.asm_arith_tac,
    ),
    src_fact_tm("sd_ring_index", [pos_, s_mdist], @int.asm_arith_tac),
    src_fact_tm(
      "val_add_nowrap",
      [out_, w1],
      seq([rw([@words.thm("VAL_WORD_1")]), @int.asm_arith_tac]),
    ),
    src_fact_tm(
      "val_sub_nowrap",
      [rem_, w1],
      seq([rw([@words.thm("VAL_WORD_1")]), @int.asm_arith_tac]),
    ),
    @tactics.rule_assum_tac(
      @simp.rewrite_rule(ths([@words.thm("VAL_WORD_1")])),
    ),
    @proofutil.have_tm(
      @quote.elab_term(
        @quote.q("MOD(val(pos_)+1,32768) == MOD(val(pos)+SUC(done_),32768)"),
        ctx~,
      ),
      @logic.solve(
        seq([
          @proofutil.have_tm(
            @quote.elab_term(
              @quote.q("val(pos)+SUC(done_) == (val(pos)+done_)+1"),
              ctx~,
            ),
            @int.arith_tac,
          ),
          @tactics.pop_assum(e => rw([e])),
          @proofutil.have_tm(
            @quote.elab_term(@quote.q("MOD(1,32768) == 1")),
            seq([@tactics.conv_tac(@calc_num.num_reduce_conv), rw([])]),
          ),
          @tactics.pop_assum(m1 => {
            seq([
              @tactics.conv_tac(
                @equal.rand_conv(
                  @simp.rewr_conv(@equal.gsym(@arith.thm("MOD_ADD_MOD"))),
                ),
              ),
              @tactics.undisch_tac(
                @quote.elab_term(
                  @quote.q("val(pos_) == MOD(val(pos)+done_,32768)"),
                  ctx~,
                ),
              ),
              @tactics.disch_then(ep => rw([ep, m1])),
            ])
          }),
        ]),
      ),
    ),
    @proofutil.have_tm(
      elab_sc(@quote.q("!(s_mdist_v == word(0))")),
      @logic.solve(
        seq([
          rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0")]),
          @int.asm_arith_tac,
        ]),
      ),
    ),
    @proofutil.have_tm(
      @quote.elab_term(
        @quote.q("val(rem_) == SUC(val(word_sub(rem_,word(1))))"),
        ctx~,
      ),
      @int.asm_arith_tac,
    ),
    @proofutil.have_tm(
      elab_cb(
        @quote.q(
          (
            #|sd_emit_run(val(word_sub(rem_,word(1))),word_add(out_,word(1)),word_and(word_add(pos_,word(1)),word(32767)),
            #|  s_mdist_v,word_zx(copy_b_v),list_update(rc,val(pos_),copy_b_v),list_update(bc,val(out_),copy_b_v)) ==
            #|sd_emit_run(val(s_mlen_v),out,pos,s_mdist_v,word(0),r1,b1)
          ),
        ),
      ),
      @logic.solve(
        seq([
          @tactics.undisch_tac(
            elab_sc(
              @quote.q(
                "sd_emit_run(val(rem_),out_,pos_,s_mdist_v,bbyte,rc,bc) == sd_emit_run(val(s_mlen_v),out,pos,s_mdist_v,word(0),r1,b1)",
              ),
            ),
          ),
          @tactics.first_assum(t => {
            guard @basics.is_eq(@kernel.concl(t)) &&
              @basics.aconv(
                @equal.lhs(@kernel.concl(t)),
                @proofutil.app("val", [rem_]),
              ) else {
              return @tactics.no_tac
            }
            @tactics.conv_tac(
              @equal.land_conv(
                @equal.land_conv(
                  @equal.rator_conv(
                    @equal.rator_conv(
                      @equal.rator_conv(
                        @equal.rator_conv(
                          @equal.rator_conv(
                            @equal.rator_conv(
                              @equal.rand_conv(@simp.rewr_conv(t)),
                            ),
                          ),
                        ),
                      ),
                    ),
                  ),
                ),
              ),
            )
          }),
          @tactics.conv_tac(
            @equal.land_conv(
              @equal.land_conv(
                @simp.pure_once_rewrite_conv(ths([thm("sd_emit_run")])),
              ),
            ),
          ),
          @tactics.first_assum(t => {
            guard @basics.is_neg(@kernel.concl(t)) &&
              @basics.is_eq(@basics.dest_neg(@kernel.concl(t))) &&
              @basics.aconv(
                @equal.lhs(@basics.dest_neg(@kernel.concl(t))),
                s_mdist,
              ) else {
              return @tactics.no_tac
            }
            rw([thm("sd_emit_byte"), t, thm("sd_fl_zx8")])
          }),
        ]),
      ),
    ),
  ])

  let copy_raw = src_fragment(
    "sd_fl_source_copy_body",
    rp,
    fl_view_rb(
      copy_locs,
      with_ci(@quote.q("ci_v && val(rem_) == copyrank")),
      rc,
      bc,
      false,
    ),
    @basics.dest_list(@kernel.rand(copy_loop)).to_array(),
    copy_done,
    src_labels_term(rp, [copy_back] + emit_in_ls),
    rules=fl_rules,
    rws=fl_rws,
    vcs=[
      seq([
        ring_base_fact,
        src_fact_tm("sd_ring_index", [pos_, s_mdist], @int.asm_arith_tac),
        arw([thm("ring_slot")]),
        @int.asm_arith_tac,
      ]),
      seq([
        src_fact_q("val_add_nowrap", [@quote.q("dst"), @quote.q("off")], ctx, @int.asm_arith_tac),
        @int.asm_arith_tac,
      ]),
      seq([ring_base_fact, @int.asm_arith_tac]),
      // VC 4: `BrIf(0)` taken -> `copy_back`
      seq([
        copy_step_facts,
        @proofutil.have_tm(
          @quote.elab_term(
            @quote.q("!(val(word_sub(rem_,word(1))) == 0)"),
            ctx~,
          ),
          @logic.solve(
            seq([
              @tactics.first_x_assum(t => {
                let c = @kernel.concl(t)
                guard @basics.is_neg(c) &&
                  @basics.is_eq(@basics.dest_neg(c)) &&
                  @logic.head_name(@equal.lhs(@basics.dest_neg(c))) ==
                    "word_sub" &&
                  @basics.aconv(@equal.rhs(@basics.dest_neg(c)), w0) else {
                  return @tactics.no_tac
                }
                @tactics.mp_tac(t)
              }),
              rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0")]),
            ]),
          ),
        ),
        @proofutil.exs_term([nil_val, nil_val]),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            rw([@lists.thm("APPEND")]),
            seq([
              @proofutil.exs_term([
                @proofutil.app("SUC", [done_]),
                elab_cb(@quote.q("list_update(rc,val(pos_),copy_b_v)")),
                elab_cb(@quote.q("list_update(bc,val(out_),copy_b_v)")),
              ]),
              @tactics.repeat_tac(@tactics.conj_tac),
              g => {
                if @basics.is_forall(g.1) {
                  fl_forall_tac(g)
                } else if @logic.head_name(g.1) == "star" {
                  @tactics.first_assum(h_star => {
                    guard @logic.head_name(@kernel.concl(h_star)) == "star" else {
                      return @tactics.no_tac
                    }
                    @tactics.accept_tac(
                      @simp.pure_rewrite_rule(ths([thm("sd_fl_zx8")]))(h_star),
                    )
                  })(g)
                } else {
                  @tactics.first(
                    @list.List([
                      @logic.solve(
                        @tactics.first_assum(t => @tactics.accept_tac(t)),
                      ),
                      @logic.solve(rw([])),
                      @logic.solve(
                        seq([
                          fl_norm_len_dist,
                          @tactics.first_assum(t => @tactics.accept_tac(t)),
                        ]),
                      ),
                      @logic.solve(
                        seq([
                          arw([
                            thm("length_list_update"),
                            @arith.thm("MOD_LT_EQ"),
                            nz_32768,
                          ]),
                          @int.asm_arith_tac,
                        ]),
                      ),
                      @logic.solve(seq([fl_norm_len_dist, @int.asm_arith_tac])),
                    ]),
                  )(g)
                }
              },
            ]),
          ]),
        ),
      ]),
      // VC 5: fall-through -> `copy_done`
      seq([
        copy_step_facts,
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("val(word_sub(rem_,word(1))) == 0"), ctx~),
          seq([
            @tactics.first_x_assum(t => {
              let c = @kernel.concl(t)
              guard @basics.is_eq(c) && @basics.aconv(@equal.rhs(c), w0) else {
                return @tactics.no_tac
              }
              @tactics.mp_tac(t)
            }),
            rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0")]),
          ]),
        ),
        @proofutil.have_tm(
          elab_sc(@quote.q("SUC(done_) == val(s_mlen_v)")),
          @int.asm_arith_tac,
        ),
        @proofutil.exs_term([
          elab_cb(@quote.q("list_update(rc,val(pos_),copy_b_v)")),
          elab_cb(@quote.q("list_update(bc,val(out_),copy_b_v)")),
        ]),
        @tactics.repeat_tac(@tactics.conj_tac),
        g => {
          if @basics.is_forall(g.1) {
            fl_forall_tac(g)
          } else if @logic.head_name(g.1) == "star" {
            @tactics.first_assum(h_star => {
              guard @logic.head_name(@kernel.concl(h_star)) == "star" else {
                return @tactics.no_tac
              }
              @tactics.accept_tac(
                @simp.pure_rewrite_rule(ths([thm("sd_fl_zx8")]))(h_star),
              )
            })(g)
          } else {
            @tactics.first(
              @list.List([
                @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                @logic.solve(
                  @tactics.first_assum(h_z => {
                    guard @basics.is_eq(@kernel.concl(h_z)) &&
                      @basics.aconv(
                        @equal.lhs(@kernel.concl(h_z)),
                        @quote.elab_term(
                          @quote.q("val(word_sub(rem_,word(1)))"),
                          ctx~,
                        ),
                      ) else {
                      return @tactics.no_tac
                    }
                    @tactics.first_assum(h_em => {
                      guard @basics.is_eq(@kernel.concl(h_em)) &&
                        @logic.head_name(@equal.lhs(@kernel.concl(h_em))) ==
                          "sd_emit_run" &&
                        @logic.show(@equal.lhs(@kernel.concl(h_em))).contains(
                          "word_sub",
                        ) else {
                        return @tactics.no_tac
                      }
                      @tactics.first_assum(h_mlen => {
                        guard @basics.is_eq(@kernel.concl(h_mlen)) &&
                          @basics.aconv(
                            @equal.lhs(@kernel.concl(h_mlen)),
                            @proofutil.app("val", [s_mlen]),
                          ) else {
                          return @tactics.no_tac
                        }
                        @tactics.first_assum(h_lk => {
                          guard @basics.is_eq(@kernel.concl(h_lk)) &&
                            @basics.aconv(
                              @equal.lhs(@kernel.concl(h_lk)),
                              @proofutil.app("val", [s_lk]),
                            ) else {
                            return @tactics.no_tac
                          }
                          @tactics.accept_tac(
                            @simp.pure_rewrite_rule(
                              ths([h_z, thm("sd_emit_run"), h_mlen, h_lk]),
                            )(h_em),
                          )
                        })
                      })
                    })
                  }),
                ),
                @logic.solve(
                  seq([
                    arw([
                      thm("length_list_update"),
                      @arith.thm("MOD_LT_EQ"),
                      nz_32768,
                    ]),
                    @int.asm_arith_tac,
                  ]),
                ),
                @logic.solve(seq([fl_norm_len_dist, @int.asm_arith_tac])),
              ]),
            )(g)
          }
        },
      ]),
    ],
  )
  let copy_piece = copy_raw.hide_vars(copy_vars).ranked(
    "sd_fl_source_copy_loop",
    copyrank,
    @proofutil.nat(259),
    copy_enter,
    fl_ranked_tac(@proofutil.app("val", [rem_]), copy_vars),
    fl_ranked_tac(@proofutil.app("val", [rem_]), copy_vars),
  )

  // 7c. Assemble `emit_yes` (`emit_then`) and `emit_no` (`emit_else`) into `src_if_empty`
  let emit_cond_v = src_word_var("emit_cond_v")
  let emit_yes_pre = fl_view(
    std_locs,
    @kernel.vsubst(
      @list.List([(after_commit_fact, ac_v), (emit_cond_tm, emit_cond_v)]),
      @quote.elab_term(
        @quote.q("ac_v && !(emit_cond_v == word(0))"),
        ctx=ctx + [ac_v, emit_cond_v],
      ),
    ),
  )
  let emit_no_pre = fl_view(
    std_locs,
    @kernel.vsubst(
      @list.List([(after_commit_fact, ac_v), (emit_cond_tm, emit_cond_v)]),
      @quote.elab_term(
        @quote.q("ac_v && emit_cond_v == word(0)"),
        ctx=ctx + [ac_v, emit_cond_v],
      ),
    ),
  )

  let emit_then_prep = src_fragment(
    "sd_fl_source_dup_prep",
    rp,
    emit_yes_pre,
    emit_then[:14].to_owned(),
    dup_enter,
    emit_in_ls_tm,
    rules=fl_rules,
    rws=fl_rws,
    vcs=[
      seq([
        @proofutil.have_tm(
          elab_sc(
            @quote.q(
              "val(pos)+val(s_mlen_v) <= 32768 && val(s_mdist_v) <= val(pos)",
            ),
          ),
          seq([
            @tactics.first_x_assum(t => {
              guard @basics.is_neg(@kernel.concl(t)) &&
                @logic.show(@kernel.concl(t)).contains("word_and") else {
                return @tactics.no_tac
              }
              @tactics.mp_tac(t)
            }),
            rw([@wasm.thm("wasm_bool")]),
            @class.cond_cases_tac,
            @tactics.try_tac(
              @logic.solve(
                seq([@tactics.conv_tac(@words.word_reduce_conv), rw([])]),
              ),
            ),
            @class.cond_cases_tac,
            @tactics.try_tac(
              @logic.solve(
                seq([@tactics.conv_tac(@words.word_reduce_conv), rw([])]),
              ),
            ),
            @tactics.disch_tac,
            src_fact_tm("val_add_nowrap", [pos, s_mlen], @int.asm_arith_tac),
            @tactics.rule_assum_tac(
              @simp.rewrite_rule(
                ths([
                  thm("val_ule"),
                  @words.thm("VAL_WORD"),
                  @words.thm("DIMINDEX_32"),
                ]),
              ),
            ),
            @tactics.rule_assum_tac(t => {
              @equal.conv_rule(@calc_num.num_reduce_conv, t)
            }),
            @int.asm_arith_tac,
          ]),
        ),
        @logic.split_conjs(),
        ring_base_fact,
        src_fact_tm("val_add_nowrap", [ring_ptr_tm, pos], @int.asm_arith_tac),
        @tactics.repeat_tac(@tactics.conj_tac),
        g => {
          if @basics.is_forall(g.1) {
            fl_forall_tac(g)
          } else if @logic.head_name(g.1) == "star" {
            seq([
              rw([thm("sd_emit_run"), @pair.thm("FST")]),
              @tactics.first_assum(t => @tactics.accept_tac(t)),
            ])(g)
          } else {
            @tactics.first(
              @list.List([
                @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                @logic.solve(
                  seq([
                    rw([thm("sd_emit_run"), @pair.thm("FST")]),
                    @tactics.first_assum(t => @tactics.accept_tac(t)),
                  ]),
                ),
                @logic.solve(seq([fl_norm_len_dist, @int.asm_arith_tac])),
                @logic.solve(@int.asm_arith_tac),
              ]),
            )(g)
          }
        },
      ]),
    ],
  )

  let dup_r_term = elab_sc(
    @quote.q("FST(sd_emit_run(val(s_mlen_v),out,pos,s_mdist_v,word(0),r1,b1))"),
  )
  let dup_b_term = elab_sc(
    @quote.q("SND(sd_emit_run(val(s_mlen_v),out,pos,s_mdist_v,word(0),r1,b1))"),
  )
  let emit_then_tail_vc = seq([
    cap_lt_2p32,
    ring_base_fact,
    src_fact_q("val_add_nowrap", [@quote.q("dst"), @quote.q("off")], ctx, @int.asm_arith_tac),
    src_fact_tm("val_add_nowrap", [ring_ptr_tm, pos], @int.asm_arith_tac),
    src_fact_tm("val_add_nowrap", [dbase_tm, out], @int.asm_arith_tac),
    src_fact_tm("val_add_nowrap", [out, s_mlen], @int.asm_arith_tac),
    src_fact_tm("val_add_nowrap", [pos, s_mlen], @int.asm_arith_tac),
    src_fact_tm("val_add_nowrap", [hist, s_mlen], @int.asm_arith_tac),
    @tactics.rule_assum_tac(
      @simp.rewrite_rule(
        ths([
          thm("wasm_bool_zero"),
          thm("val_ugt"),
          @words.thm("VAL_WORD"),
          @words.thm("DIMINDEX_32"),
        ]),
      ),
    ),
    @tactics.rule_assum_tac(t => @equal.conv_rule(@calc_num.num_reduce_conv, t)),
    src_fact_tm(
      "sd_dup_dst_copy",
      [
        @proofutil.app("val", [s_mlen]),
        @proofutil.app("val", [out]),
        @proofutil.app("val", [pos]),
        @proofutil.app("val", [s_mdist]),
        r1,
        b1,
      ],
      @int.asm_arith_tac,
    ),
    @tactics.rule_assum_tac(
      @simp.rewrite_rule(ths([@words.thm("WORD_VAL")])),
    ),
    @tactics.mp_tac(
      @proofutil.at_term(
        "sd_dup_emit_spec",
        [
          @proofutil.app("val", [s_mlen]),
          @proofutil.app("val", [out]),
          @proofutil.app("val", [pos]),
          @proofutil.app("val", [s_mdist]),
          w0,
          r1,
          b1,
        ],
      ),
    ),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([
        @int.asm_arith_tac,
        @tactics.disch_then(t => {
          @tactics.strip_assume_tac(
            @simp.rewrite_rule(ths([@words.thm("WORD_VAL")]))(t),
          )
        }),
      ]),
    ),
    @proofutil.have_tm(
      elab_sc(
        @quote.q(
          "val(word_and(word_add(pos,s_mlen_v),word(32767))) == MOD(val(pos)+val(s_mlen_v),32768)",
        ),
      ),
      seq([
        rw([thm("sd_fl_and32767")]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        arw([]),
      ]),
    ),
    @proofutil.have_tm(
      elab_sc(@quote.q("val(word_and(word_add(pos,s_mlen_v),word(32767))) < 32768")),
      seq([arw([]), rw([@arith.thm("MOD_LT_EQ"), nz_32768])]),
    ),
    @proofutil.exs_term([
      @proofutil.app("SUC", [k]),
      elab_sc(@quote.q("q1+val(s_w_v)+val(s_d_v)+val(s_dk_v)")),
      dup_r_term,
      dup_b_term,
      sc_with([
        (13, dup_rpos),
        (14, cur_),
        (15, avail_),
        (16, rem_),
        (17, chunk_),
      ]),
    ]),
    rw([@pair.thm("FST"), @pair.thm("SND")]),
    @tactics.repeat_tac(@tactics.conj_tac),
    g => {
      if @logic.head_name(g.1) == "sd_fast_trace" {
        match_trace_tac(g)
      } else if @logic.head_name(g.1) == "star" {
        seq([
          @proofutil.have_tm(
            @quote.elab_term(
              @quote.q(
                (
                  #|val(word_add(word_add(dst,off),out))-val(word_add(dst,off)) == val(out) &&
                  #|val(word_add(word_add(p,word(8192)),pos))-val(word_add(p,word(8192))) == val(pos)
                ),
              ),
              ctx~,
            ),
            @int.asm_arith_tac,
          ),
          @tactics.pop_assum(ep => {
            let (e_out, e_pos) = (@bool.conjunct1(ep), @bool.conjunct2(ep))
            @tactics.first_assum(h_star => {
              guard @logic.head_name(@kernel.concl(h_star)) == "star" else {
                return @tactics.no_tac
              }
              @tactics.first_assum(h_dc => {
                guard @basics.is_eq(@kernel.concl(h_dc)) &&
                  @logic.head_name(@equal.lhs(@kernel.concl(h_dc))) == "APPEND" else {
                  return @tactics.no_tac
                }
                let h1 = @simp.pure_rewrite_rule(ths([e_out, e_pos]))(h_star)
                let h2 = @simp.pure_rewrite_rule(ths([h_dc]))(h1)
                @tactics.accept_tac(h2)
              })
            })
          }),
        ])(g)
      } else {
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(seq([fl_norm_len_dist, @int.asm_arith_tac])),
            @logic.solve(
              seq([
                arw([
                  @words.thm("VAL_WORD"),
                  @words.thm("DIMINDEX_32"),
                  @lists.thm("APPEND_ASSOC"),
                ]),
                @tactics.conv_tac(@calc_num.num_reduce_conv),
                @int.asm_arith_tac,
              ]),
            ),
            @logic.solve(@int.asm_arith_tac),
          ]),
        )(g)
      }
    },
  ])

  let emit_then_tail = src_fragment(
    "sd_fl_source_dup_tail",
    rp,
    fl_view_rb(dup_locs, dup_done_fact, rd, b1, false),
    emit_then[15:].to_owned(),
    loop_back,
    emit_in_ls_tm,
    rules=["sd_fl_dst_copy3"] + @logic.step_rules,
    rws=fl_rws,
    vcs=[
      seq([
        ring_base_fact,
        src_fact_q("val_add_nowrap", [@quote.q("dst"), @quote.q("off")], ctx, @int.asm_arith_tac),
        src_fact_tm("val_add_nowrap", [ring_ptr_tm, pos], @int.asm_arith_tac),
        src_fact_tm("val_add_nowrap", [dbase_tm, out], @int.asm_arith_tac),
        fl_norm_len_dist,
        @int.asm_arith_tac,
      ]),
      emit_then_tail_vc,
      emit_then_tail_vc,
    ],
  ).hide_vars(dup_vars)

  let emit_else_prep = src_fragment(
    "sd_fl_source_copy_prep",
    rp,
    emit_no_pre,
    emit_else[:2].to_owned(),
    copy_enter,
    emit_in_ls_tm,
    rules=fl_rules,
    rws=fl_rws,
    vcs=[
      seq([
        @proofutil.have_tm(
          elab_sc(@quote.q("!(s_mdist_v == word(0))")),
          @logic.solve(
            seq([
              rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0")]),
              @int.asm_arith_tac,
            ]),
          ),
        ),
        @proofutil.exs_term([r1, b1]),
        @tactics.repeat_tac(@tactics.conj_tac),
        g => {
          if @basics.is_forall(g.1) {
            fl_forall_tac(g)
          } else {
            @tactics.first(
              @list.List([
                @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                @logic.solve(
                  seq([
                    @tactics.match_mp_tac(thm("sd_fl_emit_run_x")),
                    @tactics.first_assum(t => @tactics.accept_tac(t)),
                  ]),
                ),
                @logic.solve(
                  seq([
                    @tactics.match_mp_tac(@equal.gsym(@arith.thm("MOD_LT"))),
                    @int.asm_arith_tac,
                  ]),
                ),
                @logic.solve(seq([fl_norm_len_dist, @int.asm_arith_tac])),
                @logic.solve(@int.asm_arith_tac),
              ]),
            )(g)
          }
        },
      ]),
    ],
  )

  let emit_else_tail_vc = seq([
    src_fact_tm("val_add_nowrap", [hist, s_mlen], @int.asm_arith_tac),
    @tactics.rule_assum_tac(
      @simp.rewrite_rule(
        ths([
          thm("wasm_bool_zero"),
          thm("val_ugt"),
          @words.thm("VAL_WORD"),
          @words.thm("DIMINDEX_32"),
        ]),
      ),
    ),
    @tactics.rule_assum_tac(t => @equal.conv_rule(@calc_num.num_reduce_conv, t)),
    @proofutil.exs_term([
      @proofutil.app("SUC", [k]),
      elab_sc(@quote.q("q1+val(s_w_v)+val(s_d_v)+val(s_dk_v)")),
      rc,
      bc,
      sc_with([(1, bbyte), (16, rem_)]),
    ]),
    rw([@pair.thm("FST"), @pair.thm("SND")]),
    @tactics.repeat_tac(@tactics.conj_tac),
    g => {
      if @logic.head_name(g.1) == "sd_fast_trace" {
        match_trace_tac(g)
      } else {
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(seq([fl_norm_len_dist, @int.asm_arith_tac])),
            @logic.solve(
              seq([
                arw([
                  @words.thm("VAL_WORD"),
                  @words.thm("DIMINDEX_32"),
                  @lists.thm("APPEND_ASSOC"),
                ]),
                @tactics.conv_tac(@calc_num.num_reduce_conv),
                @int.asm_arith_tac,
              ]),
            ),
            @logic.solve(@int.asm_arith_tac),
          ]),
        )(g)
      }
    },
  ])

  let emit_else_tail = src_fragment(
    "sd_fl_source_copy_tail",
    rp,
    fl_view_rb(copy_locs, copy_done_fact, rc, bc, false),
    emit_else[3:].to_owned(),
    loop_back,
    emit_in_ls_tm,
    rules=fl_rules,
    rws=fl_rws,
    vcs=[emit_else_tail_vc, emit_else_tail_vc],
  ).hide_vars(copy_vars)

  let emit_yes = emit_then_prep.then_(dup_piece).then_(emit_then_tail)
  let emit_no = emit_else_prep.then_(copy_piece).then_(emit_else_tail)
  let (emit_if_pre, emit_br) = src_if_empty(emit_yes, emit_no)

  let frag_emit_cmp = src_fragment(
    "sd_fl_source_emit_cmp",
    rp,
    fl_view(std_locs, after_commit_fact),
    tok_ops[commit_if_idx + 1:emit_if_idx].to_owned(),
    emit_if_pre,
    tok_ls_tm,
    rules=fl_rules,
    rws=fl_rws,
    vcs=[
      seq([
        @tactics.try_tac(@tactics.exists_tac(emit_cond_tm)),
        rw([]),
        @class.cond_cases_tac,
        arw([thm("st"), @lists.thm("APPEND_ASSOC")]),
      ]),
    ],
  )
  let frag_emit_back = src_fragment(
    "sd_fl_source_emit_br",
    rp,
    fl_view(std_locs, with_inv(@quote.q("inv_v && val(cap)-val(out) < trank"))),
    tok_ops[emit_if_idx + 1:].to_owned(),
    loop_exit,
    tok_ls_tm,
    rules=fl_rules,
    rws=fl_rws,
    vcs=[fl_exit_vc],
  ).hide_vars(fl_state_vars)
  let frag_emit = frag_emit_cmp
    .then_(emit_br)
    .hide_vars(fl_state_vars)
    .then_(frag_emit_back)

  let tok_blk = frag_head_refill
    .then_(frag_ll)
    .then_(frag_lit)
    .then_(frag_mlen)
    .then_(frag_dist)
    .then_(frag_commit)
    .then_(frag_emit)
    .ranked(
      "sd_fl_source_tok_loop",
      trank,
      @quote.elab_term(@quote.q("val(cap)+1"), ctx~),
      loop_enter,
      fl_ranked_tac(
        @quote.elab_term(@quote.q("val(cap)-val(out)"), ctx~),
        fl_state_vars,
      ),
      fl_ranked_tac(
        @quote.elab_term(@quote.q("val(cap)-val(out)"), ctx~),
        fl_state_vars,
      ),
    )
    .block()

  // C. Epilogue `top_ops[blk_idx + 1:]`
  let epi_if_idx = blk_idx + 4
  assert_eq(@logic.head_name(top_ops[epi_if_idx]), "If")
  let epi_mid_fact = with_inv(@quote.q("inv_v && val(c4) < val(out)"))
  let epi_mid = fl_ex(epi_mid_fact)

  let epi_check = src_fragment(
    "sd_fl_source_epi_check",
    rp,
    fl_view(std_locs, fl_inv_fact),
    top_ops[blk_idx + 1:epi_if_idx + 1].to_owned(),
    epi_mid,
    rp_ls,
    rules=fl_rules,
    rws=fl_rws,
    vcs=[
      // VC 1: `out == c4` -> `Return 0`
      seq([
        @tactics.first_assum(t => {
          guard @logic.head_name(@kernel.concl(t)) == "sd_fast_trace" else {
            return @tactics.no_tac
          }
          @tactics.mp_tac(@drule.match_mp(thm("sd_fast_trace_progress"))(t))
        }),
        @tactics.first_assum(t => {
          guard @basics.is_eq(@kernel.concl(t)) &&
            @basics.aconv(@equal.lhs(@kernel.concl(t)), out) else {
            return @tactics.no_tac
          }
          @tactics.disch_then(u => {
            @tactics.strip_assume_tac(@simp.rewrite_rule(ths([t]))(u))
          })
        }),
        @proofutil.exs_term([nil_val, @proofutil.values_term([w0])]),
        rw([@lists.thm("APPEND")]),
        @tactics.disj1_tac,
        @logic.subst_only("b1"),
        @logic.subst_only("r1"),
        arw([]),
      ]),
      // VC 2: `!(out == c4)` -> `val(c4) < val(out)` -> `epi_mid`
      seq([
        @tactics.first_x_assum(t => {
          let c = @kernel.concl(t)
          guard @basics.is_neg(c) && @basics.is_eq(@basics.dest_neg(c)) else {
            return @tactics.no_tac
          }
          @tactics.mp_tac(t)
        }),
        rw([@equal.gsym(@words.thm("VAL_EQ"))]),
        @tactics.disch_tac,
        @proofutil.exs_term([k, q1, r1, b1, sc_var]),
        arw([@lists.thm("APPEND_ASSOC")]),
        @int.asm_arith_tac,
      ]),
    ],
  ).hide_vars(fl_state_vars)

  let epi_post_front = @equal.rhs(
    @kernel.concl(@simp.pure_rewrite_conv(ths([thm("sd_fl_mem_swap")]))(post)),
  )
  let epi_store = src_fragment(
    "sd_fl_source_epi_store",
    rp,
    fl_view_rb(std_locs, epi_mid_fact, r1, b1, true),
    top_ops[epi_if_idx + 1:].to_owned(),
    epi_post_front,
    rp_ls,
    rules=fl_rules,
    rws=fl_rws,
    vcs=[
      seq([
        src_fact_tm(
          "sd_fast_trace_progress",
          [
            k,
            ll,
            dd,
            @quote.elab_term(@quote.q("APPEND(base,input)"), ctx~),
            @proofutil.app("val", [c44]),
            q0,
            @proofutil.app("val", [c56]),
            @proofutil.app("val", [c60]),
            @proofutil.app("val", [c4]),
            ring,
            buf,
            q1,
            @proofutil.app("val", [hist]),
            @proofutil.app("val", [pos]),
            @proofutil.app("val", [out]),
            r1,
            b1,
          ],
          @tactics.first_assum(t => @tactics.accept_tac(t)),
        ),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("0 < k"), ctx~),
          @tactics.thenl(
            @class.asm_cases_tac(@quote.elab_term(@quote.q("k == 0"), ctx~)),
            @list.List([
              seq([
                @logic.subst_only("k"),
                @tactics.rule_assum_tac(
                  @simp.rewrite_rule(ths([thm("sd_fast_trace")])),
                ),
                @int.asm_arith_tac,
              ]),
              @int.asm_arith_tac,
            ]),
          ),
        ),
        @proofutil.have_tm(
          @quote.elab_term(
            @quote.q("val(word_jushr(nbits,word(3))) == DIV(val(nbits),8)"),
            ctx~,
          ),
          seq([
            rw([
              @words.thm("word_jushr"),
              @words.thm("VAL_WORD_USHR"),
              @words.thm("VAL_WORD"),
              @words.thm("DIMINDEX_32"),
            ]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            rw([]),
          ]),
        ),
        @proofutil.have_tm(
          @quote.elab_term(
            @quote.q("val(word_and(nbits,word(7))) == MOD(val(nbits),8)"),
            ctx~,
          ),
          seq([
            rw([thm("sd_fl_and7")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            rw([]),
          ]),
        ),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("MOD(val(nbits),8) < 8"), ctx~),
          seq([
            @tactics.assume_tac(
              @bool.conjunct2(
                @bool.mp(
                  @bool.ispecl(
                    @list.List([
                      @proofutil.app("val", [nbits]),
                      @proofutil.nat(8),
                    ]),
                    @arith.thm("DIVISION"),
                  ),
                  nz_8,
                ),
              ),
            ),
            @int.asm_arith_tac,
          ]),
        ),
        src_fact_tm(
          "sd_fl_putback",
          [
            @quote.elab_term(@quote.q("LENGTH(base)"), ctx~),
            @proofutil.app("val", [c0]),
            @proofutil.app("val", [c52]),
            q0,
            @proofutil.app("val", [used]),
            @proofutil.app("val", [nbits]),
            q1,
          ],
          @int.asm_arith_tac,
        ),
        src_fact_tm(
          "val_sub_nowrap",
          [used, @quote.elab_term(@quote.q("word_jushr(nbits,word(3))"), ctx~)],
          @int.asm_arith_tac,
        ),
        src_fact_tm(
          "sd_fl_mask_bits",
          [
            @quote.elab_term(@quote.q("APPEND(base,input)"), ctx~),
            q1,
            bitbuf,
            @proofutil.app("val", [nbits]),
            @quote.elab_term(@quote.q("word_and(nbits,word(7))"), ctx~),
          ],
          seq([
            @tactics.mp_tac(
              @bool.mp(
                @bool.ispecl(
                  @list.List([
                    @proofutil.app("val", [nbits]),
                    @proofutil.nat(8),
                  ]),
                  @arith.thm("DIVISION"),
                ),
                nz_8,
              ),
            ),
            @int.asm_arith_tac,
          ]),
        ),
        @tactics.disj2_tac,
        @proofutil.exs_term([
          k,
          @quote.elab_term(
            @quote.q("word_sub(used,word_jushr(nbits,word(3)))"),
            ctx~,
          ),
          out,
          @quote.elab_term(
            @quote.q(
              "word_and(bitbuf,word_sub(word_jshl(word(1),word_and(nbits,word(7))),word(1)))",
            ),
            ctx~,
          ),
          @quote.elab_term(@quote.q("word_and(nbits,word(7))"), ctx~),
          hist,
          pos,
          q1,
          r1,
          b1,
        ]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            @logic.solve(arw([@lists.thm("APPEND_ASSOC")])),
            @logic.solve(@int.asm_arith_tac),
          ]),
        ),
      ]),
    ],
  )
    .hide_vars(fl_state_vars)
    .with_pre(epi_mid, rw([thm("sd_fl_mem_swap")]))
    .with_post(
      post,
      seq([@simp.pure_rewrite_tac(ths([thm("sd_fl_mem_swap")])), rw([])]),
    )

  let full = prologue.then_(tok_blk).then_(epi_check).then_(epi_store)
  close_source_total(
    "sd_fast_loop_source",
    fast_loop_func,
    z31,
    pre,
    post,
    [
      p, src, i, n, dst, off, cap, c0, c4, c40, c44, c48, c52, c56, c60, base,
      input, buf, llroot, droot, ring, ll, dd, q0, fp,
    ],
    args,
    full,
    cost_vars=[cap],
    code_doc="Inline fast_loop from zlib.wasm/raw/stream_decode/fast.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="Inline WAT fast_loop decodes multi-token RFC 1951 literals and matches from 9-bit and 6-bit LSB-first root tables with >= 8 input bytes and >= 258 output bytes headroom, matching sd_fast_trace and restoring byte-aligned bit-reservoir cursors.",
  )
}

///|
fn sd_prove_source_kernels() -> Unit raise {
  prove_inflate_init_source()
  prove_leaf_memory_sources()
  prove_scan_nul_source()
  prove_emit_source()
  prove_field_source()
  prove_build_source()
  prove_symbol_source()
  prove_fast_root_source()
  prove_fast_loop_source()
}

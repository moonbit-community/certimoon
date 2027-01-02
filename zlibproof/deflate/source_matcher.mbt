// Source inline-WAT total-correctness proof for `standard_scan` in
// `zlib.wasm/raw/deflate/matcher.wasm.mbt`, reusing the hash-chain LZ77
// matcher and fixed-token pricing definitions/lemmas from `standard_*.mbt`
// and `fast_*.mbt` directly over `standard_scan_func` (`@wasm.WasmFunc`).

///|
fn prove_source_matcher_access_rules() -> Unit raise {
  let w = @words.thm
  let ctx = [
    src_value_var("v"),
    src_value_var("l"),
    src_word_var("hp"),
    src_bytes_var("hist"),
    src_word_var("src"),
    src_bytes_var("xs"),
    src_word_var("heads"),
    src_words_var("slots"),
    src_word_var("prev"),
    src_bytes_var("data"),
    src_word_var("tp"),
    src_words_var("pool"),
    src_frame_var(),
    src_word_var("j"),
    src_word_var("i"),
    src_word_var("k"),
    src_word_var("x"),
    src_word_var("d_w"),
    src_num_var("from"),
    src_num_var("n_num"),
    src_num_var("al"),
    @kernel.mk_var("b", @quote.elab_type(@quote.qty("Word[8]"))),
  ]

  // Source operand-order lemmas shared by `standard_scan` and `basic_block`
  let _ = @logic.lemma_q(
    "src_literal_price",
    @quote.q(
      "∀ b : Word[8], word_add(word(8),wasm_bool(word_uge((word_zx(b) : Word[32]),word(144)))) == word(enc_token_cost(EmitByte(b)))",
    ),
    seq([gen(), rw([w("WORD_ADD_SYM"), thm("enc_literal_price")])]),
  )
  let _ = @logic.lemma_q(
    "src_len_price",
    @quote.q(
      "∀ i : Num, i < 29 → word_add(word(12),wasm_bool(word_uge((word(i+257) : Word[32]),word(280)))) == word(fixed_width(i+257)+5)",
    ),
    seq([strip(), asimp([w("WORD_ADD_SYM"), thm("enc_len_price")])]),
  )
  let _ = @logic.lemma_q(
    "src_length_uint",
    @quote.q(
      (
        #|∀ n : Num, 3 <= n && n <= 257 →
        #|  word_sub((word(29) : Word[32]),word(word_clz(word_or((word(n-3) : Word[32]),word(4))))) == word(SND(length_formula(fixed_length_index(n)))) &&
        #|  word_add(word_jushr((word(n-3) : Word[32]),word(SND(length_formula(fixed_length_index(n))))),word_jshl(word(SND(length_formula(fixed_length_index(n)))),word(2))) == word(fixed_length_index(n)) &&
        #|  word_and((word(n-3) : Word[32]),word_sub(word_jshl(word(1),word(SND(length_formula(fixed_length_index(n))))),word(1))) == word(n-FST(length_formula(fixed_length_index(n))))
      ),
    ),
    seq([
      strip(),
      @tactics.mp_tac(
        @proofutil.at_q("enc_length_uint", [@quote.q("n")], ctx=[src_num_var("n")]),
      ),
      arw([]),
      strip(),
      arw([w("WORD_ADD_SYM")]),
    ]),
  )
  let _ = @logic.lemma_q(
    "src_distance_uint",
    @quote.q(
      (
        #|∀ n : Num, 1 <= n && n <= 32768 →
        #|  word_sub((word(30) : Word[32]),word(word_clz(word_or((word(n-1) : Word[32]),word(2))))) == word(SND(distance_formula(fixed_distance_index(n)))) &&
        #|  word_add(word_jushr((word(n-1) : Word[32]),word(SND(distance_formula(fixed_distance_index(n))))),word_jshl(word(SND(distance_formula(fixed_distance_index(n)))),word(1))) == word(fixed_distance_index(n)) &&
        #|  word_and((word(n-1) : Word[32]),word_sub(word_jshl(word(1),word(SND(distance_formula(fixed_distance_index(n))))),word(1))) == word(n-FST(distance_formula(fixed_distance_index(n))))
      ),
    ),
    seq([
      strip(),
      @tactics.mp_tac(
        @proofutil.at_q("enc_distance_uint", [@quote.q("n")], ctx=[src_num_var("n")]),
      ),
      arw([]),
      strip(),
      arw([w("WORD_ADD_SYM")]),
    ]),
  )

  // Window byte load with source `word_ult(j, word(LENGTH(hist)))` and `word_add(hp, j)`
  let win_addr_eq = @tactics.prove(
    @quote.elab_term(
      @quote.q(
        (
          #|(if wasm_bool(word_ugt(word(LENGTH(hist)),j)) == word(0) {
          #|  word_add(src,word_sub(j,word(LENGTH(hist))))
          #|} else {
          #|  word_add(j,hp)
          #|}) ==
          #|(if wasm_bool(word_ult(j,word(LENGTH(hist)))) == word(0) {
          #|  word_add(src,word_sub(j,word(LENGTH(hist))))
          #|} else {
          #|  word_add(hp,j)
          #|})
        ),
      ),
      ctx~,
    ),
    seq([
      rw([
        thm("wasm_bool_zero"),
        thm("val_ugt"),
        thm("val_ult"),
        @logic.arith_q(@quote.q("∀ a : Num, ∀ b : Num, (a > b) == (b < a)")),
      ]),
      @class.cond_cases_tac,
      rw([w("WORD_ADD_SYM")]),
    ]),
  )
  @logic.record(
    "src_window_load",
    @bool.gen_all(
      @equal.subs(
        ths([win_addr_eq]),
        @bool.spec_all(thm("enc_window_load")),
      ),
    ),
  )

  // Seed byte load with `word_add(k, if ...)` (constant 1 or 2 on left of `i32.add`)
  let seed_addr_eq = @tactics.prove(
    @quote.elab_term(
      @quote.q(
        (
          #|word_add(
          #|  if wasm_bool(word_ult(word_add(i,k),word(LENGTH(hist)))) == word(0) {
          #|    word_add(src,word_sub(i,word(LENGTH(hist))))
          #|  } else {
          #|    word_add(hp,i)
          #|  },
          #|  k) ==
          #|word_add(
          #|  k,
          #|  if wasm_bool(word_ult(word_add(i,k),word(LENGTH(hist)))) == word(0) {
          #|    word_add(src,word_sub(i,word(LENGTH(hist))))
          #|  } else {
          #|    word_add(hp,i)
          #|  })
        ),
      ),
      ctx~,
    ),
    rw([w("WORD_ADD_SYM")]),
  )
  @logic.record(
    "src_seed_byte",
    @bool.gen_all(
      @equal.subs(
        ths([seed_addr_eq]),
        @bool.spec_all(thm("enc_seed_byte")),
      ),
    ),
  )

  // 32-bit 4-byte comparison loads with source operand order (`word_add(q_ptr, k)` and `word_add(word_add(src, i), k)`)
  let win32_eq = @tactics.prove(
    @quote.elab_term(
      @quote.q(
        (
          #|word_add(
          #|  k,
          #|  if from < LENGTH(hist) {
          #|    word_add(hp,word(from))
          #|  } else {
          #|    word_add(src,word_sub(word(from),word(LENGTH(hist))))
          #|  }) ==
          #|word_add(
          #|  if from < LENGTH(hist) {
          #|    word_add(hp,word(from))
          #|  } else {
          #|    word_add(src,word_sub(word(from),word(LENGTH(hist))))
          #|  },
          #|  k)
        ),
      ),
      ctx~,
    ),
    rw([w("WORD_ADD_SYM")]),
  )
  @logic.record(
    "src_window_load32",
    @bool.gen_all(
      @equal.subs(
        ths([win32_eq]),
        @bool.spec_all(thm("enc_window_load32")),
      ),
    ),
  )
  let src32_k_eq = @tactics.prove(
    @quote.elab_term(
      @quote.q("word_add(k,word_add(src,i)) == word_add(word_add(src,i),k)"),
      ctx~,
    ),
    rw([w("WORD_ADD_SYM")]),
  )
  @logic.record(
    "src_src_load32_k",
    @bool.gen_all(
      @equal.subs(
        ths([src32_k_eq]),
        @bool.spec_all(thm("enc_src_load32_k")),
      ),
    ),
  )

  // Alignment-polymorphic hash-head 32-bit load/store (`src_heads_load`, `src_heads_store`)
  let _ = @logic.lemma_q(
    "src_heads_load",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value],
        #|∀ hp : Word[32], ∀ hist : List[Word[8]], ∀ src : Word[32], ∀ xs : List[Word[8]],
        #|∀ heads : Word[32], ∀ slots : List[Word[32]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ x : Word[32], ∀ al : Num,
        #|  val(heads)+65536 <= 4294967296 && LENGTH(slots) == 16384 →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(heads,word_jshl(word_jushr(x,word(18)),word(2)))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(pts(val(hp),hist),star(pts(val(src),xs),star(arr(val(heads),slots),fp(gs,ms))),h)),
        #|    [Load(T_i32,NONE,al,0)],
        #|    st(APPEND(v,[V_num(ConstInt32(EL(val(word_jushr(x,word(18))),slots)))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(pts(val(hp),hist),star(pts(val(src),xs),star(arr(val(heads),slots),fp(gs,ms))),h)))
      ),
    ),
    seq([
      strip(),
      @tactics.mp_tac(
        @equal.beta_rule(
          @proofutil.at_q(
            "st_arr_load_offset",
            [
              @quote.q("v"),
              @quote.q("l"),
              @quote.q("heads"),
              @quote.q("slots"),
              @quote.q(
                "(gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) => star(pts(val(hp),hist),star(pts(val(src),xs),fp(gs,ms)),h)",
              ),
              @quote.q("word_jushr(x,word(18))"),
              @quote.q("al"),
              @quote.q("0"),
            ],
            ctx~,
          ),
        ),
      ),
      @tactics.assume_tac(
        @proofutil.at_q("enc_hash_width", [@quote.q("x")], ctx~),
      ),
      arw([@class.thm("ETA_AX")] + star_rules()),
      calc(),
      arw([@arith.thm("ADD_CLAUSES")] + star_rules()),
    ]),
  )
  let _ = @logic.lemma_q(
    "src_heads_store",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value],
        #|∀ hp : Word[32], ∀ hist : List[Word[8]], ∀ src : Word[32], ∀ xs : List[Word[8]],
        #|∀ heads : Word[32], ∀ slots : List[Word[32]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ x : Word[32], ∀ d_w : Word[32], ∀ al : Num,
        #|  val(heads)+65536 <= 4294967296 && LENGTH(slots) == 16384 →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(heads,word_jshl(word_jushr(x,word(18)),word(2))))),V_num(ConstInt32(d_w))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(pts(val(hp),hist),star(pts(val(src),xs),star(arr(val(heads),slots),fp(gs,ms))),h)),
        #|    [Store(T_i32,NONE,al,0)],
        #|    st(v,l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(pts(val(hp),hist),star(pts(val(src),xs),star(arr(val(heads),list_update(slots,val(word_jushr(x,word(18))),d_w)),fp(gs,ms))),h)))
      ),
    ),
    seq([
      strip(),
      @tactics.mp_tac(
        @equal.beta_rule(
          @proofutil.at_q(
            "st_arr_store_offset",
            [
              @quote.q("v"),
              @quote.q("l"),
              @quote.q("heads"),
              @quote.q("slots"),
              @quote.q(
                "(gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) => star(pts(val(hp),hist),star(pts(val(src),xs),fp(gs,ms)),h)",
              ),
              @quote.q("word_jushr(x,word(18))"),
              @quote.q("al"),
              @quote.q("0"),
              @quote.q("d_w"),
            ],
            ctx~,
          ),
        ),
      ),
      @tactics.assume_tac(
        @proofutil.at_q("enc_hash_width", [@quote.q("x")], ctx~),
      ),
      arw([@class.thm("ETA_AX")] + star_rules()),
      calc(),
      arw([@arith.thm("ADD_CLAUSES")] + star_rules()),
    ]),
  )

  // Alignment-polymorphic 16-bit link table load/store (`src_chain_load`, `src_chain_store`)
  let _ = @logic.lemma_q(
    "src_set_link_store",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ prev : Word[32], ∀ data : List[Word[8]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ j : Word[32], ∀ x : Word[32], ∀ al : Num,
        #|  val(prev)+LENGTH(data) <= 4294967296 && val(j)+2 <= LENGTH(data) →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(prev,j))),V_num(ConstInt32(x))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(pts(val(prev),data),fp(gs,ms),h)),
        #|    [Store(T_i32,SOME(Tp_i16),al,0)],
        #|    st(v,l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(pts(val(prev),enc_set_link(data,j,x)),fp(gs,ms),h)))
      ),
    ),
    seq([
      strip(),
      @tactics.mp_tac(
        @proofutil.at_q(
          "enc_store16_split",
          [
            @quote.q("v"),
            @quote.q("l"),
            @quote.q("val(prev)"),
            @quote.q("take(val(j),data)"),
            @quote.q("take(2,drop(val(j),data))"),
            @quote.q("drop(2,drop(val(j),data))"),
            @quote.q("fp"),
            @quote.q("word_add(prev,j)"),
            @quote.q("al"),
            @quote.q("0"),
            @quote.q("x"),
          ],
          ctx~,
        ),
      ),
      @proofutil.have_tm(
        @quote.elab_term(
          @quote.q("val(j) <= LENGTH(data) && val(prev)+val(j) < 4294967296"),
          ctx~,
        ),
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      asimp([
        thm("enc_set_link"),
        thm("val_add_nowrap"),
        thm("bulk_join"),
        thm("length_take"),
        thm("bulk_slice_length"),
        @arith.thm("ADD_CLAUSES"),
        @class.thm("ETA_AX"),
      ]),
    ]),
  )
  src_rotate_step_rule("src_chain_load", "enc_load16", 2)
  src_rotate_step_rule("src_chain_store", "src_set_link_store", 3)
  src_rotate_step_rule("src_lazy_store", "st_arr_store_offset", 1)
}

///|
fn prove_standard_scan_source() -> Unit raise {
  let w = @words.thm
  let l = @lists.thm
  let a = @arith.thm
  let s = src_state_vars()
  let hp = src_word_var("hp")
  let hist = src_bytes_var("hist")
  let src = src_word_var("src")
  let xs = src_bytes_var("xs")
  let dst = src_word_var("dst")
  let buf = src_bytes_var("buf")
  let wire = src_bytes_var("wire")
  let carry = src_num_var("carry")
  let rembits = src_num_var("rembits")
  let stop = src_bool_var("stop")
  let work = src_word_var("work")
  let m0 = src_word_var("m0")
  let m1 = src_word_var("m1")
  let m4 = src_word_var("m4")
  let m5 = src_word_var("m5")
  let tape0 = src_words_var("tape0")
  let heads0 = src_words_var("heads0")
  let links0 = src_words_var("links0")
  let saved = src_word_var("saved")
  let zfact = src_bool_var("zfact")
  let ts = src_tokens_var("ts")
  let pool = src_words_var("pool")
  let slots = src_words_var("slots")
  let links = src_words_var("links")
  let data = src_bytes_var("data")
  let heads = src_word_var("heads")
  let prev = src_word_var("prev")
  let tp = src_word_var("tp")
  let i = src_num_var("i")
  let j = src_num_var("j")
  let k = src_num_var("k")
  let n = src_num_var("n")
  let d = src_num_var("d")
  let from = src_num_var("from")
  let link = src_num_var("link")
  let limit = src_num_var("limit")
  let budget = src_num_var("budget")
  let fuel = src_num_var("fuel")
  let r = src_num_var("r")
  let delta = src_word_var("delta")
  let flag_w = src_word_var("flag")
  let xv = src_word_var("xv")
  let u_tok = @kernel.mk_var("u", @quote.elab_type(@quote.qty("FixedToken")))
  let t_vars = Array::makei(31, idx => src_word_var("t\{idx}"))
  let v_vars = Array::makei(31, idx => src_word_var("v\{idx}"))
  let fp = src_frame_var()
  let args = src_value_var("args")

  // Match `std_scan_spec()` domain variables (`fast_args + ["links0", "saved"]`)
  let domain_vars = [
    dst, buf, wire, carry, rembits, hp, hist, src, xs, stop, work,
    m0, m1, m4, m5, tape0, heads0, zfact, links0, saved, fp,
  ]
  let zeros = src_zeros_term(26)
  let ctx = s.args() + domain_vars + [
    args, ts, pool, slots, links, data, heads, prev, tp,
    i, j, k, n, d, from, link, limit, budget, fuel, r,
    delta, flag_w, xv, u_tok,
  ] + t_vars + v_vars

  let fast_bounds_tm = @quote.elab_term(
    @quote.q(
      "LENGTH(hist) <= 32768 && LENGTH(xs) <= 32768 && val(hp)+LENGTH(hist) <= 4294967296 && val(src)+LENGTH(xs) <= 4294967296",
    ),
    ctx~,
  )
  let req = src_conjs([
    @quote.elab_term(
      @quote.q(
        (
          #|zfact && LENGTH(buf) < 2147483648 && val(dst)+LENGTH(buf) <= 4294967296 &&
          #|LENGTH(wire) <= LENGTH(buf) && rembits < 8 && carry < EXP(2,rembits)
        ),
      ),
      ctx~,
    ),
    fast_bounds_tm,
    @quote.elab_term(
      @quote.q(
        "val(work)+360512 <= 4294967296 && LENGTH(tape0) == 32768 && LENGTH(heads0) == 16384 && LENGTH(links0) == 32768",
      ),
      ctx~,
    ),
  ])
  let ctl_old = [
    @proofutil.cell_term(work, 0, m0),
    @proofutil.cell_term(work, 4, m1),
    @proofutil.cell_term(work, 8, @proofutil.word32(carry)),
    @proofutil.cell_term(work, 12, @proofutil.word32(rembits)),
    @proofutil.cell_term(work, 16, m4),
    @proofutil.cell_term(work, 20, m5),
  ]
  let pre_mem_h = @kernel.mk_comb(
    @proofutil.stars_term(
      [
        @proofutil.cell_term(work, 327744, saved),
        @quote.elab_term(@quote.q("arr(val(work)+196672,links0)"), ctx~),
      ] +
      ctl_old +
      [
        @proofutil.app("enc_out", [dst, buf, wire]),
        @quote.elab_term(@quote.q("pts(val(hp),hist)"), ctx~),
        @quote.elab_term(@quote.q("pts(val(src),xs)"), ctx~),
        @quote.elab_term(@quote.q("arr(val(work)+64,tape0)"), ctx~),
        @quote.elab_term(@quote.q("arr(val(work)+131136,heads0)"), ctx~),
      ],
      @proofutil.frame_term(fp, s.gs, s.ms),
    ),
    s.h,
  )
  let post_mem_h = @kernel.mk_comb(
    @proofutil.stars_term(
      ctl_old +
      [
        @proofutil.app("enc_out", [dst, buf, wire]),
        @quote.elab_term(@quote.q("pts(val(hp),hist)"), ctx~),
        @quote.elab_term(@quote.q("pts(val(src),xs)"), ctx~),
        @quote.elab_term(
          @quote.q("arr(val(work)+64,APPEND(MAP(enc_token_word,ts),pool))"),
          ctx~,
        ),
        @quote.elab_term(@quote.q("arr(val(work)+131136,slots)"), ctx~),
        @quote.elab_term(@quote.q("arr(val(work)+196672,links)"), ctx~),
        @proofutil.cell_term(
          work,
          327744,
          @quote.elab_term(@quote.q("(word(enc_price(ts)) : Word[32])"), ctx~),
        ),
      ],
      @proofutil.frame_term(fp, s.gs, s.ms),
    ),
    s.h,
  )
  let pre = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @basics.mk_eq(s.lc, @proofutil.app("APPEND", [args, zeros])),
      @quote.elab_term(
        @quote.q(
          "args == [V_num(ConstInt32(hp)),V_num(ConstInt32(word(LENGTH(hist)))),V_num(ConstInt32(src)),V_num(ConstInt32(word(LENGTH(xs)))),V_num(ConstInt32(work))]",
        ),
        ctx~,
      ),
      req,
      pre_mem_h,
    ]),
  )
  let post = s.bind(
    src_conjs([
      zfact,
      src_exs(
        [ts, pool, slots, links],
        src_conjs([
          @quote.elab_term(
            @quote.q("vs == [V_num(ConstInt32(word(LENGTH(ts))))]"),
            ctx~,
          ),
          @quote.elab_term(
            @quote.q(
              "enc_scan(hist,xs,LENGTH(xs),ts) && LENGTH(ts)+LENGTH(pool) == 32768 && LENGTH(slots) == 16384 && LENGTH(links) == 32768",
            ),
            ctx~,
          ),
          post_mem_h,
        ]),
      ),
    ]),
  )

  let zero_w = @proofutil.word32(@proofutil.nat(0))
  let ops = @basics.dest_list(standard_scan_func.code_term()).to_array()
  let seed_blk = @basics.dest_list(@kernel.rand(ops[16])).to_array()
  let seed_ops = @basics.dest_list(@kernel.rand(seed_blk[0])).to_array()
  let tok_blk = @basics.dest_list(@kernel.rand(ops[21])).to_array()
  let tok_ops = @basics.dest_list(@kernel.rand(tok_blk[0])).to_array()
  let lazy_blk = @basics.dest_list(@kernel.rand(tok_ops[6])).to_array()
  let lazy_ops = @basics.dest_list(@kernel.rand(lazy_blk[0])).to_array()
  let probe_blk = @basics.dest_list(@kernel.rand(lazy_ops[34])).to_array()
  let probe_ops = @basics.dest_list(@kernel.rand(probe_blk[0])).to_array()
  let cmp_if_ops = @basics.dest_list(
    @basics.strip_comb(probe_ops[41]).1.to_array()[1],
  ).to_array()
  let diff_ops = @basics.dest_list(@kernel.rand(cmp_if_ops[2])).to_array()
  let fast_if_ops = @basics.dest_list(
    @basics.strip_comb(diff_ops[9]).1.to_array()[1],
  ).to_array()
  let ext4_blk = @basics.dest_list(@kernel.rand(fast_if_ops[13])).to_array()
  let ext4_ops = @basics.dest_list(@kernel.rand(ext4_blk[0])).to_array()
  let byte_ops = @basics.dest_list(@kernel.rand(diff_ops[10])).to_array()
  let lazy_dec_if = @basics.dest_list(
    @basics.strip_comb(lazy_ops[46]).1.to_array()[1],
  ).to_array()
  let pack_if_arms = @basics.strip_comb(tok_ops[14]).1.to_array()
  let lit_arm_ops = @basics.dest_list(pack_if_arms[1]).to_array()
  let match_arm_ops = @basics.dest_list(pack_if_arms[2]).to_array()

  // Base 31-register builder (`0..30`)
  let base_regs = () => {
    let a = v_vars.copy()
    a[0] = hp
    a[1] = @quote.elab_term(@quote.q("(word(LENGTH(hist)) : Word[32])"), ctx~)
    a[2] = src
    a[3] = @quote.elab_term(@quote.q("(word(LENGTH(xs)) : Word[32])"), ctx~)
    a
  }
  let rp_var = src_assertion("rp")

  // ==========================================================================
  // Component A: Hash-chain seeding loop (`ops[16]`)
  // ==========================================================================
  let seed_temps = [9, 10, 14, 15]
  let seed_regs = (tvs : Array[@kernel.Term]) => {
    let a = base_regs()
    a[5] = heads
    a[6] = prev
    a[8] = @proofutil.word32(i)
    for idx in seed_temps {
      a[idx] = tvs[idx]
    }
    a
  }
  let seed_mem_h = @quote.elab_term(
    @quote.q(
      "star(pts(val(hp),hist),star(pts(val(src),xs),star(arr(val(heads),slots),star(pts(val(prev),data),fp(gs,ms)))),h)",
    ),
    ctx~,
  )
  let seed_req = src_conjs([
    fast_bounds_tm,
    @quote.elab_term(
      @quote.q(
        "val(heads)+65536 <= 4294967296 && LENGTH(slots) == 16384 && val(prev)+131072 <= 4294967296 && LENGTH(data) == 131072",
      ),
      ctx~,
    ),
  ])
  let seed_state = (extra_tm : @kernel.Term) => {
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [i, slots, data] + seed_temps.map(idx => t_vars[idx]),
          src_conjs([
            seed_req,
            @quote.elab_term(@quote.q("i <= LENGTH(hist)+LENGTH(xs)"), ctx~),
            extra_tm,
            @basics.mk_eq(s.lc, @proofutil.values_term(seed_regs(t_vars))),
            seed_mem_h,
          ]),
        ),
      ]),
    )
  }
  let seed_done = seed_state(@quote.elab_term(@quote.q("true")))
  let seed_dec = seed_state(
    @quote.elab_term(@quote.q("(LENGTH(hist)+LENGTH(xs))-i < r"), ctx~),
  )
  let labs_v = @kernel.mk_var(
    "labs",
    @quote.elab_type(
      @quote.qty(
        "List[(List[Value], List[Value], List[Value], Num, (Num) -> Option[Word[8]]) -> Bool]",
      ),
    ),
  )
  let seed_labs = [seed_dec, seed_done]
  let seed_fixed_vs = Array::makei(31, idx => idx)
    .filter(idx => idx >= 4 && idx != 5 && idx != 6 && idx != 8 && !seed_temps.contains(idx))
    .map(idx => v_vars[idx])
  let seed_scope = [hp, hist, src, xs, heads, prev, fp, rp_var, labs_v, r] + seed_fixed_vs
  let seed_test = seq([
    both([
      thm("val_ugt"),
      thm("val_ule"),
      thm("val_uge"),
      thm("val_ult"),
      thm("wasm_bool_zero"),
      thm("zand_bool"),
      @equal.gsym(w("WORD_ADD")),
    ]),
    val_words_tac(),
  ])
  let seed_active_fact = src_conjs([
    seed_req,
    @quote.elab_term(
      @quote.q("i+3 <= LENGTH(hist)+LENGTH(xs) && (LENGTH(hist)+LENGTH(xs))-i == r"),
      ctx~,
    ),
  ])
  let seed_loaded_st = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [xv, t_vars[14], t_vars[15]],
        src_conjs([
          seed_active_fact,
          @basics.mk_eq(
            s.lc,
            @proofutil.values_term({
              let a = seed_regs(t_vars)
              a[9] = v_vars[9]
              a[10] = xv
              a
            }),
          ),
          seed_mem_h,
        ]),
      ),
    ]),
  )
  let sd0 = src_fragment(
    "src_scan_seed_exit",
    seed_scope + [i, slots, data] + seed_temps.map(idx => v_vars[idx]),
    rp_var,
    s.join(
      seed_regs(v_vars),
      src_conjs([
        seed_req,
        @quote.elab_term(
          @quote.q("i <= LENGTH(hist)+LENGTH(xs) && (LENGTH(hist)+LENGTH(xs))-i == r"),
          ctx~,
        ),
      ]),
      seed_mem_h,
    ),
    seed_ops[:8].to_owned(),
    s.join(seed_regs(v_vars), seed_active_fact, seed_mem_h),
    seed_labs,
    [
      @int.arith_tac,
      seq([
        seed_test,
        src_exs_term(
          [i, slots, data] + seed_temps.map(idx => v_vars[idx]),
        ),
        arw([]),
      ]),
      seq([seed_test, arw([]), @int.asm_arith_tac]),
    ],
    labs_tail=labs_v,
  )
  let sd1 = src_fragment(
    "src_scan_seed_trigram",
    seed_scope + [i, slots, data] + seed_temps.map(idx => v_vars[idx]),
    rp_var,
    s.join(seed_regs(v_vars), seed_active_fact, seed_mem_h),
    seed_ops[8:20].to_owned(),
    seed_loaded_st,
    seed_labs,
    [
      seq([
        seed_test,
        @proofutil.have_tm(
          @quote.elab_term(
            @quote.q(
              "val(word_sub((word(i) : Word[32]),word(LENGTH(hist)))) == i-LENGTH(hist)",
            ),
            ctx~,
          ),
          seq([
            @tactics.mp_tac(
              @proofutil.at_q("enc_sub", [@quote.q("i"), @quote.q("LENGTH(hist)")], ctx~),
            ),
            @tactics.thenl(
              @tactics.ants_tac,
              @list.List([
                @int.asm_arith_tac,
                seq([@tactics.disch_tac, arw([]), val_words_tac()]),
              ]),
            ),
          ]),
        ),
        arw([]),
        @int.asm_arith_tac,
      ]),
      seq([seed_test, arw([]), @int.asm_arith_tac]),
      seq([seed_test, arw([]), @int.asm_arith_tac]),
      seq([seed_test, arw([]), @int.asm_arith_tac]),
      seq([seed_test, arw([]), @int.asm_arith_tac]),
    ],
    rules=["enc_src_load32", "enc_hist_load32", "src_window_load", "src_seed_byte"] + store_rules,
    labs_tail=labs_v,
  )
  let sd2 = src_fragment(
    "src_scan_seed_link",
    seed_scope + [i, slots, data, v_vars[9]],
    rp_var,
    seed_loaded_st,
    seed_ops[20:].to_owned(),
    seed_done,
    seed_labs,
    [
      seq([
        src_get_fact_q("enc_chain_index", [@quote.q("i")], ctx~),
        arw([]),
        @int.asm_arith_tac,
      ]),
      @int.arith_tac,
      seq([
        src_get_fact_q("enc_chain_index", [@quote.q("i")], ctx~),
        src_exs_term([@quote.elab_term(@quote.q("i+1"), ctx~)]),
        chain_witness("list_update", 3),
        chain_witness("enc_set_link", 3),
        asimp([thm("enc_update_length"), thm("enc_set_link_size")]),
        arw([@equal.gsym(w("WORD_ADD"))]),
        @int.asm_arith_tac,
      ]),
    ],
    rules=["src_heads_load", "src_chain_store", "src_heads_store"] + store_rules,
    labs_tail=labs_v,
  )
  let seed_proj = seq([
    strip(),
    arw([]),
    src_exs_term([
      @quote.elab_term(@quote.q("(LENGTH(hist)+LENGTH(xs))-i"), ctx~),
    ]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([
          src_exs_term(
            [i, slots, data] + seed_temps.map(idx => t_vars[idx]),
          ),
          arw([]),
        ]),
      ]),
    ),
  ])
  let seed_loop = sd0
    .src_then(sd1)
    .src_then(sd2)
    .src_hide([i, slots, data] + seed_temps.map(idx => v_vars[idx]))
    .src_ranked(
      "src_scan_seed_loop",
      r,
      @quote.elab_term(@quote.q("LENGTH(hist)+LENGTH(xs)"), ctx~),
      seed_done,
      seed_proj,
      seed_proj,
    )
    .src_block()

  // ==========================================================================
  // Component B: Candidate match extension (`cmp_if_ops[2]` = `Block(diff_ops)`)
  // ==========================================================================
  let ext_regs = (k_w : @kernel.Term, r10 : @kernel.Term, r15 : @kernel.Term) => {
    let a = base_regs()
    a[10] = r10
    a[14] = @quote.elab_term(@quote.q("word_add(src,word(j))"), ctx~)
    a[15] = r15
    a[18] = @proofutil.word32(limit)
    a[19] = @proofutil.word32(from)
    a[22] = k_w
    a
  }
  let ext_fixed_vs = Array::makei(31, idx => idx)
    .filter(idx => idx >= 4 && idx != 10 && idx != 14 && idx != 15 && idx != 18 && idx != 19 && idx != 22)
    .map(idx => v_vars[idx])
  let ext_mem_h = @quote.elab_term(
    @quote.q("star(pts(val(hp),hist),star(pts(val(src),xs),fp(gs,ms)),h)"),
    ctx~,
  )
  let ext_req = src_conjs([
    fast_bounds_tm,
    @quote.elab_term(
      @quote.q(
        "from < LENGTH(hist)+j && 1 <= limit && limit <= 258 && j+limit <= LENGTH(xs)",
      ),
      ctx~,
    ),
  ])
  let ext_state = (extra_tm : @kernel.Term) => {
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [k, t_vars[10], t_vars[15]],
          src_conjs([
            ext_req,
            @quote.elab_term(@quote.q("enc_matched(hist,xs,j,from,k)"), ctx~),
            extra_tm,
            @basics.mk_eq(
              s.lc,
              @proofutil.values_term(
                ext_regs(@proofutil.word32(k), t_vars[10], t_vars[15]),
              ),
            ),
            ext_mem_h,
          ]),
        ),
      ]),
    )
  }
  let exit_diff = ext_state(@quote.elab_term(@quote.q("k <= limit"), ctx~))
  let fast_after = ext_state(@quote.elab_term(@quote.q("k < limit"), ctx~))
  let q_ptr_tm = @quote.elab_term(
    @quote.q(
      "(if from < LENGTH(hist) { word_add(hp,word(from)) } else { word_add(src,word_sub(word(from),word(LENGTH(hist)))) } : Word[32])",
    ),
    ctx~,
  )
  let fast_req = src_conjs([
    ext_req,
    @quote.elab_term(@quote.q("enc_same_span(hist,from,limit)"), ctx~),
  ])
  let state4 = (extra_tm : @kernel.Term) => {
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [k, t_vars[10]],
          src_conjs([
            fast_req,
            @quote.elab_term(@quote.q("enc_matched(hist,xs,j,from,k)"), ctx~),
            extra_tm,
            @basics.mk_eq(
              s.lc,
              @proofutil.values_term(
                ext_regs(@proofutil.word32(k), t_vars[10], q_ptr_tm),
              ),
            ),
            ext_mem_h,
          ]),
        ),
      ]),
    )
  }
  let ext4_done = state4(@quote.elab_term(@quote.q("k <= limit"), ctx~))
  let ext4_dec = state4(
    @quote.elab_term(@quote.q("k <= limit && limit-k < r"), ctx~),
  )
  let ext_rules_thms = [
    @equal.gsym(w("WORD_ADD")),
    thm("val_ult"),
    thm("val_ule"),
    thm("val_ugt"),
    thm("val_uge"),
    thm("wasm_bool_zero"),
    thm("enc_zx_eq"),
  ]
  let ext_scope = [hp, hist, src, xs, j, from, limit, fp, rp_var] + ext_fixed_vs
  let ext4_check = seq([both(ext_rules_thms), val_words_tac()])
  let ext4_bail = seq([
    ext4_check,
    src_exs_term([k, v_vars[10]]),
    arw([thm("enc_empty_stack")]),
  ])
  let ext4_read = seq([
    ext4_check,
    both([thm("enc_same_span")]),
    arw([]),
    @int.asm_arith_tac,
  ])
  let ext4_proj = seq([
    strip(),
    arw([]),
    src_exs_term([@quote.elab_term(@quote.q("limit-k"), ctx~)]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([src_exs_term([k, t_vars[10]]), arw([])]),
      ]),
    ),
  ])
  let same_span_flag = @quote.elab_term(
    @quote.q("wasm_bool(enc_same_span(hist,from,limit))"),
    ctx~,
  )
  let ext_entry_fact = src_conjs([
    ext_req,
    @quote.elab_term(@quote.q("enc_matched(hist,xs,j,from,k) && k < limit"), ctx~),
  ])
  let b_dec = ext_state(
    @quote.elab_term(@quote.q("k < limit && limit-k < r"), ctx~),
  )
  let b_next_vc = (ok : Bool) => {
    seq([
      both(ext_rules_thms),
      val_words_tac(),
      both(ext_rules_thms),
      if ok {
        src_get_fact_q(
          "enc_matched_next",
          [
            @quote.q("hist"),
            @quote.q("xs"),
            @quote.q("j"),
            @quote.q("from"),
            @quote.q("k"),
          ],
          ctx~,
          tac=arw([a("ADD_SYM")]),
        )
      } else {
        @tactics.all_tac
      },
      src_exs_term([
        if ok {
          @quote.elab_term(@quote.q("k+1"), ctx~)
        } else {
          k
        },
      ]),
      arw([thm("enc_empty_stack")] + ext_rules_thms),
      val_words_tac(),
      rw(ext_rules_thms),
      arw([]),
      @int.asm_arith_tac,
    ])
  }
  let b_proj = seq([
    strip(),
    arw([]),
    src_exs_term([@quote.elab_term(@quote.q("limit-k"), ctx~)]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([src_exs_term([k, t_vars[10], t_vars[15]]), arw([])]),
      ]),
    ),
  ])

  // ==========================================================================
  // Component C: Hash-chain probe loop (`lazy_ops[34]`)
  // ==========================================================================
  let probe_temps = [10, 15, 22]
  let probe_regs = (
    n_w : @kernel.Term,
    d_w : @kernel.Term,
    from_w : @kernel.Term,
    fuel_w : @kernel.Term,
    tvs : Array[@kernel.Term],
  ) => {
    let a = base_regs()
    a[6] = prev
    a[14] = @quote.elab_term(@quote.q("word_add(src,word(j))"), ctx~)
    a[16] = n_w
    a[17] = d_w
    a[18] = @proofutil.word32(limit)
    a[19] = from_w
    a[20] = @quote.elab_term(@quote.q("(word(LENGTH(hist)+j) : Word[32])"), ctx~)
    a[21] = fuel_w
    for idx in probe_temps {
      a[idx] = tvs[idx]
    }
    a
  }
  let probe_fixed_vs = Array::makei(31, idx => idx)
    .filter(
      idx =>
        idx >= 4 &&
        idx != 6 &&
        idx != 14 &&
        idx != 16 &&
        idx != 17 &&
        idx != 18 &&
        idx != 19 &&
        idx != 20 &&
        idx != 21 &&
        !probe_temps.contains(idx),
    )
    .map(idx => v_vars[idx])
  let probe_mem_h = @quote.elab_term(
    @quote.q(
      "star(pts(val(hp),hist),star(pts(val(src),xs),star(pts(val(prev),data),fp(gs,ms))),h)",
    ),
    ctx~,
  )
  let probe_req = src_conjs([
    fast_bounds_tm,
    @quote.elab_term(
      @quote.q(
        "val(prev)+131072 <= 4294967296 && LENGTH(data) == 131072 && 3 <= limit && limit <= 258 && j+limit <= LENGTH(xs)",
      ),
      ctx~,
    ),
  ])
  let probe_active = src_conjs([
    probe_req,
    @quote.elab_term(
      @quote.q("0 < r && r <= 64 && enc_chain_match(hist,xs,j,n,delta) && n < limit"),
      ctx~,
    ),
  ])
  let probe_checked = src_conjs([
    probe_active,
    @quote.elab_term(
      @quote.q("from < LENGTH(hist)+j && (LENGTH(hist)+j)-from <= 32768"),
      ctx~,
    ),
  ])
  let probe_exit = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [n, delta, t_vars[10], t_vars[15], t_vars[19], t_vars[21], t_vars[22]],
        src_conjs([
          probe_req,
          @quote.elab_term(@quote.q("enc_chain_match(hist,xs,j,n,delta)"), ctx~),
          @basics.mk_eq(
            s.lc,
            @proofutil.values_term(
              probe_regs(@proofutil.word32(n), delta, t_vars[19], t_vars[21], t_vars),
            ),
          ),
          probe_mem_h,
        ]),
      ),
    ]),
  )
  let probe_again = (fuel_cond : @kernel.Term) => {
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [n, delta, from, fuel, t_vars[10], t_vars[15], t_vars[22]],
          src_conjs([
            probe_req,
            @quote.elab_term(
              @quote.q(
                "enc_chain_match(hist,xs,j,n,delta) && n < limit && from < 65536 && 0 < fuel && fuel <= 64",
              ),
              ctx~,
            ),
            fuel_cond,
            @basics.mk_eq(
              s.lc,
              @proofutil.values_term(
                probe_regs(
                  @proofutil.word32(n),
                  delta,
                  @proofutil.word32(from),
                  @proofutil.word32(fuel),
                  t_vars,
                ),
              ),
            ),
            probe_mem_h,
          ]),
        ),
      ]),
    )
  }
  let probe_continue = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [n, delta, from, t_vars[10], t_vars[15], t_vars[22]],
        src_conjs([
          probe_active,
          @quote.elab_term(@quote.q("from < 65536"), ctx~),
          @basics.mk_eq(
            s.lc,
            @proofutil.values_term(
              probe_regs(
                @proofutil.word32(n),
                delta,
                @proofutil.word32(from),
                @proofutil.word32(r),
                t_vars,
              ),
            ),
          ),
          probe_mem_h,
        ]),
      ),
    ]),
  )
  let probe_dec = probe_again(@quote.elab_term(@quote.q("fuel < r"), ctx~))
  let probe_scope = [hp, hist, src, xs, prev, data, j, limit, fp, rp_var] + probe_fixed_vs

  let probe_tested = s.bind(
    src_exs(
      [from, flag_w, t_vars[10], t_vars[15]],
      src_conjs([
        @quote.elab_term(@quote.q("vs == [V_num(ConstInt32(flag))]"), ctx~),
        @basics.mk_eq(
          s.lc,
          @proofutil.values_term({
            let a = probe_regs(
              @proofutil.word32(n),
              delta,
              @proofutil.word32(from),
              @proofutil.word32(r),
              v_vars,
            )
            a[10] = t_vars[10]
            a[15] = t_vars[15]
            a
          }),
        ),
        probe_checked,
        probe_mem_h,
      ]),
    ),
  )
  let p_checks = [
    thm("wasm_bool_zero"),
    thm("val_ule"),
    thm("val_uge"),
    thm("val_ugt"),
    thm("val_ult"),
    @equal.gsym(w("WORD_ADD")),
  ]
  let raw_link_tm = @quote.elab_term(
    @quote.q(
      "deserialise_i32(sign_extend(U,4,take(2,drop(val(word_jshl((word(link) : Word[32]),word(1))),data))))",
    ),
    ctx~,
  )
  let p_check_tac = seq([
    both(p_checks),
    val_words_tac(),
    @tactics.mp_tac(
      @proofutil.at_q(
        "enc_sub",
        [
          @quote.q("LENGTH(hist)+j"),
          @quote.q(
            "val(deserialise_i32(sign_extend(U,4,take(2,drop(val(word_jshl((word(link) : Word[32]),word(1))),data)))))",
          ),
        ],
        ctx~,
      ),
    ),
    rw([w("WORD_VAL")]),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([
        @int.asm_arith_tac,
        @tactics.disch_then(t => both([t] + p_checks)),
      ]),
    ),
    val_words_tac(),
  ])
  let p_addr_tac = seq([
    p_check_tac,
    @tactics.mp_tac(@bool.ispec(raw_link_tm, w("WORD_VAL"))),
    @tactics.disch_then(t => @simp.once_rewrite_tac(ths([@equal.gsym(t)]))),
    rw([@equal.gsym(w("WORD_ADD")), w("WORD_VAL")]),
    val_words_tac(),
    arw([]),
    @int.asm_arith_tac,
  ])
  let p_bail_tac = seq([
    src_exs_term([
      n,
      delta,
      v_vars[10],
      v_vars[15],
      raw_link_tm,
      @proofutil.word32(r),
      v_vars[22],
    ]),
    arw([thm("enc_empty_stack")]),
  ])

  // Build `extend_l` with `labs_tail=labs_v` so `@kernel.inst_rule` substitutes `labs_v` cleanly!
  let fast_after_l = fast_after
  let exit_diff_l = exit_diff
  let ext4_body_l = src_fragment(
    "src_scan_ext4_body_l",
    ext_scope + [labs_v, k, v_vars[10], r],
    rp_var,
    s.join(
      ext_regs(@proofutil.word32(k), v_vars[10], q_ptr_tm),
      src_conjs([
        fast_req,
        @quote.elab_term(
          @quote.q("enc_matched(hist,xs,j,from,k) && k <= limit && limit-k == r"),
          ctx~,
        ),
      ]),
      ext_mem_h,
    ),
    ext4_ops,
    ext4_done,
    [ext4_dec, ext4_done, fast_after_l, exit_diff_l],
    [
      @int.arith_tac,
      ext4_bail,
      ext4_read,
      ext4_read,
      @int.arith_tac,
      ext4_bail,
      @int.arith_tac,
      seq([
        ext4_check,
        src_get_fact_q(
          "enc_matched_next4",
          [
            @quote.q("hist"),
            @quote.q("xs"),
            @quote.q("j"),
            @quote.q("from"),
            @quote.q("k"),
          ],
          ctx~,
          tac=seq([arw([]), @int.asm_arith_tac]),
        ),
        src_exs_term([
          @quote.elab_term(@quote.q("k+4"), ctx~),
          v_vars[10],
        ]),
        arw([thm("enc_empty_stack"), @equal.gsym(w("WORD_ADD"))]),
        val_words_tac(),
        @int.asm_arith_tac,
      ]),
    ],
    rules=["src_window_load32", "src_src_load32_k"] + store_rules,
    labs_tail=labs_v,
  ).src_hide([k, v_vars[10]])
  let ext4_loop_l = ext4_body_l
    .src_ranked("src_scan_ext4_loop_l", r, @proofutil.nat(258), ext4_done, ext4_proj, ext4_proj)
    .src_block()
  let prep4_l = src_fragment(
    "src_scan_ext4_prep_l",
    ext_scope + [labs_v],
    rp_var,
    ext_state(
      @quote.elab_term(@quote.q("enc_same_span(hist,from,limit) && k < limit"), ctx~),
    ),
    fast_if_ops[:13].to_owned(),
    state4(@quote.elab_term(@quote.q("k < limit"), ctx~)),
    [fast_after_l, exit_diff_l],
    [
      seq([
        src_exs_term([k, t_vars[10]]),
        rw([thm("wasm_bool_zero"), thm("val_ult")]),
        @tactics.repeat_tac(@class.cond_cases_tac),
        val_words_tac(),
        arw([]),
        @int.asm_arith_tac,
      ]),
    ],
    rules=store_rules,
    labs_tail=labs_v,
  )
  let tail4_l = src_fragment(
    "src_scan_ext4_tail_l",
    ext_scope + [labs_v],
    rp_var,
    ext4_done,
    fast_if_ops[14:].to_owned(),
    fast_after_l,
    [fast_after_l, exit_diff_l],
    [
      @int.arith_tac,
      seq([
        ext4_check,
        src_exs_term([k, t_vars[10], q_ptr_tm]),
        arw([thm("enc_empty_stack")]),
      ]),
      seq([
        ext4_check,
        src_exs_term([k, t_vars[10], q_ptr_tm]),
        arw([]),
        @int.asm_arith_tac,
      ]),
    ],
    rules=store_rules,
    labs_tail=labs_v,
  )
  let fast_yes_l = prep4_l
    .src_then(
      ext4_loop_l.src_pre(
        state4(@quote.elab_term(@quote.q("k < limit"), ctx~)),
        seq([
          strip(),
          src_exs_term([k, t_vars[10]]),
          arw([]),
          @int.asm_arith_tac,
        ]),
      ),
    )
    .src_then(tail4_l)
  let cond4_l = src_fragment(
    "src_scan_ext4_cond_l",
    ext_scope + [labs_v, k, v_vars[10], v_vars[15]],
    rp_var,
    s.join(ext_regs(@proofutil.word32(k), v_vars[10], v_vars[15]), ext_entry_fact, ext_mem_h),
    diff_ops[:9].to_owned(),
    s.join_stack(
      [same_span_flag],
      ext_regs(@proofutil.word32(k), v_vars[10], v_vars[15]),
      ext_entry_fact,
      ext_mem_h,
    ),
    [exit_diff_l],
    [
      seq([
        rw([
          thm("enc_same_span"),
          @wasm.thm("wasm_bool"),
          thm("val_ule"),
          thm("val_uge"),
          @equal.gsym(w("WORD_ADD")),
        ]),
        @tactics.repeat_tac(@class.cond_cases_tac),
        @tactics.conv_tac(@words.word_reduce_conv),
        val_words_tac(),
        arw([]),
        @int.asm_arith_tac,
      ]),
    ],
    rules=store_rules,
    labs_tail=labs_v,
  )
  let fast_branch_l = src_guarded_if(
    fast_yes_l,
    fast_yes_l.src_skip(),
    s.exact_st(
      ext_regs(@proofutil.word32(k), v_vars[10], v_vars[15]),
      ext_entry_fact,
      ext_mem_h,
    ),
    same_span_flag,
    seq([
      both([thm("st"), thm("wasm_bool_zero")]),
      src_enter(),
      src_exs_term([k, v_vars[10], v_vars[15]]),
      arw([]),
    ]),
    seq([
      both([thm("st"), thm("wasm_bool_zero")]),
      src_enter(),
      src_exs_term([k, v_vars[10], v_vars[15]]),
      arw([]),
    ]),
  ).src_pre(
    s.join_stack(
      [same_span_flag],
      ext_regs(@proofutil.word32(k), v_vars[10], v_vars[15]),
      ext_entry_fact,
      ext_mem_h,
    ),
    seq([rw([thm("st"), l("APPEND")]), strip(), arw([])]),
  )
  let b_body_l = src_fragment(
    "src_scan_ext_bytes_l",
    ext_scope + [labs_v, r],
    rp_var,
    ext_state(@quote.elab_term(@quote.q("k < limit && limit-k == r"), ctx~)),
    byte_ops,
    exit_diff_l,
    [b_dec, exit_diff_l],
    [
      seq([rw(ext_rules_thms), val_words_tac(), arw([]), @int.asm_arith_tac]),
      seq([rw(ext_rules_thms), val_words_tac(), arw([]), @int.asm_arith_tac]),
      @int.arith_tac,
      b_next_vc(false),
      @int.arith_tac,
      b_next_vc(true),
      b_next_vc(true),
    ],
    rules=["src_window_load", "enc_src_load"] + store_rules,
    labs_tail=labs_v,
  )
  let b_loop_l = b_body_l.src_ranked(
    "src_scan_ext_bytes_loop_l",
    r,
    @proofutil.nat(258),
    fast_after_l,
    b_proj,
    b_proj,
  )
  let extend_l = cond4_l
    .src_then(fast_branch_l)
    .src_then(b_loop_l)
    .src_block()
    .src_hide([k, v_vars[10], v_vars[15]])

  // Instantiate `extend_l` inside `probe_ops[41]`
  let ext_in_probe_fp = @basics.list_mk_abs(
    @list.List([s.gs, s.ms, s.h]),
    src_conjs([
      probe_checked,
      @quote.elab_term(@quote.q("star(pts(val(prev),data),fp(gs,ms),h)"), ctx~),
    ]),
  )
  let mk_cons_chain = (items : Array[@kernel.Term], tail_tm : @kernel.Term) => {
    items.rev_fold(init=tail_tm, (acc, item) => @lists.mk_cons(item, acc))
  }
  let p_guard_l = src_fragment(
    "src_scan_probe_guard_l",
    probe_scope + [labs_v, n, delta, link, r] + probe_temps.map(idx => v_vars[idx]),
    rp_var,
    s.join(
      probe_regs(
        @proofutil.word32(n),
        delta,
        @proofutil.word32(link),
        @proofutil.word32(r),
        v_vars,
      ),
      src_conjs([
        probe_active,
        @quote.elab_term(@quote.q("link < 65536"), ctx~),
      ]),
      probe_mem_h,
    ),
    probe_ops[:41].to_owned(),
    probe_tested,
    [probe_dec, probe_exit],
    [
      seq([src_get_fact_q("enc_chain_index", [@quote.q("link")], ctx~), arw([])]),
      @int.arith_tac,
      p_bail_tac,
      @int.arith_tac,
      p_bail_tac,
      p_addr_tac,
      p_addr_tac,
      seq([
        p_check_tac,
        src_exs_term([@proofutil.app("val", [raw_link_tm])]),
        arw([w("WORD_VAL")]),
        @int.asm_arith_tac,
      ]),
    ],
    rules=["src_chain_load", "src_window_load", "enc_src_load"] + store_rules,
    labs_tail=labs_v,
  )
  let cmp_init_l = src_fragment(
    "src_scan_cmp_init_l",
    probe_scope + [labs_v, n, delta, from, r] + probe_temps.map(idx => v_vars[idx]),
    rp_var,
    s.join(
      probe_regs(
        @proofutil.word32(n),
        delta,
        @proofutil.word32(from),
        @proofutil.word32(r),
        v_vars,
      ),
      probe_checked,
      probe_mem_h,
    ),
    cmp_if_ops[:2].to_owned(),
    s.join(
      {
        let a = probe_regs(
          @proofutil.word32(n),
          delta,
          @proofutil.word32(from),
          @proofutil.word32(r),
          v_vars,
        )
        a[22] = zero_w
        a
      },
      probe_checked,
      probe_mem_h,
    ),
    [probe_continue, probe_dec, probe_exit],
    [],
    labs_tail=labs_v,
  )
  let ext_subst = @list.List([
    (prev, v_vars[6]),
    (@proofutil.word32(n), v_vars[16]),
    (delta, v_vars[17]),
    (@quote.elab_term(@quote.q("(word(LENGTH(hist)+j) : Word[32])"), ctx~), v_vars[20]),
    (@proofutil.word32(r), v_vars[21]),
    (ext_in_probe_fp, fp),
    (mk_cons_chain([probe_continue, probe_dec, probe_exit], labs_v), labs_v),
  ])
  let norm_st = [
    thm("st"),
    @equal.gsym(thm("star_assoc")),
    thm("star_pure_r"),
    @class.thm("ETA_AX"),
  ]
  let ext_in_probe = {
    safe: @equal.conv_rule(beta(), @kernel.inst_rule(ext_subst, extend_l.safe)),
    term: @equal.conv_rule(beta(), @kernel.inst_rule(ext_subst, extend_l.term)),
  }.src_pre(
    @logic.triple_l_terms(@kernel.concl(cmp_init_l.safe)).2,
    seq([
      rw(norm_st),
      strip(),
      arw([]),
      src_exs_term([@proofutil.nat(0), v_vars[10], v_vars[15]]),
      arw([thm("enc_matched"), a("LT")]),
      @int.asm_arith_tac,
    ]),
  )
  let dist_from_w = @quote.elab_term(
    @quote.q("(word((LENGTH(hist)+j)-from) : Word[32])"),
    ctx~,
  )
  let imp_upd_tac = seq([
    src_get_fact_q("enc_sub", [@quote.q("LENGTH(hist)+j"), @quote.q("from")], ctx~),
    src_get_fact_q(
      "enc_chain_verified",
      [
        @quote.q("hist"),
        @quote.q("xs"),
        @quote.q("j"),
        @quote.q("from"),
        @quote.q("k"),
      ],
      ctx~,
      tac=seq([arw([]), @int.asm_arith_tac]),
    ),
    both([thm("wasm_bool_zero"), thm("val_ule"), thm("val_uge"), thm("val_ugt")]),
    val_words_tac(),
  ])
  let imp_bail_tac = seq([
    imp_upd_tac,
    src_exs_term([
      k,
      dist_from_w,
      v_vars[10],
      v_vars[15],
      @proofutil.word32(from),
      @proofutil.word32(r),
      @proofutil.word32(k),
    ]),
    val_words_tac(),
    arw([thm("enc_empty_stack")]),
  ])
  let cmp_improve_l = src_fragment(
    "src_scan_cmp_improve_l",
    probe_scope + [labs_v, n, delta, from, r, k, v_vars[10], v_vars[15]],
    rp_var,
    s.join(
      {
        let a = probe_regs(
          @proofutil.word32(n),
          delta,
          @proofutil.word32(from),
          @proofutil.word32(r),
          v_vars,
        )
        a[22] = @proofutil.word32(k)
        a
      },
      src_conjs([
        probe_checked,
        @quote.elab_term(@quote.q("k <= limit && enc_matched(hist,xs,j,from,k)"), ctx~),
      ]),
      probe_mem_h,
    ),
    cmp_if_ops[3:].to_owned(),
    probe_continue,
    [probe_continue, probe_dec, probe_exit],
    [
      @int.arith_tac,
      imp_bail_tac,
      @int.arith_tac,
      imp_bail_tac,
      seq([
        imp_upd_tac,
        src_exs_term([
          k,
          dist_from_w,
          from,
          v_vars[10],
          v_vars[15],
          @proofutil.word32(k),
        ]),
        arw([]),
        @int.asm_arith_tac,
      ]),
      seq([
        src_exs_term([
          n,
          delta,
          from,
          v_vars[10],
          v_vars[15],
          @proofutil.word32(k),
        ]),
        arw([]),
        @int.asm_arith_tac,
      ]),
    ],
    labs_tail=labs_v,
  )
    .src_hide([k, v_vars[10], v_vars[15]])
    .src_pre(
      @logic.triple_l_terms(@kernel.concl(ext_in_probe.safe)).2,
      seq([
        rw(norm_st),
        strip(),
        src_exs_term([k, t_vars[10], t_vars[15]]),
        arw([]),
      ]),
    )
  let cmp_yes_l = cmp_init_l.src_then(ext_in_probe).src_then(cmp_improve_l)
  let cmp_branch_l = src_guarded_if(
    cmp_yes_l,
    cmp_yes_l.src_skip(),
    s.exact_st(
      probe_regs(
        @proofutil.word32(n),
        delta,
        @proofutil.word32(from),
        @proofutil.word32(r),
        v_vars,
      ),
      probe_checked,
      probe_mem_h,
    ),
    flag_w,
    seq([rw([thm("st")]), src_enter(), arw([])]),
    seq([
      rw([thm("st")]),
      src_enter(),
      src_exs_term([
        n,
        delta,
        from,
        v_vars[10],
        v_vars[15],
        v_vars[22],
      ]),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
    .src_hide([from, flag_w, v_vars[10], v_vars[15]])
    .src_pre(
      probe_tested,
      seq([
        rw([thm("st"), l("APPEND")]),
        strip(),
        src_exs_term([from, flag_w, t_vars[10], t_vars[15]]),
        arw([]),
      ]),
    )
  let p_countdown_l = src_fragment(
    "src_scan_probe_countdown_l",
    probe_scope + [labs_v, r],
    rp_var,
    probe_continue,
    probe_ops[42:].to_owned(),
    probe_exit,
    [probe_dec, probe_exit],
    [
      @int.arith_tac,
      seq([
        src_get_fact_q("enc_sub", [@quote.q("r"), @quote.q("1")], ctx~),
        @tactics.pop_assum(t => both([t, @equal.gsym(w("VAL_EQ"))])),
        val_words_tac(),
        src_exs_term([
          n,
          delta,
          from,
          @quote.elab_term(@quote.q("r-1"), ctx~),
          t_vars[10],
          t_vars[15],
          t_vars[22],
        ]),
        arw([]),
        val_words_tac(),
        @int.asm_arith_tac,
      ]),
      seq([
        src_exs_term([
          n,
          delta,
          t_vars[10],
          t_vars[15],
          @proofutil.word32(from),
          zero_w,
          t_vars[22],
        ]),
        arw([]),
      ]),
    ],
    labs_tail=labs_v,
  )
  let probe_proj = seq([
    strip(),
    arw([]),
    src_exs_term([fuel]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([
          src_exs_term(
            [n, delta, from] + probe_temps.map(idx => t_vars[idx]),
          ),
          arw([]),
        ]),
      ]),
    ),
  ])
  let probe_loop_l = p_guard_l
    .src_then(cmp_branch_l)
    .src_then(p_countdown_l)
    .src_hide([n, delta, link] + probe_temps.map(idx => v_vars[idx]))
    .src_ranked(
      "src_scan_probe_loop_l",
      r,
      @proofutil.nat(64),
      probe_again(@quote.elab_term(@quote.q("true"))),
      probe_proj,
      probe_proj,
    )
    .src_block()

  // ==========================================================================
  // Component D: Lazy lookahead (`tok_ops[6]` = `Block([Loop(lazy_ops)])`)
  //              + token packing (`tok_ops[7:]`)
  // ==========================================================================
  let tape_mem_tm = @quote.elab_term(
    @quote.q("arr(val(tp),APPEND(MAP(enc_token_word,ts),pool))"),
    ctx~,
  )
  let chain_tape_mem_h = @kernel.mk_comb(
    @proofutil.stars_term(
      [
        @quote.elab_term(@quote.q("pts(val(src),xs)"), ctx~),
        tape_mem_tm,
        @quote.elab_term(@quote.q("pts(val(hp),hist)"), ctx~),
        @quote.elab_term(@quote.q("pts(val(prev),data)"), ctx~),
      ],
      @proofutil.frame_term(fp, s.gs, s.ms),
    ),
    s.h,
  )
  let chain_tape_ok = src_conjs([
    fast_bounds_tm,
    @quote.elab_term(
      @quote.q(
        "val(prev)+131072 <= 4294967296 && LENGTH(data) == 131072 && val(tp)+131072 <= 4294967296 && LENGTH(ts)+LENGTH(pool) == 32768 && enc_scan(hist,xs,i,ts)",
      ),
      ctx~,
    ),
  ])
  let chain_live = src_conjs([
    chain_tape_ok,
    @quote.elab_term(@quote.q("i < LENGTH(xs) && LENGTH(xs)-i <= r"), ctx~),
  ])
  let tape_regs = () => {
    let a = base_regs()
    a[6] = prev
    a[7] = tp
    a[8] = @proofutil.word32(i)
    a[12] = @quote.elab_term(@quote.q("(word(LENGTH(ts)) : Word[32])"), ctx~)
    a[13] = @quote.elab_term(@quote.q("(word(enc_price(ts)) : Word[32])"), ctx~)
    a
  }
  let look_temps = [10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 30]
  let chosen_temps = [10, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 30]
  let all_tape_temps = [
    10, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30,
  ]
  let tape_fixed_vs = [v_vars[4], v_vars[5], v_vars[9]]
  let chain_chosen_st = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [i, ts, pool, n, delta] + chosen_temps.map(idx => t_vars[idx]),
        src_conjs([
          chain_live,
          @quote.elab_term(@quote.q("enc_chain_match(hist,xs,i,n,delta)"), ctx~),
          @basics.mk_eq(
            s.lc,
            @proofutil.values_term({
              let a = tape_regs()
              a[16] = @proofutil.word32(n)
              a[17] = delta
              for idx in chosen_temps {
                a[idx] = t_vars[idx]
              }
              a
            }),
          ),
          chain_tape_mem_h,
        ]),
      ),
    ]),
  )
  let chain_retry_st = (cond_tm : @kernel.Term) => {
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [j] + look_temps.map(idx => t_vars[idx]),
          src_conjs([
            chain_live,
            @quote.elab_term(
              @quote.q(
                "i <= j && j <= i+1 && j < LENGTH(xs) && (!(i == j) → enc_chain_match(hist,xs,i,val(t24),t25))",
              ),
              ctx~,
            ),
            cond_tm,
            @basics.mk_eq(
              s.lc,
              @proofutil.values_term({
                let a = tape_regs()
                a[23] = @proofutil.word32(j)
                for idx in look_temps {
                  a[idx] = t_vars[idx]
                }
                a
              }),
            ),
            chain_tape_mem_h,
          ]),
        ),
      ]),
    )
  }
  let look_dec = chain_retry_st(
    @quote.elab_term(@quote.q("(i+1)-j < fuel"), ctx~),
  )
  let tape_scope = [hp, hist, src, xs, prev, data, tp, r, fp, rp_var] + tape_fixed_vs

  // `lazy_ops[:34]`: look_start
  let look_regs_v = () => {
    let a = tape_regs()
    a[23] = @proofutil.word32(j)
    a
  }
  let pending_v_fact = src_conjs([
    chain_live,
    @quote.elab_term(
      @quote.q(
        "i <= j && j <= i+1 && j < LENGTH(xs) && (!(i == j) → enc_chain_match(hist,xs,i,val(v24),v25)) && (i+1)-j == fuel",
      ),
      ctx~,
    ),
  ])
  let look_ready_st = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [limit, budget],
        src_conjs([
          @basics.mk_eq(
            s.lc,
            @proofutil.values_term({
              let a = look_regs_v()
              a[14] = @quote.elab_term(@quote.q("word_add(src,word(j))"), ctx~)
              a[16] = @proofutil.word32(@proofutil.nat(2))
              a[18] = @proofutil.word32(limit)
              a[19] = @quote.elab_term(
                @quote.q("(word(LENGTH(hist)+j) : Word[32])"),
                ctx~,
              )
              a[20] = a[19]
              a[21] = @proofutil.word32(budget)
              a
            }),
          ),
          pending_v_fact,
          @quote.elab_term(
            @quote.q(
              "3 <= limit && limit <= 258 && j+limit <= LENGTH(xs) && 0 < budget && budget <= 64",
            ),
            ctx~,
          ),
          chain_tape_mem_h,
        ]),
      ),
    ]),
  )
  let look_fixed_more = [v_vars[11], v_vars[26], v_vars[27], v_vars[28], v_vars[29]]
  let lz_start = src_fragment(
    "src_scan_look_start",
    tape_scope + look_fixed_more + [labs_v, i, j, ts, pool, fuel] + look_temps.map(idx => v_vars[idx]),
    rp_var,
    s.join(look_regs_v(), pending_v_fact, chain_tape_mem_h),
    lazy_ops[:34].to_owned(),
    look_ready_st,
    [look_dec, chain_chosen_st],
    [
      @int.arith_tac,
      seq([
        src_exs_term(
          [i, ts, pool, @proofutil.nat(2), v_vars[17]] +
          [
            v_vars[10],
            @quote.elab_term(@quote.q("word_add(src,word(j))"), ctx~),
            v_vars[15],
            @quote.elab_term(@quote.q("word_sub((word(LENGTH(xs)) : Word[32]),word(j))"), ctx~),
            v_vars[19],
            v_vars[20],
            v_vars[21],
            v_vars[22],
            @proofutil.word32(j),
            v_vars[24],
            v_vars[25],
            v_vars[30],
          ],
        ),
        arw([thm("enc_empty_stack"), thm("enc_chain_none")]),
      ]),
      seq([
        src_get_fact_q("enc_sub", [@quote.q("LENGTH(xs)"), @quote.q("j")], ctx~),
        @tactics.pop_assum(
          t =>
            both([
              t,
              thm("val_ult"),
              thm("val_uge"),
              thm("wasm_bool_zero"),
              @equal.gsym(w("WORD_ADD")),
            ]),
        ),
        val_words_tac(),
        src_exs_term([
          @quote.elab_term(
            @quote.q(
              "if LENGTH(xs)-j < 258 { LENGTH(xs)-j } else { 258 }",
            ),
            ctx~,
          ),
          @quote.elab_term(
            @quote.q(
              "if wasm_bool(!((word(j) : Word[32]) == word(i))) == word(0) { 32 } else { 12 }",
            ),
            ctx~,
          ),
        ]),
        arw([
          thm("val_ult"),
          thm("val_uge"),
          thm("wasm_bool_zero"),
          @equal.gsym(w("WORD_ADD")),
        ]),
        val_words_tac(),
        @tactics.repeat_tac(@class.cond_cases_tac),
        arw([]),
        @int.asm_arith_tac,
      ]),
    ],
    rules=store_rules,
    labs_tail=labs_v,
  )

  // Instantiate `probe_loop_l` into `lazy_ops[34]`
  let probe_in_lazy_fp = @basics.list_mk_abs(
    @list.List([s.gs, s.ms, s.h]),
    src_conjs([
      pending_v_fact,
      @kernel.mk_comb(
        @proofutil.stars_term([tape_mem_tm], @proofutil.frame_term(fp, s.gs, s.ms)),
        s.h,
      ),
    ]),
  )
  let probe_in_lazy_subst = @list.List([
    (tp, v_vars[7]),
    (@proofutil.word32(i), v_vars[8]),
    (@quote.elab_term(@quote.q("(word(LENGTH(ts)) : Word[32])"), ctx~), v_vars[12]),
    (@quote.elab_term(@quote.q("(word(enc_price(ts)) : Word[32])"), ctx~), v_vars[13]),
    (@proofutil.word32(j), v_vars[23]),
    (probe_in_lazy_fp, fp),
    (mk_cons_chain([look_dec, chain_chosen_st], labs_v), labs_v),
  ])
  let probe_in_lazy = {
    safe: @equal.conv_rule(beta(), @kernel.inst_rule(probe_in_lazy_subst, probe_loop_l.safe)),
    term: @equal.conv_rule(beta(), @kernel.inst_rule(probe_in_lazy_subst, probe_loop_l.term)),
  }

  // `lazy_ops[35:]`: short-distance filter (`35:43`), deferred decision (`43:47`), retry (`47:`)
  let choice_fact = src_conjs([
    pending_v_fact,
    @quote.elab_term(@quote.q("enc_chain_match(hist,xs,j,n,delta)"), ctx~),
  ])
  let after_filter_st = s.bind(
    src_exs(
      [n],
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        @basics.mk_eq(
          s.lc,
          @proofutil.values_term({
            let a = look_regs_v()
            a[16] = @proofutil.word32(n)
            a[17] = delta
            a
          }),
        ),
        choice_fact,
        chain_tape_mem_h,
      ]),
    ),
  )
  let lz_filter = src_fragment(
    "src_scan_short_dist",
    tape_scope + look_fixed_more + [labs_v, i, j, ts, pool, fuel, n, delta] +
      [10, 14, 15, 18, 19, 20, 21, 22, 24, 25, 30].map(idx => v_vars[idx]),
    rp_var,
    s.join(
      {
        let a = look_regs_v()
        a[16] = @proofutil.word32(n)
        a[17] = delta
        a
      },
      choice_fact,
      chain_tape_mem_h,
    ),
    lazy_ops[35:43].to_owned(),
    after_filter_st,
    [look_dec, chain_chosen_st],
    [
      seq([src_exs_term([@proofutil.nat(2)]), arw([thm("enc_chain_none")])]),
      seq([src_exs_term([n]), arw([])]),
    ],
    rules=store_rules,
    labs_tail=labs_v,
  )

  // `lazy_ops[43:47]`: `j != i -> If([n > prev_n -> If(emit lit, restore prev), Br(2)], [])`
  let j_ne_i_w = @quote.elab_term(
    @quote.q("wasm_bool(!((word(j) : Word[32]) == word(i)))"),
    ctx~,
  )
  let dec_in_regs = () => {
    let a = look_regs_v()
    a[16] = @proofutil.word32(n)
    a[17] = delta
    a
  }
  let lz_dec_test = src_fragment(
    "src_scan_lazy_flag",
    tape_scope + look_fixed_more + [labs_v, i, j, ts, pool, fuel, n, delta] +
      [10, 14, 15, 18, 19, 20, 21, 22, 24, 25, 30].map(idx => v_vars[idx]),
    rp_var,
    s.join(dec_in_regs(), choice_fact, chain_tape_mem_h),
    lazy_ops[43:46].to_owned(),
    s.join_stack([j_ne_i_w], dec_in_regs(), choice_fact, chain_tape_mem_h),
    [look_dec, chain_chosen_st],
    [],
    labs_tail=labs_v,
  )
  let later_fact = src_conjs([
    choice_fact,
    @quote.elab_term(@quote.q("j == i+1"), ctx~),
  ])
  let dec_mid_st = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [i, ts, pool, n, delta, t_vars[12], t_vars[13], t_vars[30]],
        src_conjs([
          chain_live,
          @quote.elab_term(@quote.q("enc_chain_match(hist,xs,i,n,delta)"), ctx~),
          @basics.mk_eq(
            s.lc,
            @proofutil.values_term({
              let a = tape_regs()
              a[16] = @proofutil.word32(n)
              a[17] = delta
              a[23] = @proofutil.word32(j)
              a[30] = t_vars[30]
              a
            }),
          ),
          chain_tape_mem_h,
        ]),
      ),
    ]),
  )
  let open_pool_tac = seq([
    src_get_fact_q(
      "enc_scan_size",
      [@quote.q("hist"), @quote.q("xs"), @quote.q("i"), @quote.q("ts")],
      ctx~,
      tac=arw([]),
    ),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("!(LENGTH(pool) == 0)"), ctx~),
      @int.asm_arith_tac,
    ),
  ])
  let lit_i_tm = @quote.elab_term(@quote.q("EmitByte(EL(i,xs))"), ctx~)
  let ts_snoc_lit = @quote.elab_term(
    @quote.q("APPEND(ts,[EmitByte(EL(i,xs))])"),
    ctx~,
  )
  let lz_better0 = src_fragment(
    "src_scan_lazy_better0",
    tape_scope + look_fixed_more + [labs_v, i, j, ts, pool, fuel, n, delta] +
      [10, 14, 15, 18, 19, 20, 21, 22, 24, 25, 30].map(idx => v_vars[idx]),
    rp_var,
    s.join(dec_in_regs(), later_fact, chain_tape_mem_h),
    lazy_dec_if[:4].to_owned(),
    dec_mid_st,
    [
      s.join(dec_in_regs(), src_conjs([choice_fact, @quote.elab_term(@quote.q("i == j"), ctx~)]), chain_tape_mem_h),
      look_dec,
      chain_chosen_st,
    ],
    [
      seq([val_words_tac(), arw([]), @int.asm_arith_tac]),
      seq([
        open_pool_tac,
        rw([l("LENGTH_APPEND"), l("LENGTH_MAP")]),
        val_words_tac(),
        calc(),
        @int.asm_arith_tac,
      ]),
      seq([
        open_pool_tac,
        src_get_fact_q(
          "enc_scan_literal",
          [@quote.q("hist"), @quote.q("xs"), @quote.q("i"), @quote.q("ts")],
          ctx~,
          tac=arw([]),
        ),
        src_get_fact_q(
          "enc_tape_snoc",
          [@quote.q("ts"), @quote.q("pool"), @quote.q("EmitByte(EL(i,xs))")],
          ctx~,
          tac=arw([]),
        ),
        src_exs_term([
          @quote.elab_term(@quote.q("i+1"), ctx~),
          ts_snoc_lit,
          @quote.elab_term(@quote.q("TL(pool)"), ctx~),
          n,
          delta,
          zero_w,
          zero_w,
          @quote.elab_term(@quote.q("enc_token_word(EmitByte(EL(i,xs)))"), ctx~),
        ]),
        both([
          thm("enc_token_word"),
          thm("src_literal_price"),
          thm("enc_price_snoc"),
          @equal.gsym(w("WORD_ADD")),
          l("LENGTH_APPEND"),
          l("LENGTH"),
          a("ADD1"),
        ]),
        val_words_tac(),
        calc(),
        take_star(),
        arw([a("ADD_CLAUSES")] + star_rules()),
        @tactics.try_tac(seq([@tactics.disch_tac, arw([])])),
        @int.asm_arith_tac,
      ]),
      seq([
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("!(i == i+1)"), ctx~),
          @int.asm_arith_tac,
        ),
        @tactics.first_x_assum(
          t => {
            if @basics.is_imp(@kernel.concl(t)) {
              @tactics.mp_tac(t)
            } else {
              @tactics.no_tac
            }
          },
        ),
        arw([]),
        @tactics.disch_tac,
        src_exs_term([
          i,
          ts,
          pool,
          @quote.elab_term(@quote.q("val(v24)"), ctx~),
          v_vars[25],
          zero_w,
          zero_w,
          v_vars[30],
        ]),
        arw([w("WORD_VAL")]),
        @int.asm_arith_tac,
      ]),
    ],
    rules=["src_lazy_store"] + store_rules,
    labs_tail=labs_v,
  )
  let lz_better1 = src_fragment(
    "src_scan_lazy_better1",
    tape_scope + look_fixed_more + [labs_v, j] +
      [10, 14, 15, 18, 19, 20, 21, 22, 24, 25].map(idx => v_vars[idx]),
    rp_var,
    dec_mid_st,
    lazy_dec_if[4:].to_owned(),
    s.join(dec_in_regs(), src_conjs([choice_fact, @quote.elab_term(@quote.q("i == j"), ctx~)]), chain_tape_mem_h),
    [
      s.join(dec_in_regs(), src_conjs([choice_fact, @quote.elab_term(@quote.q("i == j"), ctx~)]), chain_tape_mem_h),
      look_dec,
      chain_chosen_st,
    ],
    [
      @int.arith_tac,
      seq([
        g => {
          let mut i_w = i
          let mut ts_w = ts
          let mut pool_w = pool
          let mut n_w = n
          for (_, a_th) in g.0 {
            let c = @kernel.concl(a_th)
            if @logic.args_of(c, "enc_scan", 4) is Some(es) {
              i_w = es[2]
              ts_w = es[3]
            } else if @logic.args_of(c, "enc_chain_match", 5) is Some(cm) {
              n_w = cm[3]
            } else if @basics.is_eq(c) &&
              @logic.args_of(@equal.lhs(c), "+", 2) is Some(pl) &&
              @logic.args_of(pl[1], "LENGTH", 1) is Some(ln) {
              pool_w = ln[0]
            }
          }
          src_exs_term([i_w, ts_w, pool_w, n_w])(g)
        },
        arw([thm("enc_empty_stack")]),
      ]),
    ],
    labs_tail=labs_v,
  )
  let lz_better_yes = lz_better0.src_then(lz_better1)
  let lz_dec_if = src_guarded_if(
    lz_better_yes,
    lz_better_yes.src_skip(),
    s.exact_st(dec_in_regs(), choice_fact, chain_tape_mem_h),
    j_ne_i_w,
    seq([
      rw([thm("st")]),
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      both([thm("wasm_bool_zero"), @equal.gsym(w("VAL_EQ"))]),
      val_words_tac(),
      arw([]),
      @int.asm_arith_tac,
    ]),
    seq([
      rw([thm("st")]),
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      both([thm("wasm_bool_zero"), @equal.gsym(w("VAL_EQ"))]),
      val_words_tac(),
      arw([]),
      @int.asm_arith_tac,
    ]),
  ).src_pre(
    s.join_stack([j_ne_i_w], dec_in_regs(), choice_fact, chain_tape_mem_h),
    seq([rw([thm("st"), l("APPEND")]), strip(), arw([])]),
  )

  let lz_stop_vc = seq([
    src_exs_term([
      j,
      ts,
      pool,
      n,
      delta,
      v_vars[10],
      v_vars[14],
      v_vars[15],
      v_vars[18],
      v_vars[19],
      v_vars[20],
      v_vars[21],
      v_vars[22],
      @proofutil.word32(j),
      v_vars[24],
      v_vars[25],
      v_vars[30],
    ]),
    arw([thm("enc_empty_stack")]),
  ])
  let lz_retry = src_fragment(
    "src_scan_lazy_retry",
    tape_scope + look_fixed_more + [labs_v, i, j, ts, pool, fuel, n, delta] +
      [10, 14, 15, 18, 19, 20, 21, 22, 24, 25, 30].map(idx => v_vars[idx]),
    rp_var,
    s.join(
      dec_in_regs(),
      src_conjs([choice_fact, @quote.elab_term(@quote.q("i == j"), ctx~)]),
      chain_tape_mem_h,
    ),
    lazy_ops[47:].to_owned(),
    chain_chosen_st,
    [look_dec, chain_chosen_st],
    [
      @int.arith_tac,
      lz_stop_vc,
      @int.arith_tac,
      lz_stop_vc,
      @int.arith_tac,
      lz_stop_vc,
      @int.arith_tac,
      seq([
        both([thm("val_ugt"), thm("wasm_bool_zero"), @equal.gsym(w("WORD_ADD"))]),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("n <= 258"), ctx~),
          seq([
            @tactics.undisch_tac(
              @quote.elab_term(@quote.q("enc_chain_match(hist,xs,j,n,delta)"), ctx~),
            ),
            rw([thm("enc_chain_match")]),
            strip(),
            arw([]),
          ]),
        ),
        val_words_tac(),
        src_exs_term([
          @quote.elab_term(@quote.q("j+1"), ctx~),
          v_vars[10],
          v_vars[14],
          v_vars[15],
          @proofutil.word32(n),
          delta,
          v_vars[18],
          v_vars[19],
          v_vars[20],
          v_vars[21],
          v_vars[22],
          @proofutil.word32(n),
          delta,
          v_vars[30],
        ]),
        arw([thm("enc_empty_stack")]),
        val_words_tac(),
        arw([]),
        @int.asm_arith_tac,
      ]),
    ],
    rules=store_rules,
    labs_tail=labs_v,
  )
  let lz_after_probe = lz_filter
    .src_then(
      lz_dec_test
      .src_then(lz_dec_if)
      .src_then(lz_retry)
      .src_hide([n])
      .src_pre(after_filter_st, seq([strip(), src_exs_term([n]), arw([])])),
    )
    .src_hide(
      [n, delta] + [10, 14, 15, 18, 19, 20, 21, 22].map(idx => v_vars[idx]),
    )
    .src_pre(
      @logic.triple_l_terms(@kernel.concl(probe_in_lazy.safe)).2,
      seq([
        rw(norm_st),
        strip(),
        src_exs_term([
          n,
          delta,
          t_vars[10],
          @quote.elab_term(@quote.q("word_add(src,word(j))"), ctx~),
          t_vars[15],
          @proofutil.word32(limit),
          t_vars[19],
          @quote.elab_term(@quote.q("(word(LENGTH(hist)+j) : Word[32])"), ctx~),
          t_vars[21],
          t_vars[22],
        ]),
        both(star_rules()),
        arw([]),
      ]),
    )
  let lz_trial = probe_in_lazy
    .src_then(lz_after_probe)
    .src_hide([limit])
    .src_pre(
      look_ready_st,
      seq([
        rw(norm_st),
        strip(),
        src_exs_term([limit]),
        arw([]),
        src_exs_term([
          @proofutil.nat(2),
          v_vars[17],
          @quote.elab_term(@quote.q("LENGTH(hist)+j"), ctx~),
          budget,
          v_vars[10],
          v_vars[15],
          v_vars[22],
        ]),
        both(star_rules()),
        arw([thm("enc_chain_none")]),
        @int.asm_arith_tac,
      ]),
    )
  let lz_proj = seq([
    strip(),
    arw([]),
    src_exs_term([@quote.elab_term(@quote.q("(i+1)-j"), ctx~)]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([
          src_exs_term([j] + look_temps.map(idx => t_vars[idx])),
          arw([]),
        ]),
      ]),
    ),
  ])
  let lazy_loop_l = lz_start
    .src_then(lz_trial)
    .src_hide([j] + look_temps.map(idx => v_vars[idx]))
    .src_ranked(
      "src_scan_lazy_loop_l",
      fuel,
      @proofutil.nat(1),
      chain_retry_st(@quote.elab_term(@quote.q("true"))),
      lz_proj,
      lz_proj,
    )
    .src_block()

  // Token packing (`tok_ops[7:]`) + outer tokenize loop (`ops[21]`)
  let tape_state = (cond_tm : @kernel.Term) => {
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [i, ts, pool] + all_tape_temps.map(idx => t_vars[idx]),
          src_conjs([
            chain_tape_ok,
            cond_tm,
            @basics.mk_eq(
              s.lc,
              @proofutil.values_term({
                let a = tape_regs()
                for idx in all_tape_temps {
                  a[idx] = t_vars[idx]
                }
                a
              }),
            ),
            chain_tape_mem_h,
          ]),
        ),
      ]),
    )
  }
  let tok_done = tape_state(@quote.elab_term(@quote.q("i == LENGTH(xs)"), ctx~))
  let tok_dec = tape_state(@quote.elab_term(@quote.q("LENGTH(xs)-i < r"), ctx~))
  let tok_labs = [tok_dec, tok_done]

  let tok_active_fact = src_conjs([
    chain_tape_ok,
    @quote.elab_term(@quote.q("i < LENGTH(xs) && LENGTH(xs)-i <= r"), ctx~),
  ])
  let tk0 = src_fragment(
    "src_scan_tok_exit",
    tape_scope + [labs_v, i, ts, pool] + all_tape_temps.map(idx => v_vars[idx]),
    rp_var,
    s.join(
      tape_regs(),
      src_conjs([
        chain_tape_ok,
        @quote.elab_term(@quote.q("LENGTH(xs)-i == r"), ctx~),
      ]),
      chain_tape_mem_h,
    ),
    tok_ops[:6].to_owned(),
    chain_retry_st(@quote.elab_term(@quote.q("true"))),
    tok_labs,
    [
      @int.arith_tac,
      seq([
        src_get_fact_q(
          "enc_scan_size",
          [@quote.q("hist"), @quote.q("xs"), @quote.q("i"), @quote.q("ts")],
          ctx~,
          tac=arw([]),
        ),
        both([thm("wasm_bool_zero"), thm("val_uge")]),
        val_words_tac(),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("i == LENGTH(xs)"), ctx~),
          @int.asm_arith_tac,
        ),
        @logic.subst_only("i"),
        src_exs_term([ts, pool]),
        arw([]),
      ]),
      seq([
        src_get_fact_q(
          "enc_scan_size",
          [@quote.q("hist"), @quote.q("xs"), @quote.q("i"), @quote.q("ts")],
          ctx~,
          tac=arw([]),
        ),
        both([thm("wasm_bool_zero"), thm("val_uge")]),
        val_words_tac(),
        src_exs_term(
          [i] + look_temps.map(idx => v_vars[idx]),
        ),
        val_words_tac(),
        arw([]),
        @int.asm_arith_tac,
      ]),
    ],
    labs_tail=labs_v,
  )
  let lazy_in_tok = {
    safe: @kernel.inst_rule(
      @list.List([(mk_cons_chain(tok_labs, labs_v), labs_v)]),
      lazy_loop_l.safe,
    ),
    term: @kernel.inst_rule(
      @list.List([(mk_cons_chain(tok_labs, labs_v), labs_v)]),
      lazy_loop_l.term,
    ),
  }

  // `tok_ops[7:]`: pack literal or match token, append to tape, `Br(0)`
  let pack_valid = @quote.elab_term(
    @quote.q(
      "1 <= d && d <= 32768 && LENGTH(take(n,drop(i,xs))) == n && enc_scan(hist,xs,i+n,APPEND(ts,[EmitMatch(take(n,drop(i,xs)),d)]))",
    ),
    ctx~,
  )
  let pack_pre_fact = src_conjs([
    tok_active_fact,
    @quote.elab_term(@quote.q("n <= 258"), ctx~),
    @bool.mk_imp(@quote.elab_term(@quote.q("3 <= n"), ctx~), pack_valid),
  ])
  let pack_regs_in = () => {
    let a = tape_regs()
    a[16] = @proofutil.word32(n)
    a[17] = @proofutil.word32(d)
    a
  }
  let n_lt_3_w = @quote.elab_term(
    @quote.q("wasm_bool(word_ult((word(n) : Word[32]),word(3)))"),
    ctx~,
  )
  let pack_p_regs = () => {
    let a = pack_regs_in()
    a[14] = @quote.elab_term(@quote.q("word_add(src,word(i))"), ctx~)
    a
  }
  let tk_pack_test = src_fragment(
    "src_scan_pack_test",
    tape_scope + [labs_v, i, ts, pool, n, d] +
      [10, 11, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30].map(
        idx => v_vars[idx],
      ),
    rp_var,
    s.join(pack_regs_in(), pack_pre_fact, chain_tape_mem_h),
    tok_ops[7:14].to_owned(),
    s.join_stack([n_lt_3_w], pack_p_regs(), pack_pre_fact, chain_tape_mem_h),
    tok_labs,
    [],
    labs_tail=labs_v,
  )
  let pack_temps_ex = [10, 11, 26, 27, 28, 29].map(idx => t_vars[idx])
  let priced_st = s.bind(
    src_exs(
      [u_tok, k] + pack_temps_ex,
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        @basics.mk_eq(
          s.lc,
          @proofutil.values_term({
            let a = pack_p_regs()
            a[13] = @quote.elab_term(
              @quote.q("word_add((word(enc_price(ts)) : Word[32]),word(enc_token_cost(u)))"),
              ctx~,
            )
            a[16] = @proofutil.word32(k)
            a[17] = @proofutil.word32(d)
            for idx in [10, 11, 26, 27, 28, 29] {
              a[idx] = t_vars[idx]
            }
            a[30] = @quote.elab_term(@quote.q("enc_token_word(u)"), ctx~)
            a
          }),
        ),
        tok_active_fact,
        @quote.elab_term(
          @quote.q("0 < k && enc_scan(hist,xs,i+k,APPEND(ts,[u]))"),
          ctx~,
        ),
        chain_tape_mem_h,
      ]),
    ),
  )
  let tk_lit_arm = src_fragment(
    "src_scan_lit_arm",
    tape_scope + [labs_v, i, ts, pool, n, d] +
      [10, 11, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30].map(
        idx => v_vars[idx],
      ),
    rp_var,
    s.join(
      pack_p_regs(),
      src_conjs([tok_active_fact, @quote.elab_term(@quote.q("n < 3"), ctx~)]),
      chain_tape_mem_h,
    ),
    lit_arm_ops,
    priced_st,
    [priced_st] + tok_labs,
    [
      seq([val_words_tac(), arw([]), @int.asm_arith_tac]),
      seq([
        src_get_fact_q(
          "enc_scan_literal",
          [@quote.q("hist"), @quote.q("xs"), @quote.q("i"), @quote.q("ts")],
          ctx~,
          tac=arw([]),
        ),
        src_exs_term([
          lit_i_tm,
          @proofutil.nat(1),
          v_vars[10],
          v_vars[11],
          v_vars[26],
          v_vars[27],
          v_vars[28],
          v_vars[29],
        ]),
        val_words_tac(),
        arw([thm("src_literal_price"), thm("enc_token_word"), a("ADD_CLAUSES")]),
        calc(),
        rw([]),
      ]),
    ],
    rules=store_rules,
    labs_tail=labs_v,
  )
  let match_in_fact = src_conjs([
    tok_active_fact,
    @quote.elab_term(@quote.q("3 <= n && n <= 258"), ctx~),
    pack_valid,
  ])
  let lk_w = @quote.elab_term(
    @quote.q("(word(SND(length_formula(fixed_length_index(n)))) : Word[32])"),
    ctx~,
  )
  let dk_w = @quote.elab_term(
    @quote.q("(word(SND(distance_formula(fixed_distance_index(d)))) : Word[32])"),
    ctx~,
  )
  let sym_m_w = @quote.elab_term(
    @quote.q("(word(fixed_length_index(n)+257) : Word[32])"),
    ctx~,
  )
  let di_m_w = @quote.elab_term(
    @quote.q("(word(fixed_distance_index(d)) : Word[32])"),
    ctx~,
  )
  let lx_m_w = @quote.elab_term(
    @quote.q("(word(n-FST(length_formula(fixed_length_index(n)))) : Word[32])"),
    ctx~,
  )
  let dx_m_w = @quote.elab_term(
    @quote.q("(word(d-FST(distance_formula(fixed_distance_index(d)))) : Word[32])"),
    ctx~,
  )
  let match_cut_regs = () => {
    let a = pack_p_regs()
    a[10] = @quote.elab_term(@quote.q("(word(n-3) : Word[32])"), ctx~)
    a[11] = @quote.elab_term(@quote.q("(word(d-1) : Word[32])"), ctx~)
    a[26] = lk_w
    a[27] = dk_w
    a[28] = sym_m_w
    a
  }
  let match_cut_fact = src_conjs([
    match_in_fact,
    @quote.elab_term(
      @quote.q(
        "word_and((word(n-3) : Word[32]),word_sub(word_jshl(word(1),word(SND(length_formula(fixed_length_index(n))))),word(1))) == word(n-FST(length_formula(fixed_length_index(n))))",
      ),
      ctx~,
    ),
  ])
  let mc_setup = seq([
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@equal.gsym(w("VAL_EQ"))]))),
    val_words_tac(),
    src_get_fact_q("enc_sub", [@quote.q("n"), @quote.q("3")], ctx~),
    src_get_fact_q("enc_sub", [@quote.q("d"), @quote.q("1")], ctx~),
    src_get_fact_q("src_distance_uint", [@quote.q("d")], ctx~, tac=arw([])),
  ])
  let mc0 = src_fragment(
    "src_scan_match_arm0",
    tape_scope + [labs_v, i, ts, pool, n, d] +
      [10, 11, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30].map(
        idx => v_vars[idx],
      ),
    rp_var,
    s.join(pack_p_regs(), match_in_fact, chain_tape_mem_h),
    match_arm_ops[:36].to_owned(),
    s.join(match_cut_regs(), match_cut_fact, chain_tape_mem_h),
    [priced_st] + tok_labs,
    [
      seq([
        mc_setup,
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("n == 258"), ctx~),
          @int.asm_arith_tac,
        ),
        @tactics.pop_assum(t => @tactics.subst_all_tac(t)),
        arw([]),
        rw([thm("fixed_length_index"), thm("length_formula")]),
        calc(),
        rw([@pair.thm("FST"), @pair.thm("SND")]),
        calc(),
        @tactics.conv_tac(@words.word_reduce_conv),
        calc(),
        arw([]),
      ]),
      seq([
        mc_setup,
        src_get_fact_q("src_length_uint", [@quote.q("n")], ctx~, tac=@int.asm_arith_tac),
        arw([@equal.gsym(w("WORD_ADD")), a("ADD_SYM")]),
      ]),
    ],
    labs_tail=labs_v,
  )
  let match_tok_tm = @quote.elab_term(
    @quote.q("EmitMatch(take(n,drop(i,xs)),d)"),
    ctx~,
  )
  let mc1 = src_fragment(
    "src_scan_match_arm1",
    tape_scope + [labs_v, i, ts, pool, n, d] +
      [15, 18, 19, 20, 21, 22, 23, 24, 25, 29, 30].map(idx => v_vars[idx]),
    rp_var,
    s.join(match_cut_regs(), match_cut_fact, chain_tape_mem_h),
    match_arm_ops[36:].to_owned(),
    priced_st,
    [priced_st] + tok_labs,
    [
      seq([
        src_get_fact_q("src_distance_uint", [@quote.q("d")], ctx~, tac=arw([])),
        src_get_fact_q("fixed_length_index_range", [@quote.q("n")], ctx~, tac=arw([])),
        src_get_fact_q(
          "src_len_price",
          [@quote.q("fixed_length_index(n)")],
          ctx~,
          tac=arw([]),
        ),
        src_get_fact_q(
          "enc_match_cost",
          [@quote.q("take(n,drop(i,xs))"), @quote.q("d")],
          ctx~,
          tac=arw([]),
        ),
        src_exs_term([
          match_tok_tm,
          n,
          lx_m_w,
          dx_m_w,
          lk_w,
          dk_w,
          sym_m_w,
          di_m_w,
        ]),
        arw([thm("enc_token_word"), @equal.gsym(w("WORD_ADD"))]),
        rw([thm("enc_pack_token"), w("word_jshl"), w("DIMINDEX_32"), w("VAL_WORD")]),
        calc(),
        arw([@equal.gsym(w("WORD_ADD"))]),
        @int.asm_arith_tac,
      ]),
    ],
    labs_tail=labs_v,
  )
  let tk_match_arm = mc0.src_then(mc1)
  let tk_pack_if = src_guarded_if(
    tk_lit_arm,
    tk_match_arm,
    s.exact_st(pack_p_regs(), pack_pre_fact, chain_tape_mem_h),
    n_lt_3_w,
    seq([
      rw([thm("st")]),
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      both([thm("val_ult"), thm("wasm_bool_zero")]),
      val_words_tac(),
      arw([]),
    ]),
    seq([
      rw([thm("st")]),
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      both([thm("val_ult"), thm("wasm_bool_zero")]),
      val_words_tac(),
      @proofutil.have_tm(
        @quote.elab_term(@quote.q("3 <= n"), ctx~),
        @int.asm_arith_tac,
      ),
      @tactics.first_x_assum(
        t => {
          if @basics.is_imp(@kernel.concl(t)) {
            @tactics.mp_tac(t)
          } else {
            @tactics.no_tac
          }
        },
      ),
      arw([]),
    ]),
  ).src_pre(
    s.join_stack([n_lt_3_w], pack_p_regs(), pack_pre_fact, chain_tape_mem_h),
    seq([rw([thm("st"), l("APPEND")]), strip(), arw([])]),
  )
  let tk_emit = src_fragment(
    "src_scan_pack_store",
    tape_scope + [labs_v, i, ts, pool, d] +
      [15, 18, 19, 20, 21, 22, 23, 24, 25].map(idx => v_vars[idx]),
    rp_var,
    priced_st,
    tok_ops[15:].to_owned(),
    tok_done,
    tok_labs,
    [
      seq([
        open_pool_tac,
        rw([l("LENGTH_APPEND"), l("LENGTH_MAP")]),
        val_words_tac(),
        calc(),
        @int.asm_arith_tac,
      ]),
      @int.arith_tac,
      seq([
        open_pool_tac,
        src_get_fact_q(
          "enc_tape_snoc",
          [@quote.q("ts"), @quote.q("pool"), @quote.q("u")],
          ctx~,
          tac=arw([]),
        ),
        src_get_fact_q(
          "enc_scan_size",
          [@quote.q("hist"), @quote.q("xs"), @quote.q("i+k"), @quote.q("APPEND(ts,[u])")],
          ctx~,
          tac=arw([]),
        ),
        src_exs_term([
          @quote.elab_term(@quote.q("i+k"), ctx~),
          @quote.elab_term(@quote.q("APPEND(ts,[u])"), ctx~),
          @quote.elab_term(@quote.q("TL(pool)"), ctx~),
          t_vars[10],
          t_vars[11],
          @quote.elab_term(@quote.q("word_add(src,word(i))"), ctx~),
          v_vars[15],
          @proofutil.word32(k),
          @proofutil.word32(d),
          v_vars[18],
          v_vars[19],
          v_vars[20],
          v_vars[21],
          v_vars[22],
          v_vars[23],
          v_vars[24],
          v_vars[25],
          t_vars[26],
          t_vars[27],
          t_vars[28],
          t_vars[29],
          @quote.elab_term(@quote.q("enc_token_word(u)"), ctx~),
        ]),
        take_star(),
        arw(
          [
            thm("enc_empty_stack"),
            thm("enc_price_snoc"),
            @equal.gsym(w("WORD_ADD")),
            l("LENGTH_APPEND"),
            l("LENGTH"),
            a("ADD1"),
          ] + star_rules(),
        ),
        val_words_tac(),
        calc(),
        arw([a("ADD_CLAUSES")] + star_rules()),
        @tactics.try_tac(seq([@tactics.disch_tac, arw([])])),
        @int.asm_arith_tac,
      ]),
    ],
    rules=["src_lazy_store"] + store_rules,
    labs_tail=labs_v,
  )
  let token_step_l = tk_pack_test
    .src_then(tk_pack_if)
    .src_then(tk_emit)
    .src_hide(
      [i, ts, pool, n, d] +
      [10, 11, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30].map(
        idx => v_vars[idx],
      ),
    )
    .src_pre(
      chain_chosen_st,
      seq([
        rw([thm("enc_chain_match")]),
        src_enter(),
        src_exs_term(
          [
            i,
            ts,
            pool,
            n,
            @quote.elab_term(@quote.q("val(delta)"), ctx~),
            t_vars[10],
            v_vars[11],
            t_vars[14],
            t_vars[15],
            t_vars[18],
            t_vars[19],
            t_vars[20],
            t_vars[21],
            t_vars[22],
            t_vars[23],
            t_vars[24],
            t_vars[25],
            v_vars[26],
            v_vars[27],
            v_vars[28],
            v_vars[29],
            t_vars[30],
          ],
        ),
        arw([w("WORD_VAL")]),
        @tactics.disch_tac,
        @tactics.first_x_assum(
          t => {
            if @basics.is_imp(@kernel.concl(t)) {
              @tactics.mp_tac(t)
            } else {
              @tactics.no_tac
            }
          },
        ),
        arw([]),
        @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
        src_get_fact_q(
          "enc_scan_match",
          [
            @quote.q("hist"),
            @quote.q("xs"),
            @quote.q("i"),
            @quote.q("ts"),
            @quote.q("from"),
            @quote.q("n"),
          ],
          ctx~,
          tac=arw([]),
        ),
        arw([]),
        val_words_tac(),
        arw([]),
      ]),
    )
  let tok_proj = seq([
    strip(),
    src_get_fact_q(
      "enc_scan_size",
      [@quote.q("hist"), @quote.q("xs"), @quote.q("i"), @quote.q("ts")],
      ctx~,
      tac=arw([]),
    ),
    arw([]),
    src_exs_term([@quote.elab_term(@quote.q("LENGTH(xs)-i"), ctx~)]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([
          src_exs_term(
            [i, ts, pool] + all_tape_temps.map(idx => t_vars[idx]),
          ),
          arw([]),
        ]),
      ]),
    ),
  ])
  let tokenize_loop_l = tk0
    .src_then(lazy_in_tok)
    .src_then(token_step_l)
    .src_hide([i, ts, pool] + all_tape_temps.map(idx => v_vars[idx]))
    .src_ranked(
      "src_scan_tokenize_loop",
      r,
      @quote.elab_term(@quote.q("LENGTH(xs)"), ctx~),
      tape_state(@quote.elab_term(@quote.q("true"))),
      tok_proj,
      tok_proj,
    )
    .src_block()

  // ==========================================================================
  // Component E: Top-level `standard_scan_func` assembly (`ops[0..26]`)
  // ==========================================================================
  let heads_ptr_tm = @quote.elab_term(@quote.q("word_add(work,word(131136))"), ctx~)
  let prev_ptr_tm = @quote.elab_term(@quote.q("word_add(work,word(196672))"), ctx~)
  let tape_ptr_tm = @quote.elab_term(@quote.q("word_add(work,word(64))"), ctx~)
  let wmem_h = (heads_ws : @kernel.Term, tape_ws : @kernel.Term, price_w : @kernel.Term) => {
    @kernel.mk_comb(
      @proofutil.stars_term(
        [
          @quote.elab_term(@quote.q("pts(val(hp),hist)"), ctx~),
          @quote.elab_term(@quote.q("pts(val(src),xs)"), ctx~),
          @proofutil.app(
            "arr",
            [@proofutil.app("val", [heads_ptr_tm]), heads_ws],
          ),
          @proofutil.app(
            "pts",
            [@proofutil.app("val", [prev_ptr_tm]), data],
          ),
          @proofutil.app(
            "arr",
            [@proofutil.app("val", [tape_ptr_tm]), tape_ws],
          ),
          @proofutil.cell_term(work, 327744, price_w),
        ],
        @proofutil.frame_term(fp, s.gs, s.ms),
      ),
      s.h,
    )
  }
  let w_req = src_conjs([
    fast_bounds_tm,
    @quote.elab_term(
      @quote.q(
        "val(work)+360512 <= 4294967296 && LENGTH(pool) == 32768 && LENGTH(slots) == 16384 && LENGTH(data) == 131072",
      ),
      ctx~,
    ),
  ])
  let core_result = s.bind(
    src_exs(
      [ts, pool, slots, links],
      src_conjs([
        @quote.elab_term(
          @quote.q("vs == [V_num(ConstInt32(word(LENGTH(ts))))]"),
          ctx~,
        ),
        @quote.elab_term(
          @quote.q(
            "enc_scan(hist,xs,LENGTH(xs),ts) && LENGTH(ts)+LENGTH(pool) == 32768 && LENGTH(slots) == 16384 && LENGTH(links) == 32768",
          ),
          ctx~,
        ),
        @kernel.mk_comb(
          @proofutil.stars_term(
            [
              @quote.elab_term(@quote.q("pts(val(hp),hist)"), ctx~),
              @quote.elab_term(@quote.q("pts(val(src),xs)"), ctx~),
              @proofutil.app(
                "arr",
                [
                  @proofutil.app("val", [tape_ptr_tm]),
                  @quote.elab_term(@quote.q("APPEND(MAP(enc_token_word,ts),pool)"), ctx~),
                ],
              ),
              @proofutil.app("arr", [@proofutil.app("val", [heads_ptr_tm]), slots]),
              @quote.elab_term(@quote.q("arr(val(work)+196672,links)"), ctx~),
              @proofutil.cell_term(
                work,
                327744,
                @quote.elab_term(@quote.q("(word(enc_price(ts)) : Word[32])"), ctx~),
              ),
            ],
            @proofutil.frame_term(fp, s.gs, s.ms),
          ),
          s.h,
        ),
      ]),
    ),
  )
  let init_regs = () => {
    let a = Array::make(31, zero_w)
    a[0] = hp
    a[1] = @quote.elab_term(@quote.q("(word(LENGTH(hist)) : Word[32])"), ctx~)
    a[2] = src
    a[3] = @quote.elab_term(@quote.q("(word(LENGTH(xs)) : Word[32])"), ctx~)
    a[4] = work
    a
  }
  let cleared_regs = () => {
    let a = init_regs()
    a[5] = heads_ptr_tm
    a[6] = prev_ptr_tm
    a[7] = tape_ptr_tm
    a
  }
  let zeroes16k = @quote.elab_term(@quote.q("REPLICATE(16384,(word(0) : Word[32]))"))
  let core_vars = [hp, hist, src, xs, work, saved, slots, pool, data, fp]
  let top_clear = src_fragment(
    "src_scan_top_clear",
    core_vars + [labs_v],
    core_result,
    s.join(init_regs(), w_req, wmem_h(slots, pool, saved)),
    ops[:16].to_owned(),
    s.join(cleared_regs(), w_req, wmem_h(zeroes16k, pool, saved)),
    [],
    [
      seq([
        src_get_fact_q("enc_dest", [@quote.q("work"), @quote.q("131136")], ctx~),
        arw([]),
        @int.asm_arith_tac,
      ]),
    ],
    rules=["enc_clear_heads"] + store_rules,
    labs_tail=labs_v,
  )
  let seed_keep_fp = @basics.list_mk_abs(
    @list.List([s.gs, s.ms, s.h]),
    src_conjs([
      @quote.elab_term(
        @quote.q("val(work)+360512 <= 4294967296 && LENGTH(pool) == 32768"),
        ctx~,
      ),
      @kernel.mk_comb(
        @proofutil.stars_term(
          [
            @proofutil.app("arr", [@proofutil.app("val", [tape_ptr_tm]), pool]),
            @proofutil.cell_term(work, 327744, saved),
          ],
          @proofutil.frame_term(fp, s.gs, s.ms),
        ),
        s.h,
      ),
    ]),
  )
  let seed_top_subst = @list.List(
    [
      (work, v_vars[4]),
      (heads_ptr_tm, heads),
      (prev_ptr_tm, prev),
      (tape_ptr_tm, v_vars[7]),
      (seed_keep_fp, fp),
      (core_result, rp_var),
    ] +
    Array::makei(31, idx => idx)
      .filter(idx => idx >= 11 && idx != 14 && idx != 15)
      .map(idx => (zero_w, v_vars[idx])),
  )
  let seed_top = {
    safe: @equal.conv_rule(beta(), @kernel.inst_rule(seed_top_subst, seed_loop.safe)),
    term: @equal.conv_rule(beta(), @kernel.inst_rule(seed_top_subst, seed_loop.term)),
  }.src_pre(
    @logic.triple_l_terms(@kernel.concl(top_clear.safe)).2,
    seq([
      rw(norm_st),
      strip(),
      src_get_fact_q("enc_dest", [@quote.q("work"), @quote.q("131136")], ctx~),
      src_get_fact_q("enc_dest", [@quote.q("work"), @quote.q("196672")], ctx~),
      arw([]),
      src_exs_term([
        @proofutil.nat(0),
        zeroes16k,
        data,
        zero_w,
        zero_w,
        zero_w,
        zero_w,
      ]),
      take_star(),
      arw([l("LENGTH_REPLICATE")] + star_rules()),
      @tactics.try_tac(seq([@tactics.disch_tac, arw([])])),
      @int.asm_arith_tac,
    ]),
  )

  // `ops[17:21]`: `[I32Const(10), LocalSet(13), I32Const(0), LocalSet(8)]`
  let seeded_regs = () => {
    let a = cleared_regs()
    a[8] = v_vars[8]
    for idx in seed_temps {
      a[idx] = v_vars[idx]
    }
    a
  }
  let price_init_regs = () => {
    let a = seeded_regs()
    a[8] = zero_w
    a[13] = @proofutil.word32(@proofutil.nat(10))
    a
  }
  let top_price_init = src_fragment(
    "src_scan_price_init",
    core_vars + [labs_v, v_vars[8]] + seed_temps.map(idx => v_vars[idx]),
    core_result,
    s.join(seeded_regs(), w_req, wmem_h(slots, pool, saved)),
    ops[17:21].to_owned(),
    s.join(price_init_regs(), w_req, wmem_h(slots, pool, saved)),
    [],
    [],
    labs_tail=labs_v,
  )
  let tok_keep_fp = @basics.list_mk_abs(
    @list.List([s.gs, s.ms, s.h]),
    src_conjs([
      @quote.elab_term(
        @quote.q("val(work)+360512 <= 4294967296 && LENGTH(slots) == 16384"),
        ctx~,
      ),
      @kernel.mk_comb(
        @proofutil.stars_term(
          [
            @proofutil.app("arr", [@proofutil.app("val", [heads_ptr_tm]), slots]),
            @proofutil.cell_term(work, 327744, saved),
          ],
          @proofutil.frame_term(fp, s.gs, s.ms),
        ),
        s.h,
      ),
    ]),
  )
  let tok_top_subst = @list.List([
    (work, v_vars[4]),
    (heads_ptr_tm, v_vars[5]),
    (prev_ptr_tm, prev),
    (tape_ptr_tm, tp),
    (tok_keep_fp, fp),
    (core_result, rp_var),
  ])
  let tok_top = {
    safe: @equal.conv_rule(beta(), @kernel.inst_rule(tok_top_subst, tokenize_loop_l.safe)),
    term: @equal.conv_rule(beta(), @kernel.inst_rule(tok_top_subst, tokenize_loop_l.term)),
  }.src_pre(
    @logic.triple_l_terms(@kernel.concl(top_price_init.safe)).2,
    seq([
      rw(norm_st),
      strip(),
      src_get_fact_q("enc_dest", [@quote.q("work"), @quote.q("64")], ctx~),
      src_get_fact_q("enc_dest", [@quote.q("work"), @quote.q("196672")], ctx~),
      arw([]),
      src_exs_term(
        [
          @proofutil.nat(0),
          @quote.elab_term(@quote.q("(NIL : List[FixedToken])")),
          pool,
          v_vars[10],
          zero_w,
          v_vars[14],
          v_vars[15],
        ] +
        Array::make(15, zero_w),
      ),
      take_star(),
      arw(
        [
          thm("enc_scan_init"),
          thm("enc_price_nil"),
          l("MAP"),
          l("APPEND"),
          l("LENGTH"),
          a("ADD_CLAUSES"),
        ] + star_rules(),
      ),
      @tactics.try_tac(seq([@tactics.disch_tac, arw([])])),
      @int.asm_arith_tac,
    ]),
  )

  // `ops[22:]`: store `enc_price(ts)` at `work+327744` and return `LENGTH(ts)`
  let finish_regs = () => {
    let a = cleared_regs()
    a[8] = @quote.elab_term(@quote.q("(word(LENGTH(xs)) : Word[32])"), ctx~)
    a[9] = v_vars[9]
    a[12] = @quote.elab_term(@quote.q("(word(LENGTH(ts)) : Word[32])"), ctx~)
    a[13] = @quote.elab_term(@quote.q("(word(enc_price(ts)) : Word[32])"), ctx~)
    for idx in all_tape_temps {
      a[idx] = v_vars[idx]
    }
    a
  }
  let top_save = src_fragment(
    "src_scan_save",
    core_vars + [labs_v, ts, v_vars[9]] + all_tape_temps.map(idx => v_vars[idx]),
    core_result,
    s.join(
      finish_regs(),
      @quote.elab_term(
        @quote.q(
          "val(work)+360512 <= 4294967296 && enc_scan(hist,xs,LENGTH(xs),ts) && LENGTH(ts)+LENGTH(pool) == 32768 && LENGTH(slots) == 16384 && LENGTH(data) == 131072",
        ),
        ctx~,
      ),
      wmem_h(
        slots,
        @quote.elab_term(@quote.q("APPEND(MAP(enc_token_word,ts),pool)"), ctx~),
        saved,
      ),
    ),
    ops[22:].to_owned(),
    core_result,
    [],
    [
      seq([
        src_get_fact_q(
          "enc_pack_dirty",
          [@quote.q("32768"), @quote.q("data")],
          ctx~,
        ),
        src_get_fact_q("enc_dest", [@quote.q("work"), @quote.q("196672")], ctx~),
        src_exs_term([
          ts,
          pool,
          slots,
          src_words_var("ys"),
        ]),
        take_star(),
        arw([thm("arr")] + star_rules()),
      ]),
    ],
    rules=store_rules,
    labs_tail=labs_v,
  )
    .src_hide([ts, pool] + all_tape_temps.map(idx => v_vars[idx]))
    .src_pre(
      @logic.triple_l_terms(@kernel.concl(tok_top.safe)).2,
      seq([
        rw(norm_st),
        strip(),
        @logic.subst_only("i"),
        src_exs_term([ts, pool] + all_tape_temps.map(idx => t_vars[idx])),
        both(star_rules()),
        arw([]),
      ]),
    )
  let run_after_seed = top_price_init
    .src_then(tok_top)
    .src_then(top_save)
    .src_hide([slots, data, v_vars[8]] + seed_temps.map(idx => v_vars[idx]))
    .src_pre(
      @logic.triple_l_terms(@kernel.concl(seed_top.safe)).2,
      seq([
        rw(norm_st),
        strip(),
        src_exs_term(
          [slots, data, @proofutil.word32(i)] + seed_temps.map(idx => t_vars[idx]),
        ),
        both(star_rules()),
        arw([]),
      ]),
    )
  let core_frag = top_clear.src_then(seed_top).src_then(run_after_seed)

  // Frame `ctl_old` and `enc_out(dst, buf, wire)` + `zfact` around `core_frag`
  let outer_fp = @basics.list_mk_abs(
    @list.List([s.gs, s.ms, s.h]),
    src_conjs([
      zfact,
      @quote.elab_term(@quote.q("val(work)+360512 <= 4294967296"), ctx~),
      @kernel.mk_comb(
        @proofutil.stars_term(
          ctl_old + [@proofutil.app("enc_out", [dst, buf, wire])],
          @proofutil.frame_term(fp, s.gs, s.ms),
        ),
        s.h,
      ),
    ]),
  )
  let final_subst = @list.List([
    (@quote.elab_term(@quote.q("words_bytes(links0)"), ctx~), data),
    (tape0, pool),
    (heads0, slots),
    (outer_fp, fp),
    (@lists.mk_list(@list.List([post]), @kernel.type_of(post)), labs_v),
  ])
  let finish_outer = seq([
    rw(norm_st),
    strip(),
    src_get_fact_q("enc_dest", [@quote.q("work"), @quote.q("64")], ctx~),
    src_get_fact_q("enc_dest", [@quote.q("work"), @quote.q("131136")], ctx~),
    src_exs_term([ts, pool, slots, links]),
    take_star(),
    arw(star_rules()),
  ])
  let frag = {
    safe: @equal.conv_rule(beta(), @kernel.inst_rule(final_subst, core_frag.safe)),
    term: @equal.conv_rule(beta(), @kernel.inst_rule(final_subst, core_frag.term)),
  }
    .src_pre(
      pre,
      seq([
        rw(norm_st),
        strip(),
        src_get_fact_q("enc_dest", [@quote.q("work"), @quote.q("64")], ctx~),
        src_get_fact_q("enc_dest", [@quote.q("work"), @quote.q("131136")], ctx~),
        src_get_fact_q("enc_dest", [@quote.q("work"), @quote.q("196672")], ctx~),
        both([thm("arr")] + star_rules()),
        arw([l("APPEND"), thm("length_words_bytes")] + star_rules()),
        @int.asm_arith_tac,
      ]),
    )
    .src_returns(post, finish_outer)
    .src_post(post, finish_outer)

  close_source_total(
    "deflate_standard_scan_source",
    standard_scan_func,
    zeros,
    pre,
    post,
    domain_vars,
    args,
    frag,
    code_doc="Inline standard_scan from zlib.wasm/raw/deflate/matcher.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="standard_scan seeds the 16K hash heads and 32K predecessor chain, runs bounded lazy lookahead with 4-byte match extension, writes a replay-certified command tape, and caches the fixed-Huffman bit price.",
  )
}

///|
fn prove_source_matcher() -> Unit raise {
  prove_source_matcher_access_rules()
  prove_standard_scan_source()
}

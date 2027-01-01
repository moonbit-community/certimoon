// Source inline-WAT total-correctness proofs for the 5 dynamic-Huffman
// kernels in `zlib.wasm/raw/deflate/dynamic.wasm.mbt`, reusing the domain
// specifications and math lemmas from `standard_*.mbt` and `fast_*.mbt`
// directly over `@wasm.WasmFunc` terms (zero `code_of_wat` / `parse_term`).

///|
fn prove_source_dynamic_access_rules() -> Unit raise {
  let w = @words.thm
  let l = @lists.thm
  let ctx_idx = [
    src_value_var("v"),
    src_value_var("l"),
    src_num_var("a"),
    src_frame_var(),
    src_word_var("k"),
    src_num_var("al"),
    src_num_var("off"),
    src_num_var("i"),
    src_words_var("ws"),
    src_word_var("x"),
    src_words_var("ys"),
    src_words_var("zs"),
  ]
  let ys_zs_ex = @quote.elab_term(
    @quote.q(
      "∃ ys : List[Word[32]], ∃ zs : List[Word[32]], LENGTH(ys) == i && ws == APPEND(ys,CONS(EL(i,ws),zs))",
    ),
    ctx=ctx_idx,
  )
  let eq_tm = @quote.elab_term(
    @quote.q("ws == APPEND(ys,CONS(EL(i,ws),zs))"),
    ctx=ctx_idx,
  )
  let len_tm = @quote.elab_term(@quote.q("LENGTH(ys) == i"), ctx=ctx_idx)
  let mk_idx_tac = (base_thm : String) => {
    seq([
      strip(),
      @proofutil.have_tm(
        ys_zs_ex,
        seq([@tactics.match_mp_tac(thm("split_at")), use_hypotheses()]),
      ),
      @tactics.pop_assum(t => @tactics.strip_assume_tac(t)),
      @tactics.undisch_then(eq_tm, t => @simp.once_rewrite_tac(ths([t]))),
      @tactics.undisch_then(
        len_tm,
        t => {
          seq([
            @tactics.assume_tac(t),
            rw([
              @equal.gsym(t),
              thm("el_split"),
              thm("list_update_split"),
            ]),
          ])
        },
      ),
      @tactics.match_mp_tac(thm(base_thm)),
      arw([]),
    ])
  }
  let _ = @logic.lemma_q(
    "src_index_word",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ a : Num,
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ k : Word[32], ∀ al : Num, ∀ off : Num, ∀ i : Num, ∀ ws : List[Word[32]],
        #|  i < LENGTH(ws) && val(k)+off == a+4*i →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(k))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(a,ws),fp(gs,ms),h)),
        #|    [Load(T_i32,NONE,al,off)],
        #|    st(APPEND(v,[V_num(ConstInt32(EL(i,ws)))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(a,ws),fp(gs,ms),h)))
      ),
    ),
    mk_idx_tac("st_arr_load"),
  )
  let _ = @logic.lemma_q(
    "src_index_store",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ a : Num,
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ k : Word[32], ∀ al : Num, ∀ off : Num, ∀ i : Num, ∀ ws : List[Word[32]], ∀ x : Word[32],
        #|  i < LENGTH(ws) && val(k)+off == a+4*i →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(k)),V_num(ConstInt32(x))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(a,ws),fp(gs,ms),h)),
        #|    [Store(T_i32,NONE,al,off)],
        #|    st(v,l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(a,list_update(ws,i,x)),fp(gs,ms),h)))
      ),
    ),
    mk_idx_tac("st_arr_store"),
  )

  // prepare_header 32-bit stores (`src_prepare_sizes`, `src_prepare_field`)
  let ctx_prep = [
    src_value_var("v"),
    src_value_var("l"),
    src_word_var("base"),
    src_words_var("frontws"),
    src_words_var("slots"),
    src_frame_var(),
    src_num_var("i"),
    src_word_var("x"),
    src_num_var("al"),
  ]
  let _ = @logic.lemma_q(
    "src_prepare_sizes",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ base : Word[32],
        #|∀ frontws : List[Word[32]], ∀ slots : List[Word[32]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ x : Word[32], ∀ al : Num,
        #|  val(base)+4688 <= 4294967296 && LENGTH(frontws) == 1152 && LENGTH(slots) == 20 →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(base)),V_num(ConstInt32(x))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(base),APPEND(frontws,slots)),fp(gs,ms),h)),
        #|    [Store(T_i32,NONE,al,4608)],
        #|    st(v,l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(base),APPEND(frontws,list_update(slots,0,x))),fp(gs,ms),h)))
      ),
    ),
    seq([
      strip(),
      @tactics.mp_tac(
        @proofutil.at_q(
          "st_arr_store_offset",
          [
            @quote.q("(v : List[Value])"),
            @quote.q("(l : List[Value])"),
            @quote.q("(base : Word[32])"),
            @quote.q("APPEND(frontws,slots)"),
            @quote.q("fp"),
            @quote.q("(word(0) : Word[32])"),
            @quote.q("al"),
            @quote.q("4608"),
            @quote.q("x"),
          ],
          ctx=ctx_prep,
        ),
      ),
      @tactics.mp_tac(
        @proofutil.at_q(
          "enc_cl_update",
          [@quote.q("frontws"), @quote.q("slots"), @quote.q("0"), @quote.q("x")],
          ctx=ctx_prep,
        ),
      ),
      arw([
        l("LENGTH_APPEND"),
        thm("length_words_bytes"),
        @class.thm("ETA_AX"),
        w("VAL_WORD"),
        w("DIMINDEX_32"),
      ]),
      calc(),
      @tactics.conv_tac(@words.word_reduce_conv),
      asimp([
        @arith.thm("MOD_LT"),
        w("WORD_ADD_0"),
        @equal.gsym(@arith.thm("ADD_ASSOC")),
      ]),
      calc(),
      @tactics.disch_tac,
      arw([]),
    ]),
  )
  let _ = @logic.lemma_q(
    "src_prepare_field",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ base : Word[32],
        #|∀ frontws : List[Word[32]], ∀ slots : List[Word[32]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ i : Num, ∀ x : Word[32], ∀ al : Num,
        #|  val(base)+4688 <= 4294967296 && LENGTH(frontws) == 1152 && LENGTH(slots) == 20 && i < 19 →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(base,word_jshl(word(i),word(2))))),V_num(ConstInt32(x))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(base),APPEND(frontws,slots)),fp(gs,ms),h)),
        #|    [Store(T_i32,NONE,al,4612)],
        #|    st(v,l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(base),APPEND(frontws,list_update(slots,i+1,x))),fp(gs,ms),h)))
      ),
    ),
    seq([
      strip(),
      @proofutil.have_tm(
        @quote.elab_term(
          @quote.q("i < 4294967296 && i+1153 < 1172"),
          ctx=ctx_prep,
        ),
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      @tactics.mp_tac(
        @proofutil.at_q(
          "st_arr_store_offset",
          [
            @quote.q("(v : List[Value])"),
            @quote.q("(l : List[Value])"),
            @quote.q("(base : Word[32])"),
            @quote.q("APPEND(frontws,slots)"),
            @quote.q("fp"),
            @quote.q("(word(i) : Word[32])"),
            @quote.q("al"),
            @quote.q("4612"),
            @quote.q("x"),
          ],
          ctx=ctx_prep,
        ),
      ),
      @tactics.mp_tac(
        @proofutil.at_q(
          "enc_cl_update",
          [
            @quote.q("frontws"),
            @quote.q("slots"),
            @quote.q("i+1"),
            @quote.q("x"),
          ],
          ctx=ctx_prep,
        ),
      ),
      arw([
        l("LENGTH_APPEND"),
        thm("length_words_bytes"),
        @class.thm("ETA_AX"),
        w("VAL_WORD"),
        w("DIMINDEX_32"),
      ]),
      calc(),
      @tactics.conv_tac(@words.word_reduce_conv),
      asimp([
        @arith.thm("MOD_LT"),
        w("WORD_ADD_0"),
        @equal.gsym(@arith.thm("ADD_ASSOC")),
      ]),
      calc(),
      @tactics.disch_tac,
      arw([]),
    ]),
  )

  // validate_runs access rules (`src_check_item`, `src_check_code`, `src_check_store`, `src_repeat_read`)
  let ctx_run = [
    src_value_var("v"),
    src_value_var("l"),
    src_word_var("base"),
    src_nums_var("ll"),
    src_nums_var("dl"),
    src_nums_var("cl"),
    src_words_var("runsw"),
    src_words_var("ws"),
    src_frame_var(),
    src_num_var("i"),
    src_num_var("j"),
    src_word_var("q"),
    src_num_var("nc"),
    src_word_var("x"),
    src_num_var("al"),
  ]
  let _ = @logic.lemma_q(
    "src_check_item",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ base : Word[32],
        #|∀ ll : List[Num], ∀ dl : List[Num],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ cl : List[Num], ∀ runsw : List[Word[32]], ∀ ws : List[Word[32]],
        #|∀ i : Num, ∀ al : Num,
        #|  val(base)+32768 <= 4294967296 && LENGTH(runsw) == 429 && i < 316 →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(base,word_jshl(word(i),word(2)))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(base)+1536,enc_book(ll)),
        #|          star(arr(val(base)+2688,enc_book(dl)),
        #|            star(arr(val(base)+2816,enc_book(cl)),
        #|              star(arr(val(base)+2892,runsw),
        #|                star(arr(val(base)+4608,ws),fp(gs,ms))))),h)),
        #|    [Load(T_i32,NONE,al,3072)],
        #|    st(APPEND(v,[V_num(ConstInt32(EL(45+i,runsw)))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(base)+1536,enc_book(ll)),
        #|          star(arr(val(base)+2688,enc_book(dl)),
        #|            star(arr(val(base)+2816,enc_book(cl)),
        #|              star(arr(val(base)+2892,runsw),
        #|                star(arr(val(base)+4608,ws),fp(gs,ms))))),h)))
      ),
    ),
    seq([
      strip(),
      src_get_fact_q("enc_shl", [@quote.q("2"), @quote.q("i")], ctx=ctx_run),
      @tactics.pop_assum(t => @tactics.mp_tac(t)),
      rw([w("WORD_VAL")]),
      calc(),
      @tactics.disch_tac,
      src_get_fact_q(
        "enc_dest",
        [@quote.q("base"), @quote.q("4*i")],
        ctx=ctx_run,
      ),
      @tactics.mp_tac(
        @equal.conv_rule(
          beta(),
          @proofutil.at_q(
            "src_index_word",
            [
              @quote.q("v"),
              @quote.q("l"),
              @quote.q("val(base)+2892"),
              @quote.q(
                "(gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) => star(arr(val(base)+1536,enc_book(ll)),star(arr(val(base)+2688,enc_book(dl)),star(arr(val(base)+2816,enc_book(cl)),star(arr(val(base)+4608,ws),fp(gs,ms)))),h)",
              ),
              @quote.q("word_add(base,word_jshl(word(i),word(2)))"),
              @quote.q("al"),
              @quote.q("3072"),
              @quote.q("45+i"),
              @quote.q("runsw"),
            ],
            ctx=ctx_run,
          ),
        ),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([arw([thm("enc_book_size")]), @int.asm_arith_tac]),
          arw([@class.thm("ETA_AX")] + star_rules()),
        ]),
      ),
    ]),
  )
  let _ = @logic.lemma_q(
    "src_check_code",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ base : Word[32],
        #|∀ ll : List[Num], ∀ dl : List[Num],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ cl : List[Num], ∀ runsw : List[Word[32]], ∀ ws : List[Word[32]],
        #|∀ q : Word[32], ∀ al : Num,
        #|  val(base)+32768 <= 4294967296 && LENGTH(cl) == 19 && val(q) < 19 →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(base,word_jshl(q,word(2)))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(base)+1536,enc_book(ll)),
        #|          star(arr(val(base)+2688,enc_book(dl)),
        #|            star(arr(val(base)+2816,enc_book(cl)),
        #|              star(arr(val(base)+2892,runsw),
        #|                star(arr(val(base)+4608,ws),fp(gs,ms))))),h)),
        #|    [Load(T_i32,NONE,al,2816)],
        #|    st(APPEND(v,[V_num(ConstInt32(EL(val(q),enc_book(cl))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(base)+1536,enc_book(ll)),
        #|          star(arr(val(base)+2688,enc_book(dl)),
        #|            star(arr(val(base)+2816,enc_book(cl)),
        #|              star(arr(val(base)+2892,runsw),
        #|                star(arr(val(base)+4608,ws),fp(gs,ms))))),h)))
      ),
    ),
    seq([
      strip(),
      src_get_fact_q(
        "enc_shl",
        [@quote.q("2"), @quote.q("val(q)")],
        ctx=ctx_run,
      ),
      @tactics.pop_assum(t => @tactics.mp_tac(t)),
      rw([w("WORD_VAL")]),
      calc(),
      @tactics.disch_tac,
      src_get_fact_q(
        "enc_dest",
        [@quote.q("base"), @quote.q("4*val(q)")],
        ctx=ctx_run,
      ),
      @tactics.mp_tac(
        @equal.conv_rule(
          beta(),
          @proofutil.at_q(
            "src_index_word",
            [
              @quote.q("v"),
              @quote.q("l"),
              @quote.q("val(base)+2816"),
              @quote.q(
                "(gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) => star(arr(val(base)+1536,enc_book(ll)),star(arr(val(base)+2688,enc_book(dl)),star(arr(val(base)+2892,runsw),star(arr(val(base)+4608,ws),fp(gs,ms)))),h)",
              ),
              @quote.q("word_add(base,word_jshl(q,word(2)))"),
              @quote.q("al"),
              @quote.q("2816"),
              @quote.q("val(q)"),
              @quote.q("enc_book(cl)"),
            ],
            ctx=ctx_run,
          ),
        ),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([arw([thm("enc_book_size")]), @int.asm_arith_tac]),
          arw([@class.thm("ETA_AX")] + star_rules()),
        ]),
      ),
    ]),
  )
  let _ = @logic.lemma_q(
    "src_check_store",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ base : Word[32],
        #|∀ ll : List[Num], ∀ dl : List[Num],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ cl : List[Num], ∀ runsw : List[Word[32]], ∀ ws : List[Word[32]],
        #|∀ nc : Num, ∀ i : Num, ∀ x : Word[32], ∀ al : Num,
        #|  val(base)+32768 <= 4294967296 && LENGTH(ws) == 384 && nc <= 19 && i < 316 →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(base,word(4*(nc+i))))),V_num(ConstInt32(x))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(base)+1536,enc_book(ll)),
        #|          star(arr(val(base)+2688,enc_book(dl)),
        #|            star(arr(val(base)+2816,enc_book(cl)),
        #|              star(arr(val(base)+2892,runsw),
        #|                star(arr(val(base)+4608,ws),fp(gs,ms))))),h)),
        #|    [Store(T_i32,NONE,al,4612)],
        #|    st(v,l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(base)+1536,enc_book(ll)),
        #|          star(arr(val(base)+2688,enc_book(dl)),
        #|            star(arr(val(base)+2816,enc_book(cl)),
        #|              star(arr(val(base)+2892,runsw),
        #|                star(arr(val(base)+4608,list_update(ws,(nc+1)+i,x)),fp(gs,ms))))),h)))
      ),
    ),
    seq([
      strip(),
      src_get_fact_q(
        "enc_dest",
        [@quote.q("base"), @quote.q("4*(nc+i)")],
        ctx=ctx_run,
      ),
      @tactics.mp_tac(
        @equal.conv_rule(
          beta(),
          @proofutil.at_q(
            "src_index_store",
            [
              @quote.q("v"),
              @quote.q("l"),
              @quote.q("val(base)+4608"),
              @quote.q(
                "(gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) => star(arr(val(base)+1536,enc_book(ll)),star(arr(val(base)+2688,enc_book(dl)),star(arr(val(base)+2816,enc_book(cl)),star(arr(val(base)+2892,runsw),fp(gs,ms)))),h)",
              ),
              @quote.q("word_add(base,word(4*(nc+i)))"),
              @quote.q("al"),
              @quote.q("4612"),
              @quote.q("(nc+1)+i"),
              @quote.q("ws"),
              @quote.q("x"),
            ],
            ctx=ctx_run,
          ),
        ),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([arw([thm("enc_book_size")]), @int.asm_arith_tac]),
          arw([@class.thm("ETA_AX")] + star_rules()),
        ]),
      ),
    ]),
  )
  let addr_eq = @tactics.prove(
    @quote.elab_term(
      @quote.q(
        (
          #|word_add(
          #|  (if wasm_bool(word_ugt((word(LENGTH(ll)) : Word[32]),word(j))) == word(0) {
          #|    word_add(word_jshl(word_sub(word(j),word(LENGTH(ll))),word(2)),word(2688))
          #|  } else {
          #|    word_add(word_jshl(word(j),word(2)),word(1536))
          #|  }),
          #|  base) ==
          #|word_add(
          #|  base,
          #|  if wasm_bool(word_ult((word(j) : Word[32]),word(LENGTH(ll)))) == word(0) {
          #|    word_add(word(2688),word_jshl(word_sub(word(j),word(LENGTH(ll))),word(2)))
          #|  } else {
          #|    word_add(word(1536),word_jshl(word(j),word(2)))
          #|  })
        ),
      ),
      ctx=ctx_run,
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
    "src_repeat_read",
    @bool.genl(
      @list.List([
        ctx_run[0],
        ctx_run[1],
        ctx_run[2],
        ctx_run[3],
        ctx_run[4],
        ctx_run[8],
        ctx_run[10],
      ]),
      @equal.subs(
        ths([addr_eq]),
        @proofutil.at_q(
          "enc_repeat_read",
          [
            @quote.q("v"),
            @quote.q("l"),
            @quote.q("base"),
            @quote.q("ll"),
            @quote.q("dl"),
            @quote.q("fp"),
            @quote.q("j"),
          ],
          ctx=ctx_run,
        ),
      ),
    ),
  )

  // validate_and_assign_codes access rules (`src_hist_read`, `src_level_read`, `src_level_write`, `src_pack_read`)
  let ctx_val = [
    src_value_var("v"),
    src_value_var("l"),
    src_word_var("counts"),
    src_word_var("lens"),
    src_nums_var("ls"),
    src_words_var("bins"),
    src_words_var("slots"),
    src_words_var("weights"),
    src_frame_var(),
    src_num_var("i"),
    src_num_var("j"),
    src_word_var("x"),
    src_num_var("al"),
  ]
  let _ = @logic.lemma_q(
    "src_hist_read",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ counts : Word[32], ∀ lens : Word[32],
        #|∀ ls : List[Num], ∀ bins : List[Word[32]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ i : Num, ∀ al : Num,
        #|  i < LENGTH(ls) && val(lens)+4*LENGTH(ls) <= 4294967296 →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(lens,word_jshl(word(i),word(2)))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(counts),bins),star(arr(val(lens),MAP((x : Num) => (word(x) : Word[32]),ls)),fp(gs,ms)),h)),
        #|    [Load(T_i32,NONE,al,0)],
        #|    st(APPEND(v,[V_num(ConstInt32(word(EL(i,ls))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(counts),bins),star(arr(val(lens),MAP((x : Num) => (word(x) : Word[32]),ls)),fp(gs,ms)),h)))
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
              @quote.q("lens"),
              @quote.q("MAP((x : Num) => (word(x) : Word[32]),ls)"),
              @quote.q(
                "(gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) => star(arr(val(counts),bins),fp(gs,ms),h)",
              ),
              @quote.q("(word(i) : Word[32])"),
              @quote.q("al"),
              @quote.q("0"),
            ],
            ctx=ctx_val,
          ),
        ),
      ),
      val_words_tac(),
      arw([@class.thm("ETA_AX"), l("LENGTH_MAP")] + star_rules()),
      calc(),
      asimp([l("EL_MAP"), @arith.thm("ADD_CLAUSES")] + star_rules()),
    ]),
  )
  let _ = @logic.lemma_q(
    "src_level_read",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ counts : Word[32], ∀ lens : Word[32],
        #|∀ ls : List[Num], ∀ bins : List[Word[32]], ∀ slots : List[Word[32]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ j : Num, ∀ al : Num,
        #|  val(counts)+128 <= 4294967296 && LENGTH(bins) == 16 && LENGTH(slots) == 16 && j < 16 →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(counts,word_jshl(word(j),word(2)))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(counts),APPEND(bins,slots)),star(arr(val(lens),MAP((x : Num) => (word(x) : Word[32]),ls)),fp(gs,ms)),h)),
        #|    [Load(T_i32,NONE,al,0)],
        #|    st(APPEND(v,[V_num(ConstInt32(EL(j,bins)))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(counts),APPEND(bins,slots)),star(arr(val(lens),MAP((x : Num) => (word(x) : Word[32]),ls)),fp(gs,ms)),h)))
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
              @quote.q("counts"),
              @quote.q("APPEND(bins,slots)"),
              @quote.q(
                "(gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) => star(arr(val(lens),MAP((x : Num) => (word(x) : Word[32]),ls)),fp(gs,ms),h)",
              ),
              @quote.q("(word(j) : Word[32])"),
              @quote.q("al"),
              @quote.q("0"),
            ],
            ctx=ctx_val,
          ),
        ),
      ),
      val_words_tac(),
      arw([l("LENGTH_APPEND"), @class.thm("ETA_AX"), @arith.thm("ADD_CLAUSES")]),
      calc(),
      arw([
        l("LENGTH_APPEND"),
        @class.thm("ETA_AX"),
        @arith.thm("ADD_CLAUSES"),
        l("EL_APPEND"),
      ]),
      @proofutil.have_tm(
        @quote.elab_term(@quote.q("j < 32"), ctx=ctx_val),
        @int.asm_arith_tac,
      ),
      arw([]),
    ]),
  )
  let _ = @logic.lemma_q(
    "src_level_write",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ counts : Word[32], ∀ lens : Word[32],
        #|∀ ls : List[Num], ∀ bins : List[Word[32]], ∀ slots : List[Word[32]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ j : Num, ∀ x : Word[32], ∀ al : Num,
        #|  val(counts)+128 <= 4294967296 && LENGTH(bins) == 16 && LENGTH(slots) == 16 && j < 16 →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(counts,word_jshl(word(j),word(2))))),V_num(ConstInt32(x))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(counts),APPEND(bins,slots)),star(arr(val(lens),MAP((x : Num) => (word(x) : Word[32]),ls)),fp(gs,ms)),h)),
        #|    [Store(T_i32,NONE,al,64)],
        #|    st(v,l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(counts),APPEND(bins,list_update(slots,j,x))),star(arr(val(lens),MAP((x : Num) => (word(x) : Word[32]),ls)),fp(gs,ms)),h)))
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
              @quote.q("counts"),
              @quote.q("APPEND(bins,slots)"),
              @quote.q(
                "(gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) => star(arr(val(lens),MAP((x : Num) => (word(x) : Word[32]),ls)),fp(gs,ms),h)",
              ),
              @quote.q("(word(j) : Word[32])"),
              @quote.q("al"),
              @quote.q("64"),
              @quote.q("x"),
            ],
            ctx=ctx_val,
          ),
        ),
      ),
      @tactics.mp_tac(
        @proofutil.at_q(
          "enc_cl_update",
          [@quote.q("bins"), @quote.q("slots"), @quote.q("j"), @quote.q("x")],
          ctx=ctx_val,
        ),
      ),
      val_words_tac(),
      arw([l("LENGTH_APPEND"), @class.thm("ETA_AX"), @arith.thm("ADD_CLAUSES")]),
      calc(),
      @proofutil.have_tm(
        @quote.elab_term(@quote.q("j+16 < 32"), ctx=ctx_val),
        @int.asm_arith_tac,
      ),
      @tactics.disch_tac,
      arw([]),
    ]),
  )
  let _ = @logic.lemma_q(
    "src_pack_read",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ counts : Word[32], ∀ slots : List[Word[32]],
        #|∀ lens : Word[32], ∀ weights : List[Word[32]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ i : Num, ∀ al : Num,
        #|  val(lens)+4*LENGTH(weights) <= 4294967296 && i < LENGTH(weights) →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(lens,word(4*i))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(lens),weights),star(arr(val(counts)+64,slots),fp(gs,ms)),h)),
        #|    [Load(T_i32,NONE,al,0)],
        #|    st(APPEND(v,[V_num(ConstInt32(EL(i,weights)))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(lens),weights),star(arr(val(counts)+64,slots),fp(gs,ms)),h)))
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
              @quote.q("lens"),
              @quote.q("weights"),
              @quote.q(
                "(gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) => star(arr(val(counts)+64,slots),fp(gs,ms),h)",
              ),
              @quote.q("(word(i) : Word[32])"),
              @quote.q("al"),
              @quote.q("0"),
            ],
            ctx=ctx_val,
          ),
        ),
      ),
      arw([
        @class.thm("ETA_AX"),
        w("word_jshl"),
        w("VAL_WORD"),
        w("DIMINDEX_32"),
      ]),
      calc(),
      @proofutil.have_tm(
        @quote.elab_term(@quote.q("i < 4294967296"), ctx=ctx_val),
        @int.asm_arith_tac,
      ),
      asimp([
        w("WORD_SHL_WORD"),
        @arith.thm("MOD_LT"),
        @arith.thm("ADD_CLAUSES"),
      ]),
      calc(),
      arw([]),
    ]),
  )
  let _ = @logic.lemma_q(
    "src_pack_slot_load",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ counts : Word[32], ∀ slots : List[Word[32]],
        #|∀ lens : Word[32], ∀ weights : List[Word[32]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ j : Num, ∀ al : Num,
        #|  val(counts)+128 <= 4294967296 && LENGTH(slots) == 16 && j < 16 →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(counts,word_jshl(word(j),word(2)))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(lens),weights),star(arr(val(counts)+64,slots),fp(gs,ms)),h)),
        #|    [Load(T_i32,NONE,al,64)],
        #|    st(APPEND(v,[V_num(ConstInt32(EL(j,slots)))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(lens),weights),star(arr(val(counts)+64,slots),fp(gs,ms)),h)))
      ),
    ),
    seq([
      strip(),
      src_get_fact_q(
        "enc_pack_address",
        [@quote.q("counts"), @quote.q("j")],
        ctx=ctx_val,
      ),
      @tactics.mp_tac(
        @equal.conv_rule(
          beta(),
          @proofutil.at_q(
            "src_index_word",
            [
              @quote.q("v"),
              @quote.q("l"),
              @quote.q("val(counts)+64"),
              @quote.q(
                "(gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) => star(arr(val(lens),weights),fp(gs,ms),h)",
              ),
              @quote.q("word_add(counts,word_jshl(word(j),word(2)))"),
              @quote.q("al"),
              @quote.q("64"),
              @quote.q("j"),
              @quote.q("slots"),
            ],
            ctx=ctx_val,
          ),
        ),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([arw([]), @int.asm_arith_tac]),
          arw([@class.thm("ETA_AX")] + star_rules()),
        ]),
      ),
    ]),
  )
  let _ = @logic.lemma_q(
    "src_pack_slot_store",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ counts : Word[32], ∀ slots : List[Word[32]],
        #|∀ lens : Word[32], ∀ weights : List[Word[32]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ j : Num, ∀ x : Word[32], ∀ al : Num,
        #|  val(counts)+128 <= 4294967296 && LENGTH(slots) == 16 && j < 16 →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(counts,word_jshl(word(j),word(2))))),V_num(ConstInt32(x))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(lens),weights),star(arr(val(counts)+64,slots),fp(gs,ms)),h)),
        #|    [Store(T_i32,NONE,al,64)],
        #|    st(v,l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(lens),weights),star(arr(val(counts)+64,list_update(slots,j,x)),fp(gs,ms)),h)))
      ),
    ),
    seq([
      strip(),
      src_get_fact_q(
        "enc_pack_address",
        [@quote.q("counts"), @quote.q("j")],
        ctx=ctx_val,
      ),
      @tactics.mp_tac(
        @equal.conv_rule(
          beta(),
          @proofutil.at_q(
            "src_index_store",
            [
              @quote.q("v"),
              @quote.q("l"),
              @quote.q("val(counts)+64"),
              @quote.q(
                "(gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) => star(arr(val(lens),weights),fp(gs,ms),h)",
              ),
              @quote.q("word_add(counts,word_jshl(word(j),word(2)))"),
              @quote.q("al"),
              @quote.q("64"),
              @quote.q("j"),
              @quote.q("slots"),
              @quote.q("x"),
            ],
            ctx=ctx_val,
          ),
        ),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([arw([]), @int.asm_arith_tac]),
          arw([@class.thm("ETA_AX")] + star_rules()),
        ]),
      ),
    ]),
  )

  // price_dynamic 32-bit token read (`src_price_token`)
  let ctx_price = [
    src_value_var("v"),
    src_value_var("l"),
    src_word_var("work"),
    src_words_var("tape"),
    src_nums_var("ll"),
    src_nums_var("dl"),
    src_frame_var(),
    src_num_var("i"),
    src_num_var("al"),
  ]
  let _ = @logic.lemma_q(
    "src_price_token",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ work : Word[32], ∀ tape : List[Word[32]],
        #|∀ ll : List[Num], ∀ dl : List[Num],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ i : Num, ∀ al : Num,
        #|  val(work)+360512 <= 4294967296 && LENGTH(tape) == 32768 && i < 32768 →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(work,word_jshl(word(i),word(2)))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(work)+64,tape),
        #|          star(arr(val(work)+329280,enc_book(ll)),
        #|            star(arr(val(work)+330432,enc_book(dl)),fp(gs,ms))),h)),
        #|    [Load(T_i32,NONE,al,64)],
        #|    st(APPEND(v,[V_num(ConstInt32(EL(i,tape)))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(work)+64,tape),
        #|          star(arr(val(work)+329280,enc_book(ll)),
        #|            star(arr(val(work)+330432,enc_book(dl)),fp(gs,ms))),h)))
      ),
    ),
    seq([
      strip(),
      src_get_fact_q(
        "enc_work_index",
        [@quote.q("work"), @quote.q("(word(i) : Word[32])")],
        ctx=ctx_price,
        tac=seq([val_words_tac(), @int.asm_arith_tac]),
      ),
      val_words_tac(),
      @tactics.mp_tac(
        @equal.conv_rule(
          beta(),
          @proofutil.at_q(
            "src_index_word",
            [
              @quote.q("v"),
              @quote.q("l"),
              @quote.q("val(work)+64"),
              @quote.q(
                "(gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) => star(arr(val(work)+329280,enc_book(ll)),star(arr(val(work)+330432,enc_book(dl)),fp(gs,ms)),h)",
              ),
              @quote.q("word_add(work,word_jshl(word(i),word(2)))"),
              @quote.q("al"),
              @quote.q("64"),
              @quote.q("i"),
              @quote.q("tape"),
            ],
            ctx=ctx_price,
          ),
        ),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([arw([]), @int.asm_arith_tac]),
          arw([@class.thm("ETA_AX")] + star_rules()),
        ]),
      ),
    ]),
  )

  // emit_dynamic_block 32-bit table reads (`src_write_command`, `src_write_ll`, `src_write_dist`, `src_write_header`)
  let ctx_wr = [
    src_value_var("v"),
    src_value_var("l"),
    src_word_var("work"),
    src_words_var("cmds"),
    src_words_var("pool"),
    src_nums_var("ll"),
    src_nums_var("dl"),
    src_words_var("headerw"),
    src_word_var("dst"),
    src_bytes_var("buf"),
    src_bytes_var("prefix"),
    src_frame_var(),
    src_word_var("q"),
    src_num_var("al"),
  ]
  let mk_wr_tac = (off_q : @quote.Quote, pos_q : @quote.Quote, ws_q : @quote.Quote, fr_q : @quote.Quote) => {
    seq([
      strip(),
      src_get_fact_q(
        "enc_work_index",
        [@quote.q("work"), @quote.q("q")],
        ctx=ctx_wr,
      ),
      @tactics.mp_tac(
        @equal.conv_rule(
          beta(),
          @proofutil.at_q(
            "src_index_word",
            [
              @quote.q("v"),
              @quote.q("l"),
              pos_q,
              fr_q,
              @quote.q("word_add(work,word_jshl(q,word(2)))"),
              @quote.q("al"),
              off_q,
              @quote.q("val(q)"),
              ws_q,
            ],
            ctx=ctx_wr,
          ),
        ),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([
            arw([l("LENGTH_APPEND"), thm("enc_book_size")]),
            @int.asm_arith_tac,
          ]),
          arw([@class.thm("ETA_AX"), l("EL_APPEND")] + star_rules()),
        ]),
      ),
    ])
  }
  let _ = @logic.lemma_q(
    "src_write_command",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ work : Word[32],
        #|∀ cmds : List[Word[32]], ∀ pool : List[Word[32]],
        #|∀ ll : List[Num], ∀ dl : List[Num], ∀ headerw : List[Word[32]],
        #|∀ dst : Word[32], ∀ buf : List[Word[8]], ∀ prefix : List[Word[8]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ q : Word[32], ∀ al : Num,
        #|  val(work)+360512 <= 4294967296 && LENGTH(cmds) <= 32768 && val(q) < LENGTH(cmds) →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(work,word_jshl(q,word(2)))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(work)+64,APPEND(cmds,pool)),
        #|          star(arr(val(work)+329280,enc_book(ll)),
        #|            star(arr(val(work)+330432,enc_book(dl)),
        #|              star(arr(val(work)+332352,headerw),
        #|                star(enc_out(dst,buf,prefix),fp(gs,ms))))),h)),
        #|    [Load(T_i32,NONE,al,64)],
        #|    st(APPEND(v,[V_num(ConstInt32(EL(val(q),cmds)))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(work)+64,APPEND(cmds,pool)),
        #|          star(arr(val(work)+329280,enc_book(ll)),
        #|            star(arr(val(work)+330432,enc_book(dl)),
        #|              star(arr(val(work)+332352,headerw),
        #|                star(enc_out(dst,buf,prefix),fp(gs,ms))))),h)))
      ),
    ),
    mk_wr_tac(
      @quote.q("64"),
      @quote.q("val(work)+64"),
      @quote.q("APPEND(cmds,pool)"),
      @quote.q(
        "(gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) => star(arr(val(work)+329280,enc_book(ll)),star(arr(val(work)+330432,enc_book(dl)),star(arr(val(work)+332352,headerw),star(enc_out(dst,buf,prefix),fp(gs,ms)))),h)",
      ),
    ),
  )
  let _ = @logic.lemma_q(
    "src_write_ll",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ work : Word[32],
        #|∀ cmds : List[Word[32]], ∀ pool : List[Word[32]],
        #|∀ ll : List[Num], ∀ dl : List[Num], ∀ headerw : List[Word[32]],
        #|∀ dst : Word[32], ∀ buf : List[Word[8]], ∀ prefix : List[Word[8]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ q : Word[32], ∀ al : Num,
        #|  val(work)+360512 <= 4294967296 && LENGTH(ll) <= 286 && val(q) < LENGTH(ll) →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(work,word_jshl(q,word(2)))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(work)+64,APPEND(cmds,pool)),
        #|          star(arr(val(work)+329280,enc_book(ll)),
        #|            star(arr(val(work)+330432,enc_book(dl)),
        #|              star(arr(val(work)+332352,headerw),
        #|                star(enc_out(dst,buf,prefix),fp(gs,ms))))),h)),
        #|    [Load(T_i32,NONE,al,329280)],
        #|    st(APPEND(v,[V_num(ConstInt32(EL(val(q),enc_book(ll))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(work)+64,APPEND(cmds,pool)),
        #|          star(arr(val(work)+329280,enc_book(ll)),
        #|            star(arr(val(work)+330432,enc_book(dl)),
        #|              star(arr(val(work)+332352,headerw),
        #|                star(enc_out(dst,buf,prefix),fp(gs,ms))))),h)))
      ),
    ),
    mk_wr_tac(
      @quote.q("329280"),
      @quote.q("val(work)+329280"),
      @quote.q("enc_book(ll)"),
      @quote.q(
        "(gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) => star(arr(val(work)+64,APPEND(cmds,pool)),star(arr(val(work)+330432,enc_book(dl)),star(arr(val(work)+332352,headerw),star(enc_out(dst,buf,prefix),fp(gs,ms)))),h)",
      ),
    ),
  )
  let _ = @logic.lemma_q(
    "src_write_dist",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ work : Word[32],
        #|∀ cmds : List[Word[32]], ∀ pool : List[Word[32]],
        #|∀ ll : List[Num], ∀ dl : List[Num], ∀ headerw : List[Word[32]],
        #|∀ dst : Word[32], ∀ buf : List[Word[8]], ∀ prefix : List[Word[8]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ q : Word[32], ∀ al : Num,
        #|  val(work)+360512 <= 4294967296 && LENGTH(dl) <= 30 && val(q) < LENGTH(dl) →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(work,word_jshl(q,word(2)))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(work)+64,APPEND(cmds,pool)),
        #|          star(arr(val(work)+329280,enc_book(ll)),
        #|            star(arr(val(work)+330432,enc_book(dl)),
        #|              star(arr(val(work)+332352,headerw),
        #|                star(enc_out(dst,buf,prefix),fp(gs,ms))))),h)),
        #|    [Load(T_i32,NONE,al,330432)],
        #|    st(APPEND(v,[V_num(ConstInt32(EL(val(q),enc_book(dl))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(work)+64,APPEND(cmds,pool)),
        #|          star(arr(val(work)+329280,enc_book(ll)),
        #|            star(arr(val(work)+330432,enc_book(dl)),
        #|              star(arr(val(work)+332352,headerw),
        #|                star(enc_out(dst,buf,prefix),fp(gs,ms))))),h)))
      ),
    ),
    mk_wr_tac(
      @quote.q("330432"),
      @quote.q("val(work)+330432"),
      @quote.q("enc_book(dl)"),
      @quote.q(
        "(gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) => star(arr(val(work)+64,APPEND(cmds,pool)),star(arr(val(work)+329280,enc_book(ll)),star(arr(val(work)+332352,headerw),star(enc_out(dst,buf,prefix),fp(gs,ms)))),h)",
      ),
    ),
  )
  let _ = @logic.lemma_q(
    "src_write_header",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ work : Word[32],
        #|∀ cmds : List[Word[32]], ∀ pool : List[Word[32]],
        #|∀ ll : List[Num], ∀ dl : List[Num], ∀ headerw : List[Word[32]],
        #|∀ dst : Word[32], ∀ buf : List[Word[8]], ∀ prefix : List[Word[8]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ q : Word[32], ∀ al : Num,
        #|  val(work)+360512 <= 4294967296 && LENGTH(headerw) == 384 && val(q) < 384 →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(work,word_jshl(q,word(2)))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(work)+64,APPEND(cmds,pool)),
        #|          star(arr(val(work)+329280,enc_book(ll)),
        #|            star(arr(val(work)+330432,enc_book(dl)),
        #|              star(arr(val(work)+332352,headerw),
        #|                star(enc_out(dst,buf,prefix),fp(gs,ms))))),h)),
        #|    [Load(T_i32,NONE,al,332352)],
        #|    st(APPEND(v,[V_num(ConstInt32(EL(val(q),headerw)))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(work)+64,APPEND(cmds,pool)),
        #|          star(arr(val(work)+329280,enc_book(ll)),
        #|            star(arr(val(work)+330432,enc_book(dl)),
        #|              star(arr(val(work)+332352,headerw),
        #|                star(enc_out(dst,buf,prefix),fp(gs,ms))))),h)))
      ),
    ),
    mk_wr_tac(
      @quote.q("332352"),
      @quote.q("val(work)+332352"),
      @quote.q("headerw"),
      @quote.q(
        "(gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) => star(arr(val(work)+64,APPEND(cmds,pool)),star(arr(val(work)+329280,enc_book(ll)),star(arr(val(work)+330432,enc_book(dl)),star(enc_out(dst,buf,prefix),fp(gs,ms)))),h)",
      ),
    ),
  )
}

// ============================================================================
// Kernel 17: prepare_header
// ============================================================================

///|
fn prove_prepare_header_source() -> Unit raise {
  let w = @words.thm
  let s = src_state_vars()
  let base = src_word_var("base")
  let nl = src_num_var("nl")
  let nd = src_num_var("nd")
  let nc = src_num_var("nc")
  let frontws = src_words_var("frontws")
  let heads0 = src_words_var("heads0")
  let slots = src_words_var("slots")
  let slots1 = src_words_var("slots'")
  let rc = src_word_var("rc")
  let i = src_num_var("i")
  let i1 = src_num_var("i'")
  let r = src_num_var("r")
  let t5 = src_word_var("t5")
  let t6 = src_word_var("t6")
  let xw = src_word_var("x")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let domain_vars = [base, nl, nd, nc, frontws, heads0, fp]
  let zeros = src_zeros_term(3)
  let ctx = s.args() + domain_vars + [args, slots, slots1, rc, i, i1, r, t5, t6, xw]
  let or14 = @bool.gen_all(
    @words.bitblast_rule(
      @quote.elab_term(
        @quote.q("word_or(word(14),x) == word_or(x,word(14))"),
        ctx=[xw],
      ),
    ),
  )
  let or3 = @bool.gen_all(
    @words.bitblast_rule(
      @quote.elab_term(
        @quote.q("word_or(word(3),x) == word_or(x,word(3))"),
        ctx=[xw],
      ),
    ),
  )
  let req = @quote.elab_term(
    @quote.q(
      "257 <= nl && nl <= 286 && 1 <= nd && nd <= 30 && 4 <= nc && nc <= 19 && val(base)+4688 <= 4294967296 && LENGTH(frontws) == 1152 && LENGTH(heads0) == 20",
    ),
    ctx~,
  )
  let eob_ok = @quote.elab_term(
    @quote.q("!((word_zx(EL(2560,words_bytes(frontws))) : Word[32]) == word(0))"),
    ctx~,
  )
  let sizes_tm = @quote.elab_term(
    @quote.q("(word(14+256*((nl-257)+32*((nd-1)+32*(nc-4)))) : Word[32])"),
    ctx~,
  )
  let mem_of = (sl : @kernel.Term) => {
    @basics.subst(
      @list.List([(sl, slots)]),
      @quote.elab_term(
        @quote.q("star(arr(val(base),APPEND(frontws,slots)),fp(gs,ms),h)"),
        ctx~,
      ),
    )
  }
  let pre = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @basics.mk_eq(s.lc, @proofutil.app("APPEND", [args, zeros])),
      @quote.elab_term(
        @quote.q(
          "args == [V_num(ConstInt32(base)),V_num(ConstInt32(word(nl))),V_num(ConstInt32(word(nd))),V_num(ConstInt32(word(nc)))]",
        ),
        ctx~,
      ),
      req,
      mem_of(heads0),
    ]),
  )
  let post = s.bind(
    src_exs(
      [rc, slots],
      src_conjs([
        @quote.elab_term(@quote.q("vs == [V_num(ConstInt32(rc))]"), ctx~),
        @quote.elab_term(@quote.q("LENGTH(slots) == 20"), ctx~),
        mem_of(slots),
        @quote.elab_term(
          @quote.q(
            "!(rc == word(0)) → rc == word(1) && !((word_zx(EL(2560,words_bytes(frontws))) : Word[32]) == word(0)) && enc_cl_prefix(frontws,nc,word(14+256*((nl-257)+32*((nd-1)+32*(nc-4)))),19,slots)",
          ),
          ctx~,
        ),
      ]),
    ),
  )
  let zero_w = @proofutil.word32(@proofutil.nat(0))
  let params_w = [
    base,
    @proofutil.word32(nl),
    @proofutil.word32(nd),
    @proofutil.word32(nc),
  ]
  let prep_rules = [
    "enc_prepare_load",
    "enc_prepare_eob",
    "src_prepare_sizes",
    "src_prepare_field",
  ] + @logic.step_rules

  let state_at = (cond_tm : @kernel.Term, through_tm : @kernel.Term) => {
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [i, slots, t5, t6],
          src_conjs([
            req,
            eob_ok,
            @quote.elab_term(@quote.q("LENGTH(slots) == 20"), ctx~),
            cond_tm,
            @proofutil.app("enc_cl_prefix", [frontws, nc, sizes_tm, through_tm, slots]),
            @basics.mk_eq(
              s.lc,
              @proofutil.values_term(params_w + [@proofutil.word32(i), t5, t6]),
            ),
            mem_of(slots),
          ]),
        ),
      ]),
    )
  }

  let ops = @basics.dest_list(prepare_header_func.code_term()).to_array()
  let loop_ops = @basics.dest_list(@kernel.rand(ops[25])).to_array()

  let st_enter = state_at(
    @quote.elab_term(@quote.q("i < 19 && 19-i == r"), ctx~),
    i,
  )
  let st_mid = state_at(
    @quote.elab_term(@quote.q("i < 19 && 19-i == r"), ctx~),
    @quote.elab_term(@quote.q("i+1"), ctx~),
  )
  let st_dec = state_at(
    @quote.elab_term(@quote.q("i < 19 && 19-i < r"), ctx~),
    i,
  )
  let st_ready = state_at(@quote.elab_term(@quote.q("i < 19"), ctx~), i)
  let st_done = state_at(
    @quote.elab_term(@quote.q("i == 19"), ctx~),
    @proofutil.nat(19),
  )

  let test_tac = seq([
    both([
      thm("wasm_bool_zero"),
      thm("val_ugt"),
      thm("val_ult"),
      @equal.gsym(w("WORD_ADD")),
      @logic.arith_q(@quote.q("∀ a : Num, ∀ b : Num, (a > b) == (b < a)")),
    ]),
    val_words_tac(),
  ])
  let byte_vc = seq([val_words_tac(), arw([]), @int.asm_arith_tac])
  let lookup_vc = seq([
    val_words_tac(),
    arw([]),
    @tactics.match_mp_tac(thm("enc_cl_byte_addr")),
    rw([thm("enc_byte_index")]),
  ])
  let field_i = @quote.elab_term(
    @quote.q(
      "word_or(word_jshl((word_zx(EL(val(word_jshl((word_zx(EL(i+16,words_bytes(frontws))) : Word[32]),word(2)))+2816,words_bytes(frontws))) : Word[32]),word(8)),word(3))",
    ),
    ctx~,
  )
  let sym_i = @quote.elab_term(
    @quote.q("(word_zx(EL(i+16,words_bytes(frontws))) : Word[32])"),
    ctx~,
  )
  let wid_i = @quote.elab_term(
    @quote.q(
      "(word_zx(EL(val(word_jshl((word_zx(EL(i+16,words_bytes(frontws))) : Word[32]),word(2)))+2816,words_bytes(frontws))) : Word[32])",
    ),
    ctx~,
  )
  let push_vc = seq([
    test_tac,
    both([or3]),
    src_exs_term([
      i,
      @proofutil.app("list_update", [slots, @quote.elab_term(@quote.q("i+1"), ctx~), field_i]),
      sym_i,
      wid_i,
    ]),
    asimp([thm("enc_update_length"), thm("enc_cl_write")]),
  ])
  let fail_vc = seq([
    src_return_value(),
    src_exs_term([zero_w, slots]),
    arw([]),
  ])
  let omit_vc = seq([
    test_tac,
    src_exs_term([i, slots, sym_i, wid_i]),
    asimp([thm("enc_cl_omit")]),
  ])
  let step0 = src_fragment(
    "src_prepare_step0",
    domain_vars + [r],
    post,
    st_enter,
    loop_ops[:16].to_owned(),
    st_mid,
    [st_dec, post],
    [byte_vc, lookup_vc, push_vc, fail_vc, omit_vc],
    rules=prep_rules,
  )
  let step_vc = seq([
    test_tac,
    src_exs_term([
      @quote.elab_term(@quote.q("i+1"), ctx~),
      slots,
      t5,
      t6,
    ]),
    arw([]),
    @int.asm_arith_tac,
  ])
  let done_vc = seq([
    test_tac,
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("i+1 == 19"), ctx~),
      @int.asm_arith_tac,
    ),
    src_exs_term([@proofutil.nat(19), slots, t5, t6]),
    @tactics.pop_assum(t => both([t])),
    arw([]),
  ])
  let step1 = src_fragment(
    "src_prepare_step1",
    domain_vars + [r],
    post,
    st_mid,
    loop_ops[16:].to_owned(),
    st_done,
    [st_dec, post],
    [
      step_vc,
      done_vc,
    ],
    rules=prep_rules,
  )
  let proj_tac = seq([
    strip(),
    arw([]),
    src_exs_term([@quote.elab_term(@quote.q("19-i"), ctx~)]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([src_exs_term([i, slots, t5, t6]), arw([])]),
      ]),
    ),
  ])
  let loop_frag = step0
    .src_then(step1)
    .src_ranked("src_prepare_loop", r, @proofutil.nat(19), st_ready, proj_tac, proj_tac)

  let valid_entry = s.join(
    params_w + [zero_w, zero_w, zero_w],
    src_conjs([req, eob_ok]),
    mem_of(heads0),
  )
  let ret0_vc = seq([
    src_return_value(),
    src_exs_term([zero_w, heads0]),
    arw([]),
  ])
  let init0 = src_fragment(
    "src_prepare_eob_check",
    domain_vars + [args],
    post,
    pre,
    ops[:4].to_owned(),
    valid_entry,
    [post],
    [ret0_vc],
    rules=prep_rules,
  )
  let enter_vc = seq([
    src_get_fact_q("enc_sub", [@quote.q("nl"), @quote.q("257")], ctx~),
    src_get_fact_q("enc_sub", [@quote.q("nd"), @quote.q("1")], ctx~),
    src_get_fact_q("enc_sub", [@quote.q("nc"), @quote.q("4")], ctx~),
    src_get_fact_q(
      "enc_header_packed",
      [@quote.q("nl"), @quote.q("nd"), @quote.q("nc")],
      ctx~,
    ),
    both([or14]),
    src_exs_term([
      @proofutil.nat(0),
      @proofutil.app("list_update", [heads0, @proofutil.nat(0), sizes_tm]),
      zero_w,
      zero_w,
    ]),
    take_star(),
    arw([
      w("word_jshl"),
      w("VAL_WORD"),
      w("DIMINDEX_32"),
      thm("enc_update_length"),
    ]),
    calc(),
    asimp([thm("enc_cl_start")]),
  ])
  let init1 = src_fragment(
    "src_prepare_sizes_store",
    domain_vars,
    post,
    valid_entry,
    ops[4:25].to_owned(),
    st_ready,
    [post],
    [enter_vc],
    rules=prep_rules,
  )
  let end_frag = src_fragment(
    "src_prepare_finish",
    domain_vars,
    post,
    st_done,
    ops[26:].to_owned(),
    post,
    [post],
    [
      seq([
        subst_vars(),
        src_exs_term([@proofutil.word32(@proofutil.nat(1)), slots]),
        arw([]),
      ]),
    ],
  )
  let frag = init0.src_then(init1).src_then(loop_frag).src_then(end_frag)
  close_source_total(
    "deflate_prepare_header_source",
    prepare_header_func,
    zeros,
    pre,
    post,
    domain_vars,
    args,
    frag,
    code_doc="Inline prepare_header from zlib.wasm/raw/deflate/dynamic.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="prepare_header rejects trees missing EOB or trailing non-zero CL lengths and otherwise writes the packed HLIT/HDIST/HCLEN and 3-bit CL fields.",
  )
}

// ============================================================================
// Kernel 18: price_dynamic
// ============================================================================

///|
fn prove_price_dynamic_source() -> Unit raise {
  let w = @words.thm
  let a = @arith.thm
  let s = src_state_vars()
  let work = src_word_var("work")
  let tape = src_words_var("tape")
  let ll = src_nums_var("ll")
  let dl = src_nums_var("dl")
  let size = src_num_var("size")
  let inputsize = src_num_var("inputsize")
  let headerbits = src_num_var("headerbits")
  let stop = src_bool_var("stop")
  let fixedbits = src_num_var("fixedbits")
  let rembits = src_num_var("rembits")
  let rc = src_word_var("rc")
  let i = src_num_var("i")
  let r = src_num_var("r")
  let z8 = src_word_var("z8")
  let z9 = src_word_var("z9")
  let z10 = src_word_var("z10")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let domain_vars = [
    work, tape, ll, dl, size, inputsize, headerbits, stop, fixedbits, rembits, fp,
  ]
  let zeros = src_zeros_term(5)
  let ctx = s.args() + domain_vars + [args, rc, i, r, z8, z9, z10]
  let req = @quote.elab_term(
    @quote.q(
      (
        #|val(work)+360512 <= 4294967296 && LENGTH(tape) == 32768 &&
        #|257 <= LENGTH(ll) && LENGTH(ll) <= 286 && 1 <= LENGTH(dl) && LENGTH(dl) <= 30 &&
        #|enc_shape(ll,15,false) && enc_coded(ll,LENGTH(ll),enc_book(ll)) && LENGTH(enc_book(ll)) == LENGTH(ll) &&
        #|enc_shape(dl,15,true) && enc_coded(dl,LENGTH(dl),enc_book(dl)) && LENGTH(enc_book(dl)) == LENGTH(dl) &&
        #|!(EL(256,ll) == 0) && size <= 32768 && inputsize <= 32768 &&
        #|29 <= headerbits && headerbits <= 6000 && rembits < 8 && fixedbits < 4294967296
      ),
    ),
    ctx~,
  )
  let wm_h = @quote.elab_term(
    @quote.q(
      (
        #|star(arr(val(work)+64,tape),
        #|  star(arr(val(work)+329280,enc_book(ll)),
        #|    star(arr(val(work)+330432,enc_book(dl)),
        #|      star(pts(val(work)+327744,serialise_i32(word(fixedbits))),
        #|        star(pts(val(work)+12,serialise_i32(word(rembits))),fp(gs,ms))))),h)
      ),
    ),
    ctx~,
  )
  let pre = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @basics.mk_eq(s.lc, @proofutil.app("APPEND", [args, zeros])),
      @quote.elab_term(
        @quote.q(
          "args == [V_num(ConstInt32(work)),V_num(ConstInt32(word(size))),V_num(ConstInt32(word(inputsize))),V_num(ConstInt32(word(LENGTH(ll)))),V_num(ConstInt32(word(LENGTH(dl)))),V_num(ConstInt32(word(headerbits))),V_num(ConstInt32(wasm_bool(stop)))]",
        ),
        ctx~,
      ),
      req,
      wm_h,
    ]),
  )
  let post = s.bind(
    src_exs(
      [rc],
      src_conjs([
        @quote.elab_term(@quote.q("vs == [V_num(ConstInt32(rc))]"), ctx~),
        @quote.elab_term(
          @quote.q(
            (
              #|!(rc == word(0)) →
              #|  enc_covered(size,tape,ll,dl) &&
              #|  29 <= headerbits+EL(256,ll)+enc_dynamic_cost(size,tape,ll,dl) &&
              #|  headerbits+EL(256,ll)+enc_dynamic_cost(size,tape,ll,dl) <= 2097152 &&
              #|  standard_type(true,rembits,inputsize,fixedbits,headerbits+EL(256,ll)+enc_dynamic_cost(size,tape,ll,dl)) == 2 &&
              #|  rc == word(FST(fast_cost(stop,rembits,inputsize,headerbits+EL(256,ll)+enc_dynamic_cost(size,tape,ll,dl))))
            ),
          ),
          ctx~,
        ),
        wm_h,
      ]),
    ),
  )

  // Frame the two post-loop cells into fp during the token-pricing loop
  let tariff_cond = @quote.elab_term(
    @quote.q(
      (
        #|val(work)+360512 <= 4294967296 && LENGTH(tape) == 32768 &&
        #|257 <= LENGTH(ll) && LENGTH(ll) <= 286 && 1 <= LENGTH(dl) && LENGTH(dl) <= 30 &&
        #|enc_shape(ll,15,false) && enc_coded(ll,LENGTH(ll),enc_book(ll)) && LENGTH(enc_book(ll)) == LENGTH(ll) &&
        #|enc_shape(dl,15,true) && enc_coded(dl,LENGTH(dl),enc_book(dl)) && LENGTH(enc_book(dl)) == LENGTH(dl) &&
        #|!(EL(256,ll) == 0) && size <= 32768 && inputsize <= 32768 &&
        #|29 <= headerbits && headerbits <= 6000
      ),
    ),
    ctx~,
  )
  let tmem_h = @quote.elab_term(
    @quote.q(
      "star(arr(val(work)+64,tape),star(arr(val(work)+329280,enc_book(ll)),star(arr(val(work)+330432,enc_book(dl)),fp(gs,ms))),h)",
    ),
    ctx~,
  )
  let terr = s.bind(
    src_conjs([
      @quote.elab_term(@quote.q("vs == [V_num(ConstInt32(word(0)))]"), ctx~),
      tmem_h,
    ]),
  )
  let zero_w = @proofutil.word32(@proofutil.nat(0))
  let tregs = (idx_tm : @kernel.Term, total_tm : @kernel.Term, t8 : @kernel.Term, t9 : @kernel.Term, t10 : @kernel.Term) => {
    [
      work,
      @proofutil.word32(size),
      @proofutil.word32(inputsize),
      @quote.elab_term(@quote.q("(word(LENGTH(ll)) : Word[32])"), ctx~),
      @quote.elab_term(@quote.q("(word(LENGTH(dl)) : Word[32])"), ctx~),
      total_tm,
      @proofutil.app("wasm_bool", [stop]),
      idx_tm,
      t8,
      t9,
      t10,
      zero_w,
    ]
  }
  let rate_i = @quote.elab_term(
    @quote.q("(word(headerbits+EL(256,ll)+enc_dynamic_cost(i,tape,ll,dl)) : Word[32])"),
    ctx~,
  )
  let rate_suc = @quote.elab_term(
    @quote.q("(word(headerbits+EL(256,ll)+enc_dynamic_cost(SUC(i),tape,ll,dl)) : Word[32])"),
    ctx~,
  )
  let rate_end = @quote.elab_term(
    @quote.q("(word(headerbits+EL(256,ll)+enc_dynamic_cost(size,tape,ll,dl)) : Word[32])"),
    ctx~,
  )
  let tstate = (cond_tm : @kernel.Term) => {
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [i, z8, z9, z10],
          src_conjs([
            @basics.mk_eq(
              s.lc,
              @proofutil.values_term(
                tregs(@proofutil.word32(i), rate_i, z8, z9, z10),
              ),
            ),
            tariff_cond,
            @quote.elab_term(
              @quote.q("i <= size && enc_covered(i,tape,ll,dl)"),
              ctx~,
            ),
            cond_tm,
            tmem_h,
          ]),
        ),
      ]),
    )
  }
  let tdone = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [z8, z9, z10],
        src_conjs([
          @basics.mk_eq(
            s.lc,
            @proofutil.values_term(
              tregs(@proofutil.word32(size), rate_end, z8, z9, z10),
            ),
          ),
          tariff_cond,
          @quote.elab_term(
            @quote.q("size <= size && enc_covered(size,tape,ll,dl)"),
            ctx~,
          ),
          tmem_h,
        ]),
      ),
    ]),
  )

  let ops = @basics.dest_list(price_dynamic_func.code_term()).to_array()
  let blk_inner = @basics.dest_list(@kernel.rand(ops[5])).to_array()
  let loop_ops = @basics.dest_list(@kernel.rand(blk_inner[0])).to_array()
  let match_ops = @basics.dest_list(
    @basics.strip_comb(loop_ops[40]).1.to_array()[1],
  ).to_array()

  let trules = [
    "src_price_token",
    "enc_price_literal",
    "enc_price_distance",
    "enc_price_eob",
  ] + @logic.step_rules
  let rp_t = src_assertion("rp_outer")
  let tcore = [work, tape, ll, dl, size, inputsize, headerbits, stop, fp, rp_t]
  let ops_thms = [
    "enc_or_zero",
    "wasm_bool_zero",
    "val_ugt",
    "val_ule",
    "val_uge",
    "val_ult",
    "zand_bool",
  ].map(thm)
  let tst = seq([both(ops_thms), val_words_tac(), both(ops_thms), val_words_tac()])
  let eq_val = @tactics.rule_assum_tac(
    @simp.rewrite_rule(ths([@equal.gsym(w("VAL_EQ"))])),
  )
  let add_sym = @equal.gsym(w("WORD_ADD"))

  let st_loop_enter = s.join(
    tregs(@proofutil.word32(i), rate_i, z8, z9, z10),
    src_conjs([
      tariff_cond,
      @quote.elab_term(
        @quote.q("i <= size && enc_covered(i,tape,ll,dl) && size-i == r"),
        ctx~,
      ),
    ]),
    tmem_h,
  )
  let st_active = s.join(
    tregs(@proofutil.word32(i), rate_i, z8, z9, z10),
    src_conjs([
      tariff_cond,
      @quote.elab_term(
        @quote.q("i < size && enc_covered(i,tape,ll,dl) && size-i == r"),
        ctx~,
      ),
    ]),
    tmem_h,
  )
  let tok_tm = @quote.elab_term(@quote.q("EL(i,tape)"), ctx~)
  let s_w = @quote.elab_term(
    @quote.q("(word(val(word_and(EL(i,tape),word(511)))) : Word[32])"),
    ctx~,
  )
  let j_w = @quote.elab_term(
    @quote.q("(word(val(word_and(word_jushr(EL(i,tape),word(14)),word(31)))) : Word[32])"),
    ctx~,
  )
  let lw_w = @quote.elab_term(
    @quote.q("(word(EL(val(word_and(EL(i,tape),word(511))),ll)) : Word[32])"),
    ctx~,
  )
  let dw_w = @quote.elab_term(
    @quote.q(
      "(word(EL(val(word_and(word_jushr(EL(i,tape),word(14)),word(31))),dl)) : Word[32])",
    ),
    ctx~,
  )
  let st_s_ok = s.join(
    tregs(@proofutil.word32(i), rate_i, tok_tm, s_w, z10),
    src_conjs([
      tariff_cond,
      @quote.elab_term(
        @quote.q(
          "i < size && enc_covered(i,tape,ll,dl) && size-i == r && val(word_and(EL(i,tape),word(511))) < LENGTH(ll) && !(val(word_and(EL(i,tape),word(511))) == 256)",
        ),
        ctx~,
      ),
    ]),
    tmem_h,
  )
  let st_lw_ok = s.join(
    tregs(@proofutil.word32(i), rate_i, tok_tm, s_w, lw_w),
    src_conjs([
      tariff_cond,
      @quote.elab_term(
        @quote.q(
          "i < size && enc_covered(i,tape,ll,dl) && size-i == r && val(word_and(EL(i,tape),word(511))) < LENGTH(ll) && !(val(word_and(EL(i,tape),word(511))) == 256) && !(EL(val(word_and(EL(i,tape),word(511))),ll) == 0)",
        ),
        ctx~,
      ),
    ]),
    tmem_h,
  )
  let rate_after_lit = @quote.elab_term(
    @quote.q(
      "(word((headerbits+EL(256,ll)+enc_dynamic_cost(i,tape,ll,dl))+EL(val(word_and(EL(i,tape),word(511))),ll)) : Word[32])",
    ),
    ctx~,
  )
  let match_cond_w = @quote.elab_term(
    @quote.q(
      "wasm_bool(word_ugt((word(val(word_and(EL(i,tape),word(511)))) : Word[32]),word(256)))",
    ),
    ctx~,
  )
  let lit_fact = src_conjs([
    tariff_cond,
    @quote.elab_term(
      @quote.q(
        "i < size && enc_covered(i,tape,ll,dl) && size-i == r && val(word_and(EL(i,tape),word(511))) < LENGTH(ll) && !(val(word_and(EL(i,tape),word(511))) == 256) && !(EL(val(word_and(EL(i,tape),word(511))),ll) == 0)",
      ),
      ctx~,
    ),
  ])
  let st_before_if = s.join_stack(
    [match_cond_w],
    tregs(@proofutil.word32(i), rate_after_lit, tok_tm, s_w, lw_w),
    lit_fact,
    tmem_h,
  )
  let st_charged = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [z9, z10],
        src_conjs([
          @basics.mk_eq(
            s.lc,
            @proofutil.values_term(
              tregs(@proofutil.word32(i), rate_suc, tok_tm, z9, z10),
            ),
          ),
          tariff_cond,
          @quote.elab_term(
            @quote.q(
              "i < size && enc_covered(i,tape,ll,dl) && size-i == r && enc_covers(ll,dl,EL(i,tape))",
            ),
            ctx~,
          ),
          tmem_h,
        ]),
      ),
    ]),
  )

  let tdec = tstate(@quote.elab_term(@quote.q("size-i < r"), ctx~))
  let tlabs = [tdec, tdone, rp_t]

  let p0 = src_fragment(
    "src_price_exit_check",
    tcore + [r, i, z8, z9, z10],
    terr,
    st_loop_enter,
    loop_ops[:4].to_owned(),
    st_active,
    tlabs,
    [
      seq([
        tst,
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("i == size"), ctx~),
          @int.asm_arith_tac,
        ),
        src_exs_term([z8, z9, z10]),
        @tactics.pop_assum(t => both([t])),
        arw([a("LE_REFL")]),
      ]),
      seq([tst, arw([]), @int.asm_arith_tac]),
    ],
    rules=trules,
  )
  let p1 = src_fragment(
    "src_price_load_tok",
    tcore + [r, i, z8, z9, z10],
    terr,
    st_active,
    loop_ops[4:23].to_owned(),
    st_s_ok,
    tlabs,
    [
      seq([tst, @int.asm_arith_tac]),
      src_return_value(),
      seq([rw([w("WORD_VAL")]), tst, eq_val, val_words_tac(), arw([]), @int.asm_arith_tac]),
    ],
    rules=trules,
  )
  let covered_vc = (ls_tm : @kernel.Term, idx_q : @quote.Quote, allow_q : @quote.Quote) => {
    seq([
      val_words_tac(),
      src_get_fact_q(
        "enc_code_depth",
        [
          if ls_tm == ll { @quote.q("ll") } else { @quote.q("dl") },
          idx_q,
          @quote.q("15"),
          allow_q,
        ],
        ctx~,
        tac=arw([]),
      ),
      eq_val,
      val_words_tac(),
      arw([]),
      @int.asm_arith_tac,
    ])
  }
  let p2 = src_fragment(
    "src_price_load_lit",
    tcore + [r, i, z10],
    terr,
    st_s_ok,
    loop_ops[23:33].to_owned(),
    st_lw_ok,
    tlabs,
    [
      seq([tst, arw([]), @int.asm_arith_tac]),
      src_return_value(),
      covered_vc(
        ll,
        @quote.q("val(word_and(EL(i,tape),word(511)))"),
        @quote.q("(false : Bool)"),
      ),
    ],
    rules=trules,
  )
  let p3 = src_fragment(
    "src_price_add_lit",
    tcore + [r, i],
    terr,
    st_lw_ok,
    loop_ops[33:40].to_owned(),
    st_before_if,
    tlabs,
    [seq([arw([add_sym])])],
    rules=trules,
  )

  // Match branch (`s > 256`) inside `loop_ops[40]`
  let match_entry_fact = src_conjs([
    lit_fact,
    @quote.elab_term(
      @quote.q("val(word_and(EL(i,tape),word(511))) > 256"),
      ctx~,
    ),
  ])
  let rate_after_lbits = @quote.elab_term(
    @quote.q(
      "(word((headerbits+EL(256,ll)+enc_dynamic_cost(i,tape,ll,dl))+EL(val(word_and(EL(i,tape),word(511))),ll)+enc_lbits(val(word_and(EL(i,tape),word(511))))) : Word[32])",
    ),
    ctx~,
  )
  let st_m_in = s.join(
    tregs(@proofutil.word32(i), rate_after_lit, tok_tm, s_w, lw_w),
    match_entry_fact,
    tmem_h,
  )
  let st_m0 = s.join(
    tregs(@proofutil.word32(i), rate_after_lbits, tok_tm, s_w, lw_w),
    match_entry_fact,
    tmem_h,
  )
  let st_m1 = s.join(
    tregs(@proofutil.word32(i), rate_after_lbits, tok_tm, j_w, lw_w),
    src_conjs([
      match_entry_fact,
      @quote.elab_term(
        @quote.q(
          "val(word_and(word_jushr(EL(i,tape),word(14)),word(31))) < LENGTH(dl)",
        ),
        ctx~,
      ),
    ]),
    tmem_h,
  )
  let st_m2 = s.join(
    tregs(@proofutil.word32(i), rate_after_lbits, tok_tm, j_w, dw_w),
    src_conjs([
      match_entry_fact,
      @quote.elab_term(
        @quote.q(
          "val(word_and(word_jushr(EL(i,tape),word(14)),word(31))) < LENGTH(dl) && !(EL(val(word_and(word_jushr(EL(i,tape),word(14)),word(31))),dl) == 0)",
        ),
        ctx~,
      ),
    ]),
    tmem_h,
  )
  let m0 = src_fragment(
    "src_price_match_lbits",
    tcore + [r, i],
    terr,
    st_m_in,
    match_ops[:8].to_owned(),
    st_m0,
    [st_charged] + tlabs,
    [
      seq([
        tst,
        src_get_fact_q(
          "enc_sub",
          [@quote.q("val(word_and(EL(i,tape),word(511)))"), @quote.q("261")],
          ctx~,
        ),
        arw([thm("enc_lbits"), thm("enc_ushr_const_2"), w("word_ushr")]),
        val_words_tac(),
        calc(),
        arw([add_sym, a("ADD_ASSOC")]),
        @int.asm_arith_tac,
      ]),
      seq([
        tst,
        arw([thm("src_enc_lbits"), add_sym, a("ADD_CLAUSES"), a("ADD_ASSOC")]),
        @int.asm_arith_tac,
      ]),
    ],
    rules=trules,
  )
  let m1 = src_fragment(
    "src_price_match_dsym",
    tcore + [r, i],
    terr,
    st_m0,
    match_ops[8:18].to_owned(),
    st_m1,
    [st_charged] + tlabs,
    [
      src_return_value(),
      seq([rw([w("WORD_VAL")]), tst, eq_val, val_words_tac(), arw([]), @int.asm_arith_tac]),
    ],
    rules=trules,
  )
  let m2 = src_fragment(
    "src_price_match_dload",
    tcore + [r, i],
    terr,
    st_m1,
    match_ops[18:28].to_owned(),
    st_m2,
    [st_charged] + tlabs,
    [
      seq([tst, arw([]), @int.asm_arith_tac]),
      src_return_value(),
      covered_vc(
        dl,
        @quote.q("val(word_and(word_jushr(EL(i,tape),word(14)),word(31)))"),
        @quote.q("(true : Bool)"),
      ),
    ],
    rules=trules,
  )
  let close_match = seq([
    src_exs_term([j_w, dw_w]),
    arw(
      [
        "enc_dynamic_cost",
        "enc_dynamic_charge",
        "enc_covers",
        "enc_in_tree",
        "enc_dbits",
      ].map(thm) + [add_sym, a("ADD_CLAUSES"), a("ADD_ASSOC")],
    ),
  ])
  let m3 = src_fragment(
    "src_price_match_dbits",
    tcore + [r, i],
    terr,
    st_m2,
    match_ops[28:].to_owned(),
    st_charged,
    [st_charged] + tlabs,
    [
      seq([
        tst,
        src_get_fact_q(
          "enc_sub",
          [
            @quote.q("val(word_and(word_jushr(EL(i,tape),word(14)),word(31)))"),
            @quote.q("2"),
          ],
          ctx~,
        ),
        @proofutil.have_tm(
          @quote.elab_term(
            @quote.q(
              "DIV(val(word_and(word_jushr(EL(i,tape),word(14)),word(31)))-2,2) == DIV(val(word_and(word_jushr(EL(i,tape),word(14)),word(31))),2)-1",
            ),
            ctx~,
          ),
          @int.asm_arith_tac,
        ),
        arw([thm("enc_dbits"), thm("enc_ushr_const_1"), w("word_ushr")]),
        val_words_tac(),
        calc(),
        close_match,
      ]),
      seq([tst, arw([thm("enc_dbits"), add_sym, a("ADD_CLAUSES")]), close_match]),
    ],
    rules=trules,
  )
  let match_yes = m0.src_then(m1).src_then(m2).src_then(m3)
  let exact_match_st = s.exact_st(
    tregs(@proofutil.word32(i), rate_after_lit, tok_tm, s_w, lw_w),
    lit_fact,
    tmem_h,
  )
  let enter_guarded = seq([
    rw([thm("st")]),
    gen(),
    @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
    tst,
  ])
  let match_if = src_guarded_if(
    match_yes,
    match_yes.src_skip(),
    exact_match_st,
    match_cond_w,
    seq([enter_guarded, arw([])]),
    seq([
      enter_guarded,
      src_exs_term([s_w, lw_w]),
      arw(
        [
          "enc_dynamic_cost",
          "enc_dynamic_charge",
          "enc_covers",
          "enc_in_tree",
        ].map(thm) + [add_sym, a("ADD_CLAUSES"), a("ADD_ASSOC")],
      ),
    ]),
  ).src_pre(
    st_before_if,
    seq([rw([thm("st"), @lists.thm("APPEND")]), strip(), arw([])]),
  )

  let p5 = src_fragment(
    "src_price_next",
    tcore + [r, i],
    terr,
    st_charged,
    loop_ops[41:].to_owned(),
    tdone,
    tlabs,
    [
      seq([
        src_get_fact_q(
          "enc_cover_step",
          [@quote.q("i"), @quote.q("tape"), @quote.q("ll"), @quote.q("dl")],
          ctx~,
          tac=arw([]),
        ),
        src_exs_term([
          @quote.elab_term(@quote.q("SUC(i)"), ctx~),
          tok_tm,
          z9,
          z10,
        ]),
        arw([add_sym, @logic.arith_q(@quote.q("∀ n : Num, n+1 == SUC(n)"))]),
        @int.asm_arith_tac,
      ]),
    ],
    rules=trules,
  )
  let tproj = seq([
    strip(),
    arw([]),
    src_exs_term([@quote.elab_term(@quote.q("size-i"), ctx~)]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([src_exs_term([i, z8, z9, z10]), arw([])]),
      ]),
    ),
  ])
  let tloop = p0
    .src_then(p1)
    .src_then(p2)
    .src_then(p3)
    .src_then(match_if)
    .src_then(p5)
    .src_hide([i, z8, z9, z10])
    .src_ranked("src_price_loop", r, @proofutil.nat(32768), tstate(@quote.elab_term(@quote.q("true"))), tproj, tproj)
    .src_block()

  let tinit_pre = s.join(
    tregs(zero_w, @proofutil.word32(headerbits), zero_w, zero_w, zero_w),
    tariff_cond,
    tmem_h,
  )
  let tinit = src_fragment(
    "src_price_init",
    tcore,
    terr,
    tinit_pre,
    ops[:5].to_owned(),
    tstate(@quote.elab_term(@quote.q("true"))),
    [rp_t],
    [
      seq([arw([thm("enc_book_size")]), @int.asm_arith_tac]),
      seq([
        src_exs_term([@proofutil.nat(0), zero_w, zero_w, zero_w]),
        arw([
          thm("enc_covered"),
          thm("enc_dynamic_cost"),
          a("ADD_CLAUSES"),
          add_sym,
          @logic.arith_q(@quote.q("∀ k : Num, !(k < 0)")),
          @logic.arith_q(@quote.q("∀ k : Num, 0 <= k")),
        ]),
      ]),
    ],
    rules=trules,
  )
  let extra_cells_fp = @quote.elab_term(
    @quote.q(
      "(gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) => (rembits < 8 && fixedbits < 4294967296) && star(pts(val(work)+327744,serialise_i32(word(fixedbits))),star(pts(val(work)+12,serialise_i32(word(rembits))),fp(gs,ms)),h)",
    ),
    ctx~,
  )
  let norm = build_call_rules()
  let priced0 = tinit.src_then(tloop)
  let priced_subst = @list.List([(extra_cells_fp, fp), (post, rp_t)])
  let priced = {
    safe: @kernel.inst_rule(priced_subst, priced0.safe),
    term: @kernel.inst_rule(priced_subst, priced0.term),
  }
    .src_returns(
      post,
      seq([
        rw(norm),
        strip(),
        src_exs_term([zero_w]),
        take_star(),
        arw(star_rules()),
      ]),
    )
    .src_pre(
      pre,
      seq([
        rw(norm),
        strip(),
        take_star(),
        arw([@lists.thm("APPEND")] + star_rules()),
        @int.asm_arith_tac,
      ]),
    )

  // Post-loop cost comparison (`ops[6:]`)
  let d_tm = @quote.elab_term(
    @quote.q("headerbits+EL(256,ll)+enc_dynamic_cost(size,tape,ll,dl)"),
    ctx~,
  )
  let accept_fact = src_conjs([
    req,
    @quote.elab_term(
      @quote.q(
        "enc_covered(size,tape,ll,dl) && 29 <= headerbits+EL(256,ll)+enc_dynamic_cost(size,tape,ll,dl) && headerbits+EL(256,ll)+enc_dynamic_cost(size,tape,ll,dl) <= 2097152",
      ),
      ctx~,
    ),
  ])
  let st_d_in = s.join(
    tregs(@proofutil.word32(size), @proofutil.word32(d_tm), z8, z9, z10),
    accept_fact,
    wm_h,
  )
  let st_d0 = s.join(
    tregs(@proofutil.word32(size), @proofutil.word32(d_tm), z8, z9, z10),
    src_conjs([
      accept_fact,
      @quote.elab_term(
        @quote.q(
          "headerbits+EL(256,ll)+enc_dynamic_cost(size,tape,ll,dl) < fixedbits",
        ),
        ctx~,
      ),
    ]),
    wm_h,
  )
  let lc_d1 = tregs(@proofutil.word32(size), @proofutil.word32(d_tm), z8, z9, z10)
  lc_d1[2] = @quote.elab_term(@quote.q("(word(inputsize+5) : Word[32])"), ctx~)
  let st_d1 = s.join(
    lc_d1,
    src_conjs([
      accept_fact,
      @quote.elab_term(
        @quote.q(
          "headerbits+EL(256,ll)+enc_dynamic_cost(size,tape,ll,dl) < fixedbits && headerbits+EL(256,ll)+enc_dynamic_cost(size,tape,ll,dl) < 8*(inputsize+5)",
        ),
        ctx~,
      ),
    ]),
    wm_h,
  )
  let lc_d2 = tregs(
    @proofutil.word32(size),
    @quote.elab_term(
      @quote.q("(word(rembits+(headerbits+EL(256,ll)+enc_dynamic_cost(size,tape,ll,dl))) : Word[32])"),
      ctx~,
    ),
    z8,
    z9,
    z10,
  )
  lc_d2[2] = @quote.elab_term(
    @quote.q("(word(fast_stored_size(rembits,inputsize)) : Word[32])"),
    ctx~,
  )
  lc_d2[11] = @proofutil.word32(rembits)
  let st_d2 = s.join(
    lc_d2,
    src_conjs([
      accept_fact,
      @quote.elab_term(
        @quote.q(
          "headerbits+EL(256,ll)+enc_dynamic_cost(size,tape,ll,dl) < fixedbits && fast_use_fixed(rembits,inputsize,headerbits+EL(256,ll)+enc_dynamic_cost(size,tape,ll,dl))",
        ),
        ctx~,
      ),
    ]),
    wm_h,
  )
  let simp_d = [
    @logic.arith_q(@quote.q("∀ i : Num, ∀ j : Num, (i >= j) == !(i < j)")),
    thm("wasm_bool_zero"),
    thm("val_uge"),
    thm("val_ugt"),
    add_sym,
    thm("enc_scale_8"),
    thm("enc_bool_add"),
    @logic.arith_q(@quote.q("∀ i : Num, (i > 5) == (5 < i)")),
  ]
  let branch_d = seq([
    both(simp_d),
    val_words_tac(),
    both(simp_d),
    val_words_tac(),
    take_star(),
    rw(star_rules()),
    @tactics.disch_tac,
    both(simp_d),
    arw(
      [
        thm("standard_dynamic_choice"),
        thm("fast_use_fixed"),
        thm("fast_stored_size"),
      ],
    ),
    @tactics.repeat_tac(@tactics.conj_tac),
    @tactics.first(
      @list.List([
        solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
        solve(@int.asm_arith_tac),
        seq([@tactics.ap_term_tac, @int.asm_arith_tac]),
      ]),
    ),
  ])
  let reject_d = seq([
    src_return_value(),
    src_exs_term([zero_w]),
    take_star(),
    arw(star_rules()),
  ])
  let d0 = src_fragment(
    "src_price_cmp_fixed",
    domain_vars + [z8, z9, z10],
    post,
    st_d_in,
    ops[6:11].to_owned(),
    st_d0,
    [post],
    [reject_d, branch_d],
  )
  let d1 = src_fragment(
    "src_price_cmp_stored0",
    domain_vars + [z8, z9, z10],
    post,
    st_d0,
    ops[11:21].to_owned(),
    st_d1,
    [post],
    [reject_d, branch_d],
  )
  let d2 = src_fragment(
    "src_price_cmp_stored1",
    domain_vars + [z8, z9, z10],
    post,
    st_d1,
    ops[21:40].to_owned(),
    st_d2,
    [post],
    [reject_d, branch_d],
  )
  let cost_res = @quote.elab_term(
    @quote.q(
      "(word(FST(fast_cost(stop,rembits,inputsize,headerbits+EL(256,ll)+enc_dynamic_cost(size,tape,ll,dl)))) : Word[32])",
    ),
    ctx~,
  )
  let d3 = src_fragment(
    "src_price_bytes_out",
    domain_vars + [z8, z9, z10],
    post,
    st_d2,
    ops[40:].to_owned(),
    post,
    [post],
    [
      seq([
        src_exs_term([cost_res]),
        @class.bool_cases_tac(stop),
        take_star(),
        arw(
          [
            thm("fast_cost"),
            thm("standard_dynamic_choice"),
            @pair.thm("FST"),
            @wasm.thm("wasm_bool"),
            @equal.gsym(w("WORD_MUL")),
            add_sym,
            a("MULT_CLAUSES"),
            a("ADD_CLAUSES"),
          ] + star_rules(),
        ),
        @proofutil.have_tm(
          @quote.elab_term(
            @quote.q(
              "rembits+(headerbits+EL(256,ll)+enc_dynamic_cost(size,tape,ll,dl))+7 < 4294967296 && rembits+(headerbits+EL(256,ll)+enc_dynamic_cost(size,tape,ll,dl)) < 4294967296",
            ),
            ctx~,
          ),
          @int.asm_arith_tac,
        ),
        @logic.split_conjs(),
        asimp([thm("enc_shift_3")]),
        @tactics.rule_assum_tac(
          @simp.rewrite_rule(ths([thm("fast_use_fixed")])),
        ),
        @logic.split_conjs(),
        arw([]),
      ]),
    ],
  )
  let choose_frag = d0
    .src_then(d1)
    .src_then(d2)
    .src_then(d3)
    .src_hide([z8, z9, z10])
    .src_pre(
      @logic.triple_l_terms(@kernel.concl(priced.safe)).2,
      seq([
        rw(norm),
        strip(),
        src_exs_term([z8, z9, z10]),
        src_get_fact_q(
          "enc_charge_bound",
          [@quote.q("size"), @quote.q("tape"), @quote.q("ll"), @quote.q("dl")],
          ctx~,
          tac=arw([]),
        ),
        src_get_fact_q(
          "enc_code_depth",
          [@quote.q("ll"), @quote.q("256"), @quote.q("15"), @quote.q("(false : Bool)")],
          ctx~,
          tac=seq([arw([]), @int.asm_arith_tac]),
        ),
        take_star(),
        arw(star_rules()),
        @tactics.try_tac(seq([@tactics.disch_tac, arw([])])),
        @int.asm_arith_tac,
      ]),
    )
  let frag = priced.src_then(choose_frag)
  close_source_total(
    "deflate_price_dynamic_source",
    price_dynamic_func,
    zeros,
    pre,
    post,
    domain_vars,
    args,
    frag,
    code_doc="Inline price_dynamic from zlib.wasm/raw/deflate/dynamic.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="price_dynamic verifies every command token is covered by the candidate trees and returns the byte cost iff dynamic Huffman beats both fixed and stored blocks.",
  )
}

// ============================================================================
// Kernel 19: validate_runs
// ============================================================================

///|
fn prove_validate_runs_source() -> Unit raise {
  let w = @words.thm
  let l = @lists.thm
  let s = src_state_vars()
  let base = src_word_var("base")
  let ll = src_nums_var("ll")
  let dl = src_nums_var("dl")
  let cl = src_nums_var("cl")
  let nc = src_num_var("nc")
  let nr = src_num_var("nr")
  let runsw = src_words_var("runsw")
  let fields0 = src_words_var("fields0")
  let ws = src_words_var("ws")
  let rc = src_word_var("rc")
  let fields = src_fields_var("fields")
  let i = src_num_var("i")
  let j = src_num_var("j")
  let prev = src_num_var("prev")
  let total = src_num_var("total")
  let sym = src_num_var("sym")
  let extra = src_num_var("extra")
  let k = src_num_var("k")
  let span = src_num_var("span")
  let value = src_num_var("value")
  let r = src_num_var("r")
  let z = src_num_var("z")
  let v7 = src_word_var("v7")
  let v8 = src_word_var("v8")
  let v9 = src_word_var("v9")
  let v10 = src_word_var("v10")
  let v12 = src_word_var("v12")
  let v13 = src_word_var("v13")
  let v14 = src_word_var("v14")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let domain_vars = [base, ll, dl, cl, nc, nr, runsw, fields0, fp]
  let zeros = src_zeros_term(12)
  let ctx = s.args() + domain_vars + [
    args, ws, rc, fields, i, j, prev, total, sym, extra, k, span, value, r, z,
    v7, v8, v9, v10, v12, v13, v14,
  ]
  let req = @quote.elab_term(
    @quote.q(
      (
        #|val(base)+32768 <= 4294967296 && LENGTH(ll) <= 286 && LENGTH(dl) <= 30 &&
        #|enc_shape(ll,15,false) && enc_shape(dl,15,true) &&
        #|LENGTH(cl) == 19 && enc_shape(cl,7,false) && enc_coded(cl,19,enc_book(cl)) &&
        #|LENGTH(runsw) == 429 && 4 <= nc && nc <= 19 && 1 <= nr && nr <= LENGTH(ll)+LENGTH(dl) &&
        #|LENGTH(fields0) == 384
      ),
    ),
    ctx~,
  )
  let mem_of = (w_tm : @kernel.Term) => {
    @basics.subst(
      @list.List([(w_tm, ws)]),
      @quote.elab_term(
        @quote.q(
          (
            #|star(arr(val(base)+1536,enc_book(ll)),
            #|  star(arr(val(base)+2688,enc_book(dl)),
            #|    star(arr(val(base)+2816,enc_book(cl)),
            #|      star(arr(val(base)+2892,runsw),
            #|        star(arr(val(base)+4608,ws),fp(gs,ms))))),h)
          ),
        ),
        ctx~,
      ),
    )
  }
  let pre = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @basics.mk_eq(s.lc, @proofutil.app("APPEND", [args, zeros])),
      @quote.elab_term(
        @quote.q(
          "args == [V_num(ConstInt32(base)),V_num(ConstInt32(word(LENGTH(ll)))),V_num(ConstInt32(word(LENGTH(dl)))),V_num(ConstInt32(word(nc))),V_num(ConstInt32(word(nr)))]",
        ),
        ctx~,
      ),
      req,
      mem_of(fields0),
    ]),
  )
  let post = s.bind(
    src_exs(
      [rc, ws],
      src_conjs([
        @quote.elab_term(@quote.q("vs == [V_num(ConstInt32(rc))]"), ctx~),
        @quote.elab_term(@quote.q("LENGTH(ws) == 384"), ctx~),
        @quote.elab_term(
          @quote.q(
            (
              #|!(rc == word(0)) →
              #|  (∃ total : Num, ∃ fields : List[(Num,Num)],
              #|    rc == word(total) && total <= 14*nr &&
              #|    (∀ b : Num, b <= nc → EL(b,ws) == EL(b,fields0)) &&
              #|    LENGTH(fields) == nr && enc_fields_at(ws,nc+1,fields) && packet_legal(fields) &&
              #|    (∀ p : Num, field_end(fields,p) == p+total) &&
              #|    (∀ ip : List[Word[8]], ∀ p : Num, write_fields(fields,ip,p) →
              #|      run_stream(LENGTH(APPEND(ll,dl)),cl,ip,p,NIL,p+total,APPEND(ll,dl))))
            ),
          ),
          ctx~,
        ),
        mem_of(ws),
      ]),
    ),
  )

  let zero_w = @proofutil.word32(@proofutil.nat(0))
  let params_w = [
    base,
    @quote.elab_term(@quote.q("(word(LENGTH(ll)) : Word[32])"), ctx~),
    @quote.elab_term(@quote.q("(word(LENGTH(dl)) : Word[32])"), ctx~),
    @proofutil.word32(nc),
    @proofutil.word32(nr),
  ]
  let check_rules = ["src_check_item", "src_check_code", "src_check_store"] + @logic.step_rules

  // Local layout for `validate_runs_func` (5 params + 12 locals = 17):
  // 5:$i, 6:$pos(j), 7:$sym, 8:$extra, 9:$eb(k), 10:$rep(span), 11:$val(prev/value),
  // 12:$code, 13:$w, 14:$off, 15:$total, 16:$out
  let out_ptr = @quote.elab_term(@quote.q("word_add(base,word(4*(nc+i)))"), ctx~)
  let mk_regs = (
    j_w : @kernel.Term,
    r7 : @kernel.Term,
    r8 : @kernel.Term,
    r9 : @kernel.Term,
    r10 : @kernel.Term,
    r11 : @kernel.Term,
    r12 : @kernel.Term,
    r13 : @kernel.Term,
    r14 : @kernel.Term,
  ) => {
    params_w + [
      @proofutil.word32(i),
      j_w,
      r7,
      r8,
      r9,
      r10,
      r11,
      r12,
      r13,
      r14,
      @proofutil.word32(total),
      out_ptr,
    ]
  }
  let steady = src_conjs([
    req,
    @quote.elab_term(
      @quote.q(
        (
          #|LENGTH(ws) == 384 &&
          #|(∀ b : Num, b <= nc → EL(b,ws) == EL(b,fields0)) &&
          #|enc_run_prefix(cl,APPEND(ll,dl),nc+1,i,j,prev,total,ws) &&
          #|j <= LENGTH(ll)+LENGTH(dl) && prev <= 15 && total <= 14*i
        ),
      ),
      ctx~,
    ),
  ])
  let live = src_conjs([
    steady,
    @quote.elab_term(@quote.q("i < nr && nr-i == r"), ctx~),
  ])
  let found = src_conjs([
    live,
    @quote.elab_term(
      @quote.q("sym <= 18 && extra < 16777216 && !(EL(sym,cl) == 0) && EL(sym,cl) <= 7"),
      ctx~,
    ),
  ])
  let ready = src_conjs([
    found,
    @quote.elab_term(
      @quote.q(
        "enc_run_case(sym,extra,k,span,value,j,prev) && k <= 7 && 1 <= span && span <= 16777227 && value <= 15",
      ),
      ctx~,
    ),
  ])
  let match_ok = src_conjs([
    ready,
    @quote.elab_term(
      @quote.q("extra < EXP(2,k) && j+span <= LENGTH(ll)+LENGTH(dl)"),
      ctx~,
    ),
  ])
  let repeated_ok = src_conjs([
    match_ok,
    @quote.elab_term(
      @quote.q("enc_repeated(APPEND(ll,dl),j,span,value)"),
      ctx~,
    ),
  ])

  let basis_vars = [i, j, prev, total, ws]
  let temp_vars = [v7, v8, v9, v10, v12, v13, v14]
  let state_outer = (cond_tm : @kernel.Term) => {
    s.bind(
      src_exs(
        basis_vars + temp_vars,
        src_conjs([
          @basics.mk_eq(s.vs, @proofutil.value_list([])),
          @basics.mk_eq(
            s.lc,
            @proofutil.values_term(
              mk_regs(
                @proofutil.word32(j),
                v7,
                v8,
                v9,
                v10,
                @proofutil.word32(prev),
                v12,
                v13,
                v14,
              ),
            ),
          ),
          steady,
          cond_tm,
          mem_of(ws),
        ]),
      ),
    )
  }
  let st_dec = state_outer(@quote.elab_term(@quote.q("i < nr && nr-i < r"), ctx~))
  let st_done = state_outer(@quote.elab_term(@quote.q("i == nr"), ctx~))
  let outer_labs = [st_dec, post]

  let ops = @basics.dest_list(validate_runs_func.code_term()).to_array()
  let outer_ops = @basics.dest_list(@kernel.rand(ops[6])).to_array()
  let inner_ops = @basics.dest_list(@kernel.rand(outer_ops[51])).to_array()

  let fail_vc = seq([
    src_return_value(),
    src_exs_term([zero_w, ws]),
    arw([]),
  ])

  // Stage 0: fetch item & check sym <= 18
  let raw_sym_w = @quote.elab_term(@quote.q("word_and(EL(45+i,runsw),word(255))"), ctx~)
  let raw_ext_w = @quote.elab_term(@quote.q("word_jushr(EL(45+i,runsw),word(8))"), ctx~)
  let st_s0 = s.join(
    mk_regs(@proofutil.word32(j), v7, v8, v9, v10, @proofutil.word32(prev), v12, v13, v14),
    live,
    mem_of(ws),
  )
  let st_seen = s.join(
    mk_regs(@proofutil.word32(j), raw_sym_w, raw_ext_w, v9, v10, @proofutil.word32(prev), v12, v13, v14),
    src_conjs([
      live,
      @quote.elab_term(@quote.q("val(word_and(EL(45+i,runsw),word(255))) <= 18"), ctx~),
    ]),
    mem_of(ws),
  )
  let code_w = @quote.elab_term(@quote.q("enc_field_word(cl,sym)"), ctx~)
  let wid_w = @quote.elab_term(@quote.q("(word(EL(sym,cl)) : Word[32])"), ctx~)
  let st_found = s.bind(
    src_exs(
      [sym, extra],
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        @basics.mk_eq(
          s.lc,
          @proofutil.values_term(
            mk_regs(
              @proofutil.word32(j),
              @proofutil.word32(sym),
              @proofutil.word32(extra),
              v9,
              v10,
              @proofutil.word32(prev),
              code_w,
              wid_w,
              v14,
            ),
          ),
        ),
        found,
        mem_of(ws),
      ]),
    ),
  )
  let f0 = src_fragment(
    "src_runs_fetch0",
    domain_vars + [r] + basis_vars + temp_vars,
    post,
    st_s0,
    outer_ops[:19].to_owned(),
    st_seen,
    outer_labs,
    [
      seq([arw([]), @int.asm_arith_tac]),
      fail_vc,
      seq([both([thm("wasm_bool_zero"), thm("val_ugt")]), val_words_tac(), arw([]), @int.asm_arith_tac]),
    ],
    rules=check_rules,
  )
  let f1 = src_fragment(
    "src_runs_fetch1",
    domain_vars + [r] + basis_vars + [v9, v10, v12, v13, v14],
    post,
    st_seen,
    outer_ops[19:33].to_owned(),
    st_found,
    outer_labs,
    [
      seq([arw([]), @int.asm_arith_tac]),
      fail_vc,
      seq([
        src_get_fact_q(
          "enc_field_access",
          [
            @quote.q("cl"),
            @quote.q("7"),
            @quote.q("(false : Bool)"),
            @quote.q("enc_book(cl)"),
            @quote.q("val(word_and(EL(45+i,runsw),word(255)))"),
          ],
          ctx~,
          tac=seq([arw([thm("enc_book_size")]), @int.asm_arith_tac]),
        ),
        @tactics.assume_tac(
          @proofutil.at_q("enc_run_extra", [@quote.q("EL(45+i,runsw)")], ctx~),
        ),
        src_exs_term([
          @quote.elab_term(@quote.q("val(word_and(EL(45+i,runsw),word(255)))"), ctx~),
          @quote.elab_term(@quote.q("val(word_jushr(EL(45+i,runsw),word(8)))"), ctx~),
        ]),
        @tactics.undisch_then(
          @quote.elab_term(
            @quote.q(
              "word_and(EL(val(word_and(EL(45+i,runsw),word(255))),enc_book(cl)),word(255)) == word(EL(val(word_and(EL(45+i,runsw),word(255))),cl))",
            ),
            ctx~,
          ),
          t => both([t]),
        ),
        @tactics.rule_assum_tac(
          @simp.rewrite_rule(ths([thm("wasm_bool_zero"), @equal.gsym(w("VAL_EQ"))])),
        ),
        val_words_tac(),
        arw([w("WORD_VAL"), @equal.gsym(w("VAL_EQ"))]),
        @int.asm_arith_tac,
      ]),
    ],
    rules=check_rules,
  )

  // Stage 1: select run kind (`outer_ops[33:37]`)
  let st_found_open = s.join(
    mk_regs(
      @proofutil.word32(j),
      @proofutil.word32(sym),
      @proofutil.word32(extra),
      v9,
      v10,
      @proofutil.word32(prev),
      code_w,
      wid_w,
      v14,
    ),
    found,
    mem_of(ws),
  )
  let st_ready_ex = s.bind(
    src_exs(
      [k, span, value],
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        @basics.mk_eq(
          s.lc,
          @proofutil.values_term(
            mk_regs(
              @proofutil.word32(j),
              @proofutil.word32(sym),
              @proofutil.word32(extra),
              @proofutil.word32(k),
              @proofutil.word32(span),
              @proofutil.word32(value),
              code_w,
              wid_w,
              v14,
            ),
          ),
        ),
        ready,
        mem_of(ws),
      ]),
    ),
  )
  let choose_vc = (k_tm : @kernel.Term, span_tm : @kernel.Term, val_tm : @kernel.Term) => {
    seq([
      @tactics.rule_assum_tac(
        @simp.rewrite_rule(
          ths([thm("wasm_bool_zero"), thm("val_ult"), @equal.gsym(w("VAL_EQ"))]),
        ),
      ),
      val_words_tac(),
      src_exs_term([k_tm, span_tm, val_tm]),
      arw([thm("enc_run_case"), @equal.gsym(w("WORD_ADD"))]),
      @int.asm_arith_tac,
    ])
  }
  let f2 = src_fragment(
    "src_runs_kind",
    domain_vars + [r] + basis_vars + [sym, extra, v9, v10, v14],
    post,
    st_found_open,
    outer_ops[33:37].to_owned(),
    st_ready_ex,
    outer_labs,
    [
      choose_vc(@proofutil.nat(0), @proofutil.nat(1), sym),
      fail_vc,
      choose_vc(
        @proofutil.nat(2),
        @quote.elab_term(@quote.q("extra+3"), ctx~),
        prev,
      ),
      choose_vc(
        @proofutil.nat(7),
        @quote.elab_term(@quote.q("extra+11"), ctx~),
        @proofutil.nat(0),
      ),
      choose_vc(
        @proofutil.nat(3),
        @quote.elab_term(@quote.q("extra+3"), ctx~),
        @proofutil.nat(0),
      ),
    ],
  )

  // Stage 2: extent checks (`outer_ops[37:43]` and `outer_ops[43:51]`)
  let st_ready_open = (fact_tm : @kernel.Term) => {
    s.join(
      mk_regs(
        @proofutil.word32(j),
        @proofutil.word32(sym),
        @proofutil.word32(extra),
        @proofutil.word32(k),
        @proofutil.word32(span),
        @proofutil.word32(value),
        code_w,
        wid_w,
        v14,
      ),
      fact_tm,
      mem_of(ws),
    )
  }
  let ready_mid = src_conjs([
    ready,
    @quote.elab_term(@quote.q("extra < EXP(2,k)"), ctx~),
  ])
  let f3 = src_fragment(
    "src_runs_extra_bound",
    domain_vars + [r] + basis_vars + [sym, extra, k, span, value, v14],
    post,
    st_ready_open(ready),
    outer_ops[37:43].to_owned(),
    st_ready_open(ready_mid),
    outer_labs,
    [
      fail_vc,
      seq([
        src_get_fact_q("enc_shl", [@quote.q("k"), @quote.q("1")], ctx~),
        @tactics.pop_assum(
          t => both([t, @arith.thm("MULT_CLAUSES"), thm("wasm_bool_zero"), thm("val_uge")]),
        ),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("EXP(2,k) <= EXP(2,7)"), ctx~),
          seq([rw([@arith.thm("LE_EXP")]), @int.asm_arith_tac]),
        ),
        @tactics.pop_assum(t => @tactics.mp_tac(t)),
        calc(),
        @tactics.disch_tac,
        val_words_tac(),
        arw([]),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let f4 = src_fragment(
    "src_runs_span_bound",
    domain_vars + [r] + basis_vars + [sym, extra, k, span, value, v14],
    post,
    st_ready_open(ready_mid),
    outer_ops[43:51].to_owned(),
    st_ready_open(match_ok),
    outer_labs,
    [
      fail_vc,
      seq([
        both([thm("wasm_bool_zero"), thm("val_ugt"), @equal.gsym(w("WORD_ADD"))]),
        val_words_tac(),
        arw([]),
        @int.asm_arith_tac,
      ]),
    ],
  )

  // Stage 3: inner repeat-verification loop (`outer_ops[51]`)
  let rk = src_num_var("rk")
  let ctx_rep = ctx + [rk]
  let rep_regs = (off_tm : @kernel.Term, r14_tm : @kernel.Term) => {
    mk_regs(
      @basics.subst(
        @list.List([(off_tm, rk)]),
        @quote.elab_term(@quote.q("(word(j+rk) : Word[32])"), ctx=ctx_rep),
      ),
      @proofutil.word32(sym),
      @proofutil.word32(extra),
      @proofutil.word32(k),
      @basics.subst(
        @list.List([(off_tm, rk)]),
        @quote.elab_term(@quote.q("(word(span-rk) : Word[32])"), ctx=ctx_rep),
      ),
      @proofutil.word32(value),
      code_w,
      wid_w,
      r14_tm,
    )
  }
  let rep_state = (cond_tm : @kernel.Term) => {
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [rk, v14],
          src_conjs([
            @basics.mk_eq(s.lc, @proofutil.values_term(rep_regs(rk, v14))),
            match_ok,
            @quote.elab_term(
              @quote.q("rk < span && enc_repeated(APPEND(ll,dl),j,rk,value)"),
              ctx=ctx_rep,
            ),
            cond_tm,
            mem_of(ws),
          ]),
        ),
      ]),
    )
  }
  let st_rep_enter = s.join(
    rep_regs(rk, v14),
    src_conjs([
      match_ok,
      @quote.elab_term(
        @quote.q(
          "rk < span && enc_repeated(APPEND(ll,dl),j,rk,value) && span-rk == z",
        ),
        ctx=ctx_rep,
      ),
    ]),
    mem_of(ws),
  )
  let sel_off = @quote.elab_term(
    @quote.q(
      "(if wasm_bool(word_ult((word(j+rk) : Word[32]),word(LENGTH(ll)))) == word(0) { word_add(word(2688),word_jshl(word_sub(word(j+rk),word(LENGTH(ll))),word(2))) } else { word_add(word(1536),word_jshl(word(j+rk),word(2))) } : Word[32])",
    ),
    ctx=ctx_rep,
  )
  let st_rep_mid = s.join(
    rep_regs(rk, sel_off),
    src_conjs([
      match_ok,
      @quote.elab_term(
        @quote.q(
          "rk < span && enc_repeated(APPEND(ll,dl),j,rk+1,value) && span-rk == z",
        ),
        ctx=ctx_rep,
      ),
    ]),
    mem_of(ws),
  )
  let st_rep_done = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [v14],
        src_conjs([
          @basics.mk_eq(s.lc, @proofutil.values_term(rep_regs(span, v14))),
          repeated_ok,
          mem_of(ws),
        ]),
      ),
    ]),
  )
  let st_rep_dec = rep_state(@quote.elab_term(@quote.q("span-rk < z"), ctx=ctx_rep))
  let w32_ty = @quote.elab_type(@quote.qty("Word[32]"))
  let advance_rep = seq([
    @tactics.undisch_then(
      @quote.elab_term(@quote.q("span-rk == z"), ctx=ctx_rep),
      t => both([@equal.gsym(t)]),
    ),
    src_get_fact_q("enc_sub", [@quote.q("span-rk"), @quote.q("1")], ctx=ctx_rep),
    @tactics.pop_assum(t => both([t])),
    @tactics.first_x_assum(t => {
      let c = @kernel.concl(t)
      let eq_tm = if @basics.is_neg(c) { @basics.dest_neg(c) } else { c }
      if @basics.is_eq(eq_tm) && @kernel.type_of(@equal.lhs(eq_tm)) == w32_ty {
        @tactics.assume_tac(@simp.rewrite_rule(ths([@equal.gsym(w("VAL_EQ"))]))(t))
      } else {
        @tactics.no_tac
      }
    }),
    val_words_tac(),
    rw([@equal.gsym(w("WORD_ADD"))]),
  ])
  let rproj = seq([
    strip(),
    arw([]),
    src_exs_term([@quote.elab_term(@quote.q("span-rk"), ctx=ctx_rep)]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([src_exs_term([rk, v14]), arw([])]),
      ]),
    ),
  ])
  let _ = @logic.lemma_q(
    "src_repeat_read_full",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ base : Word[32],
        #|∀ ll : List[Num], ∀ dl : List[Num], ∀ cl : List[Num],
        #|∀ runsw : List[Word[32]], ∀ ws : List[Word[32]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool, ∀ j : Num,
        #|  val(base)+32768 <= 4294967296 && LENGTH(ll) <= 286 && LENGTH(dl) <= 30 &&
        #|  enc_shape(ll,15,false) && enc_shape(dl,15,true) && j < LENGTH(ll)+LENGTH(dl) →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(base,if wasm_bool(word_ult((word(j) : Word[32]),word(LENGTH(ll)))) == word(0) { word_add(word(2688),word_jshl(word_sub(word(j),word(LENGTH(ll))),word(2))) } else { word_add(word(1536),word_jshl(word(j),word(2))) })))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(base)+1536,enc_book(ll)),
        #|          star(arr(val(base)+2688,enc_book(dl)),
        #|            star(arr(val(base)+2816,enc_book(cl)),
        #|              star(arr(val(base)+2892,runsw),
        #|                star(arr(val(base)+4608,ws),fp(gs,ms))))),h)),
        #|    [Load(T_i32,SOME((Tp_i8,U)),0,0)],
        #|    st(APPEND(v,[V_num(ConstInt32(word(EL(j,APPEND(ll,dl)))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(base)+1536,enc_book(ll)),
        #|          star(arr(val(base)+2688,enc_book(dl)),
        #|            star(arr(val(base)+2816,enc_book(cl)),
        #|              star(arr(val(base)+2892,runsw),
        #|                star(arr(val(base)+4608,ws),fp(gs,ms))))),h)))
      ),
    ),
    seq([
      strip(),
      @tactics.mp_tac(
        @equal.beta_rule(
          @proofutil.at_q(
            "src_repeat_read",
            [
              @quote.q("v"),
              @quote.q("l"),
              @quote.q("base"),
              @quote.q("ll"),
              @quote.q("dl"),
              @quote.q(
                "(gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) => star(arr(val(base)+2816,enc_book(cl)),star(arr(val(base)+2892,runsw),star(arr(val(base)+4608,ws),fp(gs,ms))),h)",
              ),
              @quote.q("j"),
            ],
            ctx=ctx + [src_value_var("v"), src_value_var("l")],
          ),
        ),
      ),
      arw([@class.thm("ETA_AX")] + star_rules()),
    ]),
  )
  let rf0 = src_fragment(
    "src_runs_rep_full0",
    domain_vars + [r] + basis_vars + [sym, extra, k, span, value, z, rk, v14],
    post,
    st_rep_enter,
    inner_ops[:24].to_owned(),
    st_rep_mid,
    [st_rep_dec] + outer_labs,
    [
      @int.asm_arith_tac,
      fail_vc,
      seq([
        src_get_fact_q(
          "enc_repeat_width",
          [@quote.q("base"), @quote.q("ll"), @quote.q("dl"), @quote.q("j+rk")],
          ctx=ctx_rep,
          tac=seq([arw([]), @int.asm_arith_tac]),
        ),
        both([
          thm("wasm_bool_zero"),
          @equal.gsym(w("WORD_ADD")),
          @equal.gsym(w("VAL_EQ")),
        ]),
        val_words_tac(),
        src_get_fact_q(
          "enc_repeat_more",
          [
            @quote.q("APPEND(ll,dl)"),
            @quote.q("j"),
            @quote.q("rk"),
            @quote.q("value"),
          ],
          ctx=ctx_rep,
          tac=seq([arw([l("LENGTH_APPEND")]), @int.asm_arith_tac]),
        ),
        arw([]),
      ]),
    ],
    rules=["src_repeat_read_full", "enc_select"] + @logic.step_rules,
  )
  let rf1 = src_fragment(
    "src_runs_rep_full1",
    domain_vars + [r] + basis_vars + [sym, extra, k, span, value, z, rk],
    post,
    st_rep_mid,
    inner_ops[24:].to_owned(),
    st_rep_done,
    [st_rep_dec] + outer_labs,
    [
      seq([
        advance_rep,
        src_exs_term([
          @quote.elab_term(@quote.q("rk+1"), ctx=ctx_rep),
          sel_off,
        ]),
        arw([
          @logic.arith_q(@quote.q("∀ j : Num, ∀ k : Num, j+k+1 == j+(k+1)")),
          @logic.arith_q(@quote.q("∀ n : Num, ∀ i : Num, n-i-1 == n-(i+1)")),
        ]),
        @int.asm_arith_tac,
      ]),
      seq([
        advance_rep,
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("rk+1 == span"), ctx=ctx_rep),
          @int.asm_arith_tac,
        ),
        src_exs_term([sel_off]),
        rw([
          @logic.arith_q(@quote.q("∀ j : Num, ∀ k : Num, j+k+1 == j+(k+1)")),
          @logic.arith_q(@quote.q("∀ n : Num, ∀ i : Num, n-i-1 == n-(i+1)")),
        ]),
        @tactics.pop_assum(t => both([t])),
        arw([@logic.arith_q(@quote.q("∀ n : Num, n-n == 0"))]),
      ]),
    ],
  )
  let f5 = rf0
    .src_then(rf1)
    .src_hide([rk, v14])
    .src_ranked(
      "src_runs_rep_full",
      z,
      @proofutil.nat(316),
      rep_state(@quote.elab_term(@quote.q("true"))),
      rproj,
      rproj,
    )
    .src_pre(
      st_ready_open(match_ok),
      seq([
        strip(),
        src_exs_term([@proofutil.nat(0), v14]),
        arw([
          thm("enc_repeat_zero"),
          @arith.thm("ADD_CLAUSES"),
          @arith.thm("SUB_0"),
        ]),
        @int.asm_arith_tac,
      ]),
    )

  // Stage 4: store packed run word & advance (`outer_ops[52:]`)
  let add_code_sym = @tactics.prove(
    @quote.elab_term(
      @quote.q(
        "word_add(enc_field_word(cl,sym),word(k)) == word_add(word(k),enc_field_word(cl,sym))",
      ),
      ctx~,
    ),
    rw([w("WORD_ADD_SYM")]),
  )
  let rec_word = @quote.elab_term(
    @quote.q(
      "word_or(word_add(word(k),enc_field_word(cl,sym)),word_jshl(word(extra),word_add(word(EL(sym,cl)),word(8))))",
    ),
    ctx~,
  )
  let next_ws = @quote.elab_term(
    @quote.q(
      "list_update(ws,(nc+1)+i,word_or(word_add(word(k),enc_field_word(cl,sym)),word_jshl(word(extra),word_add(word(EL(sym,cl)),word(8)))))",
    ),
    ctx~,
  )
  let fit_tac = seq([arw([l("LENGTH_APPEND")]), @int.asm_arith_tac])
  let step_outer_vc = (back : Bool) => {
    let new_i = if back { @quote.elab_term(@quote.q("i+1"), ctx~) } else { nr }
    seq([
      both([add_code_sym]),
      src_get_fact_q(
        "enc_run_next",
        [
          @quote.q("cl"),
          @quote.q("APPEND(ll,dl)"),
          @quote.q("nc+1"),
          @quote.q("i"),
          @quote.q("total"),
          @quote.q("ws"),
          @quote.q("sym"),
          @quote.q("extra"),
          @quote.q("k"),
          @quote.q("span"),
          @quote.q("value"),
          @quote.q("j"),
          @quote.q("prev"),
        ],
        ctx~,
        tac=fit_tac,
      ),
      src_get_fact_q(
        "enc_check_keep",
        [
          @quote.q("nc"),
          @quote.q("ws"),
          @quote.q("fields0"),
          @quote.q("i"),
          @quote.q(
            "word_or(word_add(word(k),enc_field_word(cl,sym)),word_jshl(word(extra),word_add(word(EL(sym,cl)),word(8))))",
          ),
        ],
        ctx~,
        tac=fit_tac,
      ),
      both([thm("wasm_bool_zero"), thm("val_ult"), @equal.gsym(w("WORD_ADD"))]),
      val_words_tac(),
      if back {
        src_exs_term([
          new_i,
          @quote.elab_term(@quote.q("j+span"), ctx~),
          value,
          @quote.elab_term(@quote.q("total+(k+EL(sym,cl))"), ctx~),
          next_ws,
        ])
      } else {
        seq([
          @proofutil.have_tm(
            @quote.elab_term(@quote.q("nr == i+1"), ctx~),
            @int.asm_arith_tac,
          ),
          @tactics.pop_assum(t => rw([t])),
          src_exs_term([
            @quote.elab_term(@quote.q("j+span"), ctx~),
            value,
            @quote.elab_term(@quote.q("total+(k+EL(sym,cl))"), ctx~),
            next_ws,
          ]),
        ])
      },
      take_star(),
      arw(
        [
          @equal.gsym(w("WORD_ADD")),
          thm("enc_update_length"),
          @logic.arith_q(@quote.q("∀ c : Num, ∀ i : Num, 4*(c+i)+4 == 4*(c+(i+1))")),
          @equal.gsym(w("WORD_ADD_ASSOC")),
        ] + star_rules(),
      ),
      @tactics.try_tac(seq([@tactics.disch_tac, arw([])])),
      @int.asm_arith_tac,
    ])
  }
  ignore(rec_word)
  let st_rep_open = s.join(
    mk_regs(
      @quote.elab_term(@quote.q("(word(j+span) : Word[32])"), ctx~),
      @proofutil.word32(sym),
      @proofutil.word32(extra),
      @proofutil.word32(k),
      zero_w,
      @proofutil.word32(value),
      code_w,
      wid_w,
      v14,
    ),
    repeated_ok,
    mem_of(ws),
  )
  let f6 = src_fragment(
    "src_runs_save",
    domain_vars + [r] + basis_vars + [sym, extra, k, span, value, v14],
    post,
    st_rep_open,
    outer_ops[52:].to_owned(),
    st_done,
    outer_labs,
    [
      seq([arw([]), @int.asm_arith_tac]),
      step_outer_vc(true),
      step_outer_vc(false),
    ],
    rules=check_rules,
  ).src_hide([v14])

  let tail_scan = f3
    .src_then(f4)
    .src_then(f5)
    .src_then(
      f6.src_pre(
        st_rep_done,
        seq([
          strip(),
          src_exs_term([v14]),
          arw([@logic.arith_q(@quote.q("∀ n : Num, n-n == 0"))]),
        ]),
      ),
    )
    .src_hide([k, span, value])
    .src_pre(
      st_ready_ex,
      seq([strip(), src_exs_term([k, span, value]), arw([])]),
    )
  let after_fetch = f2
    .src_then(tail_scan)
    .src_hide([sym, extra])
    .src_pre(
      st_found,
      seq([strip(), src_exs_term([sym, extra]), arw([])]),
    )
  let outer_iter = f0
    .src_then(f1)
    .src_then(after_fetch)
    .src_hide(basis_vars + temp_vars)
  let outer_proj = seq([
    strip(),
    arw([]),
    src_exs_term([@quote.elab_term(@quote.q("nr-i"), ctx~)]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([src_exs_term(basis_vars + temp_vars), arw([])]),
      ]),
    ),
  ])
  let outer_loop = outer_iter.src_ranked(
    "src_val_runs_loop",
    r,
    @proofutil.nat(316),
    state_outer(@quote.elab_term(@quote.q("i < nr"), ctx~)),
    outer_proj,
    outer_proj,
  )

  let init_frag = src_fragment(
    "src_runs_init",
    domain_vars + [args],
    post,
    pre,
    ops[:6].to_owned(),
    state_outer(@quote.elab_term(@quote.q("i < nr"), ctx~)),
    [post],
    [
      seq([
        arw([l("APPEND")]),
        src_get_fact_q("enc_shl", [@quote.q("2"), @quote.q("nc")], ctx~),
        src_exs_term([
          @proofutil.nat(0),
          @proofutil.nat(0),
          @proofutil.nat(0),
          @proofutil.nat(0),
          fields0,
          zero_w,
          zero_w,
          zero_w,
          zero_w,
          zero_w,
          zero_w,
          zero_w,
        ]),
        arw([
          thm("enc_run_start"),
          @arith.thm("ADD_CLAUSES"),
          @arith.thm("MULT_CLAUSES"),
        ]),
        calc(),
        arw([]),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let eq_finish_tm = @quote.elab_term(
    @quote.q(
      "(wasm_bool((word(j) : Word[32]) == word(LENGTH(ll)+LENGTH(dl))) == word(0)) == !(j == LENGTH(ll)+LENGTH(dl))",
    ),
    ctx~,
  )
  let j_eq_tm = @quote.elab_term(@quote.q("j == LENGTH(ll)+LENGTH(dl)"), ctx~)
  let end_frag = src_fragment(
    "src_runs_done",
    domain_vars,
    post,
    st_done,
    ops[7:].to_owned(),
    post,
    [post],
    [
      seq([
        @proofutil.have_tm(
          eq_finish_tm,
          seq([
            rw([thm("wasm_bool_zero"), @equal.gsym(w("VAL_EQ"))]),
            val_words_tac(),
            arw([]),
            @int.asm_arith_tac,
          ]),
        ),
        @tactics.pop_assum(h => rw([h, @equal.gsym(w("WORD_ADD"))])),
        @tactics.thenl(
          @class.asm_cases_tac(j_eq_tm),
          @list.List([
            seq([
              @tactics.undisch_then(j_eq_tm, a => both([a])),
              arw([]),
              src_get_fact_q(
                "enc_run_complete",
                [
                  @quote.q("cl"),
                  @quote.q("APPEND(ll,dl)"),
                  @quote.q("nc+1"),
                  @quote.q("nr"),
                  @quote.q("total"),
                  @quote.q("ws"),
                  @quote.q("prev"),
                ],
                ctx~,
                tac=seq([arw([l("LENGTH_APPEND")]), @int.asm_arith_tac]),
              ),
              src_exs_term([ws]),
              arw([]),
              strip(),
              src_exs_term([total, fields]),
              arw([]),
            ]),
            seq([src_exs_term([ws]), arw([])]),
          ]),
        ),
      ]),
    ],
    rules=["enc_select"] + @logic.step_rules,
  )
  let frag = init_frag.src_then(outer_loop).src_then(end_frag)
  close_source_total(
    "deflate_validate_runs_source",
    validate_runs_func,
    zeros,
    pre,
    post,
    domain_vars,
    args,
    frag,
    code_doc="Inline validate_runs from zlib.wasm/raw/deflate/dynamic.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="validate_runs checks every proposed RLE code-length run against the assigned literal/length and distance widths, writing packed bit fields and returning total run bits (or 0 on any mismatch).",
  )
}

// ============================================================================
// Kernel 20: validate_and_assign_codes
// ============================================================================

///|
fn prove_validate_and_assign_codes_source() -> Unit raise {
  let w = @words.thm
  let l = @lists.thm
  let s = src_state_vars()
  let lens = src_word_var("lens")
  let ls = src_nums_var("ls")
  let d = src_num_var("d")
  let allow = src_bool_var("allow")
  let counts = src_word_var("counts")
  let weights0 = src_words_var("weights0")
  let heads0 = src_words_var("heads0")
  let weights = src_words_var("weights")
  let bins = src_words_var("bins")
  let slots = src_words_var("slots")
  let rc = src_word_var("rc")
  let i = src_num_var("i")
  let r = src_num_var("r")
  let n_rev = src_num_var("n_rev")
  let r_rev = src_num_var("r_rev")
  let xw = src_word_var("x")
  let yw = src_word_var("y")
  let v5 = src_word_var("v5")
  let v6 = src_word_var("v6")
  let v7 = src_word_var("v7")
  let v8 = src_word_var("v8")
  let v9 = src_word_var("v9")
  let v10 = src_word_var("v10")
  let v11 = src_word_var("v11")
  let v12 = src_word_var("v12")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let domain_vars = [lens, ls, d, allow, counts, weights0, heads0, fp]
  let zeros = src_zeros_term(8)
  let ctx = s.args() + domain_vars + [
    args, weights, bins, slots, rc, i, r, n_rev, r_rev, xw, yw,
    v5, v6, v7, v8, v9, v10, v11, v12,
  ]
  let or_rev = @bool.gen_all(
    @words.bitblast_rule(
      @quote.elab_term(
        @quote.q(
          "word_or(word_jshl(y,word(1)),word_and(x,word(1))) == word_or(word_and(x,word(1)),word_jshl(y,word(1)))",
        ),
        ctx=[xw, yw],
      ),
    ),
  )
  let width_limit_tm = @quote.elab_term(
    @quote.q(
      "enc_depth(d) && 0 < d && 0 < LENGTH(ls) && LENGTH(ls) <= 286 && ALL((x : Num) => x < 4294967296,ls) && d <= 15 && val(lens)+4*LENGTH(ls) <= 4294967296 && val(counts)+128 <= 4294967296",
    ),
    ctx~,
  )
  let req = src_conjs([
    width_limit_tm,
    @quote.elab_term(
      @quote.q("LENGTH(weights0) == 16 && LENGTH(heads0) == 16"),
      ctx~,
    ),
  ])
  let width_words_tm = @quote.elab_term(
    @quote.q("MAP((x : Num) => (word(x) : Word[32]),ls)"),
    ctx~,
  )
  let vmem = (w_tm : @kernel.Term, b_tm : @kernel.Term, sl_tm : @kernel.Term) => {
    @basics.subst(
      @list.List([(w_tm, weights), (b_tm, bins), (sl_tm, slots)]),
      @quote.elab_term(
        @quote.q(
          "star(arr(val(lens),weights),star(arr(val(counts),bins),star(arr(val(counts)+64,slots),fp(gs,ms))),h)",
        ),
        ctx~,
      ),
    )
  }
  let pre = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @basics.mk_eq(s.lc, @proofutil.app("APPEND", [args, zeros])),
      @quote.elab_term(
        @quote.q(
          "args == [V_num(ConstInt32(lens)),V_num(ConstInt32(word(LENGTH(ls)))),V_num(ConstInt32(word(d))),V_num(ConstInt32(wasm_bool(allow))),V_num(ConstInt32(counts))]",
        ),
        ctx~,
      ),
      req,
      vmem(width_words_tm, weights0, heads0),
    ]),
  )
  let post = s.bind(
    src_exs(
      [rc, weights, bins, slots],
      src_conjs([
        @quote.elab_term(@quote.q("vs == [V_num(ConstInt32(rc))]"), ctx~),
        @quote.elab_term(
          @quote.q(
            "LENGTH(weights) == LENGTH(ls) && LENGTH(bins) == 16 && LENGTH(slots) == 16",
          ),
          ctx~,
        ),
        @quote.elab_term(
          @quote.q(
            "!(rc == word(0)) → enc_shape(ls,d,allow) && enc_coded(ls,LENGTH(ls),weights)",
          ),
          ctx~,
        ),
        vmem(weights, bins, slots),
      ]),
    ),
  )

  let zero_w = @proofutil.word32(@proofutil.nat(0))
  let params_w = [
    lens,
    @quote.elab_term(@quote.q("(word(LENGTH(ls)) : Word[32])"), ctx~),
    @proofutil.word32(d),
    @proofutil.app("wasm_bool", [allow]),
    counts,
  ]
  let ops = @basics.dest_list(validate_and_assign_codes_func.code_term()).to_array()
  let hist_ops = @basics.dest_list(@kernel.rand(ops[4])).to_array()
  let slot_ops = @basics.dest_list(@kernel.rand(ops[7])).to_array()
  let kraft_ops = @basics.dest_list(
    @basics.strip_comb(ops[13]).1.to_array()[1],
  ).to_array()
  let pack_ops = @basics.dest_list(@kernel.rand(ops[14])).to_array()
  let active_ops = @basics.dest_list(
    @basics.strip_comb(pack_ops[4]).1.to_array()[1],
  ).to_array()
  let rev_ops = @basics.dest_list(@kernel.rand(active_ops[18])).to_array()

  // Local layout for `validate_and_assign_codes_func`:
  // 5:$i, 6:$p, 7:$w, 8:$code(space), 9:$used, 10:$c, 11:$rev, 12:$k

  // 1. Histogram clear + scan (`ops[:5]`)
  let hcore = [lens, ls, d, allow, counts, fp]
  let hmem_h = @quote.elab_term(
    @quote.q(
      "star(arr(val(counts),bins),star(arr(val(lens),MAP((x : Num) => (word(x) : Word[32]),ls)),fp(gs,ms)),h)",
    ),
    ctx~,
  )
  let herr = s.bind(
    src_conjs([
      @quote.elab_term(@quote.q("vs == [V_num(ConstInt32(word(0)))]"), ctx~),
      src_exs(
        [bins],
        src_conjs([
          @quote.elab_term(@quote.q("LENGTH(bins) == 16"), ctx~),
          hmem_h,
        ]),
      ),
    ]),
  )
  let hregs = (i_tm : @kernel.Term, r6 : @kernel.Term, r7 : @kernel.Term, used_idx : @kernel.Term) => {
    params_w + [
      @proofutil.word32(i_tm),
      r6,
      r7,
      zero_w,
      @proofutil.word32(
        @proofutil.app("enc_used", [@proofutil.app("widths_take", [used_idx, ls])]),
      ),
      zero_w,
      zero_w,
      zero_w,
    ]
  }
  let hstate = (cond_tm : @kernel.Term, last : Bool) => {
    let bound_tm = if last {
      @quote.elab_term(@quote.q("i == LENGTH(ls)"), ctx~)
    } else {
      @quote.elab_term(@quote.q("i < LENGTH(ls)"), ctx~)
    }
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [i, bins, v6, v7],
          src_conjs([
            @basics.mk_eq(s.lc, @proofutil.values_term(hregs(i, v6, v7, i))),
            width_limit_tm,
            bound_tm,
            cond_tm,
            @quote.elab_term(
              @quote.q("LENGTH(bins) == 16 && enc_histogram(widths_take(i,ls),d,bins)"),
              ctx~,
            ),
            hmem_h,
          ]),
        ),
      ]),
    )
  }
  let hjoin = (active : Bool) => {
    let k_tm = if active { i } else { @quote.elab_term(@quote.q("SUC(i)"), ctx~) }
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [i, bins, v6],
          src_conjs([
            @basics.mk_eq(
              s.lc,
              @proofutil.values_term(
                hregs(i, v6, @quote.elab_term(@quote.q("(word(EL(i,ls)) : Word[32])"), ctx~), k_tm),
              ),
            ),
            width_limit_tm,
            @quote.elab_term(
              @quote.q(
                "i < LENGTH(ls) && LENGTH(ls)-i == r && LENGTH(bins) == 16 && EL(i,ls) <= d",
              ),
              ctx~,
            ),
            @proofutil.app(
              "enc_histogram",
              [@proofutil.app("widths_take", [k_tm, ls]), d, bins],
            ),
            hmem_h,
          ]),
        ),
      ]),
    )
  }
  let rp_v = src_assertion("rp_outer")
  let hdec = hstate(@quote.elab_term(@quote.q("LENGTH(ls)-i < r"), ctx~), false)
  let hdone = hstate(@quote.elab_term(@quote.q("true")), true)
  let h0 = src_fragment(
    "src_vac_hist0",
    hcore + [rp_v, r],
    herr,
    hstate(@quote.elab_term(@quote.q("LENGTH(ls)-i == r"), ctx~), false),
    hist_ops[:11].to_owned(),
    hjoin(true),
    [hdec, rp_v],
    [
      seq([src_return_value(), src_exs_term([bins]), arw([])]),
      seq([
        src_get_fact_q(
          "enc_width_read",
          [@quote.q("ls"), @quote.q("i")],
          ctx~,
          tac=arw([]),
        ),
        src_exs_term([i, bins, v6]),
        both([thm("wasm_bool_zero"), thm("val_ugt")]),
        val_words_tac(),
        arw([]),
        @int.asm_arith_tac,
      ]),
    ],
    rules=["src_hist_read"] + @logic.step_rules,
  )
  let hstep = seq([
    both([
      thm("wasm_bool_zero"),
      @equal.gsym(w("VAL_EQ")),
      thm("val_ult"),
      @equal.gsym(w("WORD_ADD")),
    ]),
    val_words_tac(),
    arw([]),
    @int.asm_arith_tac,
  ])
  let hbefore = seq([
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@equal.gsym(w("VAL_EQ"))]))),
    val_words_tac(),
    src_get_fact_q("enc_hist_advance", [@quote.q("ls"), @quote.q("i")], ctx~),
    src_get_fact_q(
      "enc_hist_info",
      [@quote.q("widths_take(i,ls)"), @quote.q("d"), @quote.q("bins")],
      ctx~,
      tac=arw([]),
    ),
  ])
  let h1 = src_fragment(
    "src_vac_hist1",
    hcore + [rp_v, r],
    herr,
    hjoin(true),
    hist_ops[11:13].to_owned(),
    hjoin(false),
    [hdec, rp_v],
    [
      seq([calc(), hstep]),
      seq([calc(), hstep]),
      seq([
        hbefore,
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("0 < EL(i,ls) && EL(i,ls) < 16"), ctx~),
          @int.asm_arith_tac,
        ),
        @logic.split_conjs(),
        src_get_fact_q(
          "enc_hist_add",
          [
            @quote.q("widths_take(i,ls)"),
            @quote.q("d"),
            @quote.q("bins"),
            @quote.q("EL(i,ls)"),
          ],
          ctx~,
          tac=seq([arw([]), @int.asm_arith_tac]),
        ),
        src_exs_term([
          i,
          @quote.elab_term(
            @quote.q(
              "list_update(bins,EL(i,ls),word(count(widths_take(i,ls),EL(i,ls))+1))",
            ),
            ctx~,
          ),
          @quote.elab_term(
            @quote.q("word_add(counts,word_jshl(word(EL(i,ls)),word(2)))"),
            ctx~,
          ),
        ]),
        take_star(),
        val_words_tac(),
        calc(),
        asimp([
          thm("enc_width_prefix"),
          thm("enc_update_length"),
          @equal.gsym(w("WORD_ADD")),
          @arith.thm("ADD_CLAUSES"),
        ]),
        arw([]),
      ]),
      seq([
        hbefore,
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("EL(i,ls) == 0"), ctx~),
          @int.asm_arith_tac,
        ),
        @tactics.try_tac(
          @tactics.undisch_then(
            @quote.elab_term(@quote.q("0 == EL(i,ls)"), ctx~),
            _ => @tactics.all_tac,
          ),
        ),
        src_get_fact_q(
          "enc_hist_skip",
          [@quote.q("widths_take(i,ls)"), @quote.q("d"), @quote.q("bins")],
          ctx~,
          tac=arw([]),
        ),
        src_exs_term([i, bins, v6]),
        asimp([thm("enc_width_prefix"), @arith.thm("ADD_CLAUSES")]),
        arw([]),
      ]),
    ],
  )
  let hnext = seq([
    both([
      thm("wasm_bool_zero"),
      thm("val_ult"),
      @equal.gsym(w("WORD_ADD")),
      @logic.arith_q(@quote.q("∀ n : Num, n+1 == SUC(n)")),
    ]),
    val_words_tac(),
  ])
  let h2 = src_fragment(
    "src_vac_hist2",
    hcore + [rp_v, r],
    herr,
    hjoin(false),
    hist_ops[13:].to_owned(),
    hdone,
    [hdec, rp_v],
    [
      seq([
        src_exs_term([
          @quote.elab_term(@quote.q("SUC(i)"), ctx~),
          bins,
          v6,
          @quote.elab_term(@quote.q("(word(EL(i,ls)) : Word[32])"), ctx~),
        ]),
        hnext,
        arw([]),
        @int.asm_arith_tac,
      ]),
      seq([
        src_exs_term([
          @quote.elab_term(@quote.q("LENGTH(ls)"), ctx~),
          bins,
          v6,
          @quote.elab_term(@quote.q("(word(EL(i,ls)) : Word[32])"), ctx~),
        ]),
        hnext,
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("SUC(i) == LENGTH(ls)"), ctx~),
          @int.asm_arith_tac,
        ),
        @tactics.pop_assum(t => both([t])),
        arw([]),
      ]),
    ],
  )
  let hproj = seq([
    strip(),
    arw([]),
    src_exs_term([@quote.elab_term(@quote.q("LENGTH(ls)-i"), ctx~)]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([src_exs_term([i, bins, v6, v7]), arw([])]),
      ]),
    ),
  ])
  let hready = hstate(@quote.elab_term(@quote.q("true")), false)
  let hscan = h0
    .src_then(h1)
    .src_then(h2)
    .src_ranked("src_vac_hist_loop", r, @proofutil.nat(286), hready, hproj, hproj)
  let hclear = src_fragment(
    "src_vac_hist_clear",
    hcore + [rp_v, bins],
    herr,
    s.join(
      params_w + Array::make(8, zero_w),
      src_conjs([
        width_limit_tm,
        @quote.elab_term(@quote.q("LENGTH(bins) == 16"), ctx~),
      ]),
      hmem_h,
    ),
    ops[:4].to_owned(),
    hready,
    [rp_v],
    [
      seq([
        src_exs_term([
          @proofutil.nat(0),
          @quote.elab_term(@quote.q("REPLICATE(16,(word(0) : Word[32]))")),
          zero_w,
          zero_w,
        ]),
        arw([thm("enc_hist_initial"), l("LENGTH_REPLICATE")]),
      ]),
    ],
    rules=["enc_hist_clear"] + @logic.step_rules,
  )
  let hist_full0 = hclear.src_then(hscan)
  let h_extra_fp = @quote.elab_term(
    @quote.q(
      "(gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) => LENGTH(heads0) == 16 && star(arr(val(counts)+64,heads0),fp(gs,ms),h)",
    ),
    ctx~,
  )
  let norm = build_call_rules()
  let hist_subst = @list.List([(weights0, bins), (h_extra_fp, fp), (post, rp_v)])
  let hist_stage = {
    safe: @kernel.inst_rule(hist_subst, hist_full0.safe),
    term: @kernel.inst_rule(hist_subst, hist_full0.term),
  }
    .src_returns(
      post,
      seq([
        rw(norm),
        strip(),
        src_exs_term([zero_w, width_words_tm, bins, heads0]),
        take_star(),
        arw([l("LENGTH_MAP"), @class.thm("ETA_AX")] + star_rules()),
      ]),
    )
    .src_pre(
      pre,
      seq([
        rw(norm),
        strip(),
        take_star(),
        arw([l("APPEND")] + star_rules()),
      ]),
    )

  // 2. Canonical first-code slots (`ops[5:8]`)
  let smem_h = @quote.elab_term(
    @quote.q(
      "star(arr(val(counts),APPEND(bins,slots)),star(arr(val(lens),MAP((x : Num) => (word(x) : Word[32]),ls)),fp(gs,ms)),h)",
    ),
    ctx~,
  )
  let sbases = src_conjs([
    width_limit_tm,
    @quote.elab_term(
      @quote.q("LENGTH(bins) == 16 && enc_histogram(ls,d,bins)"),
      ctx~,
    ),
  ])
  let sregs = (idx_tm : @kernel.Term, p_tm : @kernel.Term, w_tm : @kernel.Term) => {
    params_w + [
      @proofutil.word32(@proofutil.app("SUC", [idx_tm])),
      p_tm,
      w_tm,
      @proofutil.word32(@proofutil.app("code_space", [ls, idx_tm])),
      @proofutil.word32(@proofutil.app("enc_used", [ls])),
      zero_w,
      zero_w,
      zero_w,
    ]
  }
  let sstate = (cond_tm : @kernel.Term, done : Bool) => {
    let step_tm = if done {
      @quote.elab_term(@quote.q("i == d"), ctx~)
    } else {
      @quote.elab_term(@quote.q("i < d"), ctx~)
    }
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [i, slots, v6],
          src_conjs([
            @basics.mk_eq(s.lc, @proofutil.values_term(sregs(i, v6, v7))),
            sbases,
            step_tm,
            cond_tm,
            @quote.elab_term(
              @quote.q("LENGTH(slots) == 16 && enc_initial_codes(ls,i,slots)"),
              ctx~,
            ),
            smem_h,
          ]),
        ),
      ]),
    )
  }
  let s_init_regs = sregs(@proofutil.nat(0), v6, v7)
  s_init_regs[5] = @quote.elab_term(@quote.q("(word(LENGTH(ls)) : Word[32])"), ctx~)
  s_init_regs[8] = zero_w
  let s_prep = src_fragment(
    "src_vac_slots_init",
    hcore + [bins, slots, v6, v7],
    post,
    s.join(
      s_init_regs,
      src_conjs([
        sbases,
        @quote.elab_term(@quote.q("LENGTH(slots) == 16"), ctx~),
      ]),
      smem_h,
    ),
    ops[5:7].to_owned(),
    sstate(@quote.elab_term(@quote.q("true")), false),
    [post],
    [
      seq([
        src_exs_term([@proofutil.nat(0), slots, v6]),
        src_get_fact_q(
          "enc_initial_start",
          [@quote.q("ls"), @quote.q("slots")],
          ctx~,
          tac=arw([]),
        ),
        arw([
          thm("code_space"),
          thm("first"),
          thm("count"),
          @arith.thm("ADD_CLAUSES"),
          @logic.arith_q(@quote.q("SUC(0) == 1")),
        ]),
      ]),
    ],
  )
  let sdec = sstate(@quote.elab_term(@quote.q("d-i < r"), ctx~), false)
  let sdone = sstate(@quote.elab_term(@quote.q("true")), true)
  let sbase_tac = seq([
    src_get_fact_q(
      "enc_initial_step",
      [@quote.q("ls"), @quote.q("i"), @quote.q("slots")],
      ctx~,
      tac=seq([arw([]), @int.asm_arith_tac]),
    ),
    src_get_fact_q(
      "enc_hist_info",
      [@quote.q("ls"), @quote.q("d"), @quote.q("bins")],
      ctx~,
      tac=arw([]),
    ),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("SUC(i) < 16"), ctx~),
      @int.asm_arith_tac,
    ),
    both([thm("wasm_bool_zero"), thm("val_ule"), @equal.gsym(w("WORD_ADD"))]),
    val_words_tac(),
  ])
  let scarry = seq([
    both([thm("enc_slot_double"), thm("enc_space_step")]),
    asimp([
      thm("enc_update_length"),
      thm("enc_slot_double"),
      thm("enc_space_step"),
      @equal.gsym(w("WORD_ADD")),
      @logic.arith_q(@quote.q("∀ n : Num, n+1 == SUC(n)")),
    ]),
    arw([]),
    @int.asm_arith_tac,
  ])
  let sadv_slots = @quote.elab_term(
    @quote.q("list_update(slots,SUC(i),word(first(ls,SUC(i))))"),
    ctx~,
  )
  let sptr_next = @quote.elab_term(
    @quote.q("word_add(counts,word_jshl(word(SUC(i)),word(2)))"),
    ctx~,
  )
  let s_iter = src_fragment(
    "src_vac_slots_step",
    hcore + [bins, v7, r],
    post,
    sstate(@quote.elab_term(@quote.q("d-i == r"), ctx~), false),
    slot_ops,
    sdone,
    [sdec, post],
    [
      @int.asm_arith_tac,
      seq([arw([thm("enc_update_length")]), @int.asm_arith_tac]),
      seq([
        sbase_tac,
        src_exs_term([
          @quote.elab_term(@quote.q("SUC(i)"), ctx~),
          sadv_slots,
          sptr_next,
        ]),
        scarry,
      ]),
      seq([
        sbase_tac,
        src_exs_term([d, sadv_slots, sptr_next]),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("d == SUC(i)"), ctx~),
          @int.asm_arith_tac,
        ),
        @tactics.pop_assum(t => both([t])),
        scarry,
      ]),
    ],
    rules=["src_level_write", "src_level_read"] + @logic.step_rules,
  )
  let sproj = seq([
    strip(),
    arw([]),
    src_exs_term([@quote.elab_term(@quote.q("d-i"), ctx~)]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([src_exs_term([i, slots, v6]), arw([])]),
      ]),
    ),
  ])
  let valid_slot_st = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [bins, slots, v6, v7],
        src_conjs([
          @basics.mk_eq(s.lc, @proofutil.values_term(sregs(d, v6, v7))),
          sbases,
          @quote.elab_term(
            @quote.q("LENGTH(slots) == 16 && enc_initial_codes(ls,d,slots)"),
            ctx~,
          ),
          smem_h,
        ]),
      ),
    ]),
  )
  let slot_stage = s_prep
    .src_then(
      s_iter
      .src_ranked(
        "src_vac_slots_loop",
        r,
        @proofutil.nat(15),
        sstate(@quote.elab_term(@quote.q("true")), false),
        sproj,
        sproj,
      )
      .src_post(
        valid_slot_st,
        seq([
          strip(),
          @tactics.undisch_then(
            @quote.elab_term(@quote.q("i == d"), ctx~),
            t => both([t]),
          ),
          arw([]),
          src_exs_term([bins, slots, v6, v7]),
          arw([]),
        ]),
      ),
    )
    .src_hide([bins, slots, v6, v7])
    .src_pre(
      @logic.triple_l_terms(@kernel.concl(hist_stage.safe)).2,
      seq([
        rw(norm),
        strip(),
        @tactics.undisch_then(
          @quote.elab_term(@quote.q("i == LENGTH(ls)"), ctx~),
          t => both([t, thm("enc_width_end")]),
        ),
        arw([]),
        src_exs_term([bins, heads0, v6, v7]),
        take_star(),
        arw([thm("enc_width_end"), thm("arr_split")] + star_rules()),
        calc(),
        arw(star_rules()),
      ]),
    )
  let after_slots = hist_stage.src_then(slot_stage)

  // 3. Kraft inequality validation (`ops[8:14]`)
  let used_var = src_num_var("used")
  let ones_var = src_num_var("ones")
  let space_var = src_num_var("space")
  let ctx_k = ctx + [used_var, ones_var, space_var]
  let kmem_h = @quote.elab_term(
    @quote.q("star(pts(val(counts)+4,serialise_i32(word(ones))),fp(gs,ms),h)"),
    ctx=ctx_k,
  )
  let kregs = [
    lens,
    @quote.elab_term(@quote.q("(word(LENGTH(ls)) : Word[32])"), ctx=ctx_k),
    @proofutil.word32(d),
    @proofutil.app("wasm_bool", [allow]),
    counts,
    v5,
    v6,
    v7,
    @proofutil.word32(space_var),
    @proofutil.word32(used_var),
    zero_w,
    zero_w,
    zero_w,
  ]
  let kcond = @quote.elab_term(
    @quote.q(
      "enc_depth(d) && used <= 286 && ones <= 286 && space < 4294967296",
    ),
    ctx=ctx_k,
  )
  let kpartial = src_conjs([
    kcond,
    @quote.elab_term(@quote.q("!(space == EXP(2,d))"), ctx=ctx_k),
  ])
  let k1_fact = src_conjs([
    kpartial,
    @quote.elab_term(@quote.q("enc_deep(d)"), ctx=ctx_k),
  ])
  let k2_fact = src_conjs([
    k1_fact,
    @quote.elab_term(@quote.q("!(used == 0)"), ctx=ctx_k),
  ])
  let kok = @quote.elab_term(
    @quote.q("enc_kraft(d,used,ones,space,allow)"),
    ctx=ctx_k,
  )
  let kearly = s.bind(
    src_conjs([
      @quote.elab_term(
        @quote.q("vs == [V_num(ConstInt32(wasm_bool(enc_kraft(d,used,ones,space,allow))))]"),
        ctx=ctx_k,
      ),
      @quote.elab_term(
        @quote.q("enc_kraft(d,used,ones,space,allow) → used == 0"),
        ctx=ctx_k,
      ),
      kmem_h,
    ]),
  )
  let kbranch = seq([
    take_star(),
    both(
      [
        thm("enc_depth"),
        thm("enc_deep"),
        thm("enc_or_zero"),
        thm("wasm_bool_zero"),
      ] + star_rules(),
    ),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("d == 7 || d == 15"), ctx=ctx_k),
      arw([]),
    ),
    @tactics.pop_assum(t => @tactics.strip_assume_tac(t)),
    subst_vars(),
    both([thm("enc_kraft"), @equal.gsym(w("VAL_EQ"))]),
    calc(),
    val_words_tac(),
    @tactics.rule_assum_tac(t => @equal.conv_rule(@words.word_reduce_conv, t)),
    @tactics.conv_tac(@words.word_reduce_conv),
    both([
      thm("wasm_bool_zero"),
      @class.taut(
        @quote.elab_term(
          @quote.q("!(!p || !q) == (p && q)"),
          ctx=[src_bool_var("p"), src_bool_var("q")],
        ),
      ),
    ]),
    @logic.split_conjs(),
    arw([@wasm.thm("wasm_bool")]),
    @tactics.try_tac(@class.cond_cases_tac),
    arw([]),
    @int.asm_arith_tac,
  ])
  let kbail = seq([src_return_value(), kbranch])
  let kvars = [lens, ls, d, allow, counts, used_var, ones_var, space_var, v5, v6, v7, fp, rp_v]
  let k_post_st = s.join(kregs, kok, kmem_h)
  let k0 = src_fragment(
    "src_vac_kraft0",
    kvars,
    kearly,
    s.join(kregs, kpartial, kmem_h),
    kraft_ops[:4].to_owned(),
    s.join(kregs, k1_fact, kmem_h),
    [k_post_st, rp_v],
    [kbail, kbranch],
  )
  let k1 = src_fragment(
    "src_vac_kraft1",
    kvars,
    kearly,
    s.join(kregs, k1_fact, kmem_h),
    kraft_ops[4:7].to_owned(),
    s.join(kregs, k2_fact, kmem_h),
    [k_post_st, rp_v],
    [kbail, kbranch],
  )
  let k2 = src_fragment(
    "src_vac_kraft2",
    kvars,
    kearly,
    s.join(kregs, k2_fact, kmem_h),
    kraft_ops[7:].to_owned(),
    k_post_st,
    [k_post_st, rp_v],
    [kbail, kbranch],
  )
  let k_yes = k0.src_then(k1).src_then(k2)
  let ktest_w = @quote.elab_term(
    @quote.q("wasm_bool(!((word(space) : Word[32]) == word_jshl(word(1),word(d))))"),
    ctx=ctx_k,
  )
  let k_cond_frag = src_fragment(
    "src_vac_kraft_test",
    kvars,
    kearly,
    s.join(kregs, kcond, kmem_h),
    ops[8:13].to_owned(),
    s.join_stack([ktest_w], kregs, kcond, kmem_h),
    [rp_v],
    [],
  )
  let k_if = src_guarded_if(
    k_yes,
    k_yes.src_skip(),
    s.exact_st(kregs, kcond, kmem_h),
    ktest_w,
    seq([rw([thm("st")]), strip(), kbranch]),
    seq([rw([thm("st")]), strip(), kbranch]),
  ).src_pre(
    s.join_stack([ktest_w], kregs, kcond, kmem_h),
    seq([rw([thm("st"), l("APPEND")]), strip(), arw([])]),
  )
  let kraft_core = k_cond_frag.src_then(k_if)

  // 4. Bit-reverse + canonical code assignment (`ops[14:]`)
  let out_var = src_word_var("out")
  let v1_rev = src_word_var("v1_rev")
  let ctx_rev = ctx + [out_var, v1_rev]
  let rev_regs = (x_tm : @kernel.Term, y_tm : @kernel.Term, n_tm : @kernel.Term) => {
    [lens, v1_rev, @proofutil.word32(d), @proofutil.app("wasm_bool", [allow]), counts, v5, v6, v7, v8, v9, x_tm, y_tm, n_tm]
  }
  let rev_state = (extra_tm : @kernel.Term) => {
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [n_rev, xw, yw],
          src_conjs([
            @quote.elab_term(
              @quote.q("0 < n_rev && n_rev <= 15 && enc_remainder(n_rev,x,y) == out"),
              ctx=ctx_rev,
            ),
            extra_tm,
            @basics.mk_eq(
              s.lc,
              @proofutil.values_term(rev_regs(xw, yw, @proofutil.word32(n_rev))),
            ),
            @kernel.mk_comb(@proofutil.frame_term(fp, s.gs, s.ms), s.h),
          ]),
        ),
      ]),
    )
  }
  let rev_done = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [xw],
        src_conjs([
          @basics.mk_eq(
            s.lc,
            @proofutil.values_term(rev_regs(xw, out_var, zero_w)),
          ),
          @kernel.mk_comb(@proofutil.frame_term(fp, s.gs, s.ms), s.h),
        ]),
      ),
    ]),
  )
  let rev_change = seq([
    src_get_fact_q("enc_sub", [@quote.q("r_rev"), @quote.q("1")], ctx=ctx_rev),
    @tactics.pop_assum(t => both([t])),
    @proofutil.have_tm(
      @quote.elab_term(
        @quote.q("((word(r_rev-1) : Word[32]) == word(0)) == (r_rev-1 == 0)"),
        ctx=ctx_rev,
      ),
      seq([rw([@equal.gsym(w("VAL_EQ"))]), val_words_tac()]),
    ),
    @tactics.pop_assum(t => both([t])),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("SUC(r_rev-1) == r_rev"), ctx=ctx_rev),
      @int.asm_arith_tac,
    ),
  ])
  let rev_dec = rev_state(@quote.elab_term(@quote.q("n_rev < r_rev"), ctx=ctx_rev))
  let rp_rev = src_assertion("rp")
  let rev_step = src_fragment(
    "src_vac_rev_step",
    [lens, v1_rev, d, allow, counts, out_var, v5, v6, v7, v8, v9, fp, rp_rev, r_rev],
    rp_rev,
    rev_state(@quote.elab_term(@quote.q("n_rev == r_rev"), ctx=ctx_rev)),
    rev_ops,
    rev_done,
    [rev_dec, rp_rev],
    [
      seq([
        rev_change,
        both([or_rev]),
        src_exs_term([
          @quote.elab_term(@quote.q("r_rev-1"), ctx=ctx_rev),
          @quote.elab_term(@quote.q("word_jushr(x,word(1))"), ctx=ctx_rev),
          @quote.elab_term(
            @quote.q("word_or(word_and(x,word(1)),word_jshl(y,word(1)))"),
            ctx=ctx_rev,
          ),
        ]),
        arw([thm("enc_reverse_move")]),
        @int.asm_arith_tac,
      ]),
      seq([
        rev_change,
        both([or_rev]),
        src_exs_term([
          @quote.elab_term(@quote.q("word_jushr(x,word(1))"), ctx=ctx_rev),
        ]),
        @tactics.mp_tac(
          @proofutil.at_q(
            "enc_reverse_move",
            [@quote.q("r_rev-1"), @quote.q("x"), @quote.q("y")],
            ctx=ctx_rev,
          ),
        ),
        @tactics.pop_assum(t => rw([t])),
        arw([thm("enc_reverse_done")]),
      ]),
    ],
  )
  let rev_proj = seq([
    strip(),
    arw([]),
    src_exs_term([n_rev]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([src_exs_term([n_rev, xw, yw]), arw([])]),
      ]),
    ),
  ])
  let rev_loop0 = rev_step.src_ranked(
    "src_vac_rev_loop",
    r_rev,
    @proofutil.nat(15),
    rev_state(@quote.elab_term(@quote.q("true"))),
    rev_proj,
    rev_proj,
  )

  // Pack pass (`ops[14]`)
  let pmem_h = @quote.elab_term(
    @quote.q(
      "star(arr(val(lens),weights),star(arr(val(counts)+64,slots),fp(gs,ms)),h)",
    ),
    ctx~,
  )
  let pbases = src_conjs([
    width_limit_tm,
    @quote.elab_term(
      @quote.q(
        "enc_shape(ls,d,allow) && LENGTH(weights) == LENGTH(ls) && LENGTH(slots) == 16",
      ),
      ctx~,
    ),
  ])
  let pregs = (r6 : @kernel.Term, r7 : @kernel.Term, r10 : @kernel.Term, r11 : @kernel.Term, r12 : @kernel.Term) => {
    [
      @quote.elab_term(@quote.q("word_add(lens,word(4*i))"), ctx~),
      @quote.elab_term(@quote.q("(word(LENGTH(ls)-i) : Word[32])"), ctx~),
      @proofutil.word32(d),
      @proofutil.app("wasm_bool", [allow]),
      counts,
      v5,
      r6,
      r7,
      v8,
      v9,
      r10,
      r11,
      r12,
    ]
  }
  let pfacts = (idx_tm : @kernel.Term, extra_tm : @kernel.Term) => {
    src_conjs([
      pbases,
      @proofutil.app("enc_coded", [ls, idx_tm, weights]),
      @proofutil.app("enc_code_cursors", [ls, idx_tm, d, slots]),
      extra_tm,
    ])
  }
  let ptemps = [weights, slots, v6, v7, v10, v11, v12]
  let pstate = (test_tm : @kernel.Term, advanced : Bool) => {
    let idx_tm = if advanced {
      @quote.elab_term(@quote.q("SUC(i)"), ctx~)
    } else {
      i
    }
    let ex_vars = if advanced { ptemps } else { [i] + ptemps }
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          ex_vars,
          src_conjs([
            @basics.mk_eq(
              s.lc,
              @proofutil.values_term(pregs(v6, v7, v10, v11, v12)),
            ),
            pfacts(idx_tm, test_tm),
            pmem_h,
          ]),
        ),
      ]),
    )
  }
  let p_live = @quote.elab_term(
    @quote.q("i < LENGTH(ls) && LENGTH(ls)-i == r"),
    ctx~,
  )
  let p_dec = pstate(
    @quote.elab_term(@quote.q("i < LENGTH(ls) && LENGTH(ls)-i < r"), ctx~),
    false,
  )
  let p_join = pstate(p_live, true)
  let p_end = pstate(
    @quote.elab_term(@quote.q("i <= LENGTH(ls) && LENGTH(ls) <= i"), ctx~),
    false,
  )
  let pcore = [lens, ls, d, allow, counts, v5, v8, v9, fp, rp_v]
  let wi_w = @quote.elab_term(@quote.q("(word(EL(i,ls)) : Word[32])"), ctx~)
  let p0 = src_fragment(
    "src_vac_pack_load",
    pcore + [r, i] + ptemps,
    rp_v,
    s.join(pregs(v6, v7, v10, v11, v12), pfacts(i, p_live), pmem_h),
    pack_ops[:4].to_owned(),
    s.join_stack([wi_w], pregs(v6, wi_w, v10, v11, v12), pfacts(i, p_live), pmem_h),
    [p_dec, rp_v],
    [
      seq([
        src_get_fact_q(
          "enc_code_index",
          [@quote.q("ls"), @quote.q("i"), @quote.q("weights")],
          ctx~,
          tac=arw([]),
        ),
        arw([]),
      ]),
    ],
    rules=["src_pack_read"] + @logic.step_rules,
  )

  // Active symbol branch (`active_ops`)
  let active_valid = src_conjs([
    pfacts(i, p_live),
    @quote.elab_term(@quote.q("0 < EL(i,ls) && EL(i,ls) <= d"), ctx~),
  ])
  let ptr_w = @quote.elab_term(
    @quote.q("word_add(counts,word_jshl(word(EL(i,ls)),word(2)))"),
    ctx~,
  )
  let cur_w = @quote.elab_term(@quote.q("(word(enc_next_code(ls,i,EL(i,ls))) : Word[32])"), ctx~)
  let rev_w = @quote.elab_term(@quote.q("(word(dynamic_code(ls,i)) : Word[32])"), ctx~)
  let out_weights = @quote.elab_term(
    @quote.q("list_update(weights,i,enc_field_word(ls,i))"),
    ctx~,
  )
  let out_slots = @quote.elab_term(
    @quote.q("list_update(slots,EL(i,ls),word(enc_next_code(ls,SUC(i),EL(i,ls))))"),
    ctx~,
  )
  let pmem_mid = @quote.elab_term(
    @quote.q(
      "star(arr(val(lens),weights),star(arr(val(counts)+64,list_update(slots,EL(i,ls),word(enc_next_code(ls,SUC(i),EL(i,ls))))),fp(gs,ms)),h)",
    ),
    ctx~,
  )
  let sized_tac = seq([arw([]), @int.asm_arith_tac])
  let focus_slots = seq([
    src_get_fact_q(
      "enc_code_slot",
      [@quote.q("ls"), @quote.q("i"), @quote.q("d"), @quote.q("slots")],
      ctx~,
      tac=sized_tac,
    ),
    src_get_fact_q(
      "enc_next_i32",
      [@quote.q("ls"), @quote.q("i")],
      ctx~,
      tac=sized_tac,
    ),
  ])
  let a_pre = src_fragment(
    "src_vac_assign_pre",
    pcore + [r, i, weights, slots, v6, v10, v11, v12],
    rp_v,
    s.join(pregs(v6, wi_w, v10, v11, v12), active_valid, pmem_h),
    active_ops[:18].to_owned(),
    s.join(pregs(ptr_w, wi_w, cur_w, zero_w, wi_w), active_valid, pmem_mid),
    [p_join, p_dec, rp_v],
    [
      seq([arw([thm("enc_depth")]), @int.asm_arith_tac]),
      seq([arw([thm("enc_depth")]), @int.asm_arith_tac]),
      seq([
        focus_slots,
        take_star(),
        arw([@equal.gsym(w("WORD_ADD"))] + star_rules()),
      ]),
    ],
    rules=["src_pack_slot_load", "src_pack_slot_store"] + @logic.step_rules,
  )
  // Instantiate `rev_loop0` onto `pmem_mid`
  let rev_fp = @basics.list_mk_abs(
    @list.List([s.gs, s.ms, s.h]),
    src_conjs([active_valid, pmem_mid]),
  )
  // Wait: `rev_loop0` has labels `[rp_rev]`! To also have `[p_dec, post]`, let's just prove `rev_step_in` directly with `[p_dec, post]` OR note `rev_ops` only has `BrIf(0)` (self-loop, never branches to outer labels!)!
  // Wait: in `src_ranked`, the labels of the ranked loop are whatever tail labels were after `[rev_dec]`! Since `rev_step` had `[rev_dec, rp_rev]`, `rev_loop0` has labels `[rp_rev]`, which has length 1, whereas `[p_dec, post]` has length 2!
  // Proving `rev_step_p` with `[rev_dec, p_dec, post]` gives `rev_loop_p` exact labels `[p_dec, post]` in 5 lines!
  ignore(rev_loop0)
  let rev_inst_subst = @list.List([
    (@quote.elab_term(@quote.q("word_add(lens,word(4*i))"), ctx~), lens),
    (@quote.elab_term(@quote.q("(word(LENGTH(ls)-i) : Word[32])"), ctx~), v1_rev),
    (ptr_w, v6),
    (wi_w, v7),
    (rev_w, out_var),
    (rev_fp, fp),
    (rp_v, rp_rev),
  ])
  let rev_state_p = (extra_tm : @kernel.Term) => {
    @equal.rhs(
      @kernel.concl(
        @equal.try_conv(beta())(@basics.subst(rev_inst_subst, rev_state(extra_tm))),
      ),
    )
  }
  let rev_done_p = @equal.rhs(
    @kernel.concl(
      @equal.try_conv(beta())(@basics.subst(rev_inst_subst, rev_done)),
    ),
  )
  let rev_step_p = src_fragment(
    "src_vac_rev_step_p",
    pcore + [r, i, weights, slots, r_rev],
    rp_v,
    rev_state_p(@quote.elab_term(@quote.q("n_rev == r_rev"), ctx=ctx_rev)),
    rev_ops,
    rev_done_p,
    [rev_state_p(@quote.elab_term(@quote.q("n_rev < r_rev"), ctx=ctx_rev)), p_join, p_dec, rp_v],
    [
      seq([
        rev_change,
        both([or_rev]),
        src_exs_term([
          @quote.elab_term(@quote.q("r_rev-1"), ctx=ctx_rev),
          @quote.elab_term(@quote.q("word_jushr(x,word(1))"), ctx=ctx_rev),
          @quote.elab_term(
            @quote.q("word_or(word_and(x,word(1)),word_jshl(y,word(1)))"),
            ctx=ctx_rev,
          ),
        ]),
        arw([thm("enc_reverse_move")]),
        @int.asm_arith_tac,
      ]),
      seq([
        rev_change,
        both([or_rev]),
        src_exs_term([
          @quote.elab_term(@quote.q("word_jushr(x,word(1))"), ctx=ctx_rev),
        ]),
        @tactics.mp_tac(
          @proofutil.at_q(
            "enc_reverse_move",
            [@quote.q("r_rev-1"), @quote.q("x"), @quote.q("y")],
            ctx=ctx_rev,
          ),
        ),
        @tactics.pop_assum(t => rw([t])),
        arw([thm("enc_reverse_done")]),
      ]),
    ],
  )
  let rev_loop_p = rev_step_p
    .src_ranked(
      "src_vac_rev_loop_p",
      r_rev,
      @proofutil.nat(15),
      rev_state_p(@quote.elab_term(@quote.q("true"))),
      rev_proj,
      rev_proj,
    )
    .src_pre(
      s.join(pregs(ptr_w, wi_w, cur_w, zero_w, wi_w), active_valid, pmem_mid),
      seq([
        rw(norm),
        strip(),
        arw([]),
        src_exs_term([
          @quote.elab_term(@quote.q("EL(i,ls)"), ctx~),
          cur_w,
          zero_w,
        ]),
        src_get_fact_q(
          "enc_next_i32",
          [@quote.q("ls"), @quote.q("i")],
          ctx~,
          tac=sized_tac,
        ),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("EL(i,ls) <= 15"), ctx~),
          @int.asm_arith_tac,
        ),
        arw([thm("enc_remainder"), w("WORD_SHL_0"), w("WORD_ADD_0")]),
        val_words_tac(),
        arw([thm("dynamic_code"), thm("enc_next_code")]),
      ]),
    )
  let a_store = src_fragment(
    "src_vac_assign_store",
    pcore + [r, i, weights, slots, xw],
    rp_v,
    s.join(pregs(ptr_w, wi_w, xw, rev_w, zero_w), active_valid, pmem_mid),
    active_ops[19:].to_owned(),
    p_join,
    [p_join, p_dec, rp_v],
    [
      seq([
        src_get_fact_q(
          "enc_code_index",
          [@quote.q("ls"), @quote.q("i"), @quote.q("weights")],
          ctx~,
          tac=arw([]),
        ),
        src_get_fact_q(
          "enc_code_update",
          [@quote.q("ls"), @quote.q("i"), @quote.q("weights")],
          ctx~,
          tac=arw([]),
        ),
        src_get_fact_q(
          "enc_cursor_update",
          [@quote.q("ls"), @quote.q("i"), @quote.q("d"), @quote.q("slots")],
          ctx~,
          tac=sized_tac,
        ),
        src_get_fact_q(
          "enc_join_8",
          [@quote.q("EL(i,ls)"), @quote.q("dynamic_code(ls,i)")],
          ctx~,
          tac=sized_tac,
        ),
        src_exs_term([
          out_weights,
          out_slots,
          ptr_w,
          wi_w,
          xw,
          rev_w,
          zero_w,
        ]),
        take_star(),
        @simp.once_rewrite_tac(ths([w("WORD_OR_SYM")])),
        both([thm("enc_field_word")]),
        arw([thm("enc_update_length")] + star_rules()),
      ]),
    ],
    rules=["src_leaf_store"] + @logic.step_rules,
  )
    .src_hide([xw])
    .src_pre(
      rev_done_p,
      seq([rw(norm), strip(), src_exs_term([xw]), arw([])]),
    )
  let pack_yes = a_pre.src_then(rev_loop_p).src_then(a_store)
  let enter_p_if = seq([
    rw([thm("st")]),
    gen(),
    @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
    src_get_fact_q(
      "enc_code_depth",
      [@quote.q("ls"), @quote.q("i"), @quote.q("d"), @quote.q("allow")],
      ctx~,
      tac=arw([]),
    ),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@equal.gsym(w("VAL_EQ"))]))),
    val_words_tac(),
  ])
  let p1 = src_guarded_if(
    pack_yes,
    pack_yes.src_skip(),
    s.exact_st(pregs(v6, wi_w, v10, v11, v12), pfacts(i, p_live), pmem_h),
    wi_w,
    seq([enter_p_if, arw([]), @int.asm_arith_tac]),
    seq([
      enter_p_if,
      @proofutil.have_tm(
        @quote.elab_term(@quote.q("EL(i,ls) == 0"), ctx~),
        @int.asm_arith_tac,
      ),
      src_get_fact_q(
        "enc_cursor_skip",
        [@quote.q("ls"), @quote.q("i"), @quote.q("d"), @quote.q("slots")],
        ctx~,
        tac=use_hypotheses(),
      ),
      src_get_fact_q(
        "enc_code_skip",
        [@quote.q("ls"), @quote.q("i"), @quote.q("weights")],
        ctx~,
        tac=use_hypotheses(),
      ),
      src_exs_term([weights, slots, v6, wi_w, v10, v11, v12]),
      use_hypotheses(),
    ]),
  ).src_pre(
    s.join_stack([wi_w], pregs(v6, wi_w, v10, v11, v12), pfacts(i, p_live), pmem_h),
    seq([rw([thm("st"), l("APPEND")]), strip(), arw([])]),
  )
  let pbump = seq([
    src_get_fact_q("enc_sub", [@quote.q("LENGTH(ls)-i"), @quote.q("1")], ctx~),
    @tactics.pop_assum(t => both([t])),
    src_get_fact_q("enc_sub", [@quote.q("r"), @quote.q("1")], ctx~),
    @proofutil.have_tm(
      @quote.elab_term(
        @quote.q("4*SUC(i) == 4*i+4 && LENGTH(ls)-SUC(i) == LENGTH(ls)-i-1"),
        ctx~,
      ),
      @int.asm_arith_tac,
    ),
    @logic.split_conjs(),
    src_exs_term([
      @quote.elab_term(@quote.q("SUC(i)"), ctx~),
      weights,
      slots,
    ]),
    arw([@equal.gsym(w("WORD_ADD_ASSOC")), @equal.gsym(w("WORD_ADD"))]),
    both([@equal.gsym(w("VAL_EQ"))]),
    val_words_tac(),
    @int.asm_arith_tac,
  ])
  let p2 = src_fragment(
    "src_vac_pack_adv",
    pcore + [i, r],
    rp_v,
    p_join,
    pack_ops[5:].to_owned(),
    p_end,
    [p_dec, rp_v],
    [
      pbump,
      pbump,
    ],
  )
  let pproj = seq([
    strip(),
    arw([]),
    src_exs_term([@quote.elab_term(@quote.q("LENGTH(ls)-i"), ctx~)]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([src_exs_term([i] + ptemps), arw([])]),
      ]),
    ),
  ])
  let pack_loop = p0
    .src_then(p1)
    .src_then(p2)
    .src_hide([i] + ptemps)
    .src_ranked(
      "src_vac_pack_loop",
      r,
      @proofutil.nat(286),
      pstate(@quote.elab_term(@quote.q("i < LENGTH(ls)"), ctx~), false),
      pproj,
      pproj,
    )
  let p_done_frag = src_fragment(
    "src_vac_pack_done",
    pcore,
    rp_v,
    p_end,
    ops[15:].to_owned(),
    s.bind(
      src_conjs([
        @quote.elab_term(@quote.q("vs == [V_num(ConstInt32(word(1)))]"), ctx~),
        src_exs(
          [weights, slots],
          src_conjs([
            pbases,
            @quote.elab_term(@quote.q("enc_coded(ls,LENGTH(ls),weights)"), ctx~),
            pmem_h,
          ]),
        ),
      ]),
    ),
    [rp_v],
    [
      seq([
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("i == LENGTH(ls)"), ctx~),
          @int.asm_arith_tac,
        ),
        @tactics.pop_assum(t => both([t])),
        src_exs_term([weights, slots]),
        arw([]),
      ]),
    ],
  )
  let pack_both = pack_loop.src_then(p_done_frag)
  let p_extra_fp = @quote.elab_term(
    @quote.q(
      "(gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) => LENGTH(bins) == 16 && star(arr(val(counts),bins),fp(gs,ms),h)",
    ),
    ctx~,
  )
  let s_end_regs = sregs(d, v6, v7)
  let pack_subst = @list.List([
    (s_end_regs[5], v5),
    (s_end_regs[8], v8),
    (s_end_regs[9], v9),
    (p_extra_fp, fp),
    (post, rp_v),
  ])
  let pack_stage = {
    safe: @equal.conv_rule(beta(), @kernel.inst_rule(pack_subst, pack_both.safe)),
    term: @equal.conv_rule(beta(), @kernel.inst_rule(pack_subst, pack_both.term)),
  }.src_post(
    post,
    seq([
      rw(norm),
      strip(),
      src_exs_term([
        @proofutil.word32(@proofutil.nat(1)),
        weights,
        bins,
        slots,
      ]),
      take_star(),
      arw(star_rules()),
    ]),
  )

  // Connect `valid_slot_st` -> `kraft_core` -> `pack_stage`
  let main_k_fact = src_conjs([
    sbases,
    @quote.elab_term(
      @quote.q("LENGTH(slots) == 16 && enc_initial_codes(ls,d,slots)"),
      ctx~,
    ),
  ])
  let k_frame_fp = @basics.list_mk_abs(
    @list.List([s.gs, s.ms, s.h]),
    src_conjs([
      main_k_fact,
      @quote.elab_term(
        @quote.q(
          "star(enc_code_rest(val(counts),bins,1),star(arr(val(counts)+64,slots),star(arr(val(lens),MAP((x : Num) => (word(x) : Word[32]),ls)),fp(gs,ms))),h)",
        ),
        ctx~,
      ),
    ]),
  )
  let k_subst = @list.List([
    (s_end_regs[5], v5),
    (@quote.elab_term(@quote.q("enc_used(ls)"), ctx~), used_var),
    (@quote.elab_term(@quote.q("count(ls,1)"), ctx~), ones_var),
    (@quote.elab_term(@quote.q("code_space(ls,d)"), ctx~), space_var),
    (k_frame_fp, fp),
    (post, rp_v),
  ])
  let k_focus = seq([
    src_get_fact_q(
      "enc_hist_info",
      [@quote.q("ls"), @quote.q("d"), @quote.q("bins")],
      ctx~,
      tac=arw([]),
    ),
    src_get_fact_q(
      "enc_code_focus",
      [
        @quote.q("val(counts)"),
        @quote.q("bins"),
        @quote.q("1"),
        @quote.q("(word(0) : Word[32])"),
      ],
      ctx~,
      tac=@int.asm_arith_tac,
    ),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("EL(1,bins) == word(count(ls,1))"), ctx~),
      seq([@tactics.first_assum(@tactics.match_mp_tac), @int.arith_tac]),
    ),
  ])
  let k_facts = seq([
    src_get_fact_q("enc_space_i32", [@quote.q("ls"), @quote.q("d")], ctx~),
    @tactics.assume_tac(
      @proofutil.at_q("enc_hist_limit", [@quote.q("ls"), @quote.q("1")], ctx~),
    ),
    @tactics.assume_tac(@proofutil.at_q("enc_used_bound", [@quote.q("ls")], ctx~)),
  ])
  let k_split = [
    thm("arr_split"),
    @logic.arith_q(@quote.q("4*16 == 64")),
    @logic.arith_q(@quote.q("4*1 == 4")),
    @class.thm("ETA_AX"),
  ] + star_rules()
  let code_empty_rule = @simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(
    thm("enc_code_empty"),
  )
  let ok_ret_w = @quote.elab_term(
    @quote.q("wasm_bool(enc_kraft(d,enc_used(ls),count(ls,1),code_space(ls,d),allow))"),
    ctx~,
  )
  let kraft_inst = {
    safe: @kernel.inst_rule(k_subst, kraft_core.safe),
    term: @kernel.inst_rule(k_subst, kraft_core.term),
  }
    .src_returns(
      post,
      seq([
        rw(norm),
        strip(),
        k_focus,
        src_exs_term([ok_ret_w, width_words_tm, bins, slots]),
        take_star(),
        arw([l("LENGTH_MAP"), thm("wasm_bool_zero")] + k_split),
        strip(),
        arw([thm("enc_shape")] + k_split),
        @tactics.match_mp_tac(code_empty_rule),
        @tactics.first_assum(@tactics.match_mp_tac),
        arw([]),
      ]),
    )
    .src_pre(
      s.join(s_end_regs, main_k_fact, smem_h),
      seq([
        rw(norm),
        strip(),
        k_focus,
        k_facts,
        take_star(),
        arw(k_split),
        @int.asm_arith_tac,
      ]),
    )
  let kraft_and_pack = kraft_inst
    .src_then(
      pack_stage.src_pre(
        @logic.triple_l_terms(@kernel.concl(kraft_inst.safe)).2,
        seq([
          rw(norm),
          strip(),
          k_focus,
          src_get_fact_q(
            "enc_cursor_start",
            [@quote.q("ls"), @quote.q("d"), @quote.q("slots")],
            ctx~,
            tac=arw([]),
          ),
          arw([]),
          src_exs_term([
            @proofutil.nat(0),
            width_words_tm,
            slots,
            v6,
            v7,
            zero_w,
            zero_w,
            zero_w,
          ]),
          take_star(),
          arw(
            [
              thm("enc_shape"),
              thm("enc_code_initial"),
              l("LENGTH_MAP"),
              w("WORD_ADD_0"),
              @logic.arith_q(@quote.q("∀ n : Num, n-0 == n")),
              @arith.thm("MULT_CLAUSES"),
            ] + k_split,
          ),
        ]),
      ),
    )
    .src_hide([bins, slots, v6, v7])
    .src_pre(
      valid_slot_st,
      seq([strip(), src_exs_term([bins, slots, v6, v7]), arw([])]),
    )
  let frag = after_slots.src_then(kraft_and_pack)
  close_source_total(
    "deflate_validate_and_assign_codes_source",
    validate_and_assign_codes_func,
    zeros,
    pre,
    post,
    domain_vars,
    args,
    frag,
    code_doc="Inline validate_and_assign_codes from zlib.wasm/raw/deflate/dynamic.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="validate_and_assign_codes verifies depth bounds and the Kraft equality (plus RFC 1951 incomplete-tree exceptions) and assigns bit-reversed canonical Huffman codes.",
  )
}

// ============================================================================
// Kernel 21: emit_dynamic_block
// ============================================================================

///|
fn prove_emit_dynamic_block_source() -> Unit raise {
  let w = @words.thm
  let l = @lists.thm
  let s = src_state_vars()
  let work = src_word_var("work")
  let cmds = src_words_var("cmds")
  let pool = src_words_var("pool")
  let ll = src_nums_var("ll")
  let dl = src_nums_var("dl")
  let headerw = src_words_var("headerw")
  let numhdr = src_num_var("numhdr")
  let wire = src_bytes_var("wire")
  let carry = src_num_var("carry")
  let rembits = src_num_var("rembits")
  let dst = src_word_var("dst")
  let buf = src_bytes_var("buf")
  let v2 = src_word_var("v2")
  let v5 = src_word_var("v5")
  let stop = src_bool_var("stop")
  let prefix = src_bytes_var("prefix")
  let lower = src_num_var("lower")
  let upper = src_num_var("upper")
  let fields = src_fields_var("fields")
  let tail = src_fields_var("tail")
  let m0 = src_word_var("m0")
  let m1 = src_word_var("m1")
  let m4 = src_word_var("m4")
  let m5 = src_word_var("m5")
  let n = src_num_var("n")
  let x = src_num_var("x")
  let idx = src_num_var("idx")
  let j = src_num_var("j")
  let second = src_bool_var("second")
  let prev = src_word_var("prev")
  let ew = src_num_var("ew")
  let ey = src_num_var("ey")
  let width = src_num_var("width")
  let y = src_num_var("y")
  let a_n = src_num_var("a")
  let b_n = src_num_var("b")
  let c_n = src_num_var("c")
  let d_n = src_num_var("d")
  let r = src_num_var("r")
  let rd = src_num_var("rd")
  let t9 = src_word_var("t9")
  let t10 = src_word_var("t10")
  let t11 = src_word_var("t11")
  let t12 = src_word_var("t12")
  let t13 = src_word_var("t13")
  let t14 = src_word_var("t14")
  let t15 = src_word_var("t15")
  let t16 = src_word_var("t16")
  let t17 = src_word_var("t17")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let domain_vars = [
    work, cmds, pool, ll, dl, headerw, numhdr, wire, carry, rembits, dst, buf,
    v2, v5, stop, prefix, lower, upper, fields, m0, m1, m4, m5, fp,
  ]
  let zeros = src_zeros_term(11)
  let ctx = s.args() + domain_vars + [
    args, tail, n, x, idx, j, second, prev, ew, ey, width, y, a_n, b_n, c_n, d_n,
    r, rd, t9, t10, t11, t12, t13, t14, t15, t16, t17,
  ]

  let writer_req_tm = @quote.elab_term(
    @quote.q(
      (
        #|LENGTH(buf) < 2147483648 && val(dst)+LENGTH(buf) <= 4294967296 &&
        #|LENGTH(wire) <= LENGTH(buf) && val(work)+360512 <= 4294967296 &&
        #|LENGTH(cmds)+LENGTH(pool) == 32768 && LENGTH(ll) <= 286 && LENGTH(dl) <= 30 &&
        #|LENGTH(headerw) == 384 && numhdr <= 384
      ),
    ),
    ctx~,
  )
  let req = src_conjs([
    @quote.elab_term(@quote.q("lower < 8 && upper < EXP(2,lower)"), ctx~),
    writer_req_tm,
    @quote.elab_term(
      @quote.q(
        (
          #|(stop && !(rembits == 0) → LENGTH(wire) < LENGTH(buf)) &&
          #|LENGTH(fields) <= 131457 &&
          #|enc_supply(fields,headerw,numhdr,cmds,ll,dl,0,0,false,word(0),0,0) &&
          #|enc_backlog(prefix,lower+3,upper+EXP(2,lower)*((if stop {1} else {0})+4),fields,wire,carry,rembits)
        ),
      ),
      ctx~,
    ),
  ])
  let ctl_cells = (ws : Array[@kernel.Term]) => {
    ws.mapi((ci, w_tm) => @proofutil.cell_term(work, ci * 4, w_tm))
  }
  let tables_tms = [
    @quote.elab_term(@quote.q("arr(val(work)+64,APPEND(cmds,pool))"), ctx~),
    @quote.elab_term(@quote.q("arr(val(work)+329280,enc_book(ll))"), ctx~),
    @quote.elab_term(@quote.q("arr(val(work)+330432,enc_book(dl))"), ctx~),
    @quote.elab_term(@quote.q("arr(val(work)+332352,headerw)"), ctx~),
  ]
  let full_mem_h = (ctl_ws : Array[@kernel.Term], out_p : @kernel.Term) => {
    @kernel.mk_comb(
      @proofutil.stars_term(
        ctl_cells(ctl_ws) + tables_tms + [@proofutil.app("enc_out", [dst, buf, out_p])],
        @proofutil.frame_term(fp, s.gs, s.ms),
      ),
      s.h,
    )
  }
  let old_ctl = [
    m0,
    m1,
    @proofutil.word32(upper),
    @proofutil.word32(lower),
    m4,
    m5,
  ]
  let new_ctl = [
    @quote.elab_term(@quote.q("word_add(m0,v2)"), ctx~),
    @quote.elab_term(@quote.q("word_add(m1,v5)"), ctx~),
    @quote.elab_term(@quote.q("(word(if stop {0} else {carry}) : Word[32])"), ctx~),
    @quote.elab_term(@quote.q("(word(if stop {0} else {rembits}) : Word[32])"), ctx~),
    @quote.elab_term(@quote.q("(word(LENGTH(cmds)) : Word[32])"), ctx~),
    @proofutil.word32(@proofutil.nat(2)),
  ]
  let out_final = @quote.elab_term(
    @quote.q(
      "if stop && !(rembits == 0) { APPEND(wire,[(word(carry) : Word[8])]) } else { wire }",
    ),
    ctx~,
  )
  let pre = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @basics.mk_eq(s.lc, @proofutil.app("APPEND", [args, zeros])),
      @quote.elab_term(
        @quote.q(
          "args == [V_num(ConstInt32(work)),V_num(ConstInt32(word(LENGTH(cmds)))),V_num(ConstInt32(v2)),V_num(ConstInt32(word(numhdr))),V_num(ConstInt32(word_add(dst,word(LENGTH(prefix))))),V_num(ConstInt32(v5)),V_num(ConstInt32(wasm_bool(stop)))]",
        ),
        ctx~,
      ),
      req,
      full_mem_h(old_ctl, prefix),
    ]),
  )
  let post = s.bind(
    src_conjs([
      @quote.elab_term(@quote.q("vs == [V_num(ConstInt32(v5))]"), ctx~),
      full_mem_h(new_ctl, out_final),
    ]),
  )

  let zero_w = @proofutil.word32(@proofutil.nat(0))
  let ops = @basics.dest_list(emit_dynamic_block_func.code_term()).to_array()
  let outer_blk = @basics.dest_list(@kernel.rand(ops[16])).to_array()
  let outer_ops = @basics.dest_list(@kernel.rand(outer_blk[0])).to_array()
  let drain_blk = @basics.dest_list(@kernel.rand(outer_ops[0])).to_array()
  let drain_ops = @basics.dest_list(@kernel.rand(drain_blk[0])).to_array()
  let sel_ops = @basics.dest_list(@kernel.rand(outer_ops[1])).to_array()
  let inner_sel = @basics.dest_list(@kernel.rand(sel_ops[2])).to_array()
  let dist_ops = @basics.dest_list(
    @basics.strip_comb(inner_sel[5]).1.to_array()[1],
  ).to_array()

  // Source local layout for `emit_dynamic_block_func` (7 params + 11 locals = 18):
  // 0:work, 1:word(LENGTH(cmds)), 2:v2, 3:word(numhdr), 4:dst+pos, 5:v5, 6:wasm_bool(stop)
  // 7:$hold(word(x)), 8:$nb(word(n)), 9:$h(word(idx)), 10:$i(word(j)), 11:$tok(prev),
  // 12:$s(t12), 13:$v(t13), 14:$k(t14), 15:$extra(t15), 16:$width(word(ew)), 17:$dist(wasm_bool(second))
  let wmem_h = (out_p : @kernel.Term) => {
    @kernel.mk_comb(
      @proofutil.stars_term(
        tables_tms + [@proofutil.app("enc_out", [dst, buf, out_p])],
        @proofutil.frame_term(fp, s.gs, s.ms),
      ),
      s.h,
    )
  }
  let mk_wregs = (
    out_p : @kernel.Term,
    hold_w : @kernel.Term,
    nb_w : @kernel.Term,
    h_w : @kernel.Term,
    i_w : @kernel.Term,
    tok_w : @kernel.Term,
    s_w : @kernel.Term,
    v_w : @kernel.Term,
    k_w : @kernel.Term,
    ext_w : @kernel.Term,
    wid_w : @kernel.Term,
    dist_w : @kernel.Term,
  ) => {
    [
      work,
      @quote.elab_term(@quote.q("(word(LENGTH(cmds)) : Word[32])"), ctx~),
      v2,
      @proofutil.word32(numhdr),
      @proofutil.app(
        "word_add",
        [dst, @proofutil.word32(@proofutil.app("LENGTH", [out_p]))],
      ),
      v5,
      @proofutil.app("wasm_bool", [stop]),
      hold_w,
      nb_w,
      h_w,
      i_w,
      tok_w,
      s_w,
      v_w,
      k_w,
      ext_w,
      wid_w,
      dist_w,
    ]
  }
  let std_wregs = () => {
    mk_wregs(
      prefix,
      @proofutil.word32(x),
      @proofutil.word32(n),
      @proofutil.word32(idx),
      @proofutil.word32(j),
      prev,
      t12,
      t13,
      t14,
      t15,
      @proofutil.word32(ew),
      @proofutil.app("wasm_bool", [second]),
    )
  }
  let whold = src_conjs([
    writer_req_tm,
    @quote.elab_term(
      @quote.q(
        (
          #|n <= 25 && x < EXP(2,n) &&
          #|enc_backlog(prefix,n,x,fields,wire,carry,rembits) &&
          #|enc_supply(fields,headerw,numhdr,cmds,ll,dl,idx,j,second,prev,ew,ey) &&
          #|(!(ew == 0) → t15 == word(ey))
        ),
      ),
      ctx~,
    ),
  ])
  let whidden = [
    prefix, n, x, fields, idx, j, second, prev, ew, ey, t12, t13, t14, t15,
  ]
  let wstate = (cond_tm : @kernel.Term) => {
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          whidden,
          src_conjs([
            whold,
            cond_tm,
            @basics.mk_eq(s.lc, @proofutil.values_term(std_wregs())),
            wmem_h(prefix),
          ]),
        ),
      ]),
    )
  }
  let wdone_temps = [t9, t10, t11, t12, t13, t14, t15, t16, t17]
  let wdone = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        wdone_temps,
        src_conjs([
          writer_req_tm,
          @quote.elab_term(@quote.q("rembits < 8 && carry < EXP(2,rembits)"), ctx~),
          @basics.mk_eq(
            s.lc,
            @proofutil.values_term(
              mk_wregs(
                wire,
                @proofutil.word32(carry),
                @proofutil.word32(rembits),
                t9,
                t10,
                t11,
                t12,
                t13,
                t14,
                t15,
                t16,
                t17,
              ),
            ),
          ),
          wmem_h(wire),
        ]),
      ),
    ]),
  )
  let wdec = wstate(@quote.elab_term(@quote.q("LENGTH(fields) < r"), ctx~))
  let wready = wstate(
    @quote.elab_term(@quote.q("n < 8 && LENGTH(fields) == r"), ctx~),
  )
  let wcore = [
    work, cmds, pool, ll, dl, headerw, numhdr, wire, carry, rembits, dst, buf,
    v2, v5, stop, fp,
  ]
  let rp_w = src_assertion("rp")
  let outer_wlabs = [wdec, wdone, rp_w]

  // 1. Inner byte-drain loop (`outer_ops[0]` = `Block([Loop(drain_ops)])`)
  let drain_req = src_conjs([
    whold,
    @quote.elab_term(@quote.q("LENGTH(fields) == r"), ctx~),
  ])
  let dstate = (cond_tm : @kernel.Term) => {
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        src_exs(
          [prefix, n, x],
          src_conjs([
            drain_req,
            cond_tm,
            @basics.mk_eq(s.lc, @proofutil.values_term(std_wregs())),
            wmem_h(prefix),
          ]),
        ),
      ]),
    )
  }
  let d_drained = dstate(@quote.elab_term(@quote.q("n < 8"), ctx~))
  let d_dec = dstate(@quote.elab_term(@quote.q("DIV(n,8) < rd"), ctx~))
  let d_labs = [d_dec, d_drained] + outer_wlabs
  let div8 = (q_tm : @quote.Quote) => {
    @tactics.mp_tac(
      @bool.ispecl(
        @list.List([
          @quote.elab_term(q_tm, ctx~),
          @proofutil.nat(8),
        ]),
        @arith.thm("DIVISION"),
      ),
    )
  }
  let d_test = seq([both([thm("val_ult"), thm("wasm_bool_zero")]), val_words_tac()])
  let d_active_fact = src_conjs([
    drain_req,
    @quote.elab_term(@quote.q("DIV(n,8) == rd && 8 <= n"), ctx~),
  ])
  let dr0 = src_fragment(
    "src_emit_drain_exit",
    wcore + [r, rd, fields, idx, j, second, prev, ew, ey, t12, t13, t14, t15, prefix, n, x],
    rp_w,
    s.join(
      std_wregs(),
      src_conjs([
        drain_req,
        @quote.elab_term(@quote.q("DIV(n,8) == rd"), ctx~),
      ]),
      wmem_h(prefix),
    ),
    drain_ops[:4].to_owned(),
    s.join(std_wregs(), d_active_fact, wmem_h(prefix)),
    d_labs,
    [
      seq([d_test, src_exs_term([prefix, n, x]), arw([])]),
      seq([d_test, arw([]), @int.asm_arith_tac]),
    ],
  )
  let d_step_tac = seq([
    src_get_fact_q(
      "enc_backlog_drain",
      [
        @quote.q("prefix"),
        @quote.q("n"),
        @quote.q("x"),
        @quote.q("fields"),
        @quote.q("wire"),
        @quote.q("carry"),
        @quote.q("rembits"),
      ],
      ctx~,
      tac=seq([arw([]), @int.asm_arith_tac]),
    ),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("DIV(n-8,8) < DIV(n,8)"), ctx~),
      seq([div8(@quote.q("n")), div8(@quote.q("n-8")), @int.asm_arith_tac]),
    ),
  ])
  let dr1 = src_fragment(
    "src_emit_drain_step",
    wcore + [r, rd, fields, idx, j, second, prev, ew, ey, t12, t13, t14, t15, prefix, n, x],
    rp_w,
    s.join(std_wregs(), d_active_fact, wmem_h(prefix)),
    drain_ops[4:].to_owned(),
    d_drained,
    d_labs,
    [
      seq([
        d_step_tac,
        src_get_fact_q("enc_dest", [@quote.q("dst"), @quote.q("LENGTH(prefix)")], ctx~),
        arw([]),
        @int.asm_arith_tac,
      ]),
      seq([
        d_step_tac,
        src_get_fact_q(
          "enc_drain_i32",
          [@quote.q("n"), @quote.q("x")],
          ctx~,
          tac=seq([arw([]), @int.asm_arith_tac]),
        ),
        src_get_fact_q("enc_sub", [@quote.q("n"), @quote.q("8")], ctx~),
        src_exs_term([
          @quote.elab_term(@quote.q("APPEND(prefix,[(word(x) : Word[8])])"), ctx~),
          @quote.elab_term(@quote.q("n-8"), ctx~),
          @quote.elab_term(@quote.q("DIV(x,256)"), ctx~),
        ]),
        take_star(),
        arw(
          [
            @equal.gsym(w("WORD_ADD_ASSOC")),
            @equal.gsym(w("WORD_ADD")),
            l("LENGTH_APPEND"),
            l("LENGTH"),
            @logic.arith_q(@quote.q("SUC(0) == 1")),
          ] + star_rules(),
        ),
        @tactics.try_tac(seq([@tactics.disch_tac, arw([])])),
        div8(@quote.q("n")),
        div8(@quote.q("n-8")),
        @int.asm_arith_tac,
      ]),
    ],
    rules=["src_put_4"] + @logic.step_rules,
  )
  let dproj = seq([
    strip(),
    arw([]),
    src_exs_term([@quote.elab_term(@quote.q("DIV(n,8)"), ctx~)]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        seq([div8(@quote.q("n")), @int.asm_arith_tac]),
        seq([src_exs_term([prefix, n, x]), arw([])]),
      ]),
    ),
  ])
  let drain_stage = dr0
    .src_then(dr1)
    .src_hide([prefix, n, x])
    .src_ranked(
      "src_emit_drain_loop",
      rd,
      @proofutil.nat(3),
      dstate(@quote.elab_term(@quote.q("true"))),
      dproj,
      dproj,
    )
    .src_block()

  // 2. Field selector (`outer_ops[1]` = `Block(sel_ops)`) + append (`outer_ops[2:]`)
  let wr_rules = [
    "src_write_command",
    "src_write_ll",
    "src_write_dist",
    "src_write_header",
    "enc_select",
  ] + @logic.step_rules
  let add_sym = @equal.gsym(w("WORD_ADD"))
  let pair_rws = [@pair.thm("FST"), @pair.thm("SND")]
  let comp_rws = [
    thm("val_ugt"),
    thm("val_ult"),
    thm("val_uge"),
    thm("zand_bool"),
    thm("wasm_bool_zero"),
  ]

  // States inside `Block(sel_ops)`:
  // `sel_unpacked_done`: exits `Block(sel_ops)` with `k` (`word(width)`) in local 14 and `v` (`word(y)`) in local 13!
  let sel_fact_base = src_conjs([
    writer_req_tm,
    @quote.elab_term(
      @quote.q(
        (
          #|n < 8 && x < EXP(2,n) &&
          #|enc_backlog(prefix,n,x,fields,wire,carry,rembits) &&
          #|LENGTH(fields) == r && fields == CONS((width,y),tail) &&
          #|width <= 15 && y < EXP(2,width)
        ),
      ),
      ctx~,
    ),
  ])
  let sel_tail_supply = @quote.elab_term(
    @quote.q(
      "enc_supply(tail,headerw,numhdr,cmds,ll,dl,idx,j,second,prev,ew,ey) && (!(ew == 0) → t15 == word(ey))",
    ),
    ctx~,
  )
  let sel_unpacked = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [idx, j, second, prev, ew, ey, width, y, tail, t12, t15],
        src_conjs([
          sel_fact_base,
          sel_tail_supply,
          @basics.mk_eq(
            s.lc,
            @proofutil.values_term(
              mk_wregs(
                prefix,
                @proofutil.word32(x),
                @proofutil.word32(n),
                @proofutil.word32(idx),
                @proofutil.word32(j),
                prev,
                t12,
                @proofutil.word32(y),
                @proofutil.word32(width),
                t15,
                @proofutil.word32(ew),
                @proofutil.app("wasm_bool", [second]),
              ),
            ),
          ),
          wmem_h(prefix),
        ]),
      ),
    ]),
  )
  let sel_packed_cell = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [idx, j, second, prev, ew, ey, width, y, tail, t12, t14, t15],
        src_conjs([
          sel_fact_base,
          sel_tail_supply,
          @basics.mk_eq(
            s.lc,
            @proofutil.values_term(
              mk_wregs(
                prefix,
                @proofutil.word32(x),
                @proofutil.word32(n),
                @proofutil.word32(idx),
                @proofutil.word32(j),
                prev,
                t12,
                @quote.elab_term(@quote.q("(word(width+256*y) : Word[32])"), ctx~),
                t14,
                t15,
                @proofutil.word32(ew),
                @proofutil.app("wasm_bool", [second]),
              ),
            ),
          ),
          wmem_h(prefix),
        ]),
      ),
    ]),
  )

  let hold_ready_fact = src_conjs([
    whold,
    @quote.elab_term(@quote.q("n < 8 && LENGTH(fields) == r"), ctx~),
  ])
  let idle_wregs = () => {
    mk_wregs(
      prefix,
      @proofutil.word32(x),
      @proofutil.word32(n),
      @proofutil.word32(idx),
      @proofutil.word32(j),
      prev,
      t12,
      t13,
      t14,
      t15,
      zero_w,
      @proofutil.app("wasm_bool", [second]),
    )
  }
  let idle_fact = (extra_q : @quote.Quote) => {
    src_conjs([
      writer_req_tm,
      @quote.elab_term(
        @quote.q(
          (
            #|n < 8 && x < EXP(2,n) &&
            #|enc_backlog(prefix,n,x,fields,wire,carry,rembits) &&
            #|enc_supply(fields,headerw,numhdr,cmds,ll,dl,idx,j,second,prev,0,ey) &&
            #|LENGTH(fields) == r
          ),
        ),
        ctx~,
      ),
      @quote.elab_term(extra_q, ctx~),
    ])
  }

  let supply_args_q = [
    @quote.q("fields"),
    @quote.q("headerw"),
    @quote.q("numhdr"),
    @quote.q("cmds"),
    @quote.q("ll"),
    @quote.q("dl"),
    @quote.q("idx"),
    @quote.q("j"),
    @quote.q("second"),
    @quote.q("prev"),
    @quote.q("ew"),
    @quote.q("ey"),
  ]
  let still_args_q = [
    @quote.q("fields"),
    @quote.q("headerw"),
    @quote.q("numhdr"),
    @quote.q("cmds"),
    @quote.q("ll"),
    @quote.q("dl"),
    @quote.q("idx"),
    @quote.q("j"),
    @quote.q("second"),
    @quote.q("prev"),
    @quote.q("0"),
    @quote.q("ey"),
  ]
  let gate_tac = seq([
    src_get_fact_q("enc_supply_cursor", supply_args_q, ctx~, tac=arw([])),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@equal.gsym(w("VAL_EQ"))]))),
    val_words_tac(),
  ])
  let check_tac = seq([
    src_get_fact_q("enc_supply_cursor", still_args_q, ctx~, tac=arw([])),
    both(comp_rws),
    val_words_tac(),
  ])

  let sel_labs = [sel_unpacked] + outer_wlabs
  let inner_sel_labs = [sel_packed_cell] + sel_labs

  // `sel_ops[:2]`: pending extra bits (`ew != 0`)
  let s_extra = src_fragment(
    "src_emit_sel_extra",
    wcore + [r] + whidden,
    rp_w,
    s.join(std_wregs(), hold_ready_fact, wmem_h(prefix)),
    sel_ops[:2].to_owned(),
    s.join(idle_wregs(), idle_fact(@quote.q("true")), wmem_h(prefix)),
    sel_labs,
    [
      seq([
        gate_tac,
        src_get_fact_q("enc_supply_extra", supply_args_q, ctx~, tac=arw([])),
        src_exs_term([
          idx,
          j,
          second,
          prev,
          @proofutil.nat(0),
          @proofutil.nat(0),
          width,
          y,
          tail,
          t12,
          t15,
        ]),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("width == ew && y == ey"), ctx~),
          @meson.asm_meson_tac(ths([@pair.thm("PAIR_EQ")])),
        ),
        both([w("VAL_EQ")]),
        asimp([]),
      ]),
      seq([gate_tac, arw([])]),
    ],
  )

  // `inner_sel[:4]`: header field (`idx < numhdr`)
  let s_hdr = src_fragment(
    "src_emit_sel_hdr",
    wcore + [r, prefix, n, x, fields, idx, j, second, prev, ey, t12, t13, t14, t15],
    rp_w,
    s.join(idle_wregs(), idle_fact(@quote.q("true")), wmem_h(prefix)),
    inner_sel[:4].to_owned(),
    s.join(idle_wregs(), idle_fact(@quote.q("!(idx < numhdr)")), wmem_h(prefix)),
    inner_sel_labs,
    [
      seq([check_tac, @int.asm_arith_tac]),
      seq([
        check_tac,
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("idx < numhdr"), ctx~),
          @int.asm_arith_tac,
        ),
        src_get_fact_q("enc_supply_header", still_args_q, ctx~, tac=arw([])),
        src_exs_term([
          @quote.elab_term(@quote.q("idx+1"), ctx~),
          j,
          second,
          prev,
          @proofutil.nat(0),
          @proofutil.nat(0),
          width,
          y,
          tail,
          t12,
          t14,
          t15,
        ]),
        both(pair_rws),
        arw([add_sym]),
      ]),
      seq([check_tac, arw([])]),
    ],
    rules=wr_rules,
  )

  // `inner_sel[4:6]`: latched distance pass (`second == true`)
  let dist_in_fact = idle_fact(@quote.q("!(idx < numhdr) && second"))
  let packed_tok_tm = @quote.elab_term(
    @quote.q("enc_pack_token(a,b,c,d)"),
    ctx~,
  )
  let dist_mid_state = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [width, y, tail, a_n, b_n, c_n, d_n],
        src_conjs([
          sel_fact_base,
          @quote.elab_term(
            @quote.q(
              (
                #|a <= 285 && b < 32 && c < 30 && d < 8192 &&
                #|prev == enc_pack_token(a,b,c,d) && c < LENGTH(dl) &&
                #|EL(c,enc_book(dl)) == word(width+256*y) &&
                #|enc_supply(tail,headerw,numhdr,cmds,ll,dl,idx,j,false,enc_pack_token(a,b,c,d),enc_dbits(c),d)
              ),
            ),
            ctx~,
          ),
          @basics.mk_eq(
            s.lc,
            @proofutil.values_term(
              mk_wregs(
                prefix,
                @proofutil.word32(x),
                @proofutil.word32(n),
                @proofutil.word32(idx),
                @proofutil.word32(j),
                prev,
                @proofutil.word32(c_n),
                @quote.elab_term(@quote.q("(word(width+256*y) : Word[32])"), ctx~),
                t14,
                @proofutil.word32(d_n),
                @quote.elab_term(@quote.q("(word(enc_dbits(c)) : Word[32])"), ctx~),
                @proofutil.app("wasm_bool", [second]),
              ),
            ),
          ),
          wmem_h(prefix),
        ]),
      ),
    ]),
  )
  let take_tok_tac = seq([
    src_get_fact_q(
      "enc_unpack_token",
      [@quote.q("a"), @quote.q("b"), @quote.q("c"), @quote.q("d")],
      ctx~,
    ),
    both([9, 14, 19].map(sh => thm("enc_ushr_const_\{sh}"))),
    @logic.use_eqs(t => {
      @basics.is_eq(t) &&
      (@logic.head_name(@equal.rhs(t)) catch { _ => "" }) == "word" &&
      ["word_and", "word_ushr"].contains(
        @logic.head_name(@equal.lhs(t)) catch { _ => "" },
      ) &&
      ["enc_pack_token", "word_ushr"].contains(
        @logic.head_name(@kernel.rand(@kernel.rator(@equal.lhs(t)))) catch {
          _ => ""
        },
      )
    }),
    arw([]),
    val_words_tac(),
  ])
  let dist_open_tac = seq([
    src_get_fact_q("enc_supply_distance", still_args_q, ctx~, tac=arw([])),
    @logic.subst_only("prev"),
    take_tok_tac,
  ])
  let dist_post_st = s.join(
    idle_wregs(),
    idle_fact(@quote.q("!(idx < numhdr) && !second")),
    wmem_h(prefix),
  )
  let dist_0 = src_fragment(
    "src_emit_dist0",
    wcore + [r, prefix, n, x, fields, idx, j, second, prev, ey, t12, t13, t14, t15],
    rp_w,
    s.join(idle_wregs(), dist_in_fact, wmem_h(prefix)),
    dist_ops[:21].to_owned(),
    dist_mid_state,
    [dist_post_st] + inner_sel_labs,
    [
      seq([dist_open_tac, arw([]), @int.asm_arith_tac]),
      seq([
        dist_open_tac,
        both(comp_rws),
        val_words_tac(),
        src_get_fact_q(
          "enc_sub",
          [@quote.q("c"), @quote.q("2")],
          ctx~,
          tac=@int.asm_arith_tac,
        ),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("DIV(c-2,2) == DIV(c,2)-1"), ctx~),
          @int.asm_arith_tac,
        ),
        src_exs_term([width, y, tail, a_n, b_n, c_n, d_n]),
        both(
          pair_rws +
          [thm("enc_dbits"), thm("enc_ushr_const_1"), w("word_ushr")],
        ),
        arw([]),
        val_words_tac(),
        calc(),
        arw([]),
      ]),
      seq([
        dist_open_tac,
        both(comp_rws),
        val_words_tac(),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("enc_dbits(c) == 0"), ctx~),
          seq([arw([thm("enc_dbits")]), @int.asm_arith_tac]),
        ),
        src_exs_term([width, y, tail, a_n, b_n, c_n, d_n]),
        both(pair_rws),
        arw([]),
      ]),
    ],
    rules=wr_rules,
  )
  let dist_1 = src_fragment(
    "src_emit_dist1",
    wcore + [r, prefix, n, x, fields, idx, j, second, prev, t14],
    rp_w,
    dist_mid_state,
    dist_ops[21:].to_owned(),
    dist_post_st,
    [dist_post_st] + inner_sel_labs,
    [
      seq([
        src_exs_term([
          idx,
          j,
          @quote.elab_term(@quote.q("false")),
          packed_tok_tm,
          @quote.elab_term(@quote.q("enc_dbits(c)"), ctx~),
          d_n,
          width,
          y,
          tail,
          @proofutil.word32(c_n),
          t14,
          @proofutil.word32(d_n),
        ]),
        both([l("LENGTH")]),
        arw([@wasm.thm("wasm_bool")]),
      ]),
    ],
  )
  let dist_yes = dist_0.src_then(dist_1)
  let dist_test_frag = src_fragment(
    "src_emit_dist_flag",
    wcore + [r, prefix, n, x, fields, idx, j, second, prev, ey, t12, t13, t14, t15],
    rp_w,
    s.join(idle_wregs(), idle_fact(@quote.q("!(idx < numhdr)")), wmem_h(prefix)),
    [inner_sel[4]],
    s.join_stack(
      [@proofutil.app("wasm_bool", [second])],
      idle_wregs(),
      idle_fact(@quote.q("!(idx < numhdr)")),
      wmem_h(prefix),
    ),
    inner_sel_labs,
    [],
  )
  let s_dist = dist_test_frag.src_then(
    src_guarded_if(
      dist_yes,
      dist_yes.src_skip(),
      s.exact_st(idle_wregs(), idle_fact(@quote.q("!(idx < numhdr)")), wmem_h(prefix)),
      @proofutil.app("wasm_bool", [second]),
      seq([both([thm("st"), thm("wasm_bool_zero")]), src_enter(), arw([])]),
      seq([both([thm("st"), thm("wasm_bool_zero")]), src_enter(), arw([])]),
    ).src_pre(
      s.join_stack(
        [@proofutil.app("wasm_bool", [second])],
        idle_wregs(),
        idle_fact(@quote.q("!(idx < numhdr)")),
        wmem_h(prefix),
      ),
      seq([rw([thm("st"), l("APPEND")]), src_enter(), arw([])]),
    ),
  )

  // `inner_sel[6:16]` and `inner_sel[16:]`: command token load & lit/len field
  let tok_loaded_st = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      src_exs(
        [width, y, tail, a_n, b_n, c_n, d_n],
        src_conjs([
          sel_fact_base,
          @quote.elab_term(
            @quote.q(
              (
                #|a <= 285 && b < 32 && c < 30 && d < 8192 &&
                #|j <= LENGTH(cmds) && a < LENGTH(ll) &&
                #|EL(a,enc_book(ll)) == word(width+256*y) &&
                #|enc_supply(tail,headerw,numhdr,cmds,ll,dl,idx,j+1,a > 256,enc_pack_token(a,b,c,d),enc_lbits(a),b)
              ),
            ),
            ctx~,
          ),
          @basics.mk_eq(
            s.lc,
            @proofutil.values_term(
              mk_wregs(
                prefix,
                @proofutil.word32(x),
                @proofutil.word32(n),
                @proofutil.word32(idx),
                @proofutil.word32(j),
                packed_tok_tm,
                t12,
                t13,
                t14,
                t15,
                zero_w,
                zero_w,
              ),
            ),
          ),
          wmem_h(prefix),
        ]),
      ),
    ]),
  )
  let ar_tac = seq([arw([]), @int.asm_arith_tac])
  let cmd_vc = (is_eob : Bool) => {
    seq([
      check_tac,
      @proofutil.have_tm(
        @quote.elab_term(@quote.q("j <= LENGTH(cmds)"), ctx~),
        @int.asm_arith_tac,
      ),
      src_get_fact_q("enc_supply_symbol", still_args_q, ctx~, tac=arw([])),
      src_exs_term([width, y, tail, a_n, b_n, c_n, d_n]),
      @proofutil.have_tm(
        if is_eob {
          @quote.elab_term(@quote.q("j == LENGTH(cmds)"), ctx~)
        } else {
          @quote.elab_term(@quote.q("!(j == LENGTH(cmds))"), ctx~)
        },
        @int.asm_arith_tac,
      ),
      @tactics.pop_assum(t => both([t] + pair_rws)),
      val_words_tac(),
      arw([@wasm.thm("wasm_bool")]),
    ])
  }
  let t0 = src_fragment(
    "src_emit_tok_fetch",
    wcore + [r, prefix, n, x, fields, idx, j, second, prev, ey, t12, t13, t14, t15],
    rp_w,
    s.join(idle_wregs(), idle_fact(@quote.q("!(idx < numhdr) && !second")), wmem_h(prefix)),
    inner_sel[6:16].to_owned(),
    tok_loaded_st,
    inner_sel_labs,
    [
      seq([
        check_tac,
        src_get_fact_q("enc_supply_nil", still_args_q, ctx~, tac=ar_tac),
        src_get_fact_q(
          "enc_backlog_end",
          [
            @quote.q("prefix"),
            @quote.q("n"),
            @quote.q("x"),
            @quote.q("fields"),
            @quote.q("wire"),
            @quote.q("carry"),
            @quote.q("rembits"),
          ],
          ctx~,
          tac=arw([]),
        ),
        @logic.subst_only("prefix"),
        @logic.subst_only("n"),
        @logic.subst_only("x"),
        src_exs_term([
          @proofutil.word32(idx),
          @proofutil.word32(j),
          prev,
          t12,
          t13,
          t14,
          t15,
          zero_w,
          @proofutil.app("wasm_bool", [second]),
        ]),
        arw([]),
      ]),
      seq([check_tac, @int.asm_arith_tac]),
      cmd_vc(false),
      cmd_vc(true),
    ],
    rules=wr_rules,
  )
  let sym_vc = (is_long : Bool) => {
    seq([
      take_tok_tac,
      @logic.use_eqs(t => {
        @basics.is_eq(t) &&
        (@logic.head_name(@equal.lhs(t)) catch { _ => "" }) == "word_and" &&
        (@logic.head_name(@kernel.rand(@equal.lhs(t))) catch { _ => "" }) == "word"
      }),
      both(comp_rws + [l("LENGTH")]),
      val_words_tac(),
      if is_long {
        seq([
          src_get_fact_q(
            "enc_write_length",
            [@quote.q("a")],
            ctx~,
            tac=@int.asm_arith_tac,
          ),
          src_exs_term([
            idx,
            @quote.elab_term(@quote.q("j+1"), ctx~),
            @quote.elab_term(@quote.q("a > 256"), ctx~),
            packed_tok_tm,
            @quote.elab_term(@quote.q("enc_lbits(a)"), ctx~),
            b_n,
            width,
            y,
            tail,
            @proofutil.word32(a_n),
            t14,
            @proofutil.word32(b_n),
          ]),
          val_words_tac(),
          arw([add_sym]),
        ])
      } else {
        seq([
          @proofutil.have_tm(
            @quote.elab_term(@quote.q("enc_lbits(a) == 0"), ctx~),
            arw([thm("src_enc_lbits")]),
          ),
          src_exs_term([
            idx,
            @quote.elab_term(@quote.q("j+1"), ctx~),
            @quote.elab_term(@quote.q("a > 256"), ctx~),
            packed_tok_tm,
            @proofutil.nat(0),
            b_n,
            width,
            y,
            tail,
            @proofutil.word32(a_n),
            t14,
            t15,
          ]),
          @tactics.pop_assum(t => both([t])),
          val_words_tac(),
          arw([add_sym]),
        ])
      },
    ])
  }
  let t1 = src_fragment(
    "src_emit_tok_lit",
    wcore + [r, prefix, n, x, fields, idx, j, t12, t13, t14, t15],
    rp_w,
    tok_loaded_st,
    inner_sel[16:].to_owned(),
    sel_packed_cell,
    inner_sel_labs,
    [
      seq([take_tok_tac, arw([]), @int.asm_arith_tac]),
      sym_vc(true),
      sym_vc(false),
    ],
    rules=wr_rules,
  )
  let inner_sel_blk = s_hdr
    .src_then(s_dist)
    .src_then(t0)
    .src_then(t1)
    .src_block()

  let s_unpack = src_fragment(
    "src_emit_sel_unpack",
    wcore + [r, prefix, n, x, fields],
    rp_w,
    sel_packed_cell,
    sel_ops[3:].to_owned(),
    sel_unpacked,
    sel_labs,
    [
      seq([
        src_get_fact_q(
          "enc_cell_unpack",
          [@quote.q("width"), @quote.q("y")],
          ctx~,
          tac=arw([]),
        ),
        src_exs_term([
          idx, j, second, prev, ew, ey, width, y, tail, t12, t15,
        ]),
        both([l("LENGTH")]),
        arw([]),
      ]),
    ],
  )
  let sel_blk = s_extra.src_then(inner_sel_blk).src_then(s_unpack).src_block()

  let s_append = src_fragment(
    "src_emit_append",
    wcore + [r, prefix, n, x, fields],
    rp_w,
    sel_unpacked,
    outer_ops[2:].to_owned(),
    wdone,
    outer_wlabs,
    [
      seq([
        src_get_fact_q(
          "enc_append_i32",
          [@quote.q("n"), @quote.q("width"), @quote.q("x"), @quote.q("y")],
          ctx~,
          tac=ar_tac,
        ),
        src_get_fact_q(
          "append_bits_bound",
          [@quote.q("n"), @quote.q("width"), @quote.q("x"), @quote.q("y")],
          ctx~,
          tac=ar_tac,
        ),
        src_exs_term([
          prefix,
          @quote.elab_term(@quote.q("n+width"), ctx~),
          @quote.elab_term(@quote.q("x+EXP(2,n)*y"), ctx~),
          tail,
          idx,
          j,
          second,
          prev,
          ew,
          ey,
          t12,
          @proofutil.word32(y),
          @proofutil.word32(width),
          t15,
        ]),
        both([
          thm("enc_backlog_push"),
          thm("append_bits"),
          @pair.thm("FST"),
          add_sym,
          l("LENGTH"),
        ]),
        arw([]),
        @int.asm_arith_tac,
      ]),
    ],
  )

  let sel_and_append = sel_blk
    .src_then(s_append)
    .src_hide(whidden)
    .src_pre(wready, seq([strip(), src_exs_term(whidden), arw([])]))
  let drain_wrapped = drain_stage
    .src_post(
      wready,
      seq([strip(), src_exs_term(whidden), arw([])]),
    )
    .src_hide([fields, idx, j, second, prev, ew, ey, t12, t13, t14, t15])
    .src_pre(
      wstate(@quote.elab_term(@quote.q("LENGTH(fields) == r"), ctx~)),
      seq([
        strip(),
        src_exs_term([
          fields, idx, j, second, prev, ew, ey, t12, t13, t14, t15, prefix, n, x,
        ]),
        arw([]),
      ]),
    )
  let wproj = seq([
    strip(),
    arw([]),
    src_exs_term([@quote.elab_term(@quote.q("LENGTH(fields)"), ctx~)]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([src_exs_term(whidden), arw([])]),
      ]),
    ),
  ])
  let output_loop0 = drain_wrapped
    .src_then(sel_and_append)
    .src_ranked(
      "src_emit_output_loop",
      r,
      @proofutil.nat(131457),
      wstate(@quote.elab_term(@quote.q("LENGTH(fields) <= 131457"), ctx~)),
      wproj,
      wproj,
    )
    .src_block()

  // 3. Entry `ops[:16]`, output loop `ops[16]`, final flush `ops[17:23]`, commit `ops[23:]`
  let norm = build_call_rules()
  let first_hold_tm = @quote.elab_term(
    @quote.q("upper+EXP(2,lower)*((if stop {1} else {0})+4)"),
    ctx~,
  )
  let first_nb_tm = @quote.elab_term(@quote.q("lower+3"), ctx~)
  let after_btype = s.join(
    mk_wregs(
      prefix,
      @proofutil.word32(first_hold_tm),
      @proofutil.word32(first_nb_tm),
      zero_w,
      zero_w,
      zero_w,
      zero_w,
      zero_w,
      zero_w,
      zero_w,
      zero_w,
      zero_w,
    ),
    src_conjs([
      req,
      @quote.elab_term(
        @quote.q(
          "upper+EXP(2,lower)*((if stop {1} else {0})+4) < EXP(2,lower+3) && lower+3 <= 10",
        ),
        ctx~,
      ),
    ]),
    full_mem_h(old_ctl, prefix),
  )
  let add4_comm = @tactics.prove(
    @quote.elab_term(
      @quote.q(
        "word_add(word(4),wasm_bool(stop)) == word((if stop {1} else {0})+4)",
      ),
      ctx~,
    ),
    seq([
      @class.bool_cases_tac(stop),
      rw([@wasm.thm("wasm_bool")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      calc(),
      rw([]),
    ]),
  )
  let btype_frag = src_fragment(
    "src_emit_btype",
    domain_vars + [args],
    post,
    pre,
    ops[:16].to_owned(),
    after_btype,
    [post],
    [
      seq([
        arw([l("APPEND")]),
        both([add4_comm]),
        @proofutil.have_tm(
          @quote.elab_term(
            @quote.q("(if stop {1} else {0})+4 < EXP(2,3)"),
            ctx~,
          ),
          seq([@class.bool_cases_tac(stop), rw([]), calc(), @int.arith_tac]),
        ),
        src_get_fact_q(
          "enc_append_i32",
          [
            @quote.q("lower"),
            @quote.q("3"),
            @quote.q("upper"),
            @quote.q("(if stop {1} else {0})+4"),
          ],
          ctx~,
          tac=seq([arw([]), @int.asm_arith_tac]),
        ),
        @proofutil.have_tm(
          @quote.elab_term(
            @quote.q(
              "upper+EXP(2,lower)*((if stop {1} else {0})+4) < EXP(2,lower+3)",
            ),
            ctx~,
          ),
          seq([@tactics.match_mp_tac(thm("append_bits_bound")), arw([])]),
        ),
        take_star(),
        arw([add_sym, thm("append_bits"), @pair.thm("FST")] + star_rules()),
        @tactics.try_tac(seq([@tactics.disch_tac, arw([])])),
        @int.asm_arith_tac,
      ]),
    ],
  )

  let ctl_frame_fp = @basics.list_mk_abs(
    @list.List([s.gs, s.ms, s.h]),
    src_conjs([
      @quote.elab_term(
        @quote.q("stop && !(rembits == 0) → LENGTH(wire) < LENGTH(buf)"),
        ctx~,
      ),
      @kernel.mk_comb(
        @proofutil.stars_term(ctl_cells(old_ctl), @proofutil.frame_term(fp, s.gs, s.ms)),
        s.h,
      ),
    ]),
  )
  let loop_subst = @list.List([(ctl_frame_fp, fp), (post, rp_w)])
  let output_loop = {
    safe: @equal.conv_rule(beta(), @kernel.inst_rule(loop_subst, output_loop0.safe)),
    term: @equal.conv_rule(beta(), @kernel.inst_rule(loop_subst, output_loop0.term)),
  }.src_pre(
    after_btype,
    seq([
      rw(norm),
      strip(),
      src_exs_term([
        prefix,
        first_nb_tm,
        first_hold_tm,
        fields,
        @proofutil.nat(0),
        @proofutil.nat(0),
        @quote.elab_term(@quote.q("false")),
        zero_w,
        @proofutil.nat(0),
        @proofutil.nat(0),
        zero_w,
        zero_w,
        zero_w,
        zero_w,
      ]),
      @proofutil.have_tm(
        @quote.elab_term(@quote.q("lower+3 <= 25"), ctx~),
        @int.asm_arith_tac,
      ),
      take_star(),
      arw([@wasm.thm("wasm_bool")] + star_rules()),
    ]),
  )

  // Final byte flush (`ops[17:23]`) + 6-word commit (`ops[23:]`)
  let st_before_flush = s.join(
    mk_wregs(
      wire,
      @proofutil.word32(carry),
      @proofutil.word32(rembits),
      t9,
      t10,
      t11,
      t12,
      t13,
      t14,
      t15,
      t16,
      t17,
    ),
    src_conjs([
      writer_req_tm,
      @quote.elab_term(
        @quote.q(
          "rembits < 8 && carry < EXP(2,rembits) && (stop && !(rembits == 0) → LENGTH(wire) < LENGTH(buf))",
        ),
        ctx~,
      ),
    ]),
    full_mem_h(old_ctl, wire),
  )
  let st_after_flush = s.join(
    mk_wregs(
      wire,
      @quote.elab_term(@quote.q("(word(if stop {0} else {carry}) : Word[32])"), ctx~),
      @quote.elab_term(@quote.q("(word(if stop {0} else {rembits}) : Word[32])"), ctx~),
      t9,
      t10,
      t11,
      t12,
      t13,
      t14,
      t15,
      t16,
      t17,
    ),
    @quote.elab_term(@quote.q("true")),
    full_mem_h(old_ctl, out_final),
  )
  let f_gate = seq([both([thm("zand_bool"), @equal.gsym(w("VAL_EQ"))]), val_words_tac()])
  let flush_frag = src_fragment(
    "src_emit_flush",
    domain_vars + wdone_temps,
    post,
    st_before_flush,
    ops[17:23].to_owned(),
    st_after_flush,
    [post],
    [
      seq([
        f_gate,
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("LENGTH(wire) < LENGTH(buf)"), ctx~),
          @meson.asm_meson_tac(ths([])),
        ),
        src_get_fact_q("enc_dest", [@quote.q("dst"), @quote.q("LENGTH(wire)")], ctx~),
        arw([@arith.thm("ADD_CLAUSES")]),
      ]),
      seq([
        f_gate,
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("stop && !(rembits == 0)"), ctx~),
          arw([]),
        ),
        @logic.split_conjs(),
        src_get_fact_q(
          "enc_field_small",
          [@quote.q("rembits"), @quote.q("carry")],
          ctx~,
          tac=seq([arw([]), @int.asm_arith_tac]),
        ),
        take_star(),
        arw([w("word_zx")] + star_rules()),
        val_words_tac(),
        rw([]),
      ]),
      seq([
        f_gate,
        @tactics.thenl(
          @class.asm_cases_tac(stop),
          @list.List([
            seq([
              @proofutil.have_tm(
                @quote.elab_term(@quote.q("rembits == 0"), ctx~),
                @meson.asm_meson_tac(ths([])),
              ),
              @proofutil.have_tm(
                @quote.elab_term(@quote.q("carry == 0"), ctx~),
                seq([
                  @tactics.undisch_tac(
                    @quote.elab_term(@quote.q("carry < EXP(2,rembits)"), ctx~),
                  ),
                  arw([]),
                  calc(),
                  @int.arith_tac,
                ]),
              ),
              take_star(),
              arw(star_rules()),
            ]),
            seq([take_star(), arw(star_rules())]),
          ]),
        ),
      ]),
    ],
    rules=["src_put_10"] + store_rules,
  )
  let commit_vc = seq([take_star(), arw(star_rules())])
  let commit_frag = src_fragment(
    "src_emit_commit",
    domain_vars + wdone_temps,
    post,
    st_after_flush,
    ops[23:].to_owned(),
    post,
    [post],
    [commit_vc],
  )
  let tail_frag = flush_frag
    .src_then(commit_frag)
    .src_hide(wdone_temps)
    .src_pre(
      @logic.triple_l_terms(@kernel.concl(output_loop.safe)).2,
      seq([
        rw(norm),
        strip(),
        src_exs_term(wdone_temps),
        take_star(),
        arw(star_rules()),
      ]),
    )
  let frag = btype_frag.src_then(output_loop).src_then(tail_frag)
  close_source_total(
    "deflate_emit_dynamic_block_source",
    emit_dynamic_block_func,
    zeros,
    pre,
    post,
    domain_vars,
    args,
    frag,
    code_doc="Inline emit_dynamic_block from zlib.wasm/raw/deflate/dynamic.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="emit_dynamic_block writes the BFINAL/BTYPE=2 header, prepared dynamic Huffman header, command stream, EOB symbol, optional final byte flush, and six-word workspace commit.",
  )
}

///|
fn prove_source_dynamic() -> Unit raise {
  prove_source_dynamic_access_rules()
  prove_prepare_header_source()
  prove_price_dynamic_source()
  prove_validate_runs_source()
  prove_validate_and_assign_codes_source()
  prove_emit_dynamic_block_source()
}

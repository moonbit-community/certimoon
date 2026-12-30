// Verified incremental Gzip header (RFC 1952) verification for function 26 (gzip_header).
// Handles phases 15 (10-byte fixed header), 16 (XLEN), 17 (FEXTRA skip),
// 18 (FNAME NUL scan), 19 (FCOMMENT NUL scan), 20 (FHCRC), and header CRC32.

///|
fn sd_gzip_hdr_defs() -> Unit raise {
  let b = "(b : Word[8])"
  let bs_ = "(bs : \{bs})"
  let cnt = "(cnt : Num)"
  let pos = "(pos : Num)"
  let xs = sd_xs
  let flg = word("flg")
  let acc = word("acc")

  // 10-byte fixed header byte-by-byte validator
  let bad_b = "(cnt == 0 && !(val(b) == 31)) || (cnt == 1 && !(val(b) == 139)) || " +
    "(cnt == 2 && !(val(b) == 8)) || (cnt == 3 && 32 <= val(b))"
  let p15_eq = @recursion.new_recursive_definition(@ind_types.thm("list_RECURSION"))(
    tm(
      "(sd_gh_15_run : (\{bs},Num,Num,\{bs},Word[32]) -> (Bool,Num,Num,\{bs},Word[32]))(NIL,\{cnt},\{pos},\{xs},\{flg}) == (false,pos,cnt,xs,flg) && " +
      "sd_gh_15_run(CONS(\{b},\{bs_}),cnt,pos,xs,flg) == " +
      "(if \{bad_b} { (true,SUC(pos),cnt,xs,flg) } " +
      "else { sd_gh_15_run(bs,SUC(cnt),SUC(pos),if cnt == 3 { sd_write(xs,120,word_zx(b)) } else { xs },if cnt == 3 { word_zx(b) } else { flg }) })",
    ),
  )
  @logic.record("sd_gh_15_run", p15_eq, kind="definition")

  // 2-byte LE accumulator (used for XLEN in phase 16 and FHCRC in phase 20)
  let le2_eq = @recursion.new_recursive_definition(@ind_types.thm("list_RECURSION"))(
    tm(
      "(sd_gh_le2 : (\{bs},Num,Word[32]) -> Word[32])(NIL,\{cnt},\{acc}) == acc && " +
      "sd_gh_le2(CONS(\{b},\{bs_}),cnt,acc) == " +
      "sd_gh_le2(bs,SUC(cnt),if cnt == 0 { word_zx(b) } else { word_or(word_jshl(word_zx(b),word(8)),acc) })",
    ),
  )
  @logic.record("sd_gh_le2", le2_eq, kind="definition")

  let _ = lemma(
    "sd_gh_le2_append",
    "∀ xs : \{bs}, ∀ ys : \{bs}, ∀ cnt : Num, ∀ acc : Word[32], " +
    "sd_gh_le2(APPEND(xs,ys),cnt,acc) == sd_gh_le2(ys,cnt+LENGTH(xs),sd_gh_le2(xs,cnt,acc))",
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        rw([le2_eq, @lists.thm("APPEND"), @lists.thm("LENGTH"), @arith.thm("ADD_CLAUSES")]),
        seq([
          gen,
          arw([le2_eq, @lists.thm("APPEND"), @lists.thm("LENGTH"), @arith.thm("ADD_CLAUSES")]),
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "sd_gh_le2_take_suc",
    "∀ xs : \{bs}, ∀ k : Num, ∀ cnt : Num, ∀ acc : Word[32], k < LENGTH(xs) → " +
    "sd_gh_le2(take(SUC(k),xs),cnt,acc) == " +
    "(if cnt+k == 0 { word_zx(EL(k,xs)) } else { word_or(word_jshl(word_zx(EL(k,xs)),word(8)),sd_gh_le2(take(k,xs),cnt,acc)) })",
    seq([
      strip,
      sd_fact("sd_take_suc", [sd_xs, "(k : Num)"], arw([])),
      sd_fact("length_take", [sd_xs, "(k : Num)"], @int.asm_arith_tac),
      arw([thm("sd_gh_le2_append"), le2_eq]),
    ]),
  )
  let _ = lemma(
    "sd_gh_le2_pair",
    "∀ b0 : Word[8], ∀ b1 : Word[8], ∀ acc : Word[32], " +
    "val(sd_gh_le2([b0,b1],0,acc)) == gzip_le16([b0,b1],0)",
    seq([
      gen,
      rw([
        le2_eq,
        thm("gzip_le16"),
        thm("zbyte"),
        @lists.thm("EL"),
        @lists.thm("HD"),
        @lists.thm("TL"),
        arith("0+1 == SUC(0)"),
        @nums.thm("NOT_SUC"),
      ]),
      @tactics.assume_tac(at("val_byte_bound", ["(b0 : Word[8])"])),
      @tactics.assume_tac(at("val_byte_bound", ["(b1 : Word[8])"])),
      rw([@words.thm("word_jshl"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.mp_tac(
        at("sd_or_shl_add_8", [
          "(word_zx((b1 : Word[8])) : Word[32])",
          "(word_zx((b0 : Word[8])) : Word[32])",
        ]),
      ),
      rw([thm("sd_val_zx8")]),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          @int.asm_arith_tac,
          seq([
            @tactics.disch_then(t => {
              rw([
                t,
                @words.thm("word_zx"),
                @words.thm("WORD_SHL_WORD"),
                @equal.gsym(@words.thm("WORD_ADD")),
                @words.thm("VAL_WORD"),
                @words.thm("DIMINDEX_32"),
              ])
            }),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.mp_tac(
              @bool.ispecl(
                @list.List([
                  tm("256*val((b1 : Word[8]))+val((b0 : Word[8]))"),
                  tm("4294967296"),
                ]),
                @arith.thm("MOD_LT"),
              ),
            ),
            @tactics.thenl(
              @tactics.ants_tac,
              @list.List([
                @int.asm_arith_tac,
                @tactics.disch_then(t => seq([rw([t]), @int.arith_tac])),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_gh_le2_bound",
    "∀ b0 : Word[8], ∀ b1 : Word[8], ∀ acc : Word[32], " +
    "val(sd_gh_le2([b0,b1],0,acc)) <= 65535",
    seq([
      gen,
      rw([
        thm("sd_gh_le2_pair"),
        thm("gzip_le16"),
        thm("zbyte"),
        arith("0+1 == SUC(0)"),
        @lists.thm("EL"),
        @lists.thm("HD"),
        @lists.thm("TL"),
      ]),
      @tactics.assume_tac(at("val_byte_bound", ["(b0 : Word[8])"])),
      @tactics.assume_tac(at("val_byte_bound", ["(b1 : Word[8])"])),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_gh_15_run_props",
    "∀ bs : \{bs}, ∀ cnt : Num, ∀ pos : Num, ∀ xs : \{bs}, ∀ flg : Word[32], " +
    "40960 <= LENGTH(xs) → " +
    "LENGTH(FST(SND(SND(SND(sd_gh_15_run(bs,cnt,pos,xs,flg)))))) == LENGTH(xs) && " +
    "pos <= FST(SND(sd_gh_15_run(bs,cnt,pos,xs,flg))) && " +
    "FST(SND(sd_gh_15_run(bs,cnt,pos,xs,flg))) <= pos+LENGTH(bs) && " +
    "(!FST(sd_gh_15_run(bs,cnt,pos,xs,flg)) → FST(SND(sd_gh_15_run(bs,cnt,pos,xs,flg))) == pos+LENGTH(bs) && FST(SND(SND(sd_gh_15_run(bs,cnt,pos,xs,flg)))) == cnt+LENGTH(bs))",
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        seq([
          rw([p15_eq, @lists.thm("LENGTH"), @pair.thm("FST"), @pair.thm("SND")]),
          @int.arith_tac,
        ]),
        seq([
          gen,
          @tactics.disch_tac,
          rw([p15_eq, @lists.thm("LENGTH")]),
          @tactics.thenl(
            @class.cond_cases_tac,
            @list.List([
              seq([rw([@pair.thm("FST"), @pair.thm("SND")]), @int.asm_arith_tac]),
              seq([
                @logic.have(
                  "40960 <= LENGTH(if (cnt : Num) == 3 { sd_write(\{xs},120,word_zx((h : Word[8]))) } else { xs }) && " +
                  "LENGTH(if cnt == 3 { sd_write(xs,120,word_zx(h)) } else { xs }) == LENGTH(xs)",
                  @tactics.thenl(
                    @class.cond_cases_tac,
                    @list.List([
                      seq([
                        sd_fact(
                          "sd_write_view",
                          [xs, "120", "(word_zx((h : Word[8])) : Word[32])"],
                          @int.asm_arith_tac,
                        ),
                        @int.asm_arith_tac,
                      ]),
                      @int.asm_arith_tac,
                    ]),
                  ),
                ),
                @logic.split_conjs(),
                @tactics.first_assum(ih => {
                  @tactics.mp_tac(
                    @bool.specl(
                      @list.List([
                        tm("SUC((cnt : Num))"),
                        tm("SUC((pos : Num))"),
                        tm("if (cnt : Num) == 3 { sd_write(\{xs},120,word_zx((h : Word[8]))) } else { xs }"),
                        tm("if (cnt : Num) == 3 { word_zx((h : Word[8])) } else { \{flg} }"),
                      ]),
                      ih,
                    ),
                  )
                }),
                @tactics.thenl(
                  @tactics.ants_tac,
                  @list.List([
                    arw([]),
                    seq([
                      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
                      strip,
                      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
                      @tactics.first_x_assum(u => {
                        if @basics.is_imp(@kernel.concl(u)) {
                          @tactics.mp_tac(u)
                        } else {
                          @tactics.no_tac
                        }
                      }),
                      arw([]),
                      @int.asm_arith_tac,
                    ]),
                  ]),
                ),
              ]),
            ]),
          ),
        ]),
      ]),
    ),
  )

  // Phase rank for outer loop termination (strictly decreases across 15 -> 16 -> 17 -> 18 -> 19 -> 20/2)
  let ph = word("ph")
  def(
    "sd_gh_rank",
    "sd_gh_rank(\{ph}) == (if val(ph) == 2 || val(ph) == 20 { 0 } else { 20-val(ph) })",
  )

  // Single-phase outer loop state machine by primitive recursion on fuel `r`.
  let input = "(input : \{bs})"
  let off = word("off")
  let len = word("len")
  let eof = word("eof")
  let r = "(r : Num)"
  let avail = "val(\{len})-\{pos}"
  // Phase 15
  let cnt15 = "sd_at(\{xs},124)"
  let k15 = "(if 10-\{cnt15} <= \{avail} { 10-\{cnt15} } else { \{avail} })"
  let r15 = "sd_gh_15_run(take(\{k15},drop(val(\{off})+\{pos},\{input})),\{cnt15},\{pos},\{xs},\{flg})"
  let r15_bad = "FST(\{r15})"
  let r15_pos = "FST(SND(\{r15}))"
  let r15_cnt = "FST(SND(SND(\{r15})))"
  let r15_xs = "FST(SND(SND(SND(\{r15}))))"
  let r15_flg = "SND(SND(SND(SND(\{r15}))))"
  // Phase 16
  let cnt16 = "sd_at(\{xs},124)"
  let acc16 = word("word(sd_at(\{xs},128))")
  let k16 = "(if 2-\{cnt16} <= \{avail} { 2-\{cnt16} } else { \{avail} })"
  let xlen16 = "sd_gh_le2(take(\{k16},drop(val(\{off})+\{pos},\{input})),\{cnt16},\{acc16})"
  let xs16_clear = "sd_write(sd_write(\{xs},124,word(0)),128,word(0))"
  let xs16_save = "sd_write(sd_write(\{xs},124,word(\{cnt16}+\{k16})),128,\{xlen16})"
  // Phase 17
  let rem17 = "sd_at(\{xs},132)"
  let k17 = "(if \{rem17} < \{avail} { \{rem17} } else { \{avail} })"
  // Phase 18 / 19
  let nul_k = "sd_scan_nul(take(\{avail},drop(val(\{off})+\{pos},\{input})))"
  let step_body = "if \{ph} == word(2) || val(\{len}) == \{pos} || \{ph} == word(20) { (false,\{xs},\{pos},\{ph}) } " +
    "else if \{ph} == word(15) { " +
    "  if \{r15_bad} { (true,\{sd_publish("sd_write(\{r15_xs},0,word(\{r15_pos}))", "word(11)", "word(4294967295)")},\{r15_pos},word(11)) } " +
    "  else if \{r15_cnt} < 10 { (false,sd_write(\{r15_xs},124,word(\{r15_cnt})),\{r15_pos},word(15)) } " +
    "  else { sd_gh_loop(\{r},sd_write(\{r15_xs},124,word(0)),\{r15_pos},sd_gzip_next(\{r15_flg},word(15)),\{r15_flg},\{input},\{off},\{len}) } " +
    "} else if \{ph} == word(16) { " +
    "  if \{cnt16}+\{k16} < 2 { (false,\{xs16_save},\{pos}+\{k16},word(16)) } " +
    "  else if 0 < val(\{xlen16}) { sd_gh_loop(\{r},sd_write(\{xs16_clear},132,\{xlen16}),\{pos}+\{k16},word(17),\{flg},\{input},\{off},\{len}) } " +
    "  else { sd_gh_loop(\{r},\{xs16_clear},\{pos}+\{k16},sd_gzip_next(\{flg},word(17)),\{flg},\{input},\{off},\{len}) } " +
    "} else if \{ph} == word(17) { " +
    "  if \{k17} < \{rem17} { (false,sd_write(\{xs},132,word(\{rem17}-\{k17})),\{pos}+\{k17},word(17)) } " +
    "  else { sd_gh_loop(\{r},sd_write(\{xs},132,word(0)),\{pos}+\{k17},sd_gzip_next(\{flg},word(17)),\{flg},\{input},\{off},\{len}) } " +
    "} else { " +
    "  if \{nul_k} == \{avail} { (false,\{xs},val(\{len}),\{ph}) } " +
    "  else { sd_gh_loop(\{r},\{xs},\{pos}+\{nul_k}+1,sd_gzip_next(\{flg},\{ph}),\{flg},\{input},\{off},\{len}) } " +
    "}"
  let gh_loop_eq = @recursion.new_recursive_definition(@nums.thm("num_RECURSION"))(
    tm(
      "(sd_gh_loop : (Num,\{bs},Num,Word[32],Word[32],\{bs},Word[32],Word[32]) -> (Bool,\{bs},Num,Word[32]))(0,\{xs},\{pos},\{ph},\{flg},\{input},\{off},\{len}) == (false,xs,pos,ph) && " +
      "sd_gh_loop(SUC(\{r}),xs,pos,ph,flg,input,off,len) == (\{step_body})",
    ),
  )
  @logic.record("sd_gh_loop", gh_loop_eq, kind="definition")

  // Post-loop suffix: header CRC32 + phase 20 FHCRC + phase 2 / starvation
  let loop_res = "sd_gh_loop(5,\{xs},0,word(sd_at(\{xs},12)),word(sd_at(\{xs},120)),\{input},\{off},\{len})"
  let lbad = "FST(\{loop_res})"
  let xs1 = "FST(SND(\{loop_res}))"
  let pos1 = "FST(SND(SND(\{loop_res})))"
  let ph1 = "SND(SND(SND(\{loop_res})))"
  let hcrc_upd = "crc32_public(word(sd_at(\{xs1},136)),take(\{pos1},drop(val(\{off}),\{input})))"
  let xs2 = "(if 0 < \{pos1} { sd_write(sd_write(\{xs1},136,\{hcrc_upd}),0,word(\{pos1})) } else { \{xs1} })"
  let cnt20 = "sd_at(\{xs2},124)"
  let acc20 = word("word(sd_at(\{xs2},128))")
  let k20 = "(if 2-\{cnt20} <= val(\{len})-\{pos1} { 2-\{cnt20} } else { val(\{len})-\{pos1} })"
  let hcrc20 = "sd_gh_le2(take(\{k20},drop(val(\{off})+\{pos1},\{input})),\{cnt20},\{acc20})"
  let xs20_0 = "sd_write(\{xs2},0,word(\{pos1}+\{k20}))"
  let xs20_save = "sd_write(sd_write(\{xs20_0},124,word(\{cnt20}+\{k20})),128,\{hcrc20})"
  let xs20_clear = "sd_write(sd_write(\{xs20_0},124,word(0)),128,word(0))"
  let starv_rc = "(if \{eof} == word(0) { (word(1) : Word[32]) } else { word(4294967295) })"
  let starv_ph = (p_w : String) => "(if \{eof} == word(0) { \{p_w} } else { (word(11) : Word[32]) })"
  let hcrc_ok = "word_and(word(sd_at(\{xs20_clear},136)),word(65535)) == \{hcrc20}"
  let ph20_out = "if \{cnt20}+\{k20} < 2 { (\{starv_rc},\{sd_publish(xs20_save, starv_ph("word(20)"), starv_rc)}) } " +
    "else if !(\{hcrc_ok}) { (word(4294967289),\{sd_publish(xs20_clear, "word(11)", "word(4294967289)")}) } " +
    "else { (word(0),sd_write(\{xs20_clear},12,word(2))) }"
  def(
    "sd_gzip_hdr_out",
    "sd_gzip_hdr_out(\{xs},\{input},\{off},\{len},\{eof}) == " +
    "(if \{lbad} { (word(4294967295),\{xs1}) } " +
    "else if \{ph1} == word(20) { \{ph20_out} } " +
    "else if \{ph1} == word(2) { (word(0),sd_write(\{xs2},12,word(2))) } " +
    "else { (\{starv_rc},\{sd_publish(xs2, starv_ph(ph1), starv_rc)}) })",
  )

  // Outer-loop phase state invariant predicate (valid across all 6 phases 15..20 and 2)
  def(
    "sd_gh_valid",
    "sd_gh_valid(\{xs},\{pos},\{ph},\{flg},\{len}) == (" +
    "40960 <= LENGTH(\{xs}) && \{pos} <= val(\{len}) && val(\{flg}) == sd_at(\{xs},120) && " +
    "((\{ph} == word(15) && sd_at(\{xs},124) <= 9) || " +
    "(\{ph} == word(16) && sd_at(\{xs},124) <= 1 && (sd_at(\{xs},124) == 1 → sd_at(\{xs},128) < 256)) || " +
    "(\{ph} == word(17) && 1 <= sd_at(\{xs},132) && sd_at(\{xs},132) <= 65535 && sd_at(\{xs},124) == 0) || " +
    "((\{ph} == word(18) || \{ph} == word(19)) && sd_at(\{xs},124) == 0) || " +
    "(\{ph} == word(20) && sd_at(\{xs},124) <= 1 && (sd_at(\{xs},124) == 1 → sd_at(\{xs},128) < 256)) || " +
    "\{ph} == word(2)))",
  )

  // Key validity preservation lemma for gzip_next target phases (16, 18, 19, 20, 2)
  let _ = lemma(
    "sd_gh_valid_next",
    "∀ xs : \{bs}, ∀ pos : Num, ∀ ph : Word[32], ∀ flg : Word[32], ∀ len : Word[32], " +
    "40960 <= LENGTH(xs) && pos <= val(len) && val(flg) == sd_at(xs,120) && sd_at(xs,124) == 0 && " +
    "(ph == word(16) || ph == word(18) || ph == word(19) || ph == word(20) || ph == word(2)) → " +
    "sd_gh_valid(xs,pos,ph,flg,len)",
    seq([
      strip,
      arw([thm("sd_gh_valid"), arith("0 <= 1"), arith("!(0 == 1)")]),
    ]),
  )
  // Key rank-decrease lemma for gzip_next: for any phase in 15..19, sd_gh_rank(sd_gzip_next(flg, ph)) < sd_gh_rank(ph)!
  let _ = lemma(
    "sd_gh_next_rank",
    "∀ flg : Word[32], ∀ ph : Word[32], " +
    "(ph == word(15) || ph == word(17) || ph == word(18) || ph == word(19)) → " +
    "sd_gh_rank(sd_gzip_next(flg,ph)) < sd_gh_rank(ph) && " +
    "(sd_gzip_next(flg,ph) == word(16) || sd_gzip_next(flg,ph) == word(18) || sd_gzip_next(flg,ph) == word(19) || sd_gzip_next(flg,ph) == word(20) || sd_gzip_next(flg,ph) == word(2))",
    seq([
      strip,
      arw([thm("sd_gzip_next")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([])])),
      rw([thm("sd_gh_rank")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
  let _ = lemma(
    "sd_and_wasm_val",
    "∀ p : Bool, ∀ q : Bool, word_and(wasm_bool(p),wasm_bool(q)) == wasm_bool(p && q)",
    seq([
      gen,
      @class.bool_cases_tac(tm("(p : Bool)")),
      @class.bool_cases_tac(tm("(q : Bool)")),
      rw([@wasm.thm("wasm_bool")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
    ]),
  )
  let _ = lemma(
    "sd_sl_term_ex",
    "∀ fs : List[Cl], ∀ tabs : List[(Tab_t,List[V_ref])], ∀ inst : Inst, " +
    "∀ P : (A) -> \{@logic.sassn}, ∀ bs : List[B_e], ∀ b : Num, " +
    "(∀ x : A, sl_term(fs,tabs,inst,P(x),bs,b)) → " +
    "sl_term(fs,tabs,inst,(\{state_lambda}∃ x : A, P(x)(vs,lc,gs,ms,h)),bs,b)",
    seq([
      rw([thm("sl_term"), thm("keep"), thm("lift"), thm("star")]),
      @meson.meson_tac(ths([])),
    ]),
  )
  let _ = lemma(
    "sd_sl_term_le",
    "∀ fs : List[Cl], ∀ tabs : List[(Tab_t,List[V_ref])], ∀ inst : Inst, " +
    "∀ P : \{@logic.sassn}, ∀ bs : List[B_e], ∀ b1 : Num, ∀ b2 : Num, " +
    "((∀ vs : List[Value], ∀ lc : List[Value], ∀ gs : List[Value], ∀ ms : Num, ∀ h : \{heap}, P(vs,lc,gs,ms,h) → b1 <= b2) && " +
    "sl_term(fs,tabs,inst,P,bs,b1)) → sl_term(fs,tabs,inst,P,bs,b2)",
    seq([
      rw([thm("sl_term"), thm("keep"), thm("lift"), thm("star")]),
      @meson.meson_tac(ths([thm("bounded_mono")])),
    ]),
  )
}

///|
fn sd_gzip_hdr_contract() -> Contract {
  let xs = sd_xs
  let input = "(input : \{bs})"
  let p = word("p")
  let src = word("src")
  let off = word("off")
  let len = word("len")
  let table = word("table")
  let eof = word("eof")
  let out = "sd_gzip_hdr_out(\{xs},\{input},\{off},\{len},\{eof})"
  let mem = (buf : String) => {
    region([
      "pts(val(\{p}),\{buf})",
      "pts(val(\{src}),\{input})",
      "arr(val(\{table}),crc_slices)",
    ])
  }
  let req = "40960 <= LENGTH(\{xs}) && val(\{p})+LENGTH(\{xs}) <= 4294967296 && " +
    "LENGTH(\{input}) < 2147483648 && val(\{src})+LENGTH(\{input}) <= 4294967296 && " +
    "val(\{off})+val(\{len}) <= LENGTH(\{input}) && val(\{table})+8192 <= 4294967296 && val(\{eof}) <= 1 && " +
    "sd_gh_valid(\{xs},0,word(sd_at(\{xs},12)),word(sd_at(\{xs},120)),\{len}) && " +
    "!(sd_at(\{xs},12) == 2)"
  exact_contract(
    30,
    ["p", "src", "off", "len", "table", "eof"],
    ["xs : " + bs, "input : " + bs],
    ["p", "src", "off", "len", "table", "eof"],
    ["FST(\{out})"],
    mem(xs),
    mem("SND(\{out})"),
    req~,
    name="gzip_header",
  )
}

///|
fn sd_gzip_hdr_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let orig = tm(f.goal())
  let body = arbitrary_labels(orig)
  let (vars, triple) = @basics.strip_forall(body)
  let a = parts(triple)
  let ins = ops(f)
  let xs = sd_xs
  let input = "(input : \{bs})"
  let p = word("p")
  let src = word("src")
  let off = word("off")
  let len = word("len")
  let table = word("table")
  let eof = word("eof")
  let base_req = "40960 <= LENGTH(\{xs}) && val(\{p})+LENGTH(\{xs}) <= 4294967296 && " +
    "LENGTH(\{input}) < 2147483648 && val(\{src})+LENGTH(\{input}) <= 4294967296 && " +
    "val(\{off})+val(\{len}) <= LENGTH(\{input}) && val(\{table})+8192 <= 4294967296 && val(\{eof}) <= 1 && " +
    "sd_gh_valid(\{xs},0,word(sd_at(\{xs},12)),word(sd_at(\{xs},120)),\{len}) && " +
    "!(sd_at(\{xs},12) == 2)"
  let mem = (buf : String, cond : String) => {
    sd_keep_frame(
      cond,
      [
        "pts(val(\{p}),\{buf})",
        "pts(val(\{src}),\{input})",
        "arr(val(\{table}),crc_slices)",
      ],
    )
  }
  let fp_p = (cond : String) => {
    sd_keep_frame(cond, ["pts(val(\{src}),\{input})", "arr(val(\{table}),crc_slices)"])
  }
  let fp_src = (buf : String, cond : String) => {
    sd_keep_frame(cond, ["pts(val(\{p}),\{buf})", "arr(val(\{table}),crc_slices)"])
  }
  let fp_crc = (buf : String, cond : String) => {
    sd_keep_frame(cond, ["pts(val(\{p}),\{buf})"])
  }
  let off_vals = [0, 12, 32, 120, 124, 128, 132, 136].map(k => {
    @words.word_reduce_conv(tm("val(\{word("word(\{k})")})"))
  })
  let phase_neqs = []
  let gh_phases = [2, 15, 16, 17, 18, 19, 20]
  for a_ph in gh_phases {
    for b_ph in gh_phases {
      if a_ph != b_ph {
        phase_neqs.push(
          @words.word_reduce_conv(
            tm("((word(\{a_ph}) : Word[32]) == word(\{b_ph}))"),
          ),
        )
      }
    }
  }
  let base_rws = sd_exp_rws() +
    off_vals +
    phase_neqs +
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
  // Build 22-element locals vector; scratch locals default to word(0) or variables
  let mk_regs = (
    r6 : String,
    r7 : String,
    r8 : String,
    r9 : String,
    r10 : String,
    r11 : String,
    r12 : String,
    r13 : String,
    r14 : String,
    r15 : String,
    r16 : String,
    r17 : String,
    r18 : String,
    r19 : String,
    r20 : String,
    r21 : String,
  ) => {
    [
      p, src, off, len, table, eof,
      r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21,
    ]
  }
  let zeros16 = (r6 : String, r7 : String, r11 : String) => {
    mk_regs(
      r6, r7, "word(0)", "word(0)", "word(0)", r11,
      "word(0)", "word(0)", "word(0)", "word(0)", "word(0)",
      "word(0)", "word(0)", "word(0)", "word(0)", "word(0)",
    )
  }
  let scratch_names = ["w8", "w9", "w10", "w12", "w13", "w14", "w15", "w16", "w17", "w18", "w19", "w20", "w21"]
  let scratch_vars = scratch_names.map(n => "(\{n} : Word[32])")
  let scratch_regs = (r6 : String, r7 : String, r11 : String) => {
    mk_regs(
      r6, r7, word("w8"), word("w9"), word("w10"), r11,
      word("w12"), word("w13"), word("w14"), word("w15"), word("w16"),
      word("w17"), word("w18"), word("w19"), word("w20"), word("w21"),
    )
  }
  let ex_scratch = (inner : String) => {
    scratch_names.rev_fold(init=inner, (acc, n) => "(∃ \{n} : Word[32], \{acc})")
  }
  let loop_res = "sd_gh_loop(5,\{xs},0,word(sd_at(\{xs},12)),word(sd_at(\{xs},120)),\{input},\{off},\{len})"

  // Outer loop invariant state at rank `r`:
  // Existentially binds (cur_xs, cur_pos, cur_ph, cur_flg) + 13 dead scratch locals!
  let cur_xs = "(cxs : \{bs})"
  let cur_pos = "(cpos : Num)"
  let cur_ph = word("cph")
  let cur_flg = word("cflg")
  let inv_prop = (r_expr : String) => {
    "\{base_req} && LENGTH(\{cur_xs}) == LENGTH(\{xs}) && " +
    "sd_gh_valid(\{cur_xs},\{cur_pos},\{cur_ph},\{cur_flg},\{len}) && " +
    "sd_gh_rank(\{cur_ph}) <= \{r_expr} && " +
    "sd_gh_loop(\{r_expr},\{cur_xs},\{cur_pos},\{cur_ph},\{cur_flg},\{input},\{off},\{len}) == \{loop_res}"
  }
  let beta_tm = (s : String) => @equal.rhs(@kernel.concl(sd_beta()(tm(s))))
  let inv_state = (r_expr : String) => {
    let regs = scratch_regs("word(\{cur_pos})", cur_ph, cur_flg)
    let st_tm = "st(NIL,\{values(regs)},\{mem(cur_xs, inv_prop(r_expr))},vs,lc,gs,ms,h)"
    beta_tm(
      "(\{state_lambda} ∃ cxs : \{bs}, ∃ cpos : Num, ∃ cph : Word[32], ∃ cflg : Word[32], \{ex_scratch(st_tm)})",
    )
  }
  // Post-loop state: loop exited cleanly (bad == false), with (cxs, cpos, cph, cflg) matching loop_res!
  let done_prop = "\{base_req} && LENGTH(\{cur_xs}) == LENGTH(\{xs}) && " +
    "sd_gh_valid(\{cur_xs},\{cur_pos},\{cur_ph},\{cur_flg},\{len}) && " +
    "\{loop_res} == (false,\{cur_xs},\{cur_pos},\{cur_ph})"
  let done_state = {
    let regs = scratch_regs("word(\{cur_pos})", cur_ph, cur_flg)
    let st_tm = "st(NIL,\{values(regs)},\{mem(cur_xs, done_prop)},vs,lc,gs,ms,h)"
    beta_tm(
      "(\{state_lambda} ∃ cxs : \{bs}, ∃ cpos : Num, ∃ cph : Word[32], ∃ cflg : Word[32], \{ex_scratch(st_tm)})",
    )
  }

  // Prologue: read phase (12) -> r7, flags (120) -> r11
  let regs0 = zeros16("word(0)", "word(0)", "word(0)")
  let ph0_w = word("word(sd_at(\{xs},12))")
  let flg0_w = word("word(sd_at(\{xs},120))")
  let regs1 = zeros16("word(0)", ph0_w, "word(0)")
  let regs2 = zeros16("word(0)", ph0_w, flg0_w)
  let r12_call = ctx.call(body, "header_read", [p, word("word(12)"), xs, fp_p(base_req)], regs0)
  let p_r12 = scalar_piece("gh_r12", body, a[5], ins[:2].to_owned(), r12_call.entry(), rws=base_rws, vcs=[@int.asm_arith_tac]).then_(r12_call)
  let p_s12 = scalar_piece("gh_s12", body, p_r12.exit_(), [ins[3]], sd_exp_view(regs1, [], mem(xs, base_req)), rws=base_rws)
  let r120_call = ctx.call(body, "header_read", [p, word("word(120)"), xs, fp_p(base_req)], regs1)
  let p_r120 = scalar_piece("gh_r120", body, p_s12.exit_(), ins[4:6].to_owned(), r120_call.entry(), rws=base_rws, vcs=[@int.asm_arith_tac]).then_(r120_call)
  let p_s120 = scalar_piece("gh_s120", body, p_r120.exit_(), [ins[7]], sd_exp_view(regs2, [], mem(xs, base_req)), rws=base_rws)
  let prologue = p_r12.then_(p_s12).then_(p_r120).then_(p_s120)

  // === Outer loop body (unpacked at free cxs, cpos, cph, cflg, w8..w21, r) ===
  let r = "(r : Num)"
  let back_r = beta_tm(
    "(\{state_lambda} vs == NIL && (∃ t : Num, t < \{r} && (\{@term_syntax.print_term(inv_state("(t : Num)"))})(NIL,lc,gs,ms,h)))",
  )
  let loop_op = ins[8]
  let blk_op = @basics.dest_list(parts(loop_op)[1]).to_array()[0]
  let blk_ops = sd_arms(blk_op, 1)
  let more_labs = @basics.list_mk_icomb("CONS", @list.List([back_r, a[8]]))
  let blk_labs = @basics.list_mk_icomb("CONS", @list.List([done_state, more_labs]))
  let open_vars = vars.to_array() +
    [tm("(r : Num)"), tm(cur_xs), tm(cur_pos), tm(cur_ph), tm(cur_flg)] +
    scratch_vars.map(tm)
  let open_pre = sd_exp_view(scratch_regs("word(\{cur_pos})", cur_ph, cur_flg), [], mem(cur_xs, inv_prop(r)))
  let blk_goal = @bool.list_mk_forall(
    @list.List(open_vars),
    @basics.list_mk_icomb("sl_triple_g", @list.List(a[:5].to_owned() + [open_pre, parts(blk_op)[1], tm(@logic.sa_false), blk_labs])),
  )
  let c_regs = scratch_regs("word(\{cur_pos})", cur_ph, cur_flg)
  let c_req = inv_prop(r)

  // Exit test: (r7 == 2) ? 1 : ((len == r6) | (r7 == 20))
  let exit_cond = "(if wasm_bool(\{cur_ph} == word(2)) == word(0) { word_or(wasm_bool(\{len} == word(\{cur_pos})),wasm_bool(\{cur_ph} == word(20))) } else { word(1) })"
  let cmp_exit = scalar_piece(
    "gh_exit_cmp",
    blk_goal,
    open_pre,
    blk_ops[:4].to_owned(),
    sd_exp_view(c_regs, [exit_cond], mem(cur_xs, c_req)),
    rws=base_rws,
  )
  // br_if 0 exits the block to done_state!
  let active_req = "\{c_req} && !( \{cur_ph} == word(2) ) && !( val(\{len}) == \{cur_pos} ) && !( \{cur_ph} == word(20) ) && 0 < \{r}"
  let after_br0 = sd_exp_view(c_regs, [], mem(cur_xs, active_req))
  let find_gh_valid = (f : (@kernel.Thm) -> @tactics.Tactic raise) => {
    @tactics.first_assum(u => {
      let c = @kernel.concl(u)
      if @logic.head_name(c) == "sd_gh_valid" &&
        @basics.aconv(parts(c)[0], tm(cur_xs)) {
        f(u)
      } else {
        @tactics.no_tac
      }
    })
  }
  let gh_pos_le = seq([
    @logic.have(
      "\{cur_pos} <= val(\{len}) && 40960 <= LENGTH(\{cur_xs}) && val(\{cur_flg}) == sd_at(\{cur_xs},120)",
      seq([
        find_gh_valid(u => @tactics.mp_tac(u)),
        rw([thm("sd_gh_valid")]),
        strip,
        arw([]),
      ]),
    ),
    @logic.split_conjs(),
  ])
  let gh_valid_unfold = find_gh_valid(u => {
    let u_exp = @simp.rewrite_rule(ths([thm("sd_gh_valid")]))(u)
    let disj = @bool.conjunct2(@bool.conjunct2(@bool.conjunct2(u_exp)))
    seq([
      @tactics.assume_tac(@bool.conjunct1(u_exp)),
      @tactics.assume_tac(@bool.conjunct1(@bool.conjunct2(u_exp))),
      @tactics.assume_tac(
        @bool.conjunct1(@bool.conjunct2(@bool.conjunct2(u_exp))),
      ),
      @tactics.try_tac(
        @tactics.first(
          @list.List([
            @tactics.first_assum(ph_eq => {
              if @basics.is_eq(@kernel.concl(ph_eq)) &&
                @basics.aconv(@equal.lhs(@kernel.concl(ph_eq)), tm(cur_ph)) {
                let pruned = @simp.rewrite_rule(ths([ph_eq] + phase_neqs))(disj)
                @tactics.strip_assume_tac(pruned)
              } else {
                @tactics.no_tac
              }
            }),
            {
              let pruned = @simp.rewrite_rule(ths(phase_neqs))(disj)
              if !@basics.is_disj(@kernel.concl(pruned)) {
                @tactics.strip_assume_tac(pruned)
              } else {
                @tactics.all_tac
              }
            },
          ]),
        ),
      ),
    ])
  })
  let open_entail = seq([
    @tactics.rule_assum_tac(
      @simp.rewrite_rule(
        ths([
          thm("wasm_bool_zero"),
          thm("sd_and_wasm"),
          thm("sd_or_wasm"),
          @class.taut(tm("∀ p : Bool, !(!p) == p")),
        ]),
      ),
    ),
    rw(base_rws + [@class.thm("ETA_AX"), @lists.thm("APPEND")]),
    @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.disch_then(@tactics.strip_assume_tac),
  ])
  let use_loop_eq = seq([
    @tactics.first_x_assum(u => {
      if @basics.is_eq(@kernel.concl(u)) &&
        @logic.head_name(@equal.lhs(@kernel.concl(u))) == "sd_gh_loop" {
        rw([@equal.gsym(u)])
      } else {
        @tactics.no_tac
      }
    }),
    @tactics.try_tac(@tactics.undisch_tac(tm("0 < \{r}"))),
    @tactics.try_tac(
      @tactics.first_x_assum(u => {
        let c = @kernel.concl(u)
        if @logic.head_name(c) == "<=" &&
          @logic.head_name(parts(c)[0]) == "sd_gh_rank" {
          @tactics.mp_tac(u)
        } else {
          @tactics.no_tac
        }
      }),
    ),
    @tactics.thenl(
      @tactics.struct_cases_tac(@bool.spec(tm(r), @nums.thm("num_CASES"))),
      @list.List([
        seq([
          @tactics.repeat_tac(@tactics.disch_tac),
          @tactics.first(
            @list.List([
              @logic.solve(seq([@tactics.undisch_tac(tm("0 < 0")), rw([@arith.thm("LT")])])),
              @logic.solve(arw([thm("sd_gh_loop")])),
              @logic.solve(@int.asm_arith_tac),
            ]),
          ),
        ]),
        @tactics.repeat_tac(@tactics.disch_tac),
      ]),
    ),
  ])
  let num_ty = @kernel.type_of(tm("0"))
  fn is_num_arith(t : @kernel.Term) -> Bool raise {
    let h = @logic.head_name(t)
    if h == "<=" || h == "<" || h == ">=" || h == ">" {
      true
    } else if h == "=" {
      @kernel.type_of(@equal.lhs(t)) == num_ty
    } else if h == "~" {
      is_num_arith(@kernel.rand(t))
    } else if h == "/\\" || h == "\\/" {
      let p = parts(t)
      p.length() >= 2 && is_num_arith(p[0]) && is_num_arith(p[1])
    } else {
      false
    }
  }
  let pure_arith_tac : @tactics.Tactic = g => {
    let clean = @tactics.repeat_tac(
      @tactics.first_x_assum(u => {
        if !is_num_arith(@kernel.concl(u)) {
          @tactics.all_tac
        } else {
          @tactics.no_tac
        }
      }),
    )
    seq([clean, @int.asm_arith_tac])(g)
  }
  let cmp_from_wb = (name : String, args : Array[String]) => {
    seq([
      sd_rw_fact(name, args, pure_arith_tac),
      @tactics.rule_assum_tac(
        @simp.rewrite_rule(
          ths([
            thm("wasm_bool_zero"),
            @class.taut(tm("∀ p : Bool, !(!p) == p")),
          ]),
        ),
      ),
      arw(base_rws),
      @tactics.try_tac(@logic.solve(pure_arith_tac)),
    ])
  }
  let br0 = scalar_piece(
    "gh_br0",
    blk_goal,
    cmp_exit.exit_(),
    [blk_ops[4]],
    after_br0,
    rws=base_rws,
    vcs=[
      // Exit branch: exit_cond != 0 => loop_res == (false, cxs, cpos, cph)
      seq([
        gh_pos_le,
        sd_witness(["(NIL : List[Value])", "(NIL : List[Value])"]),
        rw([@lists.thm("APPEND")]),
        sd_witness([cur_xs, cur_pos]),
        arw(base_rws),
        @logic.have(
          "\{cur_ph} == word(2) || val(\{len}) == \{cur_pos} || \{cur_ph} == word(20)",
          seq([
            @class.asm_cases_tac(tm("\{cur_ph} == word(2)")),
            @tactics.try_tac(@logic.solve(arw([]))),
            @tactics.pop_assum(h => seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([h, @class.thm("DE_MORGAN_THM")] + base_rws))), rw([h, @class.thm("DE_MORGAN_THM")] + base_rws)])),
            sd_rw_fact("sd_eq_word_num", [len, cur_pos], @int.asm_arith_tac),
            arw(base_rws),
          ]),
        ),
        use_loop_eq,
        arw([thm("sd_gh_loop")]),
      ]),
      // Fallthrough branch: exit_cond == 0 => !(ph==2), !(len==pos), !(ph==20), and 0 < r
      seq([
        gh_pos_le,
        @logic.have(
          "!(\{cur_ph} == word(2)) && !(val(\{len}) == \{cur_pos}) && !(\{cur_ph} == word(20))",
          seq([
            @class.asm_cases_tac(tm("\{cur_ph} == word(2)")),
            @tactics.pop_assum(h => seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([h, @words.word_reduce_conv(tm("(word(1) : Word[32]) == word(0)"))] + base_rws))), rw([h] + base_rws)])),
            @tactics.try_tac(@logic.solve(arw([]))),
            sd_rw_fact("sd_eq_word_num", [len, cur_pos], @int.asm_arith_tac),
            arw(base_rws),
          ]),
        ),
        @logic.have(
          "0 < \{r}",
          seq([
            @tactics.undisch_tac(tm("sd_gh_valid(\{cur_xs},\{cur_pos},\{cur_ph},\{cur_flg},\{len})")),
            rw([thm("sd_gh_valid")]),
            strip,
            @tactics.try_tac(@tactics.first_x_assum(u => @logic.solve(seq([@tactics.mp_tac(u), arw([])])))),
            @tactics.undisch_tac(tm("sd_gh_rank(\{cur_ph}) <= \{r}")),
            arw([thm("sd_gh_rank")]),
            @tactics.conv_tac(@words.word_reduce_conv),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.asm_arith_tac,
          ]),
        ),
        arw(base_rws),
      ]),
    ],
  )

  // Helper to pack post-phase continuation (new_xs, new_pos, new_ph, new_flg) onto stack `[new_ph]`
  // and immediately establish the invariant at `r - 1` (for `local.set 7; br 1`).
  let next_state = {
    let nxs = "(nxs : \{bs})"
    let npos = "(npos : Num)"
    let nph = word("nph")
    let nflg = word("nflg")
    let nprop = "\{base_req} && LENGTH(\{nxs}) == LENGTH(\{xs}) && " +
      "sd_gh_valid(\{nxs},\{npos},\{nph},\{nflg},\{len}) && " +
      "sd_gh_rank(\{nph}) <= \{r}-1 && 0 < \{r} && " +
      "sd_gh_loop(\{r}-1,\{nxs},\{npos},\{nph},\{nflg},\{input},\{off},\{len}) == \{loop_res}"
    let nregs = scratch_regs("word(\{npos})", cur_ph, nflg)
    let st_tm = "st(\{values([nph])},\{values(nregs)},\{mem(nxs, nprop)},vs,lc,gs,ms,h)"
    beta_tm(
      "(\{state_lambda} ∃ nxs : \{bs}, ∃ npos : Num, ∃ nph : Word[32], ∃ nflg : Word[32], \{ex_scratch(st_tm)})",
    )
  }

  // Test phase == 15
  let t15 = "wasm_bool(\{cur_ph} == word(15))"
  let cmp15 = scalar_piece("gh_cmp15", blk_goal, after_br0, blk_ops[5:8].to_owned(), sd_exp_view(c_regs, [t15], mem(cur_xs, active_req)), rws=base_rws)
  let if15_op = blk_ops[8]
  let p15_ops = sd_arms(if15_op, 1)
  let p16_plus_ops = sd_arms(if15_op, 2)
  // Label stack inside if15: CONS(next_state, blk_labs) where blk_labs = CONS(done_state, CONS(back_r, a[8]))
  // Wait: inside if15, `br 2` hits `done_state`? Let's check depths!
  // Depth inside `if (r7 == 15)`:
  //   0: if15 (result i32)
  //   1: block (exit -> done_state!)
  //   2: loop (header -> back_r)
  // WAIT A SECOND! Look at decoder_func_26_wat line 3060 (`br 2` inside `if (r8 < 10)` inside `if (r7 == 15)`):
  //   0: `if (r8 < 10)`
  //   1: `if (r7 == 15)`
  //   2: `block` -> `done_state`!!
  // YES! `br 2` jumps to `done_state` (the outer block exit)!
  // And inside phase 16 (`if (r9 < 2)` -> `br 3`):
  //   0: `if (r9 < 2)`, 1: `if (r7 == 16)`, 2: `if (r7 == 15)`, 3: `block` -> `done_state`!!
  // And inside phase 17 (`if (r15 > r16)` -> `br 4`):
  //   0: `if (r15 > r16)`, 1: `if (r7 == 17)`, 2: `if (r7 == 16)`, 3: `if (r7 == 15)`, 4: `block` -> `done_state`!!
  // And inside phase 18/19 (`if (r17 == r20)` -> `br 4`):
  //   0: `if (r17 == r20)`, 1: `if (r7 == 17)`, 2: `if (r7 == 16)`, 3: `if (r7 == 15)`, 4: `block` -> `done_state`!!
  // EVERY SINGLE `br` DEPTH MATCHES `done_state` TO THE EXACT LABEL!!

  // ---- Phase 15 arm ----
  let labs15 = @basics.list_mk_icomb("CONS", @list.List([next_state, blk_labs]))
  let g15 = @bool.list_mk_forall(
    @list.List(open_vars),
    @basics.list_mk_icomb("sl_triple_g", @list.List(a[:5].to_owned() + [open_pre, parts(if15_op)[1], next_state, labs15])),
  )
  let req15 = "\{active_req} && \{cur_ph} == word(15)"
  let cnt15 = "sd_at(\{cur_xs},124)"
  let avail = "val(\{len})-\{cur_pos}"
  let k15 = "(if 10-\{cnt15} <= \{avail} { 10-\{cnt15} } else { \{avail} })"
  let p15_r124_call = ctx.call(g15, "header_read", [p, word("word(124)"), cur_xs, fp_p(req15)], c_regs)
  let p15_r124 = scalar_piece("gh15_r124", g15, sd_exp_view(c_regs, [], mem(cur_xs, req15)), p15_ops[:2].to_owned(), p15_r124_call.entry(), rws=base_rws, vcs=[@int.asm_arith_tac]).then_(p15_r124_call)
  let r15_regs = (pos_e : String, cnt_e : String, flg_e : String, b_e : String) => {
    mk_regs(pos_e, "word(15)", cnt_e, word("w9"), word("w10"), flg_e, b_e, word("w13"), word("w14"), word("w15"), word("w16"), word("w17"), word("w18"), word("w19"), word("w20"), word("w21"))
  }
  let p15_s124 = scalar_piece("gh15_s124", g15, p15_r124.exit_(), [p15_ops[3]], sd_exp_view(r15_regs("word(\{cur_pos})", "word(\{cnt15})", cur_flg, word("w12")), [], mem(cur_xs, req15)), rws=base_rws)

  // Inner 10-byte loop in phase 15 (rank `q` from `k15` down to `0`!)
  let q = "(q : Num)"
  let j15 = "(\{k15}-\{q})"
  let run15 = (k_e : String) => {
    "sd_gh_15_run(take(\{k_e},drop(val(\{off})+\{cur_pos},\{input})),\{cnt15},\{cur_pos},\{cur_xs},\{cur_flg})"
  }
  let r15_full = run15(k15)
  let i15_xs = "(ixs : \{bs})"
  let i15_flg = word("iflg")
  let i15_b = word("ib")
  let i15_prop = (q_e : String) => {
    let jj = "(\{k15}-\{q_e})"
    "\{req15} && \{q_e} <= \{k15} && LENGTH(\{i15_xs}) == LENGTH(\{cur_xs}) && val(\{i15_flg}) == sd_at(\{i15_xs},120) && " +
    "sd_gh_15_run(drop(\{jj},take(\{k15},drop(val(\{off})+\{cur_pos},\{input}))),\{cnt15}+\{jj},\{cur_pos}+\{jj},\{i15_xs},\{i15_flg}) == \{r15_full}"
  }
  let i15_inv = (q_e : String) => {
    let jj = "(\{k15}-\{q_e})"
    let regs = r15_regs("word(\{cur_pos}+\{jj})", "word(\{cnt15}+\{jj})", i15_flg, i15_b)
    beta_tm("(\{state_lambda} ∃ ixs : \{bs}, ∃ iflg : Word[32], ∃ ib : Word[32], st(NIL,\{values(regs)},\{mem(i15_xs, i15_prop(q_e))},vs,lc,gs,ms,h))")
  }
  let i15_done_prop = "\{req15} && LENGTH(\{i15_xs}) == LENGTH(\{cur_xs}) && val(\{i15_flg}) == sd_at(\{i15_xs},120) && \{r15_full} == (false,\{cur_pos}+\{k15},\{cnt15}+\{k15},\{i15_xs},\{i15_flg})"
  let i15_done = beta_tm(
    "(\{state_lambda} ∃ ixs : \{bs}, ∃ iflg : Word[32], ∃ ib : Word[32], st(NIL,\{values(r15_regs("word(\{cur_pos}+\{k15})", "word(\{cnt15}+\{k15})", i15_flg, i15_b))},\{mem(i15_xs, i15_done_prop)},vs,lc,gs,ms,h))",
  )
  let i15_back = beta_tm("(\{state_lambda} vs == NIL && (∃ t : Num, t < \{q} && (\{@term_syntax.print_term(i15_inv("(t : Num)"))})(NIL,lc,gs,ms,h)))")
  let l15_op = p15_ops[4]
  let l15_ops = @basics.dest_list(parts(l15_op)[1]).to_array()
  let l15_labs = @basics.list_mk_icomb("CONS", @list.List([i15_back, labs15]))
  let l15_open_vars = open_vars + [tm(q), tm(i15_xs), tm(i15_flg), tm(i15_b)]
  let l15_open_regs = r15_regs("word(\{cur_pos}+\{j15})", "word(\{cnt15}+\{j15})", i15_flg, i15_b)
  let l15_open_pre = sd_exp_view(l15_open_regs, [], mem(i15_xs, i15_prop(q)))
  let l15_goal = @bool.list_mk_forall(
    @list.List(l15_open_vars),
    @basics.list_mk_icomb("sl_triple_g", @list.List(a[:5].to_owned() + [l15_open_pre, parts(l15_op)[1], i15_done, l15_labs])),
  )
  let l15_cond = "word_and(wasm_bool(word_ilt((word(\{cnt15}+\{j15}) : Word[32]),word(10))),wasm_bool(word_igt(\{len},word(\{cur_pos}+\{j15}))))"
  let l15_test = scalar_piece("gh15_ltest", l15_goal, l15_open_pre, l15_ops[:7].to_owned(), sd_exp_view(l15_open_regs, [l15_cond], mem(i15_xs, i15_prop(q))), rws=base_rws)
  let l15_if_op = l15_ops[7]
  let l15_body = sd_arms(l15_if_op, 1)
  let l15_in_labs = @basics.list_mk_icomb("CONS", @list.List([i15_done, l15_labs]))
  let l15_bgoal = @bool.list_mk_forall(
    @list.List(l15_open_vars),
    @basics.list_mk_icomb("sl_triple_g", @list.List(a[:5].to_owned() + [l15_open_pre, parts(l15_if_op)[1], tm(@logic.sa_false), l15_in_labs])),
  )
  let l15_q_tac = seq([
    gh_valid_unfold,
    sd_rw_fact("sd_ilt_num", ["\{cnt15}+\{j15}", "10"], @int.asm_arith_tac),
    sd_rw_fact("sd_igt_word_num", [len, "\{cur_pos}+\{j15}"], @int.asm_arith_tac),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_and_wasm"), thm("wasm_bool_zero"), @class.thm("DE_MORGAN_THM")]))),
    @int.asm_arith_tac,
  ])
  let w15_idx = "word_add(\{off},word(\{cur_pos}+\{j15}))"
  let l15_active = "\{i15_prop(q)} && 0 < \{q}"
  let w15_call = ctx.call(l15_bgoal, "width", [src, w15_idx, input, fp_src(i15_xs, l15_active)], l15_open_regs)
  let w15_prep = scalar_piece(
    "gh15_wprep",
    l15_bgoal,
    sd_exp_view(l15_open_regs, [], mem(i15_xs, "\{i15_prop(q)} && !(\{l15_cond} == word(0))")),
    l15_body[:4].to_owned(),
    w15_call.entry(),
    rws=base_rws,
    vcs=[
      seq([
        gh_pos_le,
        @logic.have("0 < \{q}", l15_q_tac),
        sd_rw_fact("sd_val_add_num", [off, "\{cur_pos}+\{j15}"], @int.asm_arith_tac),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let b15 = "EL(val(\{off})+\{cur_pos}+\{j15},\{input})"
  let b15_zx = word("word_zx(\{b15})")
  let l15_regs_b = r15_regs("word(\{cur_pos}+\{j15}+1)", "word(\{cnt15}+\{j15})", i15_flg, b15_zx)
  let bad15_prop = "(\{cnt15}+\{j15} == 0 && !(val(\{b15}) == 31)) || (\{cnt15}+\{j15} == 1 && !(val(\{b15}) == 139)) || (\{cnt15}+\{j15} == 2 && !(val(\{b15}) == 8)) || (\{cnt15}+\{j15} == 3 && 32 <= val(\{b15}))"
  let bad15_w = "wasm_bool(\{bad15_prop})"
  let l15_chk_vc = seq([
    gh_valid_unfold,
    @logic.have("val(\{w15_idx}) == val(\{off})+\{cur_pos}+\{j15}", seq([
      sd_rw_fact("sd_val_add_num", [off, "\{cur_pos}+\{j15}"], @int.asm_arith_tac),
      @int.asm_arith_tac,
    ])),
    @tactics.pop_assum(u => seq([
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([u] + base_rws))),
      rw([u]),
    ])),
    @tactics.assume_tac(at("val_byte_bound", [b15])),
    @logic.have("val(\{b15_zx}) == val(\{b15})", rw([thm("sd_val_zx8")])),
    sd_rw_fact("sd_ige_word_num", [b15_zx, "32"], @int.asm_arith_tac),
    @logic.have(
      "(((word(\{cnt15}+\{j15}) : Word[32]) == word(0)) == (\{cnt15}+\{j15} == 0)) && " +
      "(((word(\{cnt15}+\{j15}) : Word[32]) == word(1)) == (\{cnt15}+\{j15} == 1)) && " +
      "(((word(\{cnt15}+\{j15}) : Word[32]) == word(2)) == (\{cnt15}+\{j15} == 2)) && " +
      "(((word(\{cnt15}+\{j15}) : Word[32]) == word(3)) == (\{cnt15}+\{j15} == 3)) && " +
      "((\{b15_zx} == word(31)) == (val(\{b15}) == 31)) && " +
      "((\{b15_zx} == word(139)) == (val(\{b15}) == 139)) && " +
      "((\{b15_zx} == word(8)) == (val(\{b15}) == 8))",
      seq([
        rw([@equal.gsym(@words.thm("VAL_EQ")), thm("sd_val_zx8")]),
        val_words_tac(),
        rw([]),
      ]),
    ),
    @tactics.pop_assum(u => seq([
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([u]))),
      rw([u, thm("sd_and_wasm_val")]),
    ])),
    arw([@wasm.thm("wasm_bool")]),
  ])
  let l15_check = scalar_piece(
    "gh15_chk",
    l15_bgoal,
    w15_call.exit_(),
    l15_body[5:17].to_owned(),
    sd_exp_view(l15_regs_b, [bad15_w], mem(i15_xs, l15_active)),
    rws=base_rws + [@equal.gsym(@words.thm("WORD_ADD"))],
    vcs=Array::make(4, l15_chk_vc),
  )
  // Bad byte branch: write_at(0, pos+j+1), publish(11, -1), return!
  let bad15_ops = sd_arms(l15_body[17], 1)
  let ixs_w0 = "sd_write(\{i15_xs},0,word(\{cur_pos}+\{j15}+1))"
  let l15_ok = "\{l15_active} && !(\{bad15_prop})"
  let bad15_post = sd_exp_view(l15_regs_b, [], mem(i15_xs, l15_ok))
  let bad15_goal = sd_with_lab(l15_bgoal, bad15_post)
  let bad15_w0 = ctx.call(bad15_goal, "write_at", [p, word("word(0)"), word("word(\{cur_pos}+\{j15}+1)"), i15_xs, fp_p(l15_active)], l15_regs_b)
  let bad15_w0_p = scalar_piece("gh15_bw0", bad15_goal, sd_exp_view(l15_regs_b, [], mem(i15_xs, l15_active)), bad15_ops[:3].to_owned(), bad15_w0.entry(), rws=base_rws, vcs=[@int.asm_arith_tac]).then_(bad15_w0)
  let bad15_pub = ctx.call(bad15_goal, "publish", [p, word("word(11)"), word("word(4294967295)"), ixs_w0, fp_p(l15_active)], l15_regs_b)
  let bad15_pub_p = scalar_piece("gh15_bpub", bad15_goal, bad15_w0_p.exit_(), bad15_ops[4:7].to_owned(), bad15_pub.entry(), rws=base_rws, vcs=[seq([sd_fact("sd_write_view", [i15_xs, "0", word("word(\{cur_pos}+\{j15}+1)")], @int.asm_arith_tac), @int.asm_arith_tac])]).then_(bad15_pub)
  let use_run15_eq = @tactics.first_x_assum(u => {
    if @basics.is_eq(@kernel.concl(u)) &&
      @logic.head_name(@equal.lhs(@kernel.concl(u))) == "sd_gh_15_run" {
      rw([@equal.gsym(u)])
    } else {
      @tactics.no_tac
    }
  })
  let drop_cons_tac = seq([
    gh_pos_le,
    @logic.have(
      "drop(\{j15},take(\{k15},drop(val(\{off})+\{cur_pos},\{input}))) == CONS(\{b15},drop(SUC(\{j15}),take(\{k15},drop(val(\{off})+\{cur_pos},\{input}))))",
      seq([
        @logic.have("\{j15} < LENGTH(take(\{k15},drop(val(\{off})+\{cur_pos},\{input})))", seq([sd_fact("length_take", ["drop(val(\{off})+\{cur_pos},\{input})", k15], seq([rw([thm("length_drop")]), @int.asm_arith_tac])), @int.asm_arith_tac])),
        sd_fact("sd_drop_suc_cons", [j15, "take(\{k15},drop(val(\{off})+\{cur_pos},\{input}))"], arw([])),
        sd_fact("el_take", ["drop(val(\{off})+\{cur_pos},\{input})", k15, j15], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
        sd_fact("el_drop", [input, "val(\{off})+\{cur_pos}", j15], @int.asm_arith_tac),
        arw([@arith.thm("ADD_ASSOC")]),
      ]),
    ),
  ])
  let bad15_ret = sd_return_with(
    bad15_w0_p.then_(bad15_pub_p),
    seq([
      @logic.beta_goal(),
      strip,
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("wasm_bool_zero"), @class.taut(tm("∀ p : Bool, !(!p) == p"))]))),
      drop_cons_tac,
      @logic.have(
        "\{loop_res} == (true,\{sd_publish(ixs_w0, "word(11)", "word(4294967295)")},\{cur_pos}+\{j15}+1,word(11))",
        seq([
          use_loop_eq,
          arw([thm("sd_gh_loop")] + base_rws),
          use_run15_eq,
          arw([thm("sd_gh_15_run"), @pair.thm("FST"), @pair.thm("SND"), @arith.thm("ADD1")] + base_rws),
        ]),
      ),
      sd_witness(["(NIL : List[Value])", values(["word(4294967295)"])]),
      arw([thm("st"), @lists.thm("APPEND"), thm("sd_gzip_hdr_out"), @pair.thm("FST"), @pair.thm("SND")] + base_rws),
    ]),
    hyp=tm("!(\{bad15_w} == word(0))"),
  )
  let bad15_no = scalar_piece("gh15_bno", bad15_goal, sd_exp_view(l15_regs_b, [], mem(i15_xs, l15_active)), [], sd_exp_view(l15_regs_b, [], mem(i15_xs, l15_active)), rws=base_rws)
  let bad15_no_p = bad15_no.post_under(bad15_post, tm("\{bad15_w} == word(0)"), seq([open_entail, arw(base_rws)]), tm("true"))
  let bad15_if = branch(l15_body[17], bad15_w, bad15_ret, bad15_no_p, bad15_post)

  // if (cnt == 3) { write_at(p, 120, r11 = b15_zx) }
  let t_cnt3 = "wasm_bool((word(\{cnt15}+\{j15}) : Word[32]) == word(3))"
  let cmp_cnt3 = scalar_piece("gh15_c3", l15_bgoal, bad15_if.exit_(), l15_body[18:21].to_owned(), sd_exp_view(l15_regs_b, [t_cnt3], mem(i15_xs, l15_ok)), rws=base_rws)
  let c3_ops = sd_arms(l15_body[21], 1)
  let l15_regs_f = r15_regs("word(\{cur_pos}+\{j15}+1)", "word(\{cnt15}+\{j15})", b15_zx, b15_zx)
  let next_ixs = "(if \{cnt15}+\{j15} == 3 { sd_write(\{i15_xs},120,\{b15_zx}) } else { \{i15_xs} })"
  let next_iflg = "(if \{cnt15}+\{j15} == 3 { \{b15_zx} } else { \{i15_flg} })"
  let l15_regs_after = r15_regs("word(\{cur_pos}+\{j15}+1)", "word(\{cnt15}+\{j15})", next_iflg, b15_zx)
  let c3_post = sd_exp_view(l15_regs_after, [], mem(next_ixs, l15_ok))
  let c3_goal = sd_with_lab(l15_bgoal, c3_post)
  let c3_w120 = ctx.call(c3_goal, "write_at", [p, word("word(120)"), b15_zx, i15_xs, fp_p(l15_ok)], l15_regs_f)
  let no_bad15 = (t : @tactics.Tactic) => {
    seq([
      @tactics.undisch_tac(tm("!(\{bad15_prop})")),
      @tactics.disch_then(_ => t),
    ])
  }
  let c3_yes = scalar_piece("gh15_w120", c3_goal, sd_exp_view(l15_regs_b, [], mem(i15_xs, l15_ok)), c3_ops[:4].to_owned(), c3_w120.entry(), rws=base_rws, vcs=[no_bad15(@int.asm_arith_tac)]).then_(c3_w120)
  let c3_no = scalar_piece("gh15_c3no", c3_goal, sd_exp_view(l15_regs_b, [], mem(i15_xs, l15_ok)), [], sd_exp_view(l15_regs_b, [], mem(i15_xs, l15_ok)), rws=base_rws)
  let c3_if = branch(
    l15_body[21],
    t_cnt3,
    c3_yes.post_under(c3_post, tm("!(\{t_cnt3} == word(0))"), seq([open_entail, gh_valid_unfold, @logic.have("\{cnt15}+\{j15} == 3", no_bad15(seq([sd_rw_fact("sd_eq_num", ["\{cnt15}+\{j15}", "3"], @int.asm_arith_tac), arw(base_rws)]))), arw(base_rws + [@class.thm("ETA_AX")])]), tm("true")),
    c3_no.post_under(c3_post, tm("\{t_cnt3} == word(0)"), seq([open_entail, gh_valid_unfold, @logic.have("!(\{cnt15}+\{j15} == 3)", no_bad15(seq([sd_rw_fact("sd_eq_num", ["\{cnt15}+\{j15}", "3"], @int.asm_arith_tac), arw(base_rws)]))), arw(base_rws + [@class.thm("ETA_AX")])]), tm("true")),
    c3_post,
  )
  // r8 += 1; br 1
  let l15_step = scalar_piece(
    "gh15_step",
    l15_bgoal,
    c3_if.exit_(),
    l15_body[22:].to_owned(),
    tm(@logic.sa_false),
    rws=base_rws,
    vcs=[
      seq([
        @tactics.undisch_tac(tm("!(\{bad15_prop})")),
        @tactics.disch_then(h_ok => seq([
          drop_cons_tac,
          sd_witness(["\{q}-1"]),
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([
              @int.asm_arith_tac,
              seq([
                sd_witness([next_ixs]),
                @logic.have("\{k15}-(\{q}-1) == SUC(\{j15})", @int.asm_arith_tac),
                @logic.have(
                  "LENGTH(\{next_ixs}) == LENGTH(\{cur_xs}) && val(\{next_iflg}) == sd_at(\{next_ixs},120)",
                  @tactics.thenl(
                    @class.asm_cases_tac(tm("\{cnt15}+\{j15} == 3")),
                    @list.List([
                      seq([
                        arw([]),
                        sd_fact("sd_write_view", [i15_xs, "120", b15_zx], @int.asm_arith_tac),
                        arw([]),
                      ]),
                      arw([]),
                    ]),
                  ),
                ),
                @tactics.assume_tac(h_ok),
                use_run15_eq,
                arw([thm("st"), thm("sd_gh_15_run"), @equal.gsym(@words.thm("WORD_ADD")), @arith.thm("ADD1"), @arith.thm("ADD_ASSOC")]),
                @tactics.repeat_tac(@tactics.conj_tac),
                @tactics.try_tac(@logic.solve(seq([@tactics.ap_term_tac, @int.arith_tac]))),
                @tactics.try_tac(@logic.solve(seq([@tactics.undisch_tac(tm("\{q} <= \{k15}")), @int.arith_tac]))),
                @tactics.try_tac(@logic.solve(no_bad15(@int.asm_arith_tac))),
              ]),
            ]),
          ),
        ])),
      ]),
    ],
  )
  let l15_yes = w15_prep.then_(w15_call).then_(l15_check).then_(bad15_if).then_(cmp_cnt3).then_(c3_if).then_(l15_step)
  let l15_no = scalar_piece(
    "gh15_lno",
    l15_bgoal,
    sd_exp_view(l15_open_regs, [], mem(i15_xs, "\{i15_prop(q)} && \{l15_cond} == word(0)")),
    [],
    i15_done,
    rws=base_rws,
    vcs=[
      seq([
        @logic.have("\{q} == 0", l15_q_tac),
        sd_witness([i15_xs]),
        @logic.have(
          "drop(\{k15},take(\{k15},drop(val(\{off})+\{cur_pos},\{input}))) == NIL",
          seq([
            gh_pos_le,
            @tactics.mp_tac(at("sd_drop_length", ["take(\{k15},drop(val(\{off})+\{cur_pos},\{input}))"])),
            sd_fact("length_take", ["drop(val(\{off})+\{cur_pos},\{input})", k15], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
            arw([]),
          ]),
        ),
        use_run15_eq,
        arw([thm("st"), @arith.thm("SUB_0"), thm("sd_gh_15_run")]),
      ]),
    ],
  )
  let l15_if = branch(
    l15_if_op,
    l15_cond,
    sd_guard_pre(l15_yes, l15_open_pre, tm("!(\{l15_cond} == word(0))"), base_rws),
    sd_guard_pre(l15_no, l15_open_pre, tm("\{l15_cond} == word(0)"), base_rws),
    i15_done,
  )
  let l15_iter_open = l15_test.then_(l15_if)
  // Pack inner existentials (ixs, iflg, ib) for Piece::ranked!
  let l15_pack_ex = (pc : Piece) => {
    sd_pack_ex(pc, [tm(i15_xs), tm(i15_flg), tm(i15_b)])
  }
  let l15_enter = scalar_piece(
    "gh15_lenter",
    g15,
    p15_s124.exit_(),
    [],
    i15_inv(k15),
    rws=base_rws,
    vcs=[
      seq([
        gh_pos_le,
        sd_witness([cur_xs]),
        arw([thm("st"), @arith.thm("SUB_REFL"), @wasm.thm("drop"), @arith.thm("ADD_CLAUSES")]),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let l15_loop = l15_pack_ex(l15_iter_open).ranked(
    "sd_gh15_loop",
    "q",
    "10",
    @term_syntax.print_term(i15_inv(k15)),
    rw([]),
    seq([
      rw([thm("st")]),
      gen,
      @tactics.disch_then(@tactics.strip_assume_tac),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          arw([]),
          seq([
            sd_witness([k15]),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                @int.asm_arith_tac,
                seq([sd_witness([i15_xs, i15_flg, i15_b]), arw([])]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )

  // Post-inner-loop of phase 15 (unpacked ixs, iflg, ib):
  let p15_post_regs = r15_regs("word(\{cur_pos}+\{k15})", "word(\{cnt15}+\{k15})", i15_flg, i15_b)
  let p15_post_pre = sd_exp_view(p15_post_regs, [], mem(i15_xs, i15_done_prop))
  let p15_post_goal = @bool.list_mk_forall(
    @list.List(open_vars + [tm(i15_xs), tm(i15_flg), tm(i15_b)]),
    @basics.list_mk_icomb("sl_triple_g", @list.List(a[:5].to_owned() + [p15_post_pre, @lists.mk_list(@list.List(p15_ops[5:].to_owned()), @kernel.type_of(tm("Drop"))), next_state, labs15])),
  )
  let t_lt10 = "wasm_bool(word_ilt((word(\{cnt15}+\{k15}) : Word[32]),word(10)))"
  let p15_cmp10 = scalar_piece("gh15_cmp10", p15_post_goal, p15_post_pre, p15_ops[5:8].to_owned(), sd_exp_view(p15_post_regs, [t_lt10], mem(i15_xs, i15_done_prop)), rws=base_rws)
  let lt10_ops = sd_arms(p15_ops[8], 1)
  let ixs_save15 = "sd_write(\{i15_xs},124,word(\{cnt15}+\{k15}))"
  let p15_done10 = "\{i15_done_prop} && \{t_lt10} == word(0)"
  let lt10_post = sd_exp_view(p15_post_regs, [], mem(i15_xs, p15_done10))
  let lt10_goal = sd_with_lab(p15_post_goal, lt10_post)
  let lt10_yes_base = {
    let pre_y = sd_exp_view(p15_post_regs, [], mem(i15_xs, "\{i15_done_prop} && !(\{t_lt10} == word(0))"))
    let w_y = ctx.call(lt10_goal, "write_at", [p, word("word(124)"), word("word(\{cnt15}+\{k15})"), i15_xs, fp_p("\{i15_done_prop} && !(\{t_lt10} == word(0))")], p15_post_regs)
    let wp_y = scalar_piece("gh15_wy", lt10_goal, pre_y, lt10_ops[:3].to_owned(), w_y.entry(), rws=base_rws, vcs=[@int.asm_arith_tac]).then_(w_y)
    let br_y = scalar_piece(
      "gh15_bry",
      lt10_goal,
      wp_y.exit_(),
      [lt10_ops[4]],
      tm(@logic.sa_false),
      rws=base_rws,
      vcs=[
        seq([
          gh_valid_unfold,
          @logic.have("\{cnt15}+\{k15} < 10", seq([
            sd_rw_fact("sd_ilt_num", ["\{cnt15}+\{k15}", "10"], @int.asm_arith_tac),
            arw(base_rws),
            @int.asm_arith_tac,
          ])),
          sd_fact("sd_write_view", [i15_xs, "124", word("word(\{cnt15}+\{k15})")], @int.asm_arith_tac),
          sd_fact("sd_write_other32", [i15_xs, "124", word("word(\{cnt15}+\{k15})"), "120"], @int.asm_arith_tac),
          sd_witness(["(NIL : List[Value])", "(NIL : List[Value])"]),
          rw([@lists.thm("APPEND")]),
          sd_witness([ixs_save15, "\{cur_pos}+\{k15}"]),
          use_loop_eq,
          arw([thm("st"), thm("sd_gh_valid"), thm("sd_gh_loop"), @pair.thm("FST"), @pair.thm("SND")] + phase_neqs),
          val_words_tac(),
          @int.asm_arith_tac,
        ]),
      ],
    )
    wp_y.then_(br_y)
  }
  let lt10_no = scalar_piece("gh15_lt10_no", lt10_goal, p15_post_pre, [], p15_post_pre, rws=base_rws)
  let lt10_if = branch(
    p15_ops[8],
    t_lt10,
    sd_guard_pre(lt10_yes_base, p15_post_pre, tm("!(\{t_lt10} == word(0))"), base_rws),
    lt10_no,
    lt10_post,
  )
  let ixs_c15 = "sd_write(\{i15_xs},124,word(0))"
  let p15_c124 = ctx.call(p15_post_goal, "write_at", [p, word("word(124)"), word("word(0)"), i15_xs, fp_p(p15_done10)], p15_post_regs)
  let p15_c124_p = scalar_piece("gh15_c124", p15_post_goal, lt10_if.exit_(), p15_ops[9:12].to_owned(), p15_c124.entry(), rws=base_rws, vcs=[@int.asm_arith_tac]).then_(p15_c124)
  let p15_gn = ctx.call(p15_post_goal, "gzip_next", [i15_flg, word("word(15)"), mem(ixs_c15, p15_done10)], p15_post_regs)
  let p15_gn_p = scalar_piece("gh15_gn", p15_post_goal, p15_c124_p.exit_(), p15_ops[13:15].to_owned(), p15_gn.entry(), rws=base_rws).then_(p15_gn)
  let p15_fin = scalar_piece(
    "gh15_fin",
    p15_post_goal,
    p15_gn_p.exit_(),
    [],
    next_state,
    rws=base_rws,
    vcs=[
      seq([
        gh_valid_unfold,
        @logic.have("!(\{cnt15}+\{k15} < 10)", cmp_from_wb("sd_ilt_num", ["\{cnt15}+\{k15}", "10"])),
        sd_fact("sd_write_view", [i15_xs, "124", word("word(0)")], @int.asm_arith_tac),
        sd_fact("sd_write_other32", [i15_xs, "124", word("word(0)"), "120"], @int.asm_arith_tac),
        sd_fact("sd_gh_next_rank", [i15_flg, word("word(15)")], rw([])),
        @logic.have("sd_gh_rank(sd_gzip_next(\{i15_flg},word(15))) <= \{r}-1", @int.asm_arith_tac),
        sd_fact("sd_gh_valid_next", [ixs_c15, "\{cur_pos}+\{k15}", "sd_gzip_next(\{i15_flg},word(15))", i15_flg, len], seq([arw([@words.thm("VAL_WORD_0")]), @int.asm_arith_tac])),
        sd_witness([ixs_c15, "\{cur_pos}+\{k15}"]),
        use_loop_eq,
        arw([thm("st"), thm("sd_gh_loop"), @pair.thm("FST"), @pair.thm("SND"), @words.thm("VAL_WORD_0"), @arith.thm("SUC_SUB1")] + phase_neqs),
        @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      ]),
    ],
  )
  let p15_post_open = p15_cmp10.then_(lt10_if).then_(p15_c124_p).then_(p15_gn_p).then_(p15_fin)
  let p15_post = sd_pack_ex(p15_post_open, [tm(i15_xs), tm(i15_flg), tm(i15_b)])
  let p15_arm = p15_r124.then_(p15_s124).then_(l15_enter).then_(l15_loop).then_(p15_post)

  // ---- Phases 16, 17, 18/19 arm ----
  let req16p = "\{active_req} && !(\{cur_ph} == word(15))"
  let g16p = @bool.list_mk_forall(
    @list.List(open_vars),
    @basics.list_mk_icomb("sl_triple_g", @list.List(a[:5].to_owned() + [sd_exp_view(c_regs, [], mem(cur_xs, req16p)), parts(if15_op)[2], next_state, labs15])),
  )
  let t16 = "wasm_bool(\{cur_ph} == word(16))"
  let cmp16 = scalar_piece("gh_cmp16", g16p, sd_exp_view(c_regs, [], mem(cur_xs, req16p)), p16_plus_ops[:3].to_owned(), sd_exp_view(c_regs, [t16], mem(cur_xs, req16p)), rws=base_rws)
  let if16_op = p16_plus_ops[3]
  let p16_ops = sd_arms(if16_op, 1)
  let p17_plus_ops = sd_arms(if16_op, 2)
  let labs16 = @basics.list_mk_icomb("CONS", @list.List([next_state, labs15]))

  // ---- Phase 16 arm (2-byte LE XLEN) ----
  let req16 = "\{req16p} && \{cur_ph} == word(16)"
  let g16 = @bool.list_mk_forall(
    @list.List(open_vars),
    @basics.list_mk_icomb("sl_triple_g", @list.List(a[:5].to_owned() + [sd_exp_view(c_regs, [], mem(cur_xs, req16)), parts(if16_op)[1], next_state, labs16])),
  )
  let cnt16 = "sd_at(\{cur_xs},124)"
  let acc16 = word("word(sd_at(\{cur_xs},128))")
  let k16 = "(if 2-\{cnt16} <= \{avail} { 2-\{cnt16} } else { \{avail} })"
  let r16_regs = (pos_e : String, cnt_e : String, acc_e : String, b_e : String) => {
    mk_regs(pos_e, "word(16)", word("w8"), cnt_e, word("w10"), cur_flg, word("w12"), acc_e, word("w14"), word("w15"), word("w16"), word("w17"), b_e, word("w19"), word("w20"), word("w21"))
  }
  let p16_r124 = ctx.call(g16, "header_read", [p, word("word(124)"), cur_xs, fp_p(req16)], c_regs)
  let p16_r124_p = scalar_piece("gh16_r124", g16, sd_exp_view(c_regs, [], mem(cur_xs, req16)), p16_ops[:2].to_owned(), p16_r124.entry(), rws=base_rws, vcs=[@int.asm_arith_tac]).then_(p16_r124)
  let p16_s124 = scalar_piece("gh16_s124", g16, p16_r124_p.exit_(), [p16_ops[3]], sd_exp_view(r16_regs("word(\{cur_pos})", "word(\{cnt16})", word("w13"), word("w18")), [], mem(cur_xs, req16)), rws=base_rws)
  let p16_r128 = ctx.call(g16, "header_read", [p, word("word(128)"), cur_xs, fp_p(req16)], r16_regs(word("word(\{cur_pos})"), word("word(\{cnt16})"), word("w13"), word("w18")))
  let p16_r128_p = scalar_piece("gh16_r128", g16, p16_s124.exit_(), p16_ops[4:6].to_owned(), p16_r128.entry(), rws=base_rws, vcs=[@int.asm_arith_tac]).then_(p16_r128)
  let p16_s128 = scalar_piece("gh16_s128", g16, p16_r128_p.exit_(), [p16_ops[7]], sd_exp_view(r16_regs("word(\{cur_pos})", "word(\{cnt16})", acc16, word("w18")), [], mem(cur_xs, req16)), rws=base_rws)

  let j16 = "(\{k16}-\{q})"
  let acc16_j = (k_e : String) => "sd_gh_le2(take(\{k_e},drop(val(\{off})+\{cur_pos},\{input})),\{cnt16},\{acc16})"
  let prev_b16 = (k_e : String) => "(if \{k_e} == 0 { \{word("w18")} } else { word_zx(EL(val(\{off})+\{cur_pos}+(\{k_e}-1),\{input})) })"
  let l16_inv = (qv : String) => {
    let jj = "(\{k16}-\{qv})"
    sd_exp_view(r16_regs("word(\{cur_pos}+\{jj})", "word(\{cnt16}+\{jj})", acc16_j(jj), prev_b16(jj)), [], mem(cur_xs, "\{req16} && \{qv} <= \{k16}"))
  }
  let l16_ranked = l16_inv(q)
  let l16_start = sd_exp_view(r16_regs("word(\{cur_pos})", "word(\{cnt16})", acc16_j("0"), prev_b16("0")), [], mem(cur_xs, req16))
  let l16_done = sd_exp_view(r16_regs("word(\{cur_pos}+\{k16})", "word(\{cnt16}+\{k16})", acc16_j(k16), prev_b16(k16)), [], mem(cur_xs, req16))
  let l16_back = beta_tm("(\{state_lambda} vs == NIL && (∃ t : Num, t < \{q} && (\{@term_syntax.print_term(l16_inv("(t : Num)"))})(NIL,lc,gs,ms,h)))")
  let l16_op = p16_ops[8]
  let l16_ops = @basics.dest_list(parts(l16_op)[1]).to_array()
  let l16_labs = @basics.list_mk_icomb("CONS", @list.List([l16_back, labs16]))
  let l16_goal = @bool.list_mk_forall(
    @list.List(open_vars + [tm(q)]),
    @basics.list_mk_icomb("sl_triple_g", @list.List(a[:5].to_owned() + [l16_ranked, parts(l16_op)[1], l16_done, l16_labs])),
  )
  let l16_cond = "word_and(wasm_bool(word_ilt((word(\{cnt16}+\{j16}) : Word[32]),word(2))),wasm_bool(word_igt(\{len},word(\{cur_pos}+\{j16}))))"
  let l16_regs_j = r16_regs("word(\{cur_pos}+\{j16})", "word(\{cnt16}+\{j16})", acc16_j(j16), prev_b16(j16))
  let l16_test = scalar_piece("gh16_ltest", l16_goal, l16_ranked, l16_ops[:7].to_owned(), sd_exp_view(l16_regs_j, [l16_cond], mem(cur_xs, "\{req16} && \{q} <= \{k16}")), rws=base_rws)
  let l16_if_op = l16_ops[7]
  let l16_body = sd_arms(l16_if_op, 1)
  let l16_bgoal = @bool.list_mk_forall(
    @list.List(open_vars + [tm(q)]),
    @basics.list_mk_icomb("sl_triple_g", @list.List(a[:5].to_owned() + [l16_ranked, parts(l16_if_op)[1], tm(@logic.sa_false), @basics.list_mk_icomb("CONS", @list.List([l16_done, l16_labs]))])),
  )
  let l16_q_tac = seq([
    gh_valid_unfold,
    sd_rw_fact("sd_ilt_num", ["\{cnt16}+\{j16}", "2"], pure_arith_tac),
    sd_rw_fact("sd_igt_word_num", [len, "\{cur_pos}+\{j16}"], pure_arith_tac),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_and_wasm"), thm("wasm_bool_zero"), @class.thm("DE_MORGAN_THM")]))),
    pure_arith_tac,
  ])
  let w16_idx = "word_add(\{off},word(\{cur_pos}+\{j16}))"
  let w16_call = ctx.call(l16_bgoal, "width", [src, w16_idx, input, fp_src(cur_xs, "\{req16} && \{q} <= \{k16} && 0 < \{q}")], l16_regs_j)
  let w16_prep = scalar_piece(
    "gh16_wprep",
    l16_bgoal,
    sd_exp_view(l16_regs_j, [], mem(cur_xs, "\{req16} && \{q} <= \{k16} && !(\{l16_cond} == word(0))")),
    l16_body[:4].to_owned(),
    w16_call.entry(),
    rws=base_rws,
    vcs=[
      seq([
        gh_pos_le,
        @logic.have("0 < \{q}", l16_q_tac),
        sd_rw_fact("sd_val_add_num", [off, "\{cur_pos}+\{j16}"], pure_arith_tac),
        pure_arith_tac,
      ]),
    ],
  )
  let l16_step = scalar_piece(
    "gh16_lstep",
    l16_bgoal,
    w16_call.exit_(),
    l16_body[5:].to_owned(),
    tm(@logic.sa_false),
    rws=base_rws,
    vcs=[
      seq([
        sd_witness(["\{q}-1"]),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            pure_arith_tac,
            seq([
              gh_valid_unfold,
              @logic.have("val(\{w16_idx}) == val(\{off})+\{cur_pos}+\{j16}", seq([
                sd_rw_fact("sd_val_add_num", [off, "\{cur_pos}+\{j16}"], pure_arith_tac),
                pure_arith_tac,
              ])),
              @logic.have("\{k16}-(\{q}-1) == SUC(\{j16})", pure_arith_tac),
              @logic.have("\{j16} < LENGTH(drop(val(\{off})+\{cur_pos},\{input}))", seq([rw([thm("length_drop")]), pure_arith_tac])),
              @logic.have("((word(\{cnt16}+\{j16}) : Word[32]) == word(0)) == (\{cnt16}+\{j16} == 0)", seq([
                rw([@equal.gsym(@words.thm("VAL_EQ"))]),
                val_words_tac(),
                rw([]),
              ])),
              sd_fact("el_drop", [input, "val(\{off})+\{cur_pos}", j16], pure_arith_tac),
              sd_fact("sd_gh_le2_take_suc", ["drop(val(\{off})+\{cur_pos},\{input})", j16, cnt16, acc16], arw([])),
              arw([thm("st"), @equal.gsym(@words.thm("WORD_ADD")), @nums.thm("NOT_SUC"), @arith.thm("SUC_SUB1")]),
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.try_tac(@logic.solve(seq([@tactics.ap_term_tac, @int.arith_tac]))),
              @tactics.try_tac(@logic.solve(arw([@arith.thm("ADD_ASSOC")]))),
              @tactics.try_tac(@logic.solve(seq([@tactics.undisch_tac(tm("\{q} <= \{k16}")), @int.arith_tac]))),
              @tactics.try_tac(@logic.solve(pure_arith_tac)),
            ]),
          ]),
        ),
      ]),
    ],
  )
  let l16_yes = w16_prep.then_(w16_call).then_(l16_step)
  let l16_no = scalar_piece("gh16_lno", l16_bgoal, sd_exp_view(l16_regs_j, [], mem(cur_xs, "\{req16} && \{q} <= \{k16} && \{l16_cond} == word(0)")), [], l16_done, rws=base_rws, vcs=[seq([@logic.have("\{q} == 0", l16_q_tac), arw([thm("st"), @arith.thm("SUB_0")])])])
  let l16_if = branch(l16_if_op, l16_cond, sd_guard_pre(l16_yes, l16_ranked, tm("!(\{l16_cond} == word(0))"), base_rws), sd_guard_pre(l16_no, l16_ranked, tm("\{l16_cond} == word(0)"), base_rws), l16_done)
  let l16_enter = scalar_piece("gh16_lenter", g16, p16_s128.exit_(), [], l16_start, rws=base_rws + [@wasm.thm("take"), thm("sd_gh_le2"), @arith.thm("ADD_CLAUSES")])
  let l16_loop = l16_test.then_(l16_if).ranked(
    "sd_gh16_loop",
    "q",
    "2",
    @term_syntax.print_term(l16_start),
    rw([]),
    seq([rw([thm("st")]), @logic.beta_goal(), gen, @tactics.disch_then(@tactics.strip_assume_tac), @tactics.thenl(@tactics.conj_tac, @list.List([arw([]), seq([sd_witness([k16]), @tactics.thenl(@tactics.conj_tac, @list.List([@int.asm_arith_tac, seq([arw([@arith.thm("SUB_REFL"), @wasm.thm("take"), thm("sd_gh_le2"), @arith.thm("ADD_CLAUSES")]), @int.asm_arith_tac])]))])]))]),
  )

  // Post-loop phase 16
  let regs16_end = r16_regs("word(\{cur_pos}+\{k16})", "word(\{cnt16}+\{k16})", acc16_j(k16), prev_b16(k16))
  let t16_lt2 = "wasm_bool(word_ilt((word(\{cnt16}+\{k16}) : Word[32]),word(2)))"
  let p16_cmp2 = scalar_piece("gh16_cmp2", g16, l16_done, p16_ops[9:12].to_owned(), sd_exp_view(regs16_end, [t16_lt2], mem(cur_xs, req16)), rws=base_rws)
  let lt2_ops = sd_arms(p16_ops[12], 1)
  let xs16_s1 = "sd_write(\{cur_xs},124,word(\{cnt16}+\{k16}))"
  let xs16_save = "sd_write(\{xs16_s1},128,\{acc16_j(k16)})"
  let req16_done = "\{req16} && \{t16_lt2} == word(0)"
  let lt2_post = sd_exp_view(regs16_end, [], mem(cur_xs, req16_done))
  let lt2_goal = sd_with_lab(g16, lt2_post)
  let lt2_yes = {
    let req_y = "\{req16} && !(\{t16_lt2} == word(0))"
    let w1 = ctx.call(lt2_goal, "write_at", [p, word("word(124)"), word("word(\{cnt16}+\{k16})"), cur_xs, fp_p(req_y)], regs16_end)
    let w1_p = scalar_piece("gh16_s124w", lt2_goal, sd_exp_view(regs16_end, [], mem(cur_xs, req_y)), lt2_ops[:3].to_owned(), w1.entry(), rws=base_rws, vcs=[@int.asm_arith_tac]).then_(w1)
    let w2 = ctx.call(lt2_goal, "write_at", [p, word("word(128)"), acc16_j(k16), xs16_s1, fp_p(req_y)], regs16_end)
    let w2_p = scalar_piece("gh16_s128w", lt2_goal, w1_p.exit_(), lt2_ops[4:7].to_owned(), w2.entry(), rws=base_rws, vcs=[seq([sd_fact("sd_write_view", [cur_xs, "124", word("word(\{cnt16}+\{k16})")], @int.asm_arith_tac), @int.asm_arith_tac])]).then_(w2)
    let br3 = scalar_piece(
      "gh16_br3",
      lt2_goal,
      w2_p.exit_(),
      [lt2_ops[8]],
      tm(@logic.sa_false),
      rws=base_rws,
      vcs=[
        seq([
          gh_valid_unfold,
          @logic.have("\{cnt16}+\{k16} < 2", cmp_from_wb("sd_ilt_num", ["\{cnt16}+\{k16}", "2"])),
          sd_fact("sd_write_view", [cur_xs, "124", word("word(\{cnt16}+\{k16})")], @int.asm_arith_tac),
          sd_fact("sd_write_view", [xs16_s1, "128", acc16_j(k16)], @int.asm_arith_tac),
          sd_fact("sd_write_other32", [cur_xs, "124", word("word(\{cnt16}+\{k16})"), "120"], @int.asm_arith_tac),
          sd_fact("sd_write_other32", [xs16_s1, "128", acc16_j(k16), "120"], @int.asm_arith_tac),
          sd_fact("sd_write_other32", [xs16_s1, "128", acc16_j(k16), "124"], @int.asm_arith_tac),
          @logic.have(
            "val(\{acc16_j(k16)}) < 256 || !(\{cnt16}+\{k16} == 1)",
            @tactics.thenl(
              @class.asm_cases_tac(tm("\{cnt16} == 0 && \{k16} == 1")),
              @list.List([
                seq([
                  @logic.split_conjs(),
                  sd_fact("sd_take_1_cons", ["drop(val(\{off})+\{cur_pos},\{input})"], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
                  arw([thm("sd_gh_le2"), thm("sd_val_zx8")]),
                  @tactics.assume_tac(at("val_byte_bound", ["EL(0,drop(val(\{off})+\{cur_pos},\{input}))"])),
                  @int.asm_arith_tac,
                ]),
                @tactics.thenl(
                  @class.asm_cases_tac(tm("\{k16} == 0")),
                  @list.List([
                    seq([
                      arw([@wasm.thm("take"), thm("sd_gh_le2")]),
                      val_words_tac(),
                      @int.asm_arith_tac,
                    ]),
                    @int.asm_arith_tac,
                  ]),
                ),
              ]),
            ),
          ),
          sd_witness(["(NIL : List[Value])", "(NIL : List[Value])"]),
          rw([@lists.thm("APPEND")]),
          sd_witness([xs16_save, "\{cur_pos}+\{k16}"]),
          use_loop_eq,
          arw([thm("st"), thm("sd_gh_valid"), thm("sd_gh_loop"), @pair.thm("FST"), @pair.thm("SND")] + phase_neqs),
          val_words_tac(),
          @int.asm_arith_tac,
        ]),
      ],
    )
    w1_p.then_(w2_p).then_(br3)
  }
  let lt2_no = scalar_piece("gh16_lt2no", lt2_goal, l16_done, [], l16_done, rws=base_rws)
  let lt2_if = branch(p16_ops[12], t16_lt2, sd_guard_pre(lt2_yes, l16_done, tm("!(\{t16_lt2} == word(0))"), base_rws), lt2_no, lt2_post)
  let xs16_c1 = "sd_write(\{cur_xs},124,word(0))"
  let xs16_clear = "sd_write(\{xs16_c1},128,word(0))"
  let p16_c1 = ctx.call(g16, "write_at", [p, word("word(124)"), word("word(0)"), cur_xs, fp_p(req16_done)], regs16_end)
  let p16_c1_p = scalar_piece("gh16_c124", g16, lt2_if.exit_(), p16_ops[13:16].to_owned(), p16_c1.entry(), rws=base_rws, vcs=[@int.asm_arith_tac]).then_(p16_c1)
  let p16_c2 = ctx.call(g16, "write_at", [p, word("word(128)"), word("word(0)"), xs16_c1, fp_p(req16_done)], regs16_end)
  let p16_c2_p = scalar_piece("gh16_c128", g16, p16_c1_p.exit_(), p16_ops[17:20].to_owned(), p16_c2.entry(), rws=base_rws, vcs=[seq([sd_fact("sd_write_view", [cur_xs, "124", word("word(0)")], @int.asm_arith_tac), @int.asm_arith_tac])]).then_(p16_c2)
  let t_xlen = "wasm_bool(word_igt(\{acc16_j(k16)},word(0)))"
  let p16_cmpx = scalar_piece("gh16_cmpx", g16, p16_c2_p.exit_(), p16_ops[21:24].to_owned(), sd_exp_view(regs16_end, [t_xlen], mem(xs16_clear, req16_done)), rws=base_rws)
  let xlen_bound_tac = seq([
    gh_valid_unfold,
    @logic.have("!(\{cnt16}+\{k16} < 2)", cmp_from_wb("sd_ilt_num", ["\{cnt16}+\{k16}", "2"])),
    // val(acc16_j(k16)) <= 65535 (2 bytes!)
    @tactics.thenl(
      @class.asm_cases_tac(tm("\{cnt16} == 0")),
      @list.List([
        seq([
          @logic.have("\{k16} == 2", @int.asm_arith_tac),
          @logic.have("2 <= LENGTH(drop(val(\{off})+\{cur_pos},\{input}))", seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
          sd_fact("sd_take_2_cons", ["drop(val(\{off})+\{cur_pos},\{input})"], arw([])),
          @tactics.mp_tac(at("sd_gh_le2_bound", ["EL(0,drop(val(\{off})+\{cur_pos},\{input}))", "EL(1,drop(val(\{off})+\{cur_pos},\{input}))", acc16])),
          arw([]),
        ]),
        seq([
          @logic.have("\{cnt16} == 1 && \{k16} == 1", @int.asm_arith_tac),
          @logic.split_conjs(),
          @logic.have("1 <= LENGTH(drop(val(\{off})+\{cur_pos},\{input}))", seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
          sd_fact("sd_take_1_cons", ["drop(val(\{off})+\{cur_pos},\{input})"], arw([])),
          arw([thm("sd_gh_le2"), @words.thm("word_jshl"), @words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          @tactics.mp_tac(at("sd_or_shl_add_8", ["(word_zx(EL(0,drop(val(\{off})+\{cur_pos},\{input}))) : Word[32])", acc16])),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              seq([
                rw([thm("sd_val_zx8")]),
                @tactics.assume_tac(at("val_byte_bound", ["EL(0,drop(val(\{off})+\{cur_pos},\{input}))"])),
                val_words_tac(),
                @int.asm_arith_tac,
              ]),
              seq([
                @tactics.disch_then(t => rw([t, @words.thm("word_zx"), @words.thm("WORD_SHL_WORD"), @equal.gsym(@words.thm("WORD_ADD"))])),
                @tactics.assume_tac(at("val_byte_bound", ["EL(0,drop(val(\{off})+\{cur_pos},\{input}))"])),
                val_words_tac(),
                @int.asm_arith_tac,
              ]),
            ]),
          ),
        ]),
      ]),
    ),
  ])
  let xlen_ops_y = sd_arms(p16_ops[24], 1)
  let xlen_ops_n = sd_arms(p16_ops[24], 2)
  let xs16_132 = "sd_write(\{xs16_clear},132,\{acc16_j(k16)})"
  let xlen_goal = sd_with_lab(g16, next_state)
  let xlen_w132 = ctx.call(xlen_goal, "write_at", [p, word("word(132)"), acc16_j(k16), xs16_clear, fp_p(req16_done)], regs16_end)
  let xlen_yes = scalar_piece("gh16_w132", xlen_goal, sd_exp_view(regs16_end, [], mem(xs16_clear, req16_done)), xlen_ops_y[:3].to_owned(), xlen_w132.entry(), rws=base_rws, vcs=[seq([sd_fact("sd_write_view", [cur_xs, "124", word("word(0)")], @int.asm_arith_tac), sd_fact("sd_write_view", [xs16_c1, "128", word("word(0)")], @int.asm_arith_tac), @int.asm_arith_tac])]).then_(xlen_w132).then_(scalar_piece("gh16_17", xlen_goal, xlen_w132.exit_(), [xlen_ops_y[4]], sd_exp_view(regs16_end, [word("word(17)")], mem(xs16_132, req16_done)), rws=base_rws))
  let xlen_gn = ctx.call(xlen_goal, "gzip_next", [cur_flg, word("word(17)"), mem(xs16_clear, req16_done)], regs16_end)
  let xlen_no = scalar_piece("gh16_gn", xlen_goal, sd_exp_view(regs16_end, [], mem(xs16_clear, req16_done)), xlen_ops_n[:2].to_owned(), xlen_gn.entry(), rws=base_rws).then_(xlen_gn)
  let fast_write_tac = seq([
    @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("40960 <= LENGTH(\{cur_xs})")) { @tactics.mp_tac(u) } else { @tactics.no_tac }),
    @tactics.repeat_tac(
      @tactics.first_x_assum(u => {
        if @basics.is_eq(@kernel.concl(u)) && @logic.head_name(@equal.lhs(@kernel.concl(u))) == "LENGTH" {
          rw([u])
        } else {
          @tactics.no_tac
        }
      }),
    ),
    @int.arith_tac,
  ])
  let fast_rank_tac = (ph_from : String, lt_thm : @tactics.Tactic) => seq([
    @tactics.first_assum(u => {
      if @logic.head_name(@kernel.concl(u)) == "<=" && @logic.head_name(@kernel.rand(@kernel.rator(@kernel.concl(u)))) == "sd_gh_rank" {
        @tactics.mp_tac(u)
      } else {
        @tactics.no_tac
      }
    }),
    @tactics.try_tac(
      @tactics.first_assum(u => {
        if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm(cur_ph)) {
          rw([u])
        } else {
          @tactics.no_tac
        }
      }),
    ),
    @tactics.thenl(
      @tactics.subgoal_then(tm(ph_from), u => @tactics.mp_tac(u)),
      @list.List([
        lt_thm,
        @int.arith_tac,
      ]),
    ),
  ])
  let xlen_if = branch(
    p16_ops[24],
    t_xlen,
    xlen_yes.post_under(next_state, tm("!(\{t_xlen} == word(0))"), seq([
      open_entail,
      @logic.have("val(\{acc16_j(k16)}) <= 65535", xlen_bound_tac),
      gh_valid_unfold,
      @logic.have("0 < val(\{acc16_j(k16)})", cmp_from_wb("sd_igt_word_num", [acc16_j(k16), "0"])),
      sd_fact("sd_write_view", [cur_xs, "124", word("word(0)")], fast_write_tac),
      sd_fact("sd_write_view", [xs16_c1, "128", word("word(0)")], fast_write_tac),
      sd_fact("sd_write_view", [xs16_clear, "132", acc16_j(k16)], fast_write_tac),
      sd_fact("sd_write_other32", [cur_xs, "124", word("word(0)"), "120"], fast_write_tac),
      sd_fact("sd_write_other32", [xs16_c1, "128", word("word(0)"), "120"], fast_write_tac),
      sd_fact("sd_write_other32", [xs16_clear, "132", acc16_j(k16), "120"], fast_write_tac),
      sd_fact("sd_write_other32", [xs16_c1, "128", word("word(0)"), "124"], fast_write_tac),
      sd_fact("sd_write_other32", [xs16_clear, "132", acc16_j(k16), "124"], fast_write_tac),
      @logic.have(
        "sd_gh_rank(word(17)) <= \{r}-1",
        fast_rank_tac(
          "sd_gh_rank(word(17)) < sd_gh_rank(word(16))",
          seq([
            rw([thm("sd_gh_rank")]),
            @tactics.conv_tac(@words.word_reduce_conv),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.arith_tac,
          ]),
        ),
      ),
      @logic.have(
        "\{cur_pos}+\{k16} <= val(\{len})",
        seq([
          @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("\{cur_pos} <= val(\{len})")) { @tactics.mp_tac(u) } else { @tactics.no_tac }),
          @int.arith_tac,
        ]),
      ),
      sd_witness([xs16_132, "\{cur_pos}+\{k16}", word("word(17)"), cur_flg, word("w8"), word("word(\{cnt16}+\{k16})"), word("w10"), word("w12"), acc16_j(k16), word("w14"), word("w15"), word("w16"), word("w17"), prev_b16(k16), word("w19"), word("w20"), word("w21")]),
      use_loop_eq,
      @logic.have("!(\{cnt16}+\{k16} < 2)", cmp_from_wb("sd_ilt_num", ["\{cnt16}+\{k16}", "2"])),
      arw([thm("st"), thm("sd_gh_valid"), thm("sd_gh_loop"), @words.thm("VAL_WORD_0"), @arith.thm("SUC_SUB1"), @class.thm("ETA_AX")] + phase_neqs),
      @tactics.try_tac(@logic.solve(seq([@tactics.match_mp_tac(arith("∀ n : Num, 0 < n → 1 <= n")), arw([])]))),
    ]), tm("true")),
    xlen_no.post_under(next_state, tm("\{t_xlen} == word(0)"), seq([
      open_entail,
      @logic.have("val(\{acc16_j(k16)}) <= 65535", xlen_bound_tac),
      gh_valid_unfold,
      @logic.have("!(0 < val(\{acc16_j(k16)}))", cmp_from_wb("sd_igt_word_num", [acc16_j(k16), "0"])),
      sd_fact("sd_write_view", [cur_xs, "124", word("word(0)")], fast_write_tac),
      sd_fact("sd_write_view", [xs16_c1, "128", word("word(0)")], fast_write_tac),
      sd_fact("sd_write_other32", [cur_xs, "124", word("word(0)"), "120"], fast_write_tac),
      sd_fact("sd_write_other32", [xs16_c1, "128", word("word(0)"), "120"], fast_write_tac),
      sd_fact("sd_write_other32", [xs16_c1, "128", word("word(0)"), "124"], fast_write_tac),
      sd_fact("sd_gh_next_rank", [cur_flg, word("word(17)")], rw([])),
      @logic.have(
        "sd_gh_rank(sd_gzip_next(\{cur_flg},word(17))) <= \{r}-1",
        seq([
          @tactics.first_assum(u => {
            if @logic.head_name(@kernel.concl(u)) == "<=" && @logic.head_name(@kernel.rand(@kernel.rator(@kernel.concl(u)))) == "sd_gh_rank" {
              @tactics.mp_tac(u)
            } else {
              @tactics.no_tac
            }
          }),
          @tactics.try_tac(
            @tactics.first_assum(u => {
              if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm(cur_ph)) {
                rw([u])
              } else {
                @tactics.no_tac
              }
            }),
          ),
          @tactics.first_assum(u => {
            if @logic.head_name(@kernel.concl(u)) == "<" && @logic.head_name(@kernel.rand(@kernel.rator(@kernel.concl(u)))) == "sd_gh_rank" {
              @tactics.mp_tac(u)
            } else {
              @tactics.no_tac
            }
          }),
          @tactics.mp_tac(@tactics.prove(
            tm("sd_gh_rank(word(17)) <= sd_gh_rank(word(16))"),
            seq([
              rw([thm("sd_gh_rank")]),
              @tactics.conv_tac(@words.word_reduce_conv),
              @tactics.conv_tac(@calc_num.num_reduce_conv),
              @int.arith_tac,
            ]),
          )),
          @int.arith_tac,
        ]),
      ),
      @logic.have(
        "\{cur_pos}+\{k16} <= val(\{len})",
        seq([
          @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("\{cur_pos} <= val(\{len})")) { @tactics.mp_tac(u) } else { @tactics.no_tac }),
          @int.arith_tac,
        ]),
      ),
      sd_fact("sd_gh_valid_next", [xs16_clear, "\{cur_pos}+\{k16}", "sd_gzip_next(\{cur_flg},word(17))", cur_flg, len], seq([arw([@words.thm("VAL_WORD_0")])])),
      sd_witness([xs16_clear, "\{cur_pos}+\{k16}", "sd_gzip_next(\{cur_flg},word(17))", cur_flg, word("w8"), word("word(\{cnt16}+\{k16})"), word("w10"), word("w12"), acc16_j(k16), word("w14"), word("w15"), word("w16"), word("w17"), prev_b16(k16), word("w19"), word("w20"), word("w21")]),
      use_loop_eq,
      @logic.have("!(\{cnt16}+\{k16} < 2)", cmp_from_wb("sd_ilt_num", ["\{cnt16}+\{k16}", "2"])),
      arw([thm("st"), thm("sd_gh_loop"), @words.thm("VAL_WORD_0"), @arith.thm("SUC_SUB1"), @class.thm("ETA_AX")] + phase_neqs),
    ]), tm("true")),
    next_state,
  )
  let p16_arm = p16_r124_p.then_(p16_s124).then_(p16_r128_p).then_(p16_s128).then_(l16_enter).then_(l16_loop).then_(p16_cmp2).then_(lt2_if).then_(p16_c1_p).then_(p16_c2_p).then_(p16_cmpx).then_(xlen_if)

  // ---- Phases 17 and 18/19 ----
  let req17p = "\{req16p} && !(\{cur_ph} == word(16))"
  let g17p = @bool.list_mk_forall(
    @list.List(open_vars),
    @basics.list_mk_icomb("sl_triple_g", @list.List(a[:5].to_owned() + [sd_exp_view(c_regs, [], mem(cur_xs, req17p)), parts(if16_op)[2], next_state, labs16])),
  )
  let t17 = "wasm_bool(\{cur_ph} == word(17))"
  let cmp17 = scalar_piece("gh_cmp17", g17p, sd_exp_view(c_regs, [], mem(cur_xs, req17p)), p17_plus_ops[:3].to_owned(), sd_exp_view(c_regs, [t17], mem(cur_xs, req17p)), rws=base_rws)
  let if17_op = p17_plus_ops[3]
  let p17_ops = sd_arms(if17_op, 1)
  let p18_ops = sd_arms(if17_op, 2)
  let labs17 = @basics.list_mk_icomb("CONS", @list.List([next_state, labs16]))

  // ---- Phase 17 arm (skip FEXTRA) ----
  let req17 = "\{req17p} && \{cur_ph} == word(17)"
  let g17 = @bool.list_mk_forall(
    @list.List(open_vars),
    @basics.list_mk_icomb("sl_triple_g", @list.List(a[:5].to_owned() + [sd_exp_view(c_regs, [], mem(cur_xs, req17)), parts(if17_op)[1], next_state, labs17])),
  )
  let rem17 = "sd_at(\{cur_xs},132)"
  let k17 = "(if \{rem17} < \{avail} { \{rem17} } else { \{avail} })"
  let p17_r132 = ctx.call(g17, "header_read", [p, word("word(132)"), cur_xs, fp_p(req17)], c_regs, prefix=[word("word(\{cur_pos})")])
  let p17_r132_p = scalar_piece("gh17_r132", g17, sd_exp_view(c_regs, [], mem(cur_xs, req17)), p17_ops[:3].to_owned(), p17_r132.entry(), rws=base_rws, vcs=[@int.asm_arith_tac]).then_(p17_r132)
  let r17_regs = mk_regs("word(\{cur_pos}+\{k17})", "word(17)", word("w8"), word("w9"), word("w10"), cur_flg, word("w12"), word("w13"), word("w14"), "word(\{rem17})", "word(\{k17})", word("w17"), word("w18"), "word(\{avail})", word("w20"), word("w21"))
  let t_rem_gt = "wasm_bool(word_igt((word(\{rem17}) : Word[32]),word(\{k17})))"
  let p17_sel = scalar_piece(
    "gh17_sel",
    g17,
    p17_r132_p.exit_(),
    p17_ops[4:19].to_owned(),
    sd_exp_view(r17_regs, [t_rem_gt], mem(cur_xs, req17)),
    rws=base_rws,
    vcs=[
      seq([
        gh_valid_unfold,
        @logic.have("word_sub(\{len},word(\{cur_pos})) == word(\{avail})", seq([
          rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_SUB_CASES")]),
          val_words_tac(),
          @int.asm_arith_tac,
        ])),
        arw([]),
        sd_rw_fact("sd_ilt_num", ["\{rem17}", "\{avail}"], @int.asm_arith_tac),
        @class.cond_cases_tac,
        arw([thm("st"), @equal.gsym(@words.thm("WORD_ADD")), @wasm.thm("wasm_bool")] + base_rws),
        @tactics.conv_tac(@words.word_reduce_conv),
        arw(base_rws),
      ]),
    ],
  )
  let r17_more_ops = sd_arms(p17_ops[19], 1)
  let xs17_rem = "sd_write(\{cur_xs},132,word(\{rem17}-\{k17}))"
  let req17_done = "\{req17} && \{t_rem_gt} == word(0)"
  let p17_if_post = sd_exp_view(r17_regs, [], mem(cur_xs, req17_done))
  let p17_if_goal = sd_with_lab(g17, p17_if_post)
  let p17_yes = {
    let req_y = "\{req17} && !(\{t_rem_gt} == word(0))"
    let w132 = ctx.call(p17_if_goal, "write_at", [p, word("word(132)"), word("word(\{rem17}-\{k17})"), cur_xs, fp_p(req_y)], r17_regs)
    let w132_p = scalar_piece(
      "gh17_wrem",
      p17_if_goal,
      sd_exp_view(r17_regs, [], mem(cur_xs, req_y)),
      r17_more_ops[:5].to_owned(),
      w132.entry(),
      rws=base_rws,
      vcs=[
        seq([
          gh_valid_unfold,
          @logic.have("word_sub((word(\{rem17}) : Word[32]),word(\{k17})) == word(\{rem17}-\{k17})", seq([
            rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_SUB_CASES")]),
            val_words_tac(),
            @int.asm_arith_tac,
          ])),
          arw(base_rws),
          @int.asm_arith_tac,
        ]),
      ],
    ).then_(w132)
    let br4 = scalar_piece(
      "gh17_br4",
      p17_if_goal,
      w132_p.exit_(),
      [r17_more_ops[6]],
      tm(@logic.sa_false),
      rws=base_rws,
      vcs=[
        seq([
          gh_valid_unfold,
          @logic.have("\{k17} < \{rem17}", cmp_from_wb("sd_igt_num", ["\{rem17}", "\{k17}"])),
          sd_fact("sd_write_view", [cur_xs, "132", word("word(\{rem17}-\{k17})")], fast_write_tac),
          sd_fact("sd_write_other32", [cur_xs, "132", word("word(\{rem17}-\{k17})"), "120"], fast_write_tac),
          sd_fact("sd_write_other32", [cur_xs, "132", word("word(\{rem17}-\{k17})"), "124"], fast_write_tac),
          sd_witness(["(NIL : List[Value])", "(NIL : List[Value])"]),
          rw([@lists.thm("APPEND")]),
          sd_witness([xs17_rem, "\{cur_pos}+\{k17}"]),
          use_loop_eq,
          arw([thm("st"), thm("sd_gh_valid"), thm("sd_gh_loop")] + phase_neqs),
          val_words_tac(),
          @int.asm_arith_tac,
        ]),
      ],
    )
    w132_p.then_(br4)
  }
  let p17_no = scalar_piece("gh17_no", p17_if_goal, sd_exp_view(r17_regs, [], mem(cur_xs, req17)), [], sd_exp_view(r17_regs, [], mem(cur_xs, req17)), rws=base_rws)
  let p17_if = branch(p17_ops[19], t_rem_gt, sd_guard_pre(p17_yes, sd_exp_view(r17_regs, [], mem(cur_xs, req17)), tm("!(\{t_rem_gt} == word(0))"), base_rws), p17_no, p17_if_post)
  let xs17_0 = "sd_write(\{cur_xs},132,word(0))"
  let p17_c132 = ctx.call(g17, "write_at", [p, word("word(132)"), word("word(0)"), cur_xs, fp_p(req17_done)], r17_regs)
  let p17_c132_p = scalar_piece("gh17_c132", g17, p17_if.exit_(), p17_ops[20:23].to_owned(), p17_c132.entry(), rws=base_rws, vcs=[@int.asm_arith_tac]).then_(p17_c132)
  let p17_gn = ctx.call(g17, "gzip_next", [cur_flg, word("word(17)"), mem(xs17_0, req17_done)], r17_regs)
  let p17_gn_p = scalar_piece("gh17_gn", g17, p17_c132_p.exit_(), p17_ops[24:26].to_owned(), p17_gn.entry(), rws=base_rws).then_(p17_gn)
  let p17_fin = scalar_piece(
    "gh17_fin",
    g17,
    p17_gn_p.exit_(),
    [],
    next_state,
    rws=base_rws,
    vcs=[
      seq([
        gh_valid_unfold,
        @logic.have("!(\{k17} < \{rem17})", cmp_from_wb("sd_igt_num", ["\{rem17}", "\{k17}"])),
        sd_fact("sd_write_view", [cur_xs, "132", word("word(0)")], fast_write_tac),
        sd_fact("sd_write_other32", [cur_xs, "132", word("word(0)"), "120"], fast_write_tac),
        sd_fact("sd_write_other32", [cur_xs, "132", word("word(0)"), "124"], fast_write_tac),
        sd_fact("sd_gh_next_rank", [cur_flg, word("word(17)")], rw([])),
        @logic.have(
          "sd_gh_rank(sd_gzip_next(\{cur_flg},word(17))) <= \{r}-1",
          seq([
            @tactics.first_assum(u => {
              if @logic.head_name(@kernel.concl(u)) == "<=" && @logic.head_name(@kernel.rand(@kernel.rator(@kernel.concl(u)))) == "sd_gh_rank" {
                @tactics.mp_tac(u)
              } else {
                @tactics.no_tac
              }
            }),
            @tactics.try_tac(
              @tactics.first_assum(u => {
                if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm(cur_ph)) {
                  rw([u])
                } else {
                  @tactics.no_tac
                }
              }),
            ),
            @tactics.first_assum(u => {
              if @logic.head_name(@kernel.concl(u)) == "<" && @logic.head_name(@kernel.rand(@kernel.rator(@kernel.concl(u)))) == "sd_gh_rank" {
                @tactics.mp_tac(u)
              } else {
                @tactics.no_tac
              }
            }),
            @int.arith_tac,
          ]),
        ),
        @logic.have(
          "\{cur_pos}+\{k17} <= val(\{len})",
          seq([
            @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("\{cur_pos} <= val(\{len})")) { @tactics.mp_tac(u) } else { @tactics.no_tac }),
            @int.arith_tac,
          ]),
        ),
        sd_fact("sd_gh_valid_next", [xs17_0, "\{cur_pos}+\{k17}", "sd_gzip_next(\{cur_flg},word(17))", cur_flg, len], arw([])),
        sd_witness([xs17_0, "\{cur_pos}+\{k17}"]),
        use_loop_eq,
        arw([thm("st"), thm("sd_gh_loop"), @arith.thm("SUC_SUB1")] + phase_neqs),
        @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      ]),
    ],
  )
  let p17_arm = p17_r132_p.then_(p17_sel).then_(p17_if).then_(p17_c132_p).then_(p17_gn_p).then_(p17_fin)

  // ---- Phases 18 / 19 arm (NUL scan) ----
  let req18 = "\{req17p} && !(\{cur_ph} == word(17))"
  let g18 = @bool.list_mk_forall(
    @list.List(open_vars),
    @basics.list_mk_icomb("sl_triple_g", @list.List(a[:5].to_owned() + [sd_exp_view(c_regs, [], mem(cur_xs, req18)), parts(if17_op)[2], next_state, labs17])),
  )
  let nul_pre = "take(val(\{off})+\{cur_pos},\{input})"
  let nul_slice = "take(\{avail},drop(val(\{off})+\{cur_pos},\{input}))"
  let nul_suf = "drop(\{avail},drop(val(\{off})+\{cur_pos},\{input}))"
  let nul_k = "sd_scan_nul(\{nul_slice})"
  let r18_regs0 = mk_regs("word(\{cur_pos})", cur_ph, word("w8"), word("w9"), word("w10"), cur_flg, word("w12"), word("w13"), word("w14"), word("w15"), word("w16"), "word(\{avail})", word("w18"), word("w19"), word("w20"), word("w21"))
  let scan_off = "word_add(\{off},word(\{cur_pos}))"
  let scan_base = "word_add(\{src},\{scan_off})"
  let fp_scan = sd_keep_frame(
    req18,
    [
      "pts(val(\{p}),\{cur_xs})",
      "arr(val(\{table}),crc_slices)",
      "pts(val(\{src}),\{nul_pre})",
      "pts(val(\{src})+val(\{off})+\{cur_pos}+(\{avail}),\{nul_suf})",
    ],
  )
  let scan_call = ctx.call(g18, "scan_nul", [src, scan_off, word("word(\{avail})"), scan_base, nul_slice, fp_scan], r18_regs0, prefix=[word("word(\{avail})")])
  let scan_split_tac = seq([
    gh_pos_le,
    sd_rw_fact("sd_val_add_num", [off, "\{cur_pos}"], @int.asm_arith_tac),
    sd_fact("val_add_nowrap", [src, scan_off], seq([
      val_words_tac(),
      @int.asm_arith_tac,
    ])),
    @logic.have(
      "LENGTH(\{nul_pre}) == val(\{off})+\{cur_pos} && LENGTH(\{nul_slice}) == \{avail}",
      seq([
        sd_fact("length_take", [input, "val(\{off})+\{cur_pos}"], @int.asm_arith_tac),
        sd_fact("length_take", ["drop(val(\{off})+\{cur_pos},\{input})", avail], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
        arw([]),
      ]),
    ),
    @logic.split_conjs(),
    @logic.have(
      "pts(val(\{src}),\{input}) == star(pts(val(\{src}),\{nul_pre}),star(pts(val(\{scan_base}),\{nul_slice}),pts(val(\{src})+val(\{off})+\{cur_pos}+(\{avail}),\{nul_suf})))",
      seq([
        @tactics.mp_tac(at("bulk_join", [input, "val(\{off})+\{cur_pos}"])),
        @tactics.mp_tac(at("bulk_join", ["drop(val(\{off})+\{cur_pos},\{input})", avail])),
        @tactics.disch_then(u1 => @tactics.disch_then(u2 => {
          seq([
            @tactics.conv_tac(@equal.land_conv(@equal.rand_conv(_ => @equal.sym(u2)))),
            rw([thm("pts_split")]),
            @tactics.conv_tac(@equal.land_conv(@equal.rand_conv(@equal.rand_conv(_ => @equal.sym(u1))))),
            rw([thm("pts_split")]),
            arw([@arith.thm("ADD_ASSOC")]),
          ])
        })),
      ]),
    ),
  ])
  let weaken_term = (pc : Piece, target_b : @kernel.Term, le_tac : @tactics.Tactic) => {
    let ta = parts(@kernel.concl(pc.term))
    let rule = @bool.ispecl(@list.List(ta[:5].to_owned() + [ta[5], target_b]), thm("sd_sl_term_le"))
    let need = @basics.dest_conj(@basics.dest_imp(@kernel.concl(rule)).0).0
    let ok = @tactics.prove(need, seq([rw(base_rws), @logic.beta_goal(), rw(base_rws), strip, le_tac]))
    Piece::{ safe: pc.safe, term: @bool.mp(rule, @bool.conj(ok, pc.term)), }
  }
  let scan_prep_raw = scalar_piece(
    "gh18_scan",
    g18,
    sd_exp_view(c_regs, [], mem(cur_xs, req18)),
    p18_ops[:9].to_owned(),
    scan_call.entry(),
    rws=base_rws,
    vcs=[
      seq([
        gh_pos_le,
        @logic.have("word_sub(\{len},word(\{cur_pos})) == word(\{avail})", seq([
          rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_SUB_CASES")]),
          val_words_tac(),
          @int.asm_arith_tac,
        ])),
        scan_split_tac,
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.try_tac(@logic.solve(seq([val_words_tac(), arw([]), @int.asm_arith_tac]))),
        @tactics.try_tac(
          @logic.solve(
            seq([
              @tactics.first_x_assum(u => {
                if @logic.head_name(@kernel.concl(u)) == "star" {
                  @tactics.mp_tac(u)
                } else {
                  @tactics.no_tac
                }
              }),
              @tactics.first_assum(u => {
                if @basics.is_eq(@kernel.concl(u)) && @logic.head_name(@equal.lhs(@kernel.concl(u))) == "pts" {
                  rw([u] + sd_stars())
                } else {
                  @tactics.no_tac
                }
              }),
              @tactics.disch_then(u => @tactics.accept_tac(u)),
            ]),
          ),
        ),
      ]),
    ],
  ).then_(scan_call)
  let scan_prep = {
    let b1 = parts(@kernel.concl(scan_prep_raw.term))[5]
    let b2 = @equal.rhs(
      @kernel.concl(
        @equal.try_conv(
          @simp.pure_rewrite_conv(
            ths([
              @kernel.assume_rule(tm("val((word(\{avail}) : Word[32])) == val(\{len})")),
              @kernel.assume_rule(tm("LENGTH(\{nul_slice}) == val(\{len})")),
            ]),
          ),
        )(b1),
      ),
    )
    weaken_term(
      scan_prep_raw,
      b2,
      seq([
        gh_pos_le,
        sd_fact("length_take", ["drop(val(\{off})+\{cur_pos},\{input})", avail], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
        val_words_tac(),
        @int.asm_arith_tac,
      ]),
    )
  }
  let r18_regs1 = mk_regs("word(\{cur_pos})", cur_ph, word("w8"), word("w9"), word("w10"), cur_flg, word("w12"), word("w13"), word("w14"), word("w15"), word("w16"), "word(\{avail})", word("w18"), word("w19"), "word(\{nul_k})", word("w21"))
  let t_nonul = "wasm_bool((word(\{avail}) : Word[32]) == word(\{nul_k}))"
  let scan_cmp = scalar_piece(
    "gh18_cmp",
    g18,
    scan_prep.exit_(),
    p18_ops[10:12].to_owned(),
    sd_exp_view(r18_regs1, [t_nonul], mem(cur_xs, req18)),
    rws=base_rws,
    vcs=[
      seq([
        scan_split_tac,
        @tactics.first_x_assum(u => {
          if @logic.head_name(@kernel.concl(u)) == "star" {
            @tactics.mp_tac(u)
          } else {
            @tactics.no_tac
          }
        }),
        @tactics.first_assum(u => {
          if @basics.is_eq(@kernel.concl(u)) && @logic.head_name(@equal.lhs(@kernel.concl(u))) == "pts" {
            rw([u] + sd_stars())
          } else {
            @tactics.no_tac
          }
        }),
        @tactics.disch_then(u => @tactics.accept_tac(u)),
      ]),
    ],
  )
  let p18_yes = scalar_piece(
    "gh18_br4",
    @bool.list_mk_forall(
      @list.List(open_vars),
      @basics.list_mk_icomb("sl_triple_g", @list.List(a[:5].to_owned() + [sd_exp_view(r18_regs1, [], mem(cur_xs, "\{req18} && !(\{t_nonul} == word(0))")), parts(p18_ops[12])[1], tm(@logic.sa_false), @basics.list_mk_icomb("CONS", @list.List([sd_exp_view(r18_regs1, [], mem(cur_xs, "\{req18} && \{t_nonul} == word(0)")), labs17]))])),
    ),
    sd_exp_view(r18_regs1, [], mem(cur_xs, "\{req18} && !(\{t_nonul} == word(0))")),
    sd_arms(p18_ops[12], 1),
    tm(@logic.sa_false),
    rws=base_rws,
    vcs=[
      seq([
        gh_valid_unfold,
        @logic.have(
          "(\{cur_ph} == word(18) || \{cur_ph} == word(19)) && sd_at(\{cur_xs},124) == 0",
          seq([
            find_gh_valid(u => @tactics.mp_tac(u)),
            rw([thm("sd_gh_valid")]),
            arw([]),
            strip,
            arw([]),
          ]),
        ),
        @logic.split_conjs(),
        @tactics.assume_tac(@bool.conjunct1(at("sd_scan_nul_bound", [nul_slice]))),
        sd_fact("length_take", ["drop(val(\{off})+\{cur_pos},\{input})", avail], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
        @logic.have(
          "\{nul_k} == \{avail}",
          seq([
            sd_rw_fact("sd_eq_num", [avail, nul_k], @int.asm_arith_tac),
            @tactics.rule_assum_tac(
              @simp.rewrite_rule(
                ths([
                  thm("wasm_bool_zero"),
                  @class.taut(tm("∀ p : Bool, !(!p) == p")),
                ]),
              ),
            ),
            @tactics.first_assum(u => @tactics.accept_tac(@equal.sym(u))),
          ]),
        ),
        sd_witness(["(NIL : List[Value])", "(NIL : List[Value])"]),
        rw([@lists.thm("APPEND")]),
        sd_witness([cur_xs, "val(\{len})"]),
        use_loop_eq,
        arw([thm("st"), thm("sd_gh_valid"), thm("sd_gh_loop"), @equal.gsym(@words.thm("WORD_ADD"))] + phase_neqs),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.try_tac(@logic.solve(seq([@tactics.ap_term_tac, @int.asm_arith_tac]))),
        @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      ]),
    ],
  )
  let req18_found = "\{req18} && \{t_nonul} == word(0)"
  let p18_if_post = sd_exp_view(r18_regs1, [], mem(cur_xs, req18_found))
  let p18_if_goal = sd_with_lab(g18, p18_if_post)
  let p18_no = scalar_piece("gh18_no", p18_if_goal, sd_exp_view(r18_regs1, [], mem(cur_xs, req18)), [], sd_exp_view(r18_regs1, [], mem(cur_xs, req18)), rws=base_rws)
  let p18_if = branch(p18_ops[12], t_nonul, sd_guard_pre(p18_yes, sd_exp_view(r18_regs1, [], mem(cur_xs, req18)), tm("!(\{t_nonul} == word(0))"), base_rws), p18_no, p18_if_post)
  let r18_regs2 = mk_regs("word(\{cur_pos}+\{nul_k}+1)", cur_ph, word("w8"), word("w9"), word("w10"), cur_flg, word("w12"), word("w13"), word("w14"), word("w15"), word("w16"), "word(\{avail})", word("w18"), word("w19"), "word(\{nul_k})", word("w21"))
  let p18_gn = ctx.call(g18, "gzip_next", [cur_flg, cur_ph, mem(cur_xs, req18_found)], r18_regs2)
  let p18_adv = scalar_piece(
    "gh18_adv",
    g18,
    p18_if.exit_(),
    p18_ops[13:21].to_owned(),
    p18_gn.entry(),
    rws=base_rws + [@equal.gsym(@words.thm("WORD_ADD"))],
    vcs=[seq([@tactics.ap_term_tac, @int.arith_tac])],
  ).then_(p18_gn)
  let p18_fin = scalar_piece(
    "gh18_fin",
    g18,
    p18_adv.exit_(),
    [],
    next_state,
    rws=base_rws,
    vcs=[
      seq([
        gh_valid_unfold,
        @logic.have(
          "(\{cur_ph} == word(18) || \{cur_ph} == word(19)) && sd_at(\{cur_xs},124) == 0",
          seq([
            find_gh_valid(u => @tactics.mp_tac(u)),
            rw([thm("sd_gh_valid")]),
            arw([]),
            strip,
            arw([]),
          ]),
        ),
        @logic.split_conjs(),
        @tactics.assume_tac(@bool.conjunct1(at("sd_scan_nul_bound", [nul_slice]))),
        sd_fact("length_take", ["drop(val(\{off})+\{cur_pos},\{input})", avail], seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
        @logic.have(
          "!(\{nul_k} == \{avail})",
          seq([
            sd_rw_fact("sd_eq_num", [avail, nul_k], @int.asm_arith_tac),
            @tactics.rule_assum_tac(
              @simp.rewrite_rule(
                ths([
                  thm("wasm_bool_zero"),
                  @class.taut(tm("∀ p : Bool, !(!p) == p")),
                ]),
              ),
            ),
            @int.asm_arith_tac,
          ]),
        ),
        sd_fact("sd_gh_next_rank", [cur_flg, cur_ph], arw([])),
        @logic.have(
          "sd_gh_rank(sd_gzip_next(\{cur_flg},\{cur_ph})) <= \{r}-1",
          seq([
            @tactics.first_assum(u => {
              if @logic.head_name(@kernel.concl(u)) == "<=" && @logic.head_name(@kernel.rand(@kernel.rator(@kernel.concl(u)))) == "sd_gh_rank" {
                @tactics.mp_tac(u)
              } else {
                @tactics.no_tac
              }
            }),
            @tactics.first_assum(u => {
              if @logic.head_name(@kernel.concl(u)) == "<" && @logic.head_name(@kernel.rand(@kernel.rator(@kernel.concl(u)))) == "sd_gh_rank" {
                @tactics.mp_tac(u)
              } else {
                @tactics.no_tac
              }
            }),
            @int.arith_tac,
          ]),
        ),
        sd_fact("sd_gh_valid_next", [cur_xs, "\{cur_pos}+\{nul_k}+1", "sd_gzip_next(\{cur_flg},\{cur_ph})", cur_flg, len], seq([arw([]), @int.asm_arith_tac])),
        sd_witness([cur_xs, "\{cur_pos}+\{nul_k}+1"]),
        use_loop_eq,
        arw([thm("st"), thm("sd_gh_loop"), @arith.thm("SUC_SUB1")] + phase_neqs),
        @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      ]),
    ],
  )
  let p18_arm = scan_prep.then_(scan_cmp).then_(p18_if).then_(p18_adv).then_(p18_fin)

  // Stitch the 4-way phase dispatch inside the outer block!
  let if17 = branch(if17_op, t17, sd_guard_pre(p17_arm, sd_exp_view(c_regs, [], mem(cur_xs, req17p)), tm("!(\{t17} == word(0))"), base_rws), sd_guard_pre(p18_arm, sd_exp_view(c_regs, [], mem(cur_xs, req17p)), tm("\{t17} == word(0)"), base_rws), next_state)
  let p16p_arm = cmp16.then_(branch(if16_op, t16, sd_guard_pre(p16_arm, sd_exp_view(c_regs, [], mem(cur_xs, req16p)), tm("!(\{t16} == word(0))"), base_rws), sd_guard_pre(cmp17.then_(if17), sd_exp_view(c_regs, [], mem(cur_xs, req16p)), tm("\{t16} == word(0)"), base_rws), next_state))
  let if15 = branch(if15_op, t15, sd_guard_pre(p15_arm, after_br0, tm("!(\{t15} == word(0))"), base_rws), sd_guard_pre(p16p_arm, after_br0, tm("\{t15} == word(0)"), base_rws), next_state)

  // Unpack next_state -> local.set 7; br 1 -> back_r!
  let set_and_br = {
    let nxs = "(nxs : \{bs})"
    let npos = "(npos : Num)"
    let nph = word("nph")
    let nflg = word("nflg")
    let nprop = "\{base_req} && LENGTH(\{nxs}) == LENGTH(\{xs}) && " +
      "sd_gh_valid(\{nxs},\{npos},\{nph},\{nflg},\{len}) && " +
      "sd_gh_rank(\{nph}) <= \{r}-1 && 0 < \{r} && " +
      "sd_gh_loop(\{r}-1,\{nxs},\{npos},\{nph},\{nflg},\{input},\{off},\{len}) == \{loop_res}"
    let nregs = scratch_regs("word(\{npos})", cur_ph, nflg)
    let npre = sd_exp_view(nregs, [nph], mem(nxs, nprop))
    let ngo = @bool.list_mk_forall(
      @list.List(open_vars + [tm(nxs), tm(npos), tm(nph), tm(nflg)]),
      @basics.list_mk_icomb("sl_triple_g", @list.List(a[:5].to_owned() + [npre, @lists.mk_list(@list.List(blk_ops[9:].to_owned()), @kernel.type_of(tm("Drop"))), tm(@logic.sa_false), blk_labs])),
    )
    let open_pc = scalar_piece(
      "gh_br1",
      ngo,
      npre,
      blk_ops[9:].to_owned(),
      tm(@logic.sa_false),
      rws=base_rws,
      vcs=[
        seq([
          sd_witness(["\{r}-1"]),
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([
              @int.asm_arith_tac,
              seq([sd_witness([nxs, npos]), arw([thm("st")])]),
            ]),
          ),
        ]),
      ],
    )
    let ex_vs = [tm(nxs), tm(npos), tm(nph), tm(nflg)] + scratch_vars.map(tm)
    sd_pack_ex(open_pc, ex_vs)
  }
  let blk_open = cmp_exit.then_(br0).then_(cmp15).then_(if15).then_(set_and_br).post_under(done_state, tm("true"), arw([]), tm("true")).block(@kernel.rand(parts(blk_op)[0]))
  // Wrap open_vars (cxs, cpos, cph, cflg, w8..w21) in existentials for outer Piece::ranked!
  let outer_iter = {
    let ex_vs = [tm(cur_xs), tm(cur_pos), tm(cur_ph), tm(cur_flg)] + scratch_vars.map(tm)
    sd_pack_ex(blk_open, ex_vs)
  }
  let outer_enter = scalar_piece(
    "gh_lenter",
    body,
    prologue.exit_(),
    [],
    inv_state("5"),
    rws=base_rws,
    vcs=[
      seq([
        sd_witness([xs, "0"]),
        @tactics.undisch_tac(tm("sd_gh_valid(\{xs},0,\{ph0_w},\{flg0_w},\{len})")),
        rw([thm("sd_gh_valid")]),
        strip,
        arw([thm("sd_gh_rank"), thm("st")]),
        @tactics.conv_tac(@words.word_reduce_conv),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let outer_loop = outer_iter.ranked(
    "sd_gh_outer_loop",
    "r",
    "5",
    @term_syntax.print_term(inv_state("5")),
    rw([]),
    seq([
      rw([thm("st")]),
      gen,
      @tactics.disch_then(@tactics.strip_assume_tac),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          arw([]),
          seq([
            sd_witness(["5"]),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                @int.asm_arith_tac,
                seq([
                  sd_witness([cur_xs, cur_pos, cur_ph, cur_flg] + scratch_vars),
                  arw([]),
                ]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )


  // === Post-loop suffix (unpacked cxs, cpos, cph, cflg, w8..w21) ===
  let suf_vars = vars.to_array() + [tm(cur_xs), tm(cur_pos), tm(cur_ph), tm(cur_flg)] + scratch_vars.map(tm)
  let suf_pre = sd_exp_view(c_regs, [], mem(cur_xs, done_prop))
  let suf_goal = @bool.list_mk_forall(
    @list.List(suf_vars),
    @basics.list_mk_icomb("sl_triple_g", @list.List(a[:5].to_owned() + [suf_pre, @lists.mk_list(@list.List(ins[9:].to_owned()), @kernel.type_of(tm("Drop"))), a[7], a[8]])),
  )

  // 1. if (r6 > 0) { write_at(136, crc32_update(read(136), src, off, r6, table)); write_at(0, r6) }
  let t_pos = "wasm_bool(word_igt((word(\{cur_pos}) : Word[32]),word(0)))"
  let cmp_pos = scalar_piece("gh_cpos", suf_goal, suf_pre, ins[9:12].to_owned(), sd_exp_view(c_regs, [t_pos], mem(cur_xs, done_prop)), rws=base_rws)
  let crc_ops = sd_arms(ins[12], 1)
  let crc_req = "\{done_prop} && !(\{t_pos} == word(0))"
  let crc_val = "crc32_public(word(sd_at(\{cur_xs},136)),take(\{cur_pos},drop(val(\{off}),\{input})))"
  let xs_c136 = "sd_write(\{cur_xs},136,\{crc_val})"
  let xs_c0 = "sd_write(\{xs_c136},0,word(\{cur_pos}))"
  let crc_r136 = ctx.call(suf_goal, "header_read", [p, word("word(136)"), cur_xs, fp_p(crc_req)], c_regs, prefix=[p, word("word(136)")])
  let crc_r136_p = scalar_piece("gh_crc_r", suf_goal, sd_exp_view(c_regs, [], mem(cur_xs, crc_req)), crc_ops[:4].to_owned(), crc_r136.entry(), rws=base_rws, vcs=[@int.asm_arith_tac]).then_(crc_r136)
  let crc_call = ctx.call(suf_goal, "crc32_update", [word("word(sd_at(\{cur_xs},136))"), src, off, word("word(\{cur_pos})"), table, input, fp_crc(cur_xs, crc_req)], c_regs, prefix=[p, word("word(136)")])
  let crc_call_p = scalar_piece(
    "gh_crc_u",
    suf_goal,
    crc_r136_p.exit_(),
    crc_ops[5:9].to_owned(),
    crc_call.entry(),
    rws=base_rws,
    vcs=[
      seq([
        gh_pos_le,
        val_words_tac(),
        @int.asm_arith_tac,
      ]),
    ],
  ).then_(crc_call)
  let crc_w136 = ctx.call(suf_goal, "write_at", [p, word("word(136)"), crc_val, cur_xs, fp_p(crc_req)], c_regs)
  let crc_w136_p = scalar_piece(
    "gh_crc_w136",
    suf_goal,
    crc_call_p.exit_(),
    [],
    crc_w136.entry(),
    rws=base_rws,
    vcs=[
      seq([
        gh_pos_le,
        val_words_tac(),
        @int.asm_arith_tac,
      ]),
    ],
  ).then_(crc_w136)
  let crc_w0 = ctx.call(suf_goal, "write_at", [p, word("word(0)"), word("word(\{cur_pos})"), xs_c136, fp_p(crc_req)], c_regs)
  let crc_w0_p = scalar_piece("gh_crc_w0", suf_goal, crc_w136_p.exit_(), crc_ops[11:14].to_owned(), crc_w0.entry(), rws=base_rws, vcs=[seq([sd_fact("sd_write_view", [cur_xs, "136", crc_val], @int.asm_arith_tac), @int.asm_arith_tac])]).then_(crc_w0)
  let crc_yes_raw = crc_r136_p.then_(crc_call_p).then_(crc_w136_p).then_(crc_w0_p)
  let crc_yes = {
    let b1 = parts(@kernel.concl(crc_yes_raw.term))[5]
    let b2 = @equal.rhs(
      @kernel.concl(
        @equal.try_conv(
          @simp.pure_rewrite_conv(
            ths([
              @kernel.assume_rule(tm("val((word(\{cur_pos}) : Word[32])) == val(\{len})")),
            ]),
          ),
        )(b1),
      ),
    )
    weaken_term(
      crc_yes_raw,
      b2,
      seq([
        gh_pos_le,
        val_words_tac(),
        @int.asm_arith_tac,
      ]),
    )
  }
  let crc_no = scalar_piece("gh_crc_no", suf_goal, suf_pre, [], suf_pre, rws=base_rws)
  let xs2 = "(if 0 < \{cur_pos} { \{xs_c0} } else { \{cur_xs} })"
  let crc_post = sd_exp_view(c_regs, [], mem(xs2, done_prop))
  let pos_igt_tac = seq([
    gh_pos_le,
    cmp_from_wb("sd_igt_num", ["\{cur_pos}", "0"]),
  ])
  let crc_if = branch(
    ins[12],
    t_pos,
    sd_guard_pre(crc_yes, suf_pre, tm("!(\{t_pos} == word(0))"), base_rws).post_under(crc_post, tm("!(\{t_pos} == word(0))"), seq([open_entail, @logic.have("0 < \{cur_pos}", pos_igt_tac), arw(base_rws + [@class.thm("ETA_AX")])]), tm("true")),
    crc_no.post_under(crc_post, tm("\{t_pos} == word(0)"), seq([open_entail, @logic.have("!(0 < \{cur_pos})", pos_igt_tac), arw(base_rws + [@class.thm("ETA_AX")])]), tm("true")),
    crc_post,
  )
  let fast_room_tac = seq([
    @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("40960 <= LENGTH(\{xs})")) { @tactics.mp_tac(u) } else { @tactics.no_tac }),
    @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("val(\{p})+LENGTH(\{xs}) <= 4294967296")) { @tactics.mp_tac(u) } else { @tactics.no_tac }),
    @tactics.repeat_tac(
      @tactics.first_x_assum(u => {
        if @basics.is_eq(@kernel.concl(u)) && @logic.head_name(@equal.lhs(@kernel.concl(u))) == "LENGTH" {
          rw([u])
        } else {
          @tactics.no_tac
        }
      }),
    ),
    @int.arith_tac,
  ])
  let xs2_len_tac = @tactics.thenl(
    @class.cond_cases_tac,
    @list.List([
      seq([
        sd_fact("sd_write_view", [cur_xs, "136", crc_val], fast_room_tac),
        sd_fact("sd_write_view", [xs_c136, "0", word("word(\{cur_pos})")], fast_room_tac),
        fast_room_tac,
      ]),
      fast_room_tac,
    ]),
  )
  let xs2_other_tac = (off_k : String) => @tactics.thenl(
    @class.cond_cases_tac,
    @list.List([
      seq([
        sd_fact("sd_write_view", [cur_xs, "136", crc_val], fast_room_tac),
        sd_fact("sd_write_other32", [cur_xs, "136", crc_val, off_k], fast_room_tac),
        sd_fact("sd_write_other32", [xs_c136, "0", word("word(\{cur_pos})"), off_k], fast_room_tac),
        arw([]),
      ]),
      arw([]),
    ]),
  )

  // 2. if (r7 == 20) { 2-byte FHCRC loop + check }
  let t20 = "wasm_bool(\{cur_ph} == word(20))"
  let cmp20 = scalar_piece("gh_cmp20", suf_goal, crc_if.exit_(), ins[13:16].to_owned(), sd_exp_view(c_regs, [t20], mem(xs2, done_prop)), rws=base_rws)
  let p20_ops = sd_arms(ins[16], 1)
  let req20 = "\{done_prop} && \{cur_ph} == word(20)"
  let cnt20 = "sd_at(\{xs2},124)"
  let acc20 = word("word(sd_at(\{xs2},128))")
  let k20 = "(if 2-\{cnt20} <= \{avail} { 2-\{cnt20} } else { \{avail} })"
  let r20_regs = (pos_e : String, cnt_e : String, acc_e : String, b_e : String) => {
    mk_regs(pos_e, "word(20)", word("w8"), word("w9"), cnt_e, cur_flg, word("w12"), word("w13"), acc_e, word("w15"), word("w16"), word("w17"), word("w18"), word("w19"), word("w20"), b_e)
  }
  let p20_r124 = ctx.call(suf_goal, "header_read", [p, word("word(124)"), xs2, fp_p(req20)], c_regs)
  let p20_r124_p = scalar_piece("gh20_r124", suf_goal, sd_exp_view(c_regs, [], mem(xs2, req20)), p20_ops[:2].to_owned(), p20_r124.entry(), rws=base_rws, vcs=[xs2_len_tac]).then_(p20_r124)
  let p20_s124 = scalar_piece("gh20_s124", suf_goal, p20_r124_p.exit_(), [p20_ops[3]], sd_exp_view(r20_regs("word(\{cur_pos})", "word(\{cnt20})", word("w14"), word("w21")), [], mem(xs2, req20)), rws=base_rws)
  let p20_r128 = ctx.call(suf_goal, "header_read", [p, word("word(128)"), xs2, fp_p(req20)], r20_regs(word("word(\{cur_pos})"), word("word(\{cnt20})"), word("w14"), word("w21")))
  let p20_r128_p = scalar_piece("gh20_r128", suf_goal, p20_s124.exit_(), p20_ops[4:6].to_owned(), p20_r128.entry(), rws=base_rws, vcs=[xs2_len_tac]).then_(p20_r128)
  let p20_s128 = scalar_piece("gh20_s128", suf_goal, p20_r128_p.exit_(), [p20_ops[7]], sd_exp_view(r20_regs("word(\{cur_pos})", "word(\{cnt20})", acc20, word("w21")), [], mem(xs2, req20)), rws=base_rws)

  let j20 = "(\{k20}-\{q})"
  let acc20_j = (k_e : String) => "sd_gh_le2(take(\{k_e},drop(val(\{off})+\{cur_pos},\{input})),\{cnt20},\{acc20})"
  let prev_b20 = (k_e : String) => "(if \{k_e} == 0 { \{word("w21")} } else { word_zx(EL(val(\{off})+\{cur_pos}+(\{k_e}-1),\{input})) })"
  let l20_inv = (qv : String) => {
    let jj = "(\{k20}-\{qv})"
    sd_exp_view(r20_regs("word(\{cur_pos}+\{jj})", "word(\{cnt20}+\{jj})", acc20_j(jj), prev_b20(jj)), [], mem(xs2, "\{req20} && \{qv} <= \{k20}"))
  }
  let l20_ranked = l20_inv(q)
  let l20_start = sd_exp_view(r20_regs("word(\{cur_pos})", "word(\{cnt20})", acc20_j("0"), prev_b20("0")), [], mem(xs2, req20))
  let l20_done = sd_exp_view(r20_regs("word(\{cur_pos}+\{k20})", "word(\{cnt20}+\{k20})", acc20_j(k20), prev_b20(k20)), [], mem(xs2, req20))
  let l20_back = beta_tm("(\{state_lambda} vs == NIL && (∃ t : Num, t < \{q} && (\{@term_syntax.print_term(l20_inv("(t : Num)"))})(NIL,lc,gs,ms,h)))")
  let l20_op = p20_ops[8]
  let l20_ops = @basics.dest_list(parts(l20_op)[1]).to_array()
  let l20_labs = @basics.list_mk_icomb("CONS", @list.List([l20_back, a[8]]))
  let l20_goal = @bool.list_mk_forall(
    @list.List(suf_vars + [tm(q)]),
    @basics.list_mk_icomb("sl_triple_g", @list.List(a[:5].to_owned() + [l20_ranked, parts(l20_op)[1], l20_done, l20_labs])),
  )
  let l20_cond = "word_and(wasm_bool(word_ilt((word(\{cnt20}+\{j20}) : Word[32]),word(2))),wasm_bool(word_igt(\{len},word(\{cur_pos}+\{j20}))))"
  let l20_regs_j = r20_regs("word(\{cur_pos}+\{j20})", "word(\{cnt20}+\{j20})", acc20_j(j20), prev_b20(j20))
  let l20_test = scalar_piece("gh20_ltest", l20_goal, l20_ranked, l20_ops[:7].to_owned(), sd_exp_view(l20_regs_j, [l20_cond], mem(xs2, "\{req20} && \{q} <= \{k20}")), rws=base_rws)
  let l20_if_op = l20_ops[7]
  let l20_body = sd_arms(l20_if_op, 1)
  let l20_bgoal = @bool.list_mk_forall(
    @list.List(suf_vars + [tm(q)]),
    @basics.list_mk_icomb("sl_triple_g", @list.List(a[:5].to_owned() + [l20_ranked, parts(l20_if_op)[1], tm(@logic.sa_false), @basics.list_mk_icomb("CONS", @list.List([l20_done, l20_labs]))])),
  )
  let l20_arith = seq([
    @logic.have("\{cnt20} == sd_at(\{cur_xs},124)", xs2_other_tac("124")),
    @tactics.pop_assum(u => seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([u]))), rw([u])])),
    pure_arith_tac,
  ])
  let l20_q_tac = seq([
    gh_valid_unfold,
    sd_rw_fact("sd_ilt_num", ["\{cnt20}+\{j20}", "2"], l20_arith),
    sd_rw_fact("sd_igt_word_num", [len, "\{cur_pos}+\{j20}"], l20_arith),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_and_wasm"), thm("wasm_bool_zero"), @class.thm("DE_MORGAN_THM")]))),
    l20_arith,
  ])
  let w20_idx = "word_add(\{off},word(\{cur_pos}+\{j20}))"
  let w20_call = ctx.call(l20_bgoal, "width", [src, w20_idx, input, fp_src(xs2, "\{req20} && \{q} <= \{k20} && 0 < \{q}")], l20_regs_j)
  let w20_prep = scalar_piece(
    "gh20_wprep",
    l20_bgoal,
    sd_exp_view(l20_regs_j, [], mem(xs2, "\{req20} && \{q} <= \{k20} && !(\{l20_cond} == word(0))")),
    l20_body[:4].to_owned(),
    w20_call.entry(),
    rws=base_rws,
    vcs=[
      seq([
        gh_pos_le,
        @logic.have("0 < \{q}", l20_q_tac),
        sd_rw_fact("sd_val_add_num", [off, "\{cur_pos}+\{j20}"], l20_arith),
        l20_arith,
      ]),
    ],
  )
  let l20_step = scalar_piece(
    "gh20_lstep",
    l20_bgoal,
    w20_call.exit_(),
    l20_body[5:].to_owned(),
    tm(@logic.sa_false),
    rws=base_rws,
    vcs=[
      seq([
        sd_witness(["\{q}-1"]),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            pure_arith_tac,
            seq([
              gh_valid_unfold,
              @logic.have("val(\{w20_idx}) == val(\{off})+\{cur_pos}+\{j20}", seq([
                sd_rw_fact("sd_val_add_num", [off, "\{cur_pos}+\{j20}"], l20_arith),
                l20_arith,
              ])),
              @logic.have("\{k20}-(\{q}-1) == SUC(\{j20})", l20_arith),
              @logic.have("\{j20} < LENGTH(drop(val(\{off})+\{cur_pos},\{input}))", seq([rw([thm("length_drop")]), l20_arith])),
              @logic.have("((word(\{cnt20}+\{j20}) : Word[32]) == word(0)) == (\{cnt20}+\{j20} == 0)", seq([
                @logic.have("\{cnt20} == sd_at(\{cur_xs},124)", xs2_other_tac("124")),
                @tactics.pop_assum(u => seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([u]))), rw([u])])),
                rw([@equal.gsym(@words.thm("VAL_EQ")), @words.thm("VAL_WORD_0")]),
                @logic.have("val((word(sd_at(\{cur_xs},124)+((if 2-sd_at(\{cur_xs},124) <= \{avail} { 2-sd_at(\{cur_xs},124) } else { \{avail} })-\{q})) : Word[32])) == sd_at(\{cur_xs},124)+((if 2-sd_at(\{cur_xs},124) <= \{avail} { 2-sd_at(\{cur_xs},124) } else { \{avail} })-\{q})", seq([@tactics.match_mp_tac(thm("zval")), pure_arith_tac])),
                arw([]),
              ])),
              sd_fact("el_drop", [input, "val(\{off})+\{cur_pos}", j20], l20_arith),
              sd_fact("sd_gh_le2_take_suc", ["drop(val(\{off})+\{cur_pos},\{input})", j20, cnt20, acc20], arw([])),
              arw([thm("st"), @equal.gsym(@words.thm("WORD_ADD")), @nums.thm("NOT_SUC"), @arith.thm("SUC_SUB1")]),
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.try_tac(@logic.solve(seq([@tactics.ap_term_tac, @int.arith_tac]))),
              @tactics.try_tac(@logic.solve(arw([@arith.thm("ADD_ASSOC")]))),
              @tactics.try_tac(@logic.solve(seq([@tactics.undisch_tac(tm("\{q} <= \{k20}")), @int.arith_tac]))),
              @tactics.try_tac(@logic.solve(l20_arith)),
            ]),
          ]),
        ),
      ]),
    ],
  )
  let l20_yes = w20_prep.then_(w20_call).then_(l20_step)
  let l20_no = scalar_piece("gh20_lno", l20_bgoal, sd_exp_view(l20_regs_j, [], mem(xs2, "\{req20} && \{q} <= \{k20} && \{l20_cond} == word(0)")), [], l20_done, rws=base_rws, vcs=[seq([@logic.have("\{q} == 0", l20_q_tac), arw([thm("st"), @arith.thm("SUB_0")])])])
  let l20_if = branch(l20_if_op, l20_cond, sd_guard_pre(l20_yes, l20_ranked, tm("!(\{l20_cond} == word(0))"), base_rws), sd_guard_pre(l20_no, l20_ranked, tm("\{l20_cond} == word(0)"), base_rws), l20_done)
  let l20_enter = scalar_piece("gh20_lenter", suf_goal, p20_s128.exit_(), [], l20_start, rws=base_rws + [@wasm.thm("take"), thm("sd_gh_le2"), @arith.thm("ADD_CLAUSES")])
  let l20_loop = l20_test.then_(l20_if).ranked(
    "sd_gh20_loop",
    "q",
    "2",
    @term_syntax.print_term(l20_start),
    rw([]),
    seq([rw([thm("st")]), @logic.beta_goal(), gen, @tactics.disch_then(@tactics.strip_assume_tac), @tactics.thenl(@tactics.conj_tac, @list.List([arw([]), seq([sd_witness([k20]), @tactics.thenl(@tactics.conj_tac, @list.List([l20_arith, seq([arw([@arith.thm("SUB_REFL"), @wasm.thm("take"), thm("sd_gh_le2"), @arith.thm("ADD_CLAUSES")]), l20_arith])]))])]))]),
  )

  // Post-loop phase 20: write_at(0, pos+k20), check cnt20+k20 < 2, clear 124/128, check hcrc, set r7 = 2
  let regs20_end = r20_regs("word(\{cur_pos}+\{k20})", "word(\{cnt20}+\{k20})", acc20_j(k20), prev_b20(k20))
  let xs20_0 = "sd_write(\{xs2},0,word(\{cur_pos}+\{k20}))"
  let p20_w0 = ctx.call(suf_goal, "write_at", [p, word("word(0)"), word("word(\{cur_pos}+\{k20})"), xs2, fp_p(req20)], regs20_end)
  let p20_w0_p = scalar_piece("gh20_w0", suf_goal, l20_done, p20_ops[9:12].to_owned(), p20_w0.entry(), rws=base_rws, vcs=[xs2_len_tac]).then_(p20_w0)
  let xs20_0_tac = seq([
    @logic.have("40960 <= LENGTH(\{xs2}) && val(\{p})+LENGTH(\{xs2}) <= 4294967296", xs2_len_tac),
    @logic.split_conjs(),
    sd_fact("sd_write_view", [xs2, "0", word("word(\{cur_pos}+\{k20})")], seq([@tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("40960 <= LENGTH(\{xs2})")) { @tactics.mp_tac(u) } else { @tactics.no_tac }), @int.arith_tac])),
    @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("40960 <= LENGTH(\{xs2})")) { @tactics.mp_tac(u) } else { @tactics.no_tac }),
    @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("val(\{p})+LENGTH(\{xs2}) <= 4294967296")) { @tactics.mp_tac(u) } else { @tactics.no_tac }),
    @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("LENGTH(\{xs20_0}) == LENGTH(\{xs2})")) { rw([u]) } else { @tactics.no_tac }),
    @int.arith_tac,
  ])
  let t20_lt2 = "wasm_bool(word_ilt((word(\{cnt20}+\{k20}) : Word[32]),word(2)))"
  let p20_cmp2 = scalar_piece("gh20_cmp2", suf_goal, p20_w0_p.exit_(), p20_ops[13:16].to_owned(), sd_exp_view(regs20_end, [t20_lt2], mem(xs20_0, req20)), rws=base_rws)
  let s20_ops = sd_arms(p20_ops[16], 1)
  let xs20_124 = "sd_write(\{xs20_0},124,word(\{cnt20}+\{k20}))"
  let xs20_save = "sd_write(\{xs20_124},128,\{acc20_j(k20)})"
  let p20_s1 = ctx.call(suf_goal, "write_at", [p, word("word(124)"), word("word(\{cnt20}+\{k20})"), xs20_0, fp_p(req20)], regs20_end)
  let p20_s1_p = scalar_piece("gh20_s124w", suf_goal, sd_exp_view(regs20_end, [], mem(xs20_0, req20)), s20_ops[:3].to_owned(), p20_s1.entry(), rws=base_rws, vcs=[xs20_0_tac]).then_(p20_s1)
  let xs20_124_tac = seq([
    @logic.have("40960 <= LENGTH(\{xs20_0}) && val(\{p})+LENGTH(\{xs20_0}) <= 4294967296", xs20_0_tac),
    @logic.split_conjs(),
    sd_fact("sd_write_view", [xs20_0, "124", word("word(\{cnt20}+\{k20})")], seq([@tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("40960 <= LENGTH(\{xs20_0})")) { @tactics.mp_tac(u) } else { @tactics.no_tac }), @int.arith_tac])),
    @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("40960 <= LENGTH(\{xs20_0})")) { @tactics.mp_tac(u) } else { @tactics.no_tac }),
    @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("val(\{p})+LENGTH(\{xs20_0}) <= 4294967296")) { @tactics.mp_tac(u) } else { @tactics.no_tac }),
    @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("LENGTH(\{xs20_124}) == LENGTH(\{xs20_0})")) { rw([u]) } else { @tactics.no_tac }),
    @int.arith_tac,
  ])
  let p20_s2 = ctx.call(suf_goal, "write_at", [p, word("word(128)"), acc20_j(k20), xs20_124, fp_p(req20)], regs20_end)
  let p20_s2_p = scalar_piece("gh20_s128w", suf_goal, p20_s1_p.exit_(), s20_ops[4:7].to_owned(), p20_s2.entry(), rws=base_rws, vcs=[xs20_124_tac]).then_(p20_s2)
  let xs20_save_tac = seq([
    @logic.have("40960 <= LENGTH(\{xs20_124}) && val(\{p})+LENGTH(\{xs20_124}) <= 4294967296", xs20_124_tac),
    @logic.split_conjs(),
    sd_fact("sd_write_view", [xs20_124, "128", acc20_j(k20)], seq([@tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("40960 <= LENGTH(\{xs20_124})")) { @tactics.mp_tac(u) } else { @tactics.no_tac }), @int.arith_tac])),
    @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("40960 <= LENGTH(\{xs20_124})")) { @tactics.mp_tac(u) } else { @tactics.no_tac }),
    @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("val(\{p})+LENGTH(\{xs20_124}) <= 4294967296")) { @tactics.mp_tac(u) } else { @tactics.no_tac }),
    @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("LENGTH(\{xs20_save}) == LENGTH(\{xs20_124})")) { rw([u]) } else { @tactics.no_tac }),
    @int.arith_tac,
  ])
  let s20_get = scalar_piece("gh20_sget", suf_goal, p20_s2_p.exit_(), [s20_ops[8]], sd_exp_view(regs20_end, [eof], mem(xs20_save, req20)), rws=base_rws)
  let s20_pub_y = {
    let c = ctx.call(suf_goal, "publish", [p, word("word(11)"), word("word(4294967295)"), xs20_save, fp_p(req20)], regs20_end)
    scalar_piece("gh20_sy", suf_goal, sd_exp_view(regs20_end, [], mem(xs20_save, req20)), sd_arms(s20_ops[9], 1)[:3].to_owned(), c.entry(), rws=base_rws, vcs=[xs20_save_tac]).then_(c)
  }
  let s20_pub_n = {
    let c = ctx.call(suf_goal, "publish", [p, word("word(20)"), word("word(1)"), xs20_save, fp_p(req20)], regs20_end)
    scalar_piece("gh20_sn", suf_goal, sd_exp_view(regs20_end, [], mem(xs20_save, req20)), sd_arms(s20_ops[9], 2)[:3].to_owned(), c.entry(), rws=base_rws, vcs=[xs20_save_tac]).then_(c)
  }
  let s20_rc = "(if \{eof} == word(0) { word(1) } else { word(4294967295) })"
  let s20_ph = "(if \{eof} == word(0) { word(20) } else { word(11) })"
  let s20_eof = branch(s20_ops[9], eof, s20_pub_y, s20_pub_n, sd_exp_view(regs20_end, [s20_rc], mem(sd_publish(xs20_save, s20_ph, s20_rc), req20)))
  let s20_ret = sd_return_with(
    p20_s1_p.then_(p20_s2_p).then_(s20_get).then_(s20_eof),
    seq([
      @logic.beta_goal(),
      strip,
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("wasm_bool_zero"), @class.taut(tm("∀ p : Bool, !(!p) == p"))]))),
      @logic.have(
        "\{cnt20}+\{k20} < 2",
        seq([
          gh_valid_unfold,
          sd_rw_fact("sd_ilt_num", ["\{cnt20}+\{k20}", "2"], l20_arith),
          @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("wasm_bool_zero"), @class.taut(tm("∀ p : Bool, !(!p) == p"))]))),
          arw(base_rws),
        ]),
      ),
      sd_witness(["(NIL : List[Value])", values([s20_rc])]),
      arw([thm("st"), @lists.thm("APPEND"), thm("sd_gzip_hdr_out"), @pair.thm("FST"), @pair.thm("SND")] + base_rws),
    ]),
    hyp=tm("!(\{t20_lt2} == word(0))"),
  )
  let s20_no = scalar_piece("gh20_sno", suf_goal, sd_exp_view(regs20_end, [], mem(xs20_0, req20)), [], sd_exp_view(regs20_end, [], mem(xs20_0, req20)), rws=base_rws)
  let req20_done = "\{req20} && \{t20_lt2} == word(0)"
  let s20_if = branch(p20_ops[16], t20_lt2, s20_ret, s20_no, sd_exp_view(regs20_end, [], mem(xs20_0, req20_done)))

  let xs20_c1 = "sd_write(\{xs20_0},124,word(0))"
  let xs20_clear = "sd_write(\{xs20_c1},128,word(0))"
  let p20_c1 = ctx.call(suf_goal, "write_at", [p, word("word(124)"), word("word(0)"), xs20_0, fp_p(req20_done)], regs20_end)
  let p20_c1_p = scalar_piece("gh20_c124", suf_goal, s20_if.exit_(), p20_ops[17:20].to_owned(), p20_c1.entry(), rws=base_rws, vcs=[xs20_0_tac]).then_(p20_c1)
  let xs20_c1_tac = seq([
    @logic.have("40960 <= LENGTH(\{xs20_0}) && val(\{p})+LENGTH(\{xs20_0}) <= 4294967296", xs20_0_tac),
    @logic.split_conjs(),
    sd_fact("sd_write_view", [xs20_0, "124", word("word(0)")], seq([@tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("40960 <= LENGTH(\{xs20_0})")) { @tactics.mp_tac(u) } else { @tactics.no_tac }), @int.arith_tac])),
    @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("40960 <= LENGTH(\{xs20_0})")) { @tactics.mp_tac(u) } else { @tactics.no_tac }),
    @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("val(\{p})+LENGTH(\{xs20_0}) <= 4294967296")) { @tactics.mp_tac(u) } else { @tactics.no_tac }),
    @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("LENGTH(\{xs20_c1}) == LENGTH(\{xs20_0})")) { rw([u]) } else { @tactics.no_tac }),
    @int.arith_tac,
  ])
  let p20_c2 = ctx.call(suf_goal, "write_at", [p, word("word(128)"), word("word(0)"), xs20_c1, fp_p(req20_done)], regs20_end)
  let p20_c2_p = scalar_piece("gh20_c128", suf_goal, p20_c1_p.exit_(), p20_ops[21:24].to_owned(), p20_c2.entry(), rws=base_rws, vcs=[xs20_c1_tac]).then_(p20_c2)
  let xs20_clear_tac = seq([
    @logic.have("40960 <= LENGTH(\{xs20_c1}) && val(\{p})+LENGTH(\{xs20_c1}) <= 4294967296", xs20_c1_tac),
    @logic.split_conjs(),
    sd_fact("sd_write_view", [xs20_c1, "128", word("word(0)")], seq([@tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("40960 <= LENGTH(\{xs20_c1})")) { @tactics.mp_tac(u) } else { @tactics.no_tac }), @int.arith_tac])),
    @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("40960 <= LENGTH(\{xs20_c1})")) { @tactics.mp_tac(u) } else { @tactics.no_tac }),
    @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("val(\{p})+LENGTH(\{xs20_c1}) <= 4294967296")) { @tactics.mp_tac(u) } else { @tactics.no_tac }),
    @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("LENGTH(\{xs20_clear}) == LENGTH(\{xs20_c1})")) { rw([u]) } else { @tactics.no_tac }),
    @int.arith_tac,
  ])
  let p20_r136 = ctx.call(suf_goal, "header_read", [p, word("word(136)"), xs20_clear, fp_p(req20_done)], regs20_end)
  let p20_r136_p = scalar_piece("gh20_r136", suf_goal, p20_c2_p.exit_(), p20_ops[25:27].to_owned(), p20_r136.entry(), rws=base_rws, vcs=[xs20_clear_tac]).then_(p20_r136)
  let t_hcrc_bad = "wasm_bool(!(word_and(word(sd_at(\{xs20_clear},136)),word(65535)) == \{acc20_j(k20)}))"
  let p20_cmph = scalar_piece("gh20_cmph", suf_goal, p20_r136_p.exit_(), p20_ops[28:32].to_owned(), sd_exp_view(regs20_end, [t_hcrc_bad], mem(xs20_clear, req20_done)), rws=base_rws)
  let hbad_ops = sd_arms(p20_ops[32], 1)
  let hbad_pub = ctx.call(suf_goal, "publish", [p, word("word(11)"), word("word(4294967289)"), xs20_clear, fp_p(req20_done)], regs20_end)
  let hbad_pub_p = scalar_piece("gh20_hbad", suf_goal, sd_exp_view(regs20_end, [], mem(xs20_clear, req20_done)), hbad_ops[:3].to_owned(), hbad_pub.entry(), rws=base_rws, vcs=[xs20_clear_tac]).then_(hbad_pub)
  let hbad_ret = sd_return_with(
    hbad_pub_p,
    seq([
      @logic.beta_goal(),
      strip,
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("wasm_bool_zero"), @class.taut(tm("∀ p : Bool, !(!p) == p"))]))),
      @logic.have(
        "!(\{cnt20}+\{k20} < 2)",
        seq([
          gh_valid_unfold,
          sd_rw_fact("sd_ilt_num", ["\{cnt20}+\{k20}", "2"], l20_arith),
          @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("wasm_bool_zero"), @class.taut(tm("∀ p : Bool, !(!p) == p"))]))),
          arw(base_rws),
        ]),
      ),
      sd_witness(["(NIL : List[Value])", values(["word(4294967289)"])]),
      arw([thm("st"), @lists.thm("APPEND"), thm("sd_gzip_hdr_out"), @pair.thm("FST"), @pair.thm("SND")] + base_rws),
    ]),
    hyp=tm("!(\{t_hcrc_bad} == word(0))"),
  )
  let hbad_no = scalar_piece("gh20_hok", suf_goal, sd_exp_view(regs20_end, [], mem(xs20_clear, req20_done)), [], sd_exp_view(regs20_end, [], mem(xs20_clear, req20_done)), rws=base_rws)
  let req20_ok = "\{req20_done} && \{t_hcrc_bad} == word(0)"
  let hbad_if = branch(p20_ops[32], t_hcrc_bad, hbad_ret, hbad_no, sd_exp_view(regs20_end, [], mem(xs20_clear, req20_ok)))
  let regs20_fin = mk_regs("word(\{cur_pos}+\{k20})", "word(2)", word("w8"), word("w9"), "word(\{cnt20}+\{k20})", cur_flg, word("w12"), word("w13"), acc20_j(k20), word("w15"), word("w16"), word("w17"), word("w18"), word("w19"), word("w20"), prev_b20(k20))
  let p20_set2 = scalar_piece("gh20_set2", suf_goal, hbad_if.exit_(), p20_ops[33:35].to_owned(), sd_exp_view(regs20_fin, [], mem(xs20_clear, req20_ok)), rws=base_rws)
  let p20_yes = p20_r124_p.then_(p20_s124).then_(p20_r128_p).then_(p20_s128).then_(l20_enter).then_(l20_loop).then_(p20_w0_p).then_(p20_cmp2).then_(s20_if).then_(p20_c1_p).then_(p20_c2_p).then_(p20_r136_p).then_(p20_cmph).then_(hbad_if).then_(p20_set2)
  let p20_no = scalar_piece("gh20_skip", suf_goal, sd_exp_view(c_regs, [], mem(xs2, "\{done_prop} && !(\{cur_ph} == word(20))")), [], sd_exp_view(c_regs, [], mem(xs2, "\{done_prop} && !(\{cur_ph} == word(20))")), rws=base_rws)

  let is20 = "\{cur_ph} == word(20)"
  let xs3 = "(if \{is20} { \{xs20_clear} } else { \{xs2} })"
  let ph3 = "(if \{is20} { word(2) } else { \{cur_ph} })"
  let regs3 = mk_regs(
    "(if \{is20} { word(\{cur_pos}+\{k20}) } else { word(\{cur_pos}) })",
    ph3,
    word("w8"),
    word("w9"),
    "(if \{is20} { word(\{cnt20}+\{k20}) } else { \{word("w10")} })",
    cur_flg,
    word("w12"),
    word("w13"),
    "(if \{is20} { \{acc20_j(k20)} } else { \{word("w14")} })",
    word("w15"),
    word("w16"),
    word("w17"),
    word("w18"),
    word("w19"),
    word("w20"),
    "(if \{is20} { \{prev_b20(k20)} } else { \{word("w21")} })",
  )
  let req3 = "\{done_prop} && 40960 <= LENGTH(\{xs3}) && val(\{p})+LENGTH(\{xs3}) <= 4294967296 && " +
    "(\{is20} → !(\{cnt20}+\{k20} < 2) && word_and(word(sd_at(\{xs20_clear},136)),word(65535)) == \{acc20_j(k20)})"
  let p20_post = sd_exp_view(regs3, [], mem(xs3, req3))
  let if20 = branch(
    ins[16],
    t20,
    sd_guard_pre(p20_yes, sd_exp_view(c_regs, [], mem(xs2, done_prop)), tm("!(\{t20} == word(0))"), base_rws).post_under(p20_post, tm("!(\{t20} == word(0))"), seq([
      open_entail,
      @logic.have("40960 <= LENGTH(\{xs20_clear}) && val(\{p})+LENGTH(\{xs20_clear}) <= 4294967296", xs20_clear_tac),
      @logic.have(
        "!(\{cnt20}+\{k20} < 2)",
        seq([
          gh_valid_unfold,
          sd_rw_fact("sd_ilt_num", ["\{cnt20}+\{k20}", "2"], l20_arith),
          @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("wasm_bool_zero"), @class.taut(tm("∀ p : Bool, !(!p) == p"))]))),
          arw(base_rws),
        ]),
      ),
      arw(base_rws + [@class.thm("ETA_AX")]),
    ]), tm("true")),
    sd_guard_pre(p20_no, sd_exp_view(c_regs, [], mem(xs2, done_prop)), tm("\{t20} == word(0)"), base_rws).post_under(p20_post, tm("\{t20} == word(0)"), seq([
      open_entail,
      @logic.have("40960 <= LENGTH(\{xs2}) && val(\{p})+LENGTH(\{xs2}) <= 4294967296", xs2_len_tac),
      arw(base_rws + [@class.thm("ETA_AX")]),
    ]), tm("true")),
    p20_post,
  )

  // 3. if (r7 == 2) { write_at(12, 2); return 0 }
  let t2 = "wasm_bool(\{ph3} == word(2))"
  let cmp2 = scalar_piece("gh_cmp2", suf_goal, if20.exit_(), ins[17:20].to_owned(), sd_exp_view(regs3, [t2], mem(xs3, req3)), rws=base_rws)
  let p2_ops = sd_arms(ins[20], 1)
  let p2_w12 = ctx.call(suf_goal, "write_at", [p, word("word(12)"), word("word(2)"), xs3, fp_p(req3)], regs3)
  let xs3_room_tac = seq([
    @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("40960 <= LENGTH(\{xs3})")) { @tactics.mp_tac(u) } else { @tactics.no_tac }),
    @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("val(\{p})+LENGTH(\{xs3}) <= 4294967296")) { @tactics.mp_tac(u) } else { @tactics.no_tac }),
    @int.arith_tac,
  ])
  let p2_w12_p = scalar_piece("gh2_w12", suf_goal, sd_exp_view(regs3, [], mem(xs3, req3)), p2_ops[:3].to_owned(), p2_w12.entry(), rws=base_rws, vcs=[xs3_room_tac]).then_(p2_w12)
  let p2_z = scalar_piece("gh2_z", suf_goal, p2_w12_p.exit_(), [p2_ops[4]], sd_exp_view(regs3, ["word(0)"], mem("sd_write(\{xs3},12,word(2))", req3)), rws=base_rws)
  let p2_ret = sd_return_with(
    p2_w12_p.then_(p2_z),
    seq([
      @logic.beta_goal(),
      strip,
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("wasm_bool_zero"), @class.taut(tm("∀ p : Bool, !(!p) == p"))]))),
      sd_witness(["(NIL : List[Value])", values(["word(0)"])]),
      @tactics.thenl(
        @class.asm_cases_tac(tm("\{is20}")),
        @list.List([
          seq([
            @tactics.first_assum(h => {
              if @basics.aconv(@kernel.concl(h), tm("\{is20}")) {
                seq([
                  @tactics.first_assum(u => {
                    if @basics.is_imp(@kernel.concl(u)) && @basics.aconv(@basics.dest_imp(@kernel.concl(u)).0, @kernel.concl(h)) {
                      @tactics.strip_assume_tac(@bool.mp(u, h))
                    } else {
                      @tactics.no_tac
                    }
                  }),
                  @tactics.rule_assum_tac(@simp.rewrite_rule(ths([h]))),
                ])
              } else {
                @tactics.no_tac
              }
            }),
            arw([thm("st"), @lists.thm("APPEND"), thm("sd_gzip_hdr_out"), @pair.thm("FST"), @pair.thm("SND")] + base_rws),
          ]),
          seq([
            @tactics.first_assum(h => {
              if @basics.aconv(@kernel.concl(h), tm("!(\{is20})")) {
                @tactics.rule_assum_tac(@simp.rewrite_rule(ths([h])))
              } else {
                @tactics.no_tac
              }
            }),
            arw([thm("st"), @lists.thm("APPEND"), thm("sd_gzip_hdr_out"), @pair.thm("FST"), @pair.thm("SND")] + base_rws),
          ]),
        ]),
      ),
    ]),
    hyp=tm("!(\{t2} == word(0))"),
  )
  let p2_no = scalar_piece("gh2_no", suf_goal, sd_exp_view(regs3, [], mem(xs3, req3)), [], sd_exp_view(regs3, [], mem(xs3, req3)), rws=base_rws)
  let req_st = "\{req3} && \{t2} == word(0)"
  let if2 = branch(ins[20], t2, p2_ret, p2_no, sd_exp_view(regs3, [], mem(xs3, req_st)))

  // 4. Starvation publish(eof ? 11 : r7, eof ? -1 : 1)
  let fin_get = scalar_piece("gh_fget", suf_goal, if2.exit_(), [ins[21]], sd_exp_view(regs3, [eof], mem(xs3, req_st)), rws=base_rws)
  let fin_y = {
    let c = ctx.call(suf_goal, "publish", [p, word("word(11)"), word("word(4294967295)"), xs3, fp_p(req_st)], regs3)
    scalar_piece("gh_fy", suf_goal, sd_exp_view(regs3, [], mem(xs3, req_st)), sd_arms(ins[22], 1)[:3].to_owned(), c.entry(), rws=base_rws, vcs=[xs3_room_tac]).then_(c)
  }
  let fin_n = {
    let c = ctx.call(suf_goal, "publish", [p, ph3, word("word(1)"), xs3, fp_p(req_st)], regs3)
    scalar_piece("gh_fn", suf_goal, sd_exp_view(regs3, [], mem(xs3, req_st)), sd_arms(ins[22], 2)[:3].to_owned(), c.entry(), rws=base_rws, vcs=[xs3_room_tac]).then_(c)
  }
  let fin_rc = "(if \{eof} == word(0) { word(1) } else { word(4294967295) })"
  let fin_ph = "(if \{eof} == word(0) { \{ph3} } else { word(11) })"
  let fin_if = branch(ins[22], eof, fin_y, fin_n, sd_exp_view(regs3, [fin_rc], mem(sd_publish(xs3, fin_ph, fin_rc), req_st)))
  let fin_end = scalar_piece(
    "gh_fin",
    suf_goal,
    fin_if.exit_(),
    [],
    a[7],
    rws=base_rws + [thm("sd_gzip_hdr_out"), @pair.thm("FST"), @pair.thm("SND")],
    vcs=[
      seq([
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("wasm_bool_zero"), @class.taut(tm("∀ p : Bool, !(!p) == p"))]))),
        @tactics.thenl(
          @class.asm_cases_tac(tm("\{is20}")),
          @list.List([
            seq([
              @tactics.first_assum(h => {
                if @basics.aconv(@kernel.concl(h), tm("\{is20}")) {
                  @tactics.rule_assum_tac(@simp.rewrite_rule(ths([h])))
                } else {
                  @tactics.no_tac
                }
              }),
              @tactics.undisch_tac(tm("false")),
              rw([]),
            ]),
            @tactics.first_assum(h => {
              if @basics.aconv(@kernel.concl(h), tm("!(\{is20})")) {
                seq([
                  @tactics.rule_assum_tac(@simp.rewrite_rule(ths([h]))),
                  arw([h] + base_rws),
                ])
              } else {
                @tactics.no_tac
              }
            }),
          ]),
        ),
      ]),
    ],
  )
  let suf_open = cmp_pos.then_(crc_if).then_(cmp20).then_(if20).then_(cmp2).then_(if2).then_(fin_get).then_(fin_if).then_(fin_end)
  let suffix = {
    let ex_vs = [tm(cur_xs), tm(cur_pos), tm(cur_ph), tm(cur_flg)] + scratch_vars.map(tm)
    sd_pack_ex(suf_open, ex_vs)
  }
  let full = prologue.then_(outer_enter).then_(outer_loop).then_(suffix)
  let labels = parts(@basics.strip_forall(orig).1)[8]
  let safe = @kernel.inst_rule(@list.List([(labels, a[8])]), full.safe)
  ctx.finish(f, { ..full, safe, })
}

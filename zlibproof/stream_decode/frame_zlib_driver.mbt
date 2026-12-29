// Stage 3B (part 2B): Pure HOL Zlib streaming driver bridge and unconditional
// chunk-invariance theorem `zlib_stream_decode_total` (RFC 1950 + FDICT
// resumable handshake + strict CINFO window).

///|
let sd_zlib_driver_statement : String = "∀ dopt : Option[\{bs}], ∀ cs : \{sd_queue}, ∀ tail : \{bs}, 40704 <= LENGTH(tail) → " +
  "sd_zlib_drive(LENGTH(cs)+2064*LENGTH(stream_flat(cs))+16,dopt,NIL,NIL,cs,APPEND(sd_initial_zlib,tail))"

///|
fn sd_zlib_driver_defs() -> Unit raise {
  let dopt = "(dopt : Option[\{bs}])"
  let c = "(c : \{bs})"
  let out = "(out : \{bs})"
  let rc = "(rc : Num)"
  let cs = "(cs : \{sd_queue})"
  let state = "(state : \{bs})"
  let n = "(n : Num)"
  let remain = "stream_queue(\{cs},true,LENGTH((x : \{bs})))"
  let more = "stream_queue(\{cs},\{rc} == 2,LENGTH((x : \{bs})))"
  let carry = "APPEND(\{c},(x : \{bs})),APPEND(\{out},(y : \{bs}))"

  def(
    "sd_zlib_final",
    "sd_zlib_final(\{dopt},\{c},\{out},\{rc},\{cs}) == (" +
    "(rc == 0 && (∀ z : \{bs}, ∀ limit : Num, spec_zlib_dict_into(dopt,APPEND(c,z),LENGTH(out)+limit) == Ok(out,LENGTH(c)))) || " +
    "(rc == 4294967295 && (∀ limit : Num, spec_zlib_dict_into(dopt,APPEND(c,stream_flat(cs)),LENGTH(out)+limit) == Invalid)) || " +
    "(rc == 4294967289 && (∀ z : \{bs}, ∀ limit : Num, spec_zlib_dict_into(dopt,APPEND(c,z),LENGTH(out)+limit) == ChecksumMismatch)))",
    doc="Terminal outcomes for streaming Zlib: exact-boundary Ok (0), stream-level Invalid (-1), and exact-boundary ChecksumMismatch (-7).",
  )

  let z_answer = "(rc : Num) => (next : \{bs}) => (x : \{bs}) => (y : \{bs}) => " +
    "(APPEND(x,stream_flat(\{remain})) == stream_flat(cs) && sd_zlib_final(dopt,\{carry},rc,\{remain})) || " +
    "((rc == 1 || rc == 2) && APPEND(x,stream_flat(\{more})) == stream_flat(cs) && " +
    "sd_zlib_drive(n,dopt,\{carry},\{more},next)) || " +
    "((rc == 3 || rc == 4294967290) && APPEND(x,stream_flat(\{remain})) == stream_flat(cs) && y == NIL && " +
    "(rc == 3 → dopt == NONE && (∀ z : \{bs}, ∀ cap : Num, spec_zlib_dict_into(NONE,APPEND(APPEND(c,x),z),cap) == NeedDictionary(sd_at(next,8)))) && " +
    "(rc == 4294967290 → (∃ dict : \{bs}, dopt == SOME(dict) && !(adler32(dict) == sd_at(next,8)) && (∀ z : \{bs}, ∀ cap : Num, spec_zlib_dict_into(SOME(dict),APPEND(APPEND(c,x),z),cap) == WrongDictionary(sd_at(next,8))))) && " +
    "(∀ seed : \{bs}, adler32(seed) == sd_at(next,8) → sd_zlib_drive(n,SOME(seed),APPEND(c,x),NIL,\{remain},next)))"
  let z_rec = "(sd_zlib_drive : (Num,Option[\{bs}],\{bs},\{bs},\{sd_queue},\{bs}) -> Bool)(0,dopt,c,out,cs,state) == false && " +
    "sd_zlib_drive(SUC(n),dopt,c,out,cs,state) == (∀ last : Bool, ∀ size : Num, sd_legal(cs,last) && 0 < size → " +
    "sd_zcall(state,dopt,dec_offer(cs),size,last,\{z_answer}))"
  let z_eq = @recursion.new_recursive_definition(@nums.thm("num_RECURSION"))(tm(z_rec))
  @logic.record(
    "sd_zlib_drive",
    z_eq,
    kind="definition",
    doc="Fuel-bounded streaming Zlib driver contract: handles arbitrary chunking, positive output offers, exact-boundary completion/checksum failure, and resumable NeedDictionary (3) / WrongDictionary (-6) handshakes.",
  )

  let base = "LENGTH(\{cs})+2064*LENGTH(stream_flat(\{cs}))"
  let hdr_base = "sd_valid(\{state}) && sd_hdr_clean(\{state}) && sd_at(\{state},24) == 1 && sd_at(\{state},36) == 1 && \{out} == NIL"
  let arm12 = "(\{hdr_base} && sd_at(\{state},12) == 12 && \{base}+10 < \{n} && " +
    "((sd_at(\{state},124) == 0 && \{c} == NIL) || " +
    "(sd_at(\{state},124) == 1 && LENGTH(\{c}) == 1 && sd_at(\{state},128) == val(EL(0,\{c})) && MOD(val(EL(0,\{c})),16) == 8 && DIV(val(EL(0,\{c})),16) <= 7)))"
  let arm13 = "(\{hdr_base} && sd_at(\{state},12) == 13 && \{base}+10 < \{n} && " +
    "2 <= LENGTH(\{c}) && sd_at(\{state},124) <= 3 && LENGTH(\{c}) == 2+sd_at(\{state},124) && " +
    "zheader_valid(\{c}) && has_dictionary(\{c}) && sd_at(\{state},44) == zwindow(\{c}) && " +
    "sd_at(\{state},128) == val(sd_be_shift(drop(2,\{c}),word(0))))"
  let arm14 = "(\{hdr_base} && sd_at(\{state},12) == 14 && LENGTH(\{c}) == 6 && " +
    "zheader_valid(\{c}) && has_dictionary(\{c}) && sd_at(\{state},44) == zwindow(\{c}) && " +
    "sd_at(\{state},8) == adler_trailer(\{c},2) && " +
    "(if (∃ seed : \{bs}, \{dopt} == SOME(seed) && adler32(seed) == sd_at(\{state},8)) { \{base}+8 < \{n} } else { \{base}+9 < \{n} }))"
  let arm_body = "(40960 <= LENGTH(\{state}) && sd_valid(\{state}) && sd_at(\{state},24) == 1 && " +
    "2 <= sd_at(\{state},12) && sd_at(\{state},12) <= 9 && " +
    "(∃ hdr : \{bs}, ∃ raw : \{bs}, ∃ seed : \{bs}, ∃ win : Num, ∃ v : StreamDecState, " +
    "\{c} == APPEND(hdr,raw) && zlib_header_ok(hdr,\{dopt},seed,win) && sd_at(\{state},44) == win && " +
    "sd_at(\{state},36) == adler32(\{out}) && sd_rep(\{state},v) && dec_trace_win(seed,win,raw,\{out},v) && " +
    "dec_rank(v,\{cs})+6 < \{n}))"
  let arm_trl = "(40960 <= LENGTH(\{state}) && sd_valid(\{state}) && sd_at(\{state},24) == 1 && " +
    "sd_at(\{state},12) == 21 && " +
    "(∃ hdr : \{bs}, ∃ raw : \{bs}, ∃ trl : \{bs}, ∃ seed : \{bs}, ∃ win : Num, " +
    "\{c} == APPEND(hdr,APPEND(raw,trl)) && zlib_header_ok(hdr,\{dopt},seed,win) && " +
    "sd_at(\{state},36) == adler32(\{out}) && sd_at(\{state},124) == LENGTH(trl) && LENGTH(trl) <= 3 && " +
    "sd_at(\{state},128) == val(sd_be_shift(trl,word(0))) && " +
    "(∀ z : \{bs}, ∀ cap : Num, spec_flate_win_into(seed,win,APPEND(raw,z),LENGTH(\{out})+cap) == Ok(\{out},LENGTH(raw))) && " +
    "\{base}+5 < \{n}))"
  def(
    "sd_zlib_live_n",
    "sd_zlib_live_n(\{n},\{dopt},\{state},\{c},\{out},\{cs}) == (\{arm12} || \{arm13} || \{arm14} || \{arm_body} || \{arm_trl})",
  )

  let next = "(next : \{bs})"
  let x = "(x : \{bs})"
  let y = "(y : \{bs})"
  def(
    "sd_zlib_step_post",
    "sd_zlib_step_post(\{n},\{dopt},\{c},\{out},\{cs},\{rc},\{next},\{x},\{y}) == (" +
    "(APPEND(x,stream_flat(\{remain})) == stream_flat(cs) && sd_zlib_final(dopt,\{carry},rc,\{remain})) || " +
    "((rc == 1 || rc == 2) && APPEND(x,stream_flat(\{more})) == stream_flat(cs) && " +
    "sd_zlib_live_n(n,dopt,next,\{carry},\{more})) || " +
    "((rc == 3 || rc == 4294967290) && APPEND(x,stream_flat(\{remain})) == stream_flat(cs) && y == NIL && " +
    "(rc == 3 → dopt == NONE && (∀ z : \{bs}, ∀ cap : Num, spec_zlib_dict_into(NONE,APPEND(APPEND(c,x),z),cap) == NeedDictionary(sd_at(next,8)))) && " +
    "(rc == 4294967290 → (∃ dict : \{bs}, dopt == SOME(dict) && !(adler32(dict) == sd_at(next,8)) && (∀ z : \{bs}, ∀ cap : Num, spec_zlib_dict_into(SOME(dict),APPEND(APPEND(c,x),z),cap) == WrongDictionary(sd_at(next,8))))) && " +
    "(∀ seed : \{bs}, adler32(seed) == sd_at(next,8) → sd_zlib_live_n(n,SOME(seed),next,APPEND(c,x),NIL,\{remain}))))",
  )
}

///|
fn sd_zlib_pure_bridge() -> Unit raise {
  sd_zlib_driver_defs()
  let l = @lists.thm
  let a = @arith.thm
  let w = @words.thm
  let calc = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let wred = @tactics.conv_tac(@words.word_reduce_conv)
  let na = sd_num_arith()
  let contra_na : @tactics.Tactic = seq([
    @logic.have("F", @logic.solve(na)),
    @tactics.pop_assum(u => g => @tactics.accept_tac(@bool.contr(g.1, u))(g)),
  ])
  let ana = seq([arw([]), na])
  let sh = (stmt : String, tac : @tactics.Tactic) => {
    @logic.have(stmt, @logic.solve(tac))
  }
  let intro_min = (e : String, props : String) => {
    seq([
      sh("∃ k : Num, \{e} == k", seq([@tactics.exists_tac(tm(e)), rw([])])),
      @tactics.pop_assum(@tactics.strip_assume_tac),
      @tactics.first_x_assum(u => {
        if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm(e)) {
          seq([
            rw([u]),
            sh(props, seq([@tactics.mp_tac(u), @class.cond_cases_tac, na])),
          ])
        } else {
          @tactics.no_tac
        }
      }),
      @logic.split_conjs(),
    ])
  }
  let valid_from_clean = (st : String) => {
    seq([
      @tactics.first_assum(u => {
        if @logic.head_name(@kernel.concl(u)) == "sd_hdr_clean" &&
          @basics.aconv(@kernel.rand(@kernel.concl(u)), tm(st)) {
          @tactics.mp_tac(u)
        } else {
          @tactics.no_tac
        }
      }),
      rw([thm("sd_hdr_clean"), thm("sd_valid")]),
      strip,
      arw([]),
      calc,
      rw([]),
      @tactics.try_tac(na),
    ])
  }
  let s = "(state : \{bs})"
  let xs = sd_xs
  let dopt = "(dopt : Option[\{bs}])"
  let c = "(c : \{bs})"
  let out = "(out : \{bs})"
  let cs = "(cs : \{sd_queue})"
  let chunk = "dec_offer(\{cs})"
  let clen = "(word(LENGTH(\{chunk})) : Word[32])"
  let last = "(last : Bool)"
  let n = "(n : Num)"
  let base = "LENGTH(\{cs})+2064*LENGTH(stream_flat(\{cs}))"

  // Small helper: take(1, xs) when 1 <= LENGTH(xs)
  let _ = lemma(
    "sd_take1_el",
    "∀ xs : \{bs}, 1 <= LENGTH(xs) → LENGTH(take(1,xs)) == 1 && EL(0,take(1,xs)) == EL(0,xs)",
    seq([
      strip,
      sd_fact("length_take", [xs, "1"], @int.asm_arith_tac),
      sd_fact("el_take", [xs, "1", "0"], @int.asm_arith_tac),
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_take2_el",
    "∀ xs : \{bs}, 2 <= LENGTH(xs) → LENGTH(take(2,xs)) == 2 && EL(0,take(2,xs)) == EL(0,xs) && EL(1,take(2,xs)) == EL(1,xs)",
    seq([
      strip,
      sd_fact("length_take", [xs, "2"], @int.asm_arith_tac),
      sd_fact("el_take", [xs, "2", "0"], @int.asm_arith_tac),
      sd_fact("el_take", [xs, "2", "1"], @int.asm_arith_tac),
      arw([]),
    ]),
  )

  // Small helper: invalid zheader implies spec_zlib_dict_into == Invalid
  let _ = lemma(
    "sd_zlib_invalid_hdr",
    "∀ dopt : Option[\{bs}], ∀ input : \{bs}, ∀ cap : Num, !zheader_valid(input) → spec_zlib_dict_into(dopt,input,cap) == Invalid",
    seq([strip, arw([thm("spec_zlib_dict_into")])]),
  )
  let _ = lemma(
    "sd_zlib_trunc_dictid",
    "∀ dopt : Option[\{bs}], ∀ input : \{bs}, ∀ cap : Num, zheader_valid(input) && has_dictionary(input) && LENGTH(input) < 6 → spec_zlib_dict_into(dopt,input,cap) == Invalid",
    seq([strip, arw([thm("spec_zlib_dict_into")])]),
  )
  let _ = lemma(
    "sd_ring_len_zero",
    "∀ ys : \{bs}, ring_len(LENGTH(ys)) == 0 → ys == NIL",
    seq([
      gen,
      @tactics.struct_cases_tac(@bool.ispec(tm("(ys : \{bs})"), @ind_types.cases("list"))),
      rw([thm("ring_len"), l("LENGTH")]),
      @class.cond_cases_tac,
      @int.arith_tac,
    ]),
  )

  // 1. Unified Zlib trailer transition (works for direct phase 21 AND post-raw code == 0)
  let trl_out = "sd_trailer_zlib_out(\{xs},\{chunk},word(0),\{clen},sd_eof_w(\{last}))"
  let x_pre = "(x_pre : \{bs})"
  let y_out = "(y_out : \{bs})"
  let hdr = "(hdr : \{bs})"
  let raw = "(raw : \{bs})"
  let trl = "(trl : \{bs})"
  let seed = "(seed : \{bs})"
  let win = "(win : Num)"
  let kv = "(k : Num)"
  let zk_cond = "(if 4-LENGTH(\{trl}) <= LENGTH(\{chunk})-sd_at(\{xs},0) { 4-LENGTH(trl) } else { LENGTH(\{chunk})-sd_at(xs,0) })"
  let trl_new = "APPEND(\{trl},take(\{kv},drop(sd_at(\{xs},0),\{chunk})))"
  let zxs0_t = "sd_write(\{xs},0,word(LENGTH(\{chunk})))"
  let zxs1_t = "sd_write(\{zxs0_t},124,word(LENGTH(\{trl})+\{kv}))"
  let zxs2_t = "sd_write(\{zxs1_t},128,sd_be_shift(\{trl_new},word(0)))"
  let zxs3_t = "sd_write(\{zxs2_t},12,word(21))"
  let zxs4_t = "sd_write(\{zxs3_t},32,word(1))"
  let _ = lemma(
    "sd_zlib_trl_preserves",
    "∀ n : Num, ∀ dopt : Option[\{bs}], ∀ c : \{bs}, ∀ out : \{bs}, ∀ cs : \{sd_queue}, ∀ last : Bool, " +
    "∀ xs : \{bs}, ∀ x_pre : \{bs}, ∀ y_out : \{bs}, ∀ hdr : \{bs}, ∀ raw : \{bs}, ∀ trl : \{bs}, ∀ seed : \{bs}, ∀ win : Num, " +
    "40960 <= LENGTH(xs) && sd_common(xs) && sd_private(xs) && sd_at(xs,24) == 1 && " +
    "sd_at(xs,0) <= LENGTH(\{chunk}) && LENGTH(\{chunk}) < 2147483648 && " +
    "x_pre == take(sd_at(xs,0),\{chunk}) && APPEND(c,x_pre) == APPEND(hdr,APPEND(raw,trl)) && " +
    "sd_at(xs,36) == adler32(APPEND(out,y_out)) && sd_at(xs,124) == LENGTH(trl) && LENGTH(trl) <= 3 && " +
    "sd_at(xs,128) == val(sd_be_shift(trl,word(0))) && zlib_header_ok(hdr,dopt,seed,win) && " +
    "(∀ z : \{bs}, ∀ cap : Num, spec_flate_win_into(seed,win,APPEND(raw,z),LENGTH(APPEND(out,y_out))+cap) == Ok(APPEND(out,y_out),LENGTH(raw))) && " +
    "sd_legal(cs,last) && \{base}+4 < n → " +
    "sd_zlib_step_post(n,dopt,c,out,cs,val(FST(\{trl_out})),SND(\{trl_out}),take(sd_at(SND(\{trl_out}),0),\{chunk}),y_out)",
    seq([
      gen,
      @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
      @tactics.mp_tac(thm("sd_adler32_props")),
      @tactics.disch_then(@tactics.strip_assume_tac),
      sh("adler32(APPEND(\{out},\{y_out})) < 4294967296", arw([])),
      sd_fact("zval", ["LENGTH(\{chunk})"], na),
      rw([thm("sd_trailer_zlib_out"), w("VAL_WORD_0"), a("ADD_CLAUSES")]),
      arw([]),
      intro_min(
        zk_cond,
        "\{kv} <= LENGTH(\{chunk})-sd_at(\{xs},0) && LENGTH(\{trl})+\{kv} <= 4 && (LENGTH(trl)+\{kv} < 4 → sd_at(xs,0)+\{kv} == LENGTH(\{chunk}))",
      ),
      sd_fact("length_take", ["drop(sd_at(\{xs},0),\{chunk})", kv], seq([rw([thm("length_drop")]), na])),
      sh(
        "sd_be_shift(take(\{kv},drop(sd_at(\{xs},0),\{chunk})),word(val(sd_be_shift(\{trl},word(0))))) == sd_be_shift(\{trl_new},word(0))",
        rw([w("WORD_VAL"), thm("sd_be_shift_append")]),
      ),
      sh(
        "take(sd_at(\{xs},0)+\{kv},\{chunk}) == APPEND(\{x_pre},take(\{kv},drop(sd_at(\{xs},0),\{chunk})))",
        seq([
          rw([@equal.gsym(thm("sd_take_add"))]),
          @tactics.ap_thm_tac,
          @tactics.ap_term_tac,
          @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("\{x_pre} == take(sd_at(\{xs},0),\{chunk})")) { @tactics.accept_tac(@equal.sym(u)) } else { @tactics.no_tac }),
        ]),
      ),
      @tactics.thenl(
        @class.cond_cases_tac,
        @list.List([
          // Branch A: LENGTH(trl) + k < 4 (starve or EOF truncate)
          seq([
            sh("sd_at(\{xs},0)+\{kv} == LENGTH(\{chunk})", seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])),
            rw([@pair.thm("FST"), @pair.thm("SND")]),
            @tactics.thenl(
              @class.asm_cases_tac(tm(last)),
              @list.List([
                // A1: last = true -> EOF truncation (-1)
                seq([
                  arw([thm("sd_eof_w")]),
                  wred,
                  rw([]),
                  wred,
                  sd_fact("sd_queue_eof_nil", [cs, last], arw([])),
                  sh(
                    "sd_at(sd_write(sd_write(sd_write(sd_write(sd_write(\{xs},0,word(LENGTH(\{chunk}))),124,word(LENGTH(\{trl})+\{kv})),128,sd_be_shift(\{trl_new},word(0))),12,word(11)),32,word(4294967295)),0) == LENGTH(\{chunk})",
                    seq([sd_writes_tac(), arw([])]),
                  ),
                  arw([thm("sd_zlib_step_post"), thm("sd_take_all")]),
                  @tactics.disj1_tac,
                  @tactics.thenl(
                    @tactics.conj_tac,
                    @list.List([
                      seq([@tactics.mp_tac(at("sd_queue_suffix", [cs, "LENGTH(\{chunk})"])), arw([thm("sd_take_all")])]),
                      seq([
                        rw([thm("sd_zlib_final"), arith("!(4294967295 == 0)")]),
                        @tactics.disj1_tac,
                        arw([l("APPEND_NIL")]),
                        sh(
                          "APPEND(\{c},\{chunk}) == APPEND(\{hdr},APPEND(\{raw},\{trl_new}))",
                          seq([
                            sh("\{chunk} == APPEND(\{x_pre},take(\{kv},drop(sd_at(\{xs},0),\{chunk})))", seq([@tactics.undisch_tac(tm("take(sd_at(\{xs},0)+\{kv},\{chunk}) == APPEND(\{x_pre},take(\{kv},drop(sd_at(\{xs},0),\{chunk})))")), arw([thm("sd_take_all")])])),
                            @tactics.mp_tac(
                              at("sd_append_chunk", [
                                c,
                                chunk,
                                x_pre,
                                "take(\{kv},drop(sd_at(\{xs},0),\{chunk}))",
                                "APPEND(\{hdr},APPEND(\{raw},\{trl}))",
                              ]),
                            ),
                            rw([l("APPEND_ASSOC")]),
                            @tactics.disch_then(@tactics.match_mp_tac),
                            @tactics.thenl(
                              @tactics.conj_tac,
                              @list.List([
                                @tactics.first_assum(u => @tactics.accept_tac(u)),
                                arw([l("APPEND_ASSOC")]),
                              ]),
                            ),
                          ]),
                        ),
                        @tactics.first_assum(u => if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm("APPEND(\{c},\{chunk})")) { @tactics.subst1_tac(u) } else { @tactics.no_tac }),
                        @tactics.match_mp_tac(thm("zlib_stream_trunc")),
                        sd_witness([seed, win]),
                        arw([l("LENGTH_APPEND")]),
                      ]),
                    ]),
                  ),
                ]),
                // A2: last = false -> starve (rc = 1, phase = 21)
                seq([
                  arw([thm("sd_eof_w")]),
                  wred,
                  rw([]),
                  wred,
                  sd_fact("sd_queue_starve_lt", [cs, last], arw([])),
                  sd_fact("zval", ["LENGTH(\{trl})+\{kv}"], na),
                  sh(
                    "LENGTH(\{zxs4_t}) == LENGTH(\{xs}) && sd_at(\{zxs4_t},0) == LENGTH(\{chunk}) && " +
                    "sd_at(\{zxs4_t},12) == 21 && sd_at(\{zxs4_t},24) == 1 && sd_at(\{zxs4_t},32) == 1 && " +
                    "sd_at(\{zxs4_t},36) == adler32(APPEND(\{out},\{y_out})) && " +
                    "sd_at(\{zxs4_t},124) == LENGTH(\{trl})+\{kv} && " +
                    "sd_at(\{zxs4_t},128) == val(sd_be_shift(\{trl_new},word(0)))",
                    seq([sd_writes_tac(), arw([@words.word_reduce_conv(tm("val((word(21) : Word[32]))")), @words.word_reduce_conv(tm("val((word(1) : Word[32]))"))])]),
                  ),
                  @logic.split_conjs(),
                  sh(
                    "sd_common(\{zxs4_t}) && sd_private(\{zxs4_t})",
                    seq([
                      sd_fact("sd_common_private_write", [xs, "0", word("word(LENGTH(\{chunk}))")], na),
                      sd_fact("sd_write_other32", [xs, "0", word("word(LENGTH(\{chunk}))"), "24"], na),
                      sd_fact("sd_write_len", [xs, "0", word("word(LENGTH(\{chunk}))")], na),
                      sd_fact("sd_common_private_write", [zxs0_t, "124", word("word(LENGTH(\{trl})+\{kv})")], na),
                      sd_fact("sd_write_other32", [zxs0_t, "124", word("word(LENGTH(\{trl})+\{kv})"), "24"], na),
                      sd_fact("sd_write_len", [zxs0_t, "124", word("word(LENGTH(\{trl})+\{kv})")], na),
                      sd_fact("sd_common_private_write", [zxs1_t, "128", "sd_be_shift(\{trl_new},word(0))"], na),
                      sd_fact("sd_write_other32", [zxs1_t, "128", "sd_be_shift(\{trl_new},word(0))", "24"], na),
                      sd_fact("sd_write_len", [zxs1_t, "128", "sd_be_shift(\{trl_new},word(0))"], na),
                      sd_fact("sd_common_private_write12", [zxs2_t, word("word(21)")], seq([wred, ana])),
                      sd_fact("sd_write_other32", [zxs2_t, "12", word("word(21)"), "24"], na),
                      sd_fact("sd_write_len", [zxs2_t, "12", word("word(21)")], na),
                      sd_fact("sd_common_private_write", [zxs3_t, "32", word("word(1)")], na),
                      arw([]),
                    ]),
                  ),
                  @logic.split_conjs(),
                  sh(
                    "sd_valid(\{zxs4_t})",
                    seq([arw([thm("sd_valid")]), calc, rw([]), na]),
                  ),
                  arw([thm("sd_zlib_step_post"), thm("sd_take_all")]),
                  @tactics.disj2_tac,
                  @tactics.disj1_tac,
                  @tactics.thenl(
                    @tactics.conj_tac,
                    @list.List([
                      seq([@tactics.mp_tac(at("sd_queue_input", [cs])), arw([arith("!(1 == 2)")])]),
                      seq([
                        rw([arith("!(1 == 2)"), thm("sd_zlib_live_n")]),
                        @tactics.disj2_tac,
                        @tactics.disj2_tac,
                        @tactics.disj2_tac,
                        @tactics.disj2_tac,
                        arw([]),
                        sd_witness([hdr, raw, trl_new, seed, win]),
                        sh("\{chunk} == APPEND(\{x_pre},take(\{kv},drop(sd_at(\{xs},0),\{chunk})))", seq([@tactics.undisch_tac(tm("take(sd_at(\{xs},0)+\{kv},\{chunk}) == APPEND(\{x_pre},take(\{kv},drop(sd_at(\{xs},0),\{chunk})))")), arw([thm("sd_take_all")])])),
                        sh(
                          "APPEND(\{c},\{chunk}) == APPEND(\{hdr},APPEND(\{raw},\{trl_new}))",
                          seq([
                            @tactics.mp_tac(
                              at("sd_append_chunk", [
                                c,
                                chunk,
                                x_pre,
                                "take(\{kv},drop(sd_at(\{xs},0),\{chunk}))",
                                "APPEND(\{hdr},APPEND(\{raw},\{trl}))",
                              ]),
                            ),
                            rw([l("APPEND_ASSOC")]),
                            @tactics.disch_then(@tactics.match_mp_tac),
                            @tactics.thenl(
                              @tactics.conj_tac,
                              @list.List([
                                @tactics.first_assum(u => @tactics.accept_tac(u)),
                                arw([l("APPEND_ASSOC")]),
                              ]),
                            ),
                          ]),
                        ),
                        @tactics.repeat_tac(@tactics.conj_tac),
                        @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
                        arw([l("LENGTH_APPEND")]),
                        na,
                      ]),
                    ]),
                  ),
                ]),
              ]),
            ),
          ]),
          // Branch B: !(LENGTH(trl) + k < 4) -> LENGTH(trl') == 4 (Ok or ChecksumMismatch)
          seq([
            sh("LENGTH(\{trl_new}) == 4", seq([rw([l("LENGTH_APPEND")]), na])),
            sd_fact("sd_be_shift_len4", [trl_new], arw([])),
            sh(
              "sd_at(sd_write(\{xs},0,word(sd_at(xs,0)+\{kv})),36) == adler32(APPEND(\{out},\{y_out}))",
              seq([sd_writes_tac(), arw([])]),
            ),
            sh(
              "(word(adler32(APPEND(\{out},\{y_out}))) == sd_be_shift(\{trl_new},word(0))) == (adler_trailer(\{trl_new},0) == adler32(APPEND(\{out},\{y_out})))",
              seq([
                rw([@equal.gsym(w("VAL_EQ"))]),
                sd_fact("zval", ["adler32(APPEND(\{out},\{y_out}))"], na),
                arw([]),
                @tactics.eq_tac,
                @int.arith_tac,
              ]),
            ),
            sd_fact("zval", ["sd_at(\{xs},0)+\{kv}"], na),
            rw([@pair.thm("FST"), @pair.thm("SND")]),
            arw([]),
            sh(
              "APPEND(\{c},APPEND(take(sd_at(\{xs},0),\{chunk}),take(\{kv},drop(sd_at(\{xs},0),\{chunk})))) == APPEND(\{hdr},APPEND(\{raw},\{trl_new}))",
              seq([
                @tactics.first_assum(u => {
                  if @basics.aconv(@kernel.concl(u), tm("\{x_pre} == take(sd_at(\{xs},0),\{chunk})")) {
                    rw([@equal.gsym(u)])
                  } else {
                    @tactics.no_tac
                  }
                }),
                arw([l("APPEND_ASSOC")]),
              ]),
            ),
            sh(
              "∀ z : \{bs}, ∀ cap : Num, spec_zlib_dict_into(\{dopt},APPEND(APPEND(\{hdr},APPEND(\{raw},\{trl_new})),z),LENGTH(APPEND(\{out},\{y_out}))+cap) == (if adler_trailer(\{trl_new},0) == adler32(APPEND(\{out},\{y_out})) { Ok(APPEND(\{out},\{y_out}),LENGTH(\{hdr})+LENGTH(\{raw})+4) } else { ChecksumMismatch })",
              seq([
                @tactics.match_mp_tac(thm("zlib_stream_ok")),
                sd_witness([seed, win]),
                arw([]),
              ]),
            ),
            sh(
              "LENGTH(APPEND(\{hdr},APPEND(\{raw},\{trl_new}))) == LENGTH(\{hdr})+LENGTH(\{raw})+4",
              seq([arw([l("LENGTH_APPEND")]), na]),
            ),
            @tactics.thenl(
              @class.asm_cases_tac(tm("adler_trailer(\{trl_new},0) == adler32(APPEND(\{out},\{y_out}))")),
              @list.List([
                // B1: checksum match -> rc = 0
                seq([
                  arw([]),
                  sh(
                    "sd_at(sd_write(sd_write(sd_write(\{xs},0,word(sd_at(xs,0)+\{kv})),12,word(10)),32,word(0)),0) == sd_at(xs,0)+\{kv}",
                    seq([sd_writes_tac(), arw([])]),
                  ),
                  arw([thm("sd_zlib_step_post"), w("VAL_WORD_0")]),
                  @tactics.disj1_tac,
                  @tactics.thenl(
                    @tactics.conj_tac,
                    @list.List([
                      seq([
                        sd_fact("length_take", [chunk, "sd_at(\{xs},0)"], na),
                        @tactics.mp_tac(at("sd_queue_suffix", [cs, "sd_at(\{xs},0)+\{kv}"])),
                        arw([l("LENGTH_APPEND")]),
                      ]),
                      seq([rw([thm("sd_zlib_final")]), @tactics.disj1_tac, arw([])]),
                    ]),
                  ),
                ]),
                // B2: checksum mismatch -> rc = 4294967289 (-7)
                seq([
                  arw([]),
                  sh(
                    "sd_at(sd_write(sd_write(sd_write(\{xs},0,word(sd_at(xs,0)+\{kv})),12,word(11)),32,word(4294967289)),0) == sd_at(xs,0)+\{kv}",
                    seq([sd_writes_tac(), arw([])]),
                  ),
                  arw([thm("sd_zlib_step_post")]),
                  wred,
                  rw([]),
                  @tactics.disj1_tac,
                  @tactics.thenl(
                    @tactics.conj_tac,
                    @list.List([
                      seq([
                        sd_fact("length_take", [chunk, "sd_at(\{xs},0)"], na),
                        @tactics.mp_tac(at("sd_queue_suffix", [cs, "sd_at(\{xs},0)+\{kv}"])),
                        arw([l("LENGTH_APPEND")]),
                      ]),
                      seq([rw([thm("sd_zlib_final")]), @tactics.disj2_tac, @tactics.disj2_tac, arw([])]),
                    ]),
                  ),
                ]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )

  // 2. Unified Zlib post-raw transition (works for Body AND Header->Body)
  let mid = "(mid : \{bs})"
  let pre = word("pre")
  let x_raw = "(x_raw : \{bs})"
  let y = "(y : \{bs})"
  let code = word("code")
  let v = "(v : StreamDecState)"
  let size = "(size : Num)"
  let post_out = "sd_zlib_post_raw(\{mid},\{pre},\{y},\{chunk},word(0),\{clen},sd_eof_w(\{last}),\{code})"
  let mid0 = "sd_write(\{mid},0,word_add(\{pre},word(sd_at(\{mid},0))))"
  let z_xsc = "(if \{y} == NIL { \{mid0} } else { sd_write(\{mid0},36,word(adler32_seed_update(sd_at(\{mid0},36),\{y}))) })"
  let xsc_v = "(xsc : \{bs})"
  let z_s1 = "sd_write(\{xsc_v},124,word(0))"
  let z_s2 = "sd_write(\{z_s1},128,word(0))"
  let z_s3 = "sd_write(\{z_s2},132,word(0))"
  let z_xst = "sd_write(\{z_s3},12,word(21))"
  let _ = lemma(
    "sd_zlib_post_raw_preserves",
    "∀ n : Num, ∀ dopt : Option[\{bs}], ∀ c : \{bs}, ∀ out : \{bs}, ∀ cs : \{sd_queue}, ∀ last : Bool, ∀ size : Num, " +
    "∀ xs_in : \{bs}, ∀ mid : \{bs}, ∀ pre : Word[32], ∀ x_pre : \{bs}, ∀ x_raw : \{bs}, ∀ y : \{bs}, ∀ code : Word[32], " +
    "∀ hdr : \{bs}, ∀ raw : \{bs}, ∀ seed : \{bs}, ∀ win : Num, ∀ v : StreamDecState, " +
    "40960 <= LENGTH(xs_in) && sd_at(xs_in,24) == 1 && sd_at(xs_in,36) == adler32(out) && sd_at(xs_in,44) == win && " +
    "val(pre) <= LENGTH(\{chunk}) && LENGTH(\{chunk}) < 2147483648 && x_pre == take(val(pre),\{chunk}) && " +
    "APPEND(c,x_pre) == APPEND(hdr,raw) && zlib_header_ok(hdr,dopt,seed,win) && dec_trace_win(seed,win,raw,out,v) && " +
    "sd_legal(cs,last) && 0 < size && \{base}+5 < n && " +
    "sd_raw_answer(sd_rep,xs_in,v,drop(val(pre),\{chunk}),size,last,val(code),mid,x_raw,y) && " +
    "(∀ t : StreamDecState, dec_step(v,drop(val(pre),\{chunk}),size,last,val(code),x_raw,y,t) && (val(code) == 1 || val(code) == 2) → " +
    "  APPEND(APPEND(x_pre,x_raw),stream_flat(stream_queue(cs,val(code) == 2,LENGTH(APPEND(x_pre,x_raw))))) == stream_flat(cs) && " +
    "  dec_rank(t,stream_queue(cs,val(code) == 2,LENGTH(APPEND(x_pre,x_raw))))+6 < n) → " +
    "sd_zlib_step_post(n,dopt,c,out,cs,val(FST(\{post_out})),SND(\{post_out}),take(sd_at(SND(\{post_out}),0),\{chunk}),y)",
    seq([
      gen,
      @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
      @tactics.first_x_assum(u => {
        if @logic.head_name(@kernel.concl(u)) == "sd_raw_answer" {
          let cs0 = sd_fields(@simp.rewrite_rule(ths([thm("sd_raw_answer"), thm("sd_frame_same")]))(u))
          seq(cs0[:cs0.length() - 1].to_owned().map(t => @tactics.assume_tac(t)) + [@tactics.strip_assume_tac(cs0[cs0.length() - 1])])
        } else {
          @tactics.no_tac
        }
      }),
      @tactics.mp_tac(thm("sd_adler32_props")),
      @tactics.disch_then(@tactics.strip_assume_tac),
      sh(
        "LENGTH(\{x_pre}) == val(\{pre}) && LENGTH(\{x_raw}) <= LENGTH(\{chunk})-val(pre) && " +
        "LENGTH(APPEND(\{x_pre},\{x_raw})) == val(pre)+LENGTH(x_raw) && val(pre)+LENGTH(x_raw) <= LENGTH(\{chunk})",
        seq([
          sd_fact("length_take", [chunk, "val(\{pre})"], na),
          @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("length_drop")]))),
          arw([l("LENGTH_APPEND")]),
          na,
        ]),
      ),
      @logic.split_conjs(),
      sh(
        "take(val(\{pre})+LENGTH(\{x_raw}),\{chunk}) == APPEND(\{x_pre},\{x_raw})",
        seq([
          rw([@equal.gsym(thm("sd_take_add"))]),
          @tactics.first_assum(u => {
            if @basics.aconv(@kernel.concl(u), tm("\{x_raw} == take(LENGTH(\{x_raw}),drop(val(\{pre}),\{chunk}))")) {
              rw([@equal.gsym(u)])
            } else {
              @tactics.no_tac
            }
          }),
          @tactics.ap_thm_tac,
          @tactics.ap_term_tac,
          @tactics.first_assum(u => {
            if @basics.aconv(@kernel.concl(u), tm("\{x_pre} == take(val(\{pre}),\{chunk})")) {
              @tactics.accept_tac(@equal.sym(u))
            } else {
              @tactics.no_tac
            }
          }),
        ]),
      ),
      @tactics.first_x_assum(u => {
        if @basics.aconv(@kernel.concl(u), tm("\{x_pre} == take(val(\{pre}),\{chunk})")) {
          @tactics.assume_tac(@equal.sym(u))
        } else {
          @tactics.no_tac
        }
      }),
      sd_fact("dec_trace_win_next", [seed, win, raw, out, v, x_raw, y, "(t : StreamDecState)", "drop(val(\{pre}),\{chunk})", size, last, "val(\{code})"], arw([])),
      // Extract sd_common(mid) && sd_private(mid) from sd_valid(mid)
      sh(
        "sd_common(\{mid}) && sd_private(\{mid})",
        seq([@tactics.undisch_tac(tm("sd_valid(\{mid})")), rw([thm("sd_valid")]), strip, arw([])]),
      ),
      @logic.split_conjs(),
      // Properties of mid0 = sd_write(mid, 0, word_add(pre, word(sd_at(mid, 0))))
      sh(
        "val(word_add(\{pre},word(sd_at(\{mid},0)))) == val(pre)+LENGTH(\{x_raw})",
        seq([
          sd_fact("zval", ["LENGTH(\{x_raw})"], na),
          sd_fact("val_add_nowrap", [pre, word("word(LENGTH(\{x_raw}))")], na),
          arw([]),
        ]),
      ),
      sh(
        "LENGTH(\{z_xsc}) == LENGTH(\{mid}) && sd_common(\{z_xsc}) && sd_private(\{z_xsc}) && " +
        "sd_at(\{z_xsc},0) == val(\{pre})+LENGTH(\{x_raw}) && sd_at(\{z_xsc},12) == sd_at(mid,12) && " +
        "sd_at(\{z_xsc},24) == 1 && sd_at(\{z_xsc},36) == adler32(APPEND(\{out},\{y})) && sd_at(\{z_xsc},44) == \{win} && " +
        "(sd_rep(\{mid},(t : StreamDecState)) → sd_rep(\{z_xsc},t))",
        seq([
          sh(
            "LENGTH(\{mid0}) == LENGTH(\{mid}) && sd_common(\{mid0}) && sd_private(\{mid0}) && " +
            "sd_at(\{mid0},0) == val(\{pre})+LENGTH(\{x_raw}) && sd_at(\{mid0},12) == sd_at(mid,12) && " +
            "sd_at(\{mid0},24) == 1 && sd_at(\{mid0},36) == adler32(\{out}) && sd_at(\{mid0},44) == \{win} && " +
            "(sd_rep(\{mid},(t : StreamDecState)) → sd_rep(\{mid0},t))",
            seq([
              sd_fact("sd_common_private_write", [mid, "0", "word_add(\{pre},word(sd_at(\{mid},0)))"], na),
              sd_writes_tac(),
              arw([]),
              strip,
              @tactics.match_mp_tac(thm("sd_rep_write_0_36")),
              ana,
            ]),
          ),
          @logic.split_conjs(),
          @class.cond_cases_tac,
          @tactics.try_tac(@logic.solve(arw([l("APPEND_NIL")]))),
          sh("adler32_seed_update(adler32(\{out}),\{y}) == adler32(APPEND(out,y)) && adler32(APPEND(out,y)) < 4294967296", arw([])),
          @logic.split_conjs(),
          sd_fact("zval", ["adler32(APPEND(\{out},\{y}))"], na),
          @tactics.mp_tac(at("sd_common_private_write", [mid0, "36", word("word(adler32_seed_update(sd_at(\{mid0},36),\{y}))")])),
          @tactics.thenl(@tactics.ants_tac, @list.List([na, @tactics.disch_then(u => rw([u]))])),
          sd_writes_tac(),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.try_tac(@logic.solve(arw([]))),
          strip,
          @tactics.match_mp_tac(thm("sd_rep_write_0_36")),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.try_tac(@logic.solve(ana)),
          @tactics.first_assum(@tactics.match_mp_tac),
          arw([]),
        ]),
      ),
      @logic.split_conjs(),
      rw([thm("sd_zlib_post_raw")]),
      sh("∃ xsc : \{bs}, \{z_xsc} == xsc", seq([@tactics.exists_tac(tm(z_xsc)), rw([])])),
      @tactics.pop_assum(@tactics.strip_assume_tac),
      @tactics.first_x_assum(u => {
        if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm(z_xsc)) {
          seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([u]))), rw([u])])
        } else {
          @tactics.no_tac
        }
      }),
      @tactics.thenl(
        @class.cond_cases_tac,
        @list.List([
          // Case code == word(0): hand off to sd_zlib_trl_preserves!
          seq([
            sh("val(\{code}) == 0", arw([w("VAL_WORD_0")])),
            sh(
              "dec_complete((t : StreamDecState))",
              seq([
                @tactics.first_assum(u => {
                  if @logic.head_name(@kernel.concl(u)) == "dec_step" {
                    @tactics.mp_tac(@simp.rewrite_rule(ths([thm("dec_step")]))(u))
                  } else {
                    @tactics.no_tac
                  }
                }),
                arw([arith("!(0 == 1)"), arith("!(0 == 2)"), arith("!(0 == 4294967295)")]),
                strip,
                arw([]),
              ]),
            ),
            sd_fact("dec_trace_win_complete", [seed, win, "APPEND(\{raw},\{x_raw})", "APPEND(\{out},\{y})", "(t : StreamDecState)"], arw([])),
            @tactics.match_mp_tac(thm("sd_zlib_trl_preserves")),
            sd_witness(["APPEND(\{x_pre},\{x_raw})", hdr, "APPEND(\{raw},\{x_raw})", "(NIL : \{bs})", seed, win]),
            sh(
              "LENGTH(\{z_xst}) == LENGTH(\{mid}) && sd_common(\{z_xst}) && sd_private(\{z_xst}) && " +
              "sd_at(\{z_xst},0) == val(\{pre})+LENGTH(\{x_raw}) && sd_at(\{z_xst},24) == 1 && " +
              "sd_at(\{z_xst},36) == adler32(APPEND(\{out},\{y})) && sd_at(\{z_xst},124) == 0 && sd_at(\{z_xst},128) == 0",
              seq([
                sd_fact("sd_common_private_write", [xsc_v, "124", word("word(0)")], na),
                sd_fact("sd_write_other32", [xsc_v, "124", word("word(0)"), "24"], na),
                sd_fact("sd_write_len", [xsc_v, "124", word("word(0)")], na),
                sd_fact("sd_common_private_write", [z_s1, "128", word("word(0)")], na),
                sd_fact("sd_write_other32", [z_s1, "128", word("word(0)"), "24"], na),
                sd_fact("sd_write_len", [z_s1, "128", word("word(0)")], na),
                sd_fact("sd_common_private_write", [z_s2, "132", word("word(0)")], na),
                sd_fact("sd_write_other32", [z_s2, "132", word("word(0)"), "24"], na),
                sd_fact("sd_write_len", [z_s2, "132", word("word(0)")], na),
                sd_fact("sd_common_private_write12", [z_s3, word("word(21)")], seq([wred, ana])),
                sd_writes_tac(),
                arw([w("VAL_WORD_0")]),
              ]),
            ),
            arw([l("LENGTH"), l("APPEND_NIL"), l("APPEND_ASSOC"), thm("sd_be_shift"), w("VAL_WORD_0")]),
            na,
          ]),
          // Case !(code == word(0)): val(code) in {1, 2, 4294967295}
          seq([
            sh("!(val(\{code}) == 0)", seq([@tactics.undisch_tac(tm("!(\{code} == word(0))")), rw([@equal.gsym(w("VAL_EQ")), w("VAL_WORD_0")])])),
            rw([@pair.thm("FST"), @pair.thm("SND")]),
            arw([]),
            @tactics.first_x_assum(u => {
              if @logic.head_name(@kernel.concl(u)) == "dec_step" {
                seq(
                  sd_fields(@simp.rewrite_rule(ths([thm("dec_step")]))(u)).map(t => @tactics.assume_tac(t)) +
                  [@tactics.assume_tac(u)],
                )
              } else {
                @tactics.no_tac
              }
            }),
            @tactics.first_x_assum(u => {
              if @logic.head_name(@kernel.concl(u)) == "\\/" {
                @tactics.strip_assume_tac(u)
              } else {
                @tactics.no_tac
              }
            }),
            @tactics.try_tac(
              @tactics.first_x_assum(u => {
                if @basics.aconv(@kernel.concl(u), tm("\{x_raw} == drop(val(\{pre}),\{chunk})")) {
                  @tactics.assume_tac(@equal.sym(u))
                } else {
                  @tactics.no_tac
                }
              }),
            ),
            // Subcase 1 & 2: val(code) == 1 or val(code) == 2 (wait -> live_n Body arm)
            g => {
              let is_wait = g.0.iter().any(p => {
                let c0 = @kernel.concl(p.1)
                @basics.aconv(c0, tm("val(\{code}) == 1")) || @basics.aconv(c0, tm("val(\{code}) == 2"))
              })
              if !is_wait {
                @tactics.all_tac(g)
              } else {
                @logic.solve(
                  seq([
                    sh("val(\{code}) == 1 || val(code) == 2", arw([])),
                    sh(
                      "APPEND(APPEND(\{x_pre},\{x_raw}),stream_flat(stream_queue(\{cs},val(\{code}) == 2,val(\{pre})+LENGTH(\{x_raw})))) == stream_flat(cs) && dec_rank((t : StreamDecState),stream_queue(cs,val(code) == 2,val(pre)+LENGTH(x_raw)))+6 < \{n}",
                      seq([
                        @tactics.first_assum(u => {
                          if @basics.is_forall(@kernel.concl(u)) &&
                            @kernel.type_of(@basics.dest_forall(@kernel.concl(u)).0) == @kernel.type_of(tm("(t : StreamDecState)")) {
                            @tactics.mp_tac(@bool.spec(tm("(t : StreamDecState)"), u))
                          } else {
                            @tactics.no_tac
                          }
                        }),
                        @tactics.thenl(
                          @tactics.ants_tac,
                          @list.List([
                            seq([
                              @tactics.conj_tac,
                              @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
                              arw([]),
                            ]),
                            arw([]),
                          ]),
                        ),
                      ]),
                    ),
                    @logic.split_conjs(),
                    @tactics.first_assum(u => {
                      if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm("val(\{code})")) {
                        seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([u]))), @tactics.assume_tac(u)])
                      } else {
                        @tactics.no_tac
                      }
                    }),
                    sh("sd_rep(\{xsc_v},(t : StreamDecState))", seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])),
                    sh("sd_valid(\{xsc_v}) && 2 <= sd_at(\{mid},12) && sd_at(\{mid},12) <= 9", seq([@tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("sd_rep(\{xsc_v},(t : StreamDecState))")) { @tactics.mp_tac(u) } else { @tactics.no_tac }), rw([thm("sd_rep")]), strip, arw([]), na])),
                    @logic.split_conjs(),
                    rw([thm("sd_zlib_step_post")]),
                    @tactics.disj2_tac,
                    @tactics.disj1_tac,
                    arw([thm("sd_zlib_live_n")]),
                    @tactics.disj2_tac,
                    @tactics.disj2_tac,
                    @tactics.disj2_tac,
                    @tactics.disj1_tac,
                    arw([]),
                    sd_witness([hdr, "APPEND(\{raw},\{x_raw})", seed, win, "(t : StreamDecState)"]),
                    arw([l("APPEND_ASSOC")]),
                  ]),
                )(g)
              }
            },
            // Subcase 3: val(code) == 0 -> contradiction
            @tactics.try_tac(@logic.solve(na)),
            // Subcase 4: val(code) == 4294967295 (Invalid)
            rw([thm("sd_zlib_step_post")]),
            @tactics.disj1_tac,
            sh(
              "APPEND(APPEND(\{x_pre},\{x_raw}),stream_flat(stream_queue(\{cs},true,val(\{pre})+LENGTH(\{x_raw})))) == stream_flat(cs)",
              seq([@tactics.mp_tac(at("sd_queue_suffix", [cs, "val(\{pre})+LENGTH(\{x_raw})"])), arw([])]),
            ),
            arw([thm("sd_zlib_final"), arith("!(4294967295 == 0)")]),
            @tactics.disj1_tac,
            sh(
              "dec_reject((t : StreamDecState),stream_flat(stream_queue(\{cs},true,val(\{pre})+LENGTH(\{x_raw}))))",
              seq([
                @tactics.try_tac(@logic.solve(arw([]))),
                sh(
                  "val(\{pre})+LENGTH(\{x_raw}) == LENGTH(\{chunk})",
                  seq([
                    @tactics.first_assum(u => {
                      if @basics.aconv(@kernel.concl(u), tm("drop(val(\{pre}),\{chunk}) == \{x_raw}")) {
                        rw([@equal.gsym(u), thm("length_drop")])
                      } else {
                        @tactics.no_tac
                      }
                    }),
                    na,
                  ]),
                ),
                sd_fact("sd_queue_eof_nil", [cs, last], arw([])),
                arw([]),
              ]),
            ),
            sd_fact("dec_trace_win_reject", [seed, win, "APPEND(\{raw},\{x_raw})", "APPEND(\{out},\{y})", "(t : StreamDecState)", "stream_flat(stream_queue(\{cs},true,val(\{pre})+LENGTH(\{x_raw})))"], arw([])),
            sh(
              "APPEND(APPEND(\{c},APPEND(\{x_pre},\{x_raw})),stream_flat(stream_queue(\{cs},true,val(\{pre})+LENGTH(\{x_raw})))) == APPEND(\{hdr},APPEND(APPEND(\{raw},\{x_raw}),stream_flat(stream_queue(cs,true,val(pre)+LENGTH(x_raw)))))",
              arw([l("APPEND_ASSOC")]),
            ),
            arw([]),
            @tactics.match_mp_tac(thm("zlib_stream_reject")),
            sd_witness([seed, win]),
            arw([]),
          ]),
        ]),
      ),
    ]),
  )

  // 3. Phase 14 transition (FDICT presence + Adler32 check + ring seeding)
  let zh14 = "sd_zh_14(\{xs},sd_opt_data(\{dopt}),sd_opt_has(\{dopt}))"
  let v_hdr = "(res : (Word[32],\{bs})) => dec_start_win(if sd_at(SND(res),56) == 0 { NIL } else { sd_opt_data(\{dopt}) },sd_at(SND(res),44))"
  let hdr_body_ok = (res_s : String, c_in : String) =>
    "(FST(\{res_s}) == word(0) → " +
    "sd_running_rep(SND(\{res_s}),(\{v_hdr})(\{res_s})) && sd_at(SND(\{res_s}),0) <= LENGTH(\{chunk}) && " +
    "LENGTH(SND(\{res_s})) == LENGTH(\{xs}) && " +
    "(∀ code : Word[32], ∀ mid : \{bs}, ∀ x_raw : \{bs}, ∀ y : \{bs}, " +
    "sd_raw_answer(sd_rep,SND(\{res_s}),(\{v_hdr})(\{res_s}),drop(sd_at(SND(\{res_s}),0),\{chunk}),(size : Num),\{last},val(code),mid,x_raw,y) → " +
    "sd_zlib_step_post(\{n},\{dopt},\{c_in},NIL,\{cs},val(FST(sd_zlib_post_raw(mid,word(sd_at(SND(\{res_s}),0)),y,\{chunk},word(0),\{clen},sd_eof_w(\{last}),code))),SND(sd_zlib_post_raw(mid,word(sd_at(SND(\{res_s}),0)),y,\{chunk},word(0),\{clen},sd_eof_w(\{last}),code)),take(sd_at(SND(sd_zlib_post_raw(mid,word(sd_at(SND(\{res_s}),0)),y,\{chunk},word(0),\{clen},sd_eof_w(\{last}),code)),0),\{chunk}),y))) && " +
    "(!(FST(\{res_s}) == word(0)) → sd_zlib_step_post(\{n},\{dopt},\{c_in},NIL,\{cs},val(FST(\{res_s})),SND(\{res_s}),take(sd_at(SND(\{res_s}),0),\{chunk}),NIL))"
  let p14_need = "sd_write(sd_write(\{xs},12,word(14)),32,word(3))"
  let p14_wrong = "sd_write(sd_write(\{xs},12,word(14)),32,word(4294967290))"
  let _ = lemma(
    "sd_zh_14_preserves",
    "∀ n : Num, ∀ dopt : Option[\{bs}], ∀ c : \{bs}, ∀ cs : \{sd_queue}, ∀ last : Bool, ∀ size : Num, ∀ xs : \{bs}, ∀ x_pre : \{bs}, " +
    "sd_hdr_clean(xs) && sd_at(xs,24) == 1 && sd_at(xs,36) == 1 && " +
    "sd_at(xs,0) <= LENGTH(\{chunk}) && LENGTH(\{chunk}) < 2147483648 && LENGTH(sd_opt_data(dopt)) < 2147483648 && " +
    "x_pre == take(sd_at(xs,0),\{chunk}) && LENGTH(APPEND(c,x_pre)) == 6 && " +
    "zheader_valid(APPEND(c,x_pre)) && has_dictionary(APPEND(c,x_pre)) && " +
    "sd_at(xs,44) == zwindow(APPEND(c,x_pre)) && sd_at(xs,8) == adler_trailer(APPEND(c,x_pre),2) && " +
    "sd_legal(cs,last) && 0 < size && " +
    "(if (∃ seed : \{bs}, dopt == SOME(seed) && adler32(seed) == sd_at(xs,8)) { \{base}+7 < n } else { \{base}+8 < n }) → " +
    hdr_body_ok(zh14, c),
    seq([
      gen,
      @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
      sh("LENGTH(\{x_pre}) == sd_at(\{xs},0)", seq([sd_fact("length_take", [chunk, "sd_at(\{xs},0)"], na), arw([])])),
      @tactics.first_x_assum(u => {
        if @basics.aconv(@kernel.concl(u), tm("\{x_pre} == take(sd_at(\{xs},0),\{chunk})")) {
          @tactics.assume_tac(@equal.sym(u))
        } else {
          @tactics.no_tac
        }
      }),
      sh("40960 <= LENGTH(\{xs})", seq([@tactics.first_assum(u => if @logic.head_name(@kernel.concl(u)) == "sd_hdr_clean" { @tactics.mp_tac(u) } else { @tactics.no_tac }), rw([thm("sd_hdr_clean")]), strip, arw([])])),
      @tactics.mp_tac(thm("sd_adler32_props")),
      @tactics.disch_then(@tactics.strip_assume_tac),
      sh("sd_at(\{xs},8) < 4294967296", rw([thm("sd_at_bound")])),
      @tactics.thenl(
        @tactics.strip_assume_tac(@bool.ispec(tm(dopt), @ind_types.cases("option"))),
        @list.List([
          // Case dopt = NONE -> rc = 3 (NeedDictionary)
          seq([
            arw([thm("sd_zh_14"), thm("sd_opt_has"), thm("sd_opt_data"), @pair.thm("FST"), @pair.thm("SND")]),
            wred,
            rw([]),
            sh("sd_hdr_clean(\{p14_need})", seq([sd_fact("sd_hdr_clean_write12", [xs, word("word(14)")], seq([wred, ana])), sd_fact("sd_hdr_clean_write", ["sd_write(\{xs},12,word(14))", "32", word("word(3)")], seq([sd_writes_tac(), ana])), arw([])])),
            sh(
              "LENGTH(\{p14_need}) == LENGTH(\{xs}) && sd_at(\{p14_need},0) == sd_at(xs,0) && sd_at(\{p14_need},8) == sd_at(xs,8) && sd_at(\{p14_need},12) == 14 && sd_at(\{p14_need},24) == 1 && sd_at(\{p14_need},32) == 3 && sd_at(\{p14_need},36) == 1 && sd_at(\{p14_need},44) == sd_at(xs,44)",
              seq([sd_writes_tac(), arw([@words.word_reduce_conv(tm("val((word(14) : Word[32]))")), @words.word_reduce_conv(tm("val((word(3) : Word[32]))"))])]),
            ),
            @logic.split_conjs(),
            sh("sd_valid(\{p14_need})", valid_from_clean(p14_need)),
            sh(
              "\{base}+8 < \{n}",
              seq([
                @tactics.first_assum(u => if @logic.head_name(@kernel.concl(u)) == "COND" { @tactics.mp_tac(u) } else { @tactics.no_tac }),
                @class.cond_cases_tac,
                @tactics.try_tac(@logic.solve(arw([]))),
                @tactics.first_x_assum(u => if @basics.is_exists(@kernel.concl(u)) { @tactics.strip_assume_tac(u) } else { @tactics.no_tac }),
                @tactics.mp_tac(@bool.ispec(tm("(seed : \{bs})"), @ind_types.thm("option_DISTINCT"))),
                @tactics.undisch_tac(tm("\{dopt} == SOME((seed : \{bs}))")),
                arw([]),
                @tactics.disch_then(u => rw([u])),
              ]),
            ),
            rw([thm("sd_zlib_step_post")]),
            @tactics.disj2_tac,
            @tactics.disj2_tac,
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.try_tac(@logic.solve(rw([]))),
            @tactics.try_tac(@logic.solve(seq([@tactics.mp_tac(at("sd_queue_suffix", [cs, "sd_at(\{xs},0)"])), arw([])]))),
            @tactics.try_tac(@logic.solve(seq([strip, arw([]), @tactics.mp_tac(at("zlib_need_wrong_dict", ["APPEND(\{c},\{x_pre})", "(NIL : \{bs})", "(z : \{bs})", "(cap : Num)"])), arw([]), strip, arw([])]))),
            @tactics.try_tac(@logic.solve(seq([rw([arith("!(3 == 4294967290)")])]))),
            strip,
            rw([thm("sd_zlib_live_n")]),
            @tactics.disj2_tac,
            @tactics.disj2_tac,
            @tactics.disj1_tac,
            arw([]),
            sh("∃ seed' : \{bs}, SOME((seed : \{bs})) == SOME(seed') && adler32(seed') == adler_trailer(APPEND(\{c},\{x_pre}),2)", seq([@tactics.exists_tac(tm("(seed : \{bs})")), arw([])])),
            arw([]),
            @tactics.mp_tac(at("sd_queue_true_le", [cs, "sd_at(\{xs},0)"])),
            na,
          ]),
          // Case dopt = SOME(a)
          seq([
            sh("LENGTH((a : \{bs})) < 2147483648", seq([@tactics.undisch_tac(tm("LENGTH(sd_opt_data(\{dopt})) < 2147483648")), arw([thm("sd_opt_data")])])),
            arw([thm("sd_zh_14"), thm("sd_opt_has"), thm("sd_opt_data")]),
            wred,
            rw([]),
            sh("adler32((a : \{bs})) < 4294967296", arw([])),
            sh(
              "((word(adler32((a : \{bs}))) : Word[32]) == word(adler_trailer(APPEND(\{c},\{x_pre}),2))) == (adler32(a) == adler_trailer(APPEND(c,x_pre),2))",
              seq([rw([@equal.gsym(w("VAL_EQ"))]), sd_fact("zval", ["adler32((a : \{bs}))"], na), sd_fact("zval", ["adler_trailer(APPEND(\{c},\{x_pre}),2)"], na), arw([])]),
            ),
            arw([]),
            @tactics.thenl(
              @class.cond_cases_tac,
              @list.List([
                // Subcase !(adler32(a) == sd_at(xs,8)) -> rc = 4294967290 (WrongDictionary)
                seq([
                  rw([@pair.thm("FST"), @pair.thm("SND")]),
                  wred,
                  rw([]),
                  sh("sd_hdr_clean(\{p14_wrong})", seq([sd_fact("sd_hdr_clean_write12", [xs, word("word(14)")], seq([wred, ana])), sd_fact("sd_hdr_clean_write", ["sd_write(\{xs},12,word(14))", "32", word("word(4294967290)")], seq([sd_writes_tac(), ana])), arw([])])),
                  sh(
                    "LENGTH(\{p14_wrong}) == LENGTH(\{xs}) && sd_at(\{p14_wrong},0) == sd_at(xs,0) && sd_at(\{p14_wrong},8) == sd_at(xs,8) && sd_at(\{p14_wrong},12) == 14 && sd_at(\{p14_wrong},24) == 1 && sd_at(\{p14_wrong},32) == 4294967290 && sd_at(\{p14_wrong},36) == 1 && sd_at(\{p14_wrong},44) == sd_at(xs,44)",
                    seq([sd_writes_tac(), arw([@words.word_reduce_conv(tm("val((word(14) : Word[32]))")), @words.word_reduce_conv(tm("val((word(4294967290) : Word[32]))"))])]),
                  ),
                  @logic.split_conjs(),
                  sh("sd_valid(\{p14_wrong})", valid_from_clean(p14_wrong)),
                  sh(
                    "\{base}+8 < \{n}",
                    seq([
                      @tactics.first_assum(u => if @logic.head_name(@kernel.concl(u)) == "COND" { @tactics.mp_tac(u) } else { @tactics.no_tac }),
                      @class.cond_cases_tac,
                      @tactics.try_tac(@logic.solve(arw([]))),
                      @tactics.first_x_assum(u => if @basics.is_exists(@kernel.concl(u)) { @tactics.strip_assume_tac(u) } else { @tactics.no_tac }),
                      sh("(seed : \{bs}) == (a : \{bs})", seq([@tactics.undisch_tac(tm("\{dopt} == SOME((seed : \{bs}))")), arw([@ind_types.thm("option_INJ")]), @tactics.disch_then(u => @tactics.accept_tac(@equal.sym(u)))])),
                      @tactics.undisch_tac(tm("adler32((seed : \{bs})) == sd_at(\{xs},8)")),
                      arw([]),
                      strip,
                      na,
                    ]),
                  ),
                  rw([thm("sd_zlib_step_post")]),
                  @tactics.disj2_tac,
                  @tactics.disj2_tac,
                  @tactics.repeat_tac(@tactics.conj_tac),
                  @tactics.try_tac(@logic.solve(rw([]))),
                  @tactics.try_tac(@logic.solve(seq([@tactics.mp_tac(at("sd_queue_suffix", [cs, "sd_at(\{xs},0)"])), arw([])]))),
                  @tactics.try_tac(@logic.solve(seq([rw([arith("!(4294967290 == 3)")])]))),
                  @tactics.try_tac(@logic.solve(seq([strip, @tactics.exists_tac(tm("(a : \{bs})")), arw([]), strip, sh("!(adler_trailer(APPEND(\{c},\{x_pre}),2) == adler32((a : \{bs})))", ana), @tactics.mp_tac(at("zlib_need_wrong_dict", ["APPEND(\{c},\{x_pre})", "(a : \{bs})", "(z : \{bs})", "(cap : Num)"])), arw([]), strip, arw([])]))),
                  strip,
                  rw([thm("sd_zlib_live_n")]),
                  @tactics.disj2_tac,
                  @tactics.disj2_tac,
                  @tactics.disj1_tac,
                  arw([]),
                  sh("∃ seed' : \{bs}, SOME((seed : \{bs})) == SOME(seed') && adler32(seed') == adler_trailer(APPEND(\{c},\{x_pre}),2)", seq([@tactics.exists_tac(tm("(seed : \{bs})")), arw([])])),
                  arw([]),
                  @tactics.mp_tac(at("sd_queue_true_le", [cs, "sd_at(\{xs},0)"])),
                  na,
                ]),
                // Subcase adler32(a) == sd_at(xs,8) -> rc = 0, seed ring, hand off to post_raw!
                seq([
                  rw([@pair.thm("FST"), @pair.thm("SND")]),
                  @logic.beta_goal(),
                  rw([@pair.thm("SND")]),
                  sh("\{base}+7 < \{n}", seq([@tactics.first_assum(u => if @logic.head_name(@kernel.concl(u)) == "COND" { @tactics.mp_tac(u) } else { @tactics.no_tac }), @class.cond_cases_tac, na])),
                  sd_fact("sd_hdr_running_dict", [xs, "(a : \{bs})"], arw([])),
                  @tactics.first_assum(u => {
                    if @basics.aconv(@kernel.concl(u), tm("sd_at(\{xs},44) == zwindow(APPEND(\{c},\{x_pre}))")) {
                      seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([u]))), @tactics.assume_tac(u)])
                    } else {
                      @tactics.no_tac
                    }
                  }),
                  sh(
                    "(if ring_len(LENGTH((a : \{bs}))) == 0 { NIL } else { a }) == a",
                    seq([@class.cond_cases_tac, arw([]), sd_fact("sd_ring_len_zero", ["(a : \{bs})"], arw([])), arw([])]),
                  ),
                  arw([]),
                  strip,
                  @tactics.match_mp_tac(thm("sd_zlib_post_raw_preserves")),
                  @tactics.exists_tac(tm("(size : Num)")),
                  @tactics.first_assum(u => {
                    if @logic.head_name(@kernel.concl(u)) == "sd_running_rep" {
                      @tactics.exists_tac(@basics.strip_comb(@kernel.concl(u)).1.to_array()[0])
                    } else {
                      @tactics.no_tac
                    }
                  }),
                  sd_witness([
                    x_pre,
                    "(x_raw : \{bs})",
                    "APPEND(\{c},\{x_pre})",
                    "(NIL : \{bs})",
                    "(a : \{bs})",
                    "zwindow(APPEND(\{c},\{x_pre}))",
                    "dec_start_win((a : \{bs}),zwindow(APPEND(\{c},\{x_pre})))",
                  ]),
                  sd_fact("zval", ["sd_at(\{xs},0)"], na),
                  @tactics.repeat_tac(@tactics.conj_tac),
                  @tactics.try_tac(@logic.solve(arw([l("APPEND_NIL"), thm("dec_trace_win_start")]))),
                  @tactics.try_tac(@logic.solve(na)),
                  @tactics.try_tac(@logic.solve(seq([rw([thm("zlib_header_ok")]), arw([])]))),
                  @tactics.try_tac(@logic.solve(seq([arw([]), @tactics.first_assum(u => @tactics.accept_tac(u))]))),
                  // Fuel bound for raw step from header
                  strip,
                  @tactics.mp_tac(at("sd_raw_from_hdr_rank", ["(a : \{bs})", "zwindow(APPEND(\{c},\{x_pre}))", cs, last, size, "val((code : Word[32]))", x_pre, x_raw, y, "(t : StreamDecState)"])),
                  @tactics.thenl(
                    @tactics.ants_tac,
                    @list.List([
                      seq([
                        @tactics.repeat_tac(@tactics.conj_tac),
                        @tactics.try_tac(@logic.solve(arw([]))),
                        @tactics.first_x_assum(u => if @logic.head_name(@kernel.concl(u)) == "dec_step" { @tactics.mp_tac(u) } else { @tactics.no_tac }),
                        arw([]),
                      ]),
                      seq([arw([]), strip, na]),
                    ]),
                  ),
                ]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )

  // 4. Phase 13 transition (4-byte BE DICTID -> starve/EOF-reject or fallthrough to sd_zh_14)
  let c0_v = "(c0 : Num)"
  let r13 = "sd_zh_13(\{xs},\{c0_v},\{chunk},word(0),\{clen},sd_eof_w(\{last}))"
  let out13 = "(if FST(\{r13}) { (FST(SND(\{r13})),SND(SND(\{r13}))) } else { sd_zh_14(SND(SND(\{r13})),sd_opt_data(\{dopt}),sd_opt_has(\{dopt})) })"
  let k13_cond = "(if 4-sd_at(\{xs},124) <= LENGTH(\{chunk})-\{c0_v} { 4-sd_at(xs,124) } else { LENGTH(\{chunk})-c0 })"
  let sl13 = "take(\{kv},drop(\{c0_v},\{chunk}))"
  let acc13_end = "sd_be_shift(APPEND(drop(2,APPEND(\{c},\{x_pre})),\{sl13}),word(0))"
  let pub13_eof = "sd_write(sd_write(sd_write(sd_write(sd_write(\{xs},0,word(LENGTH(\{chunk}))),124,word(sd_at(xs,124)+\{kv})),128,\{acc13_end}),12,word(11)),32,word(4294967295))"
  let s13_0 = "sd_write(\{xs},0,word(LENGTH(\{chunk})))"
  let s13_1 = "sd_write(\{s13_0},124,word(sd_at(\{xs},124)+\{kv}))"
  let s13_2 = "sd_write(\{s13_1},128,\{acc13_end})"
  let s13_3 = "sd_write(\{s13_2},12,word(13))"
  let s13_4 = "sd_write(\{s13_3},32,word(1))"
  let ok13_0 = "sd_write(\{xs},0,word(\{c0_v}+\{kv}))"
  let ok13_1 = "sd_write(\{ok13_0},8,\{acc13_end})"
  let ok13_2 = "sd_write(\{ok13_1},124,word(0))"
  let xs13_ok = "sd_write(\{ok13_2},128,word(0))"
  let _ = lemma(
    "sd_zh_13_preserves",
    "∀ n : Num, ∀ dopt : Option[\{bs}], ∀ c : \{bs}, ∀ cs : \{sd_queue}, ∀ last : Bool, ∀ size : Num, ∀ xs : \{bs}, ∀ c0 : Num, ∀ x_pre : \{bs}, " +
    "sd_hdr_clean(xs) && sd_at(xs,24) == 1 && sd_at(xs,36) == 1 && " +
    "c0 <= LENGTH(\{chunk}) && LENGTH(\{chunk}) < 2147483648 && LENGTH(sd_opt_data(dopt)) < 2147483648 && " +
    "x_pre == take(c0,\{chunk}) && 2 <= LENGTH(APPEND(c,x_pre)) && sd_at(xs,124) <= 3 && " +
    "LENGTH(APPEND(c,x_pre)) == 2+sd_at(xs,124) && zheader_valid(APPEND(c,x_pre)) && has_dictionary(APPEND(c,x_pre)) && " +
    "sd_at(xs,44) == zwindow(APPEND(c,x_pre)) && sd_at(xs,128) == val(sd_be_shift(drop(2,APPEND(c,x_pre)),word(0))) && " +
    "sd_legal(cs,last) && 0 < size && \{base}+9 < n → " +
    hdr_body_ok(out13, c),
    seq([
      gen,
      @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
      sh("40960 <= LENGTH(\{xs})", seq([@tactics.first_assum(u => if @logic.head_name(@kernel.concl(u)) == "sd_hdr_clean" { @tactics.mp_tac(u) } else { @tactics.no_tac }), rw([thm("sd_hdr_clean")]), strip, arw([])])),
      sd_fact("zval", ["LENGTH(\{chunk})"], na),
      rw([thm("sd_zh_13"), w("VAL_WORD_0"), a("ADD_CLAUSES")]),
      arw([]),
      intro_min(
        k13_cond,
        "\{kv} <= LENGTH(\{chunk})-\{c0_v} && sd_at(\{xs},124)+\{kv} <= 4 && \{c0_v}+\{kv} <= LENGTH(\{chunk}) && (sd_at(xs,124)+\{kv} < 4 → \{c0_v}+\{kv} == LENGTH(\{chunk}))",
      ),
      sd_fact("length_take", ["drop(\{c0_v},\{chunk})", kv], seq([rw([thm("length_drop")]), na])),
      sh("LENGTH(\{x_pre}) == \{c0_v}", seq([sd_fact("length_take", [chunk, c0_v], na), arw([])])),
      sh("LENGTH(\{c})+LENGTH(\{x_pre}) == 2+sd_at(\{xs},124)", seq([@tactics.undisch_tac(tm("LENGTH(APPEND(\{c},\{x_pre})) == 2+sd_at(\{xs},124)")), rw([l("LENGTH_APPEND")])])),
      sh(
        "take(\{c0_v}+\{kv},\{chunk}) == APPEND(\{x_pre},\{sl13})",
        seq([
          rw([@equal.gsym(thm("sd_take_add"))]),
          @tactics.ap_thm_tac,
          @tactics.ap_term_tac,
          @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("\{x_pre} == take(\{c0_v},\{chunk})")) { @tactics.accept_tac(@equal.sym(u)) } else { @tactics.no_tac }),
        ]),
      ),
      @tactics.first_x_assum(u => {
        if @basics.aconv(@kernel.concl(u), tm("\{x_pre} == take(\{c0_v},\{chunk})")) {
          @tactics.assume_tac(@equal.sym(u))
        } else {
          @tactics.no_tac
        }
      }),
      sh(
        "drop(2,APPEND(\{c},APPEND(\{x_pre},\{sl13}))) == APPEND(drop(2,APPEND(c,x_pre)),\{sl13})",
        seq([
          rw([l("APPEND_ASSOC")]),
          @tactics.match_mp_tac(thm("drop_append_left")),
          na,
        ]),
      ),
      sh(
        "sd_be_shift(\{sl13},word(val(sd_be_shift(drop(2,APPEND(\{c},\{x_pre})),word(0))))) == \{acc13_end}",
        arw([w("WORD_VAL"), thm("sd_be_shift_append")]),
      ),
      sh(
        "zheader_valid(APPEND(\{c},APPEND(\{x_pre},\{sl13}))) && has_dictionary(APPEND(c,APPEND(x_pre,\{sl13}))) && zwindow(APPEND(c,APPEND(x_pre,\{sl13}))) == zwindow(APPEND(c,x_pre))",
        seq([
          rw([l("APPEND_ASSOC")]),
          sd_fact("zheader_prefix", ["APPEND(\{c},\{x_pre})", sl13], na),
          arw([]),
        ]),
      ),
      @logic.split_conjs(),
      arw([]),
      @tactics.thenl(
        @class.asm_cases_tac(tm("sd_at(\{xs},124)+\{kv} < 4")),
        @list.List([
          // Branch A: cnt13 + k < 4 -> starve or EOF-truncate
          seq([
            arw([@pair.thm("FST"), @pair.thm("SND")]),
            sh("\{c0_v}+\{kv} == LENGTH(\{chunk})", seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])),
            @tactics.thenl(
              @class.asm_cases_tac(tm(last)),
              @list.List([
                // A1: last = true -> EOF truncation (-1)
                seq([
                  arw([thm("sd_eof_w")]),
                  wred,
                  rw([]),
                  wred,
                  sd_fact("sd_queue_eof_nil", [cs, last], arw([])),
                  sh("sd_at(\{pub13_eof},0) == LENGTH(\{chunk})", seq([sd_writes_tac(), arw([])])),
                  arw([thm("sd_zlib_step_post"), thm("sd_take_all")]),
                  @tactics.disj1_tac,
                  @tactics.thenl(
                    @tactics.conj_tac,
                    @list.List([
                      seq([@tactics.mp_tac(at("sd_queue_suffix", [cs, "LENGTH(\{chunk})"])), arw([thm("sd_take_all")])]),
                      seq([
                        rw([thm("sd_zlib_final"), arith("!(4294967295 == 0)")]),
                        @tactics.disj1_tac,
                        strip,
                        arw([l("APPEND_NIL")]),
                        sh("\{chunk} == APPEND(\{x_pre},\{sl13})", seq([@tactics.undisch_tac(tm("take(\{c0_v}+\{kv},\{chunk}) == APPEND(\{x_pre},\{sl13})")), arw([thm("sd_take_all")])])),
                        sh(
                          "APPEND(\{c},\{chunk}) == APPEND(\{c},APPEND(\{x_pre},\{sl13}))",
                          seq([@tactics.ap_term_tac, @tactics.first_assum(u => @tactics.accept_tac(u))]),
                        ),
                        @tactics.first_assum(u => if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm("APPEND(\{c},\{chunk})")) { @tactics.subst1_tac(u) } else { @tactics.no_tac }),
                        @tactics.match_mp_tac(thm("sd_zlib_trunc_dictid")),
                        arw([l("LENGTH_APPEND")]),
                        na,
                      ]),
                    ]),
                  ),
                ]),
                // A2: last = false -> starve (rc = 1, phase = 13)
                seq([
                  arw([thm("sd_eof_w")]),
                  wred,
                  rw([]),
                  wred,
                  sd_fact("sd_queue_starve_lt", [cs, last], arw([])),
                  sd_fact("zval", ["sd_at(\{xs},124)+\{kv}"], na),
                  sh(
                    "sd_hdr_clean(\{s13_4})",
                    seq([
                      sd_fact("sd_hdr_clean_write", [xs, "0", word("word(LENGTH(\{chunk}))")], ana),
                      sd_fact("sd_write_other32", [xs, "0", word("word(LENGTH(\{chunk}))"), "24"], na),
                      sd_fact("sd_hdr_clean_write", [s13_0, "124", word("word(sd_at(\{xs},124)+\{kv})")], ana),
                      sd_fact("sd_write_other32", [s13_0, "124", word("word(sd_at(\{xs},124)+\{kv})"), "24"], seq([sd_writes_tac(), na])),
                      sd_fact("sd_hdr_clean_write", [s13_1, "128", acc13_end], ana),
                      sd_fact("sd_hdr_clean_write12", [s13_2, word("word(13)")], seq([wred, ana])),
                      sd_fact("sd_write_other32", [s13_1, "128", acc13_end, "24"], seq([sd_writes_tac(), na])),
                      sd_fact("sd_write_other32", [s13_2, "12", word("word(13)"), "24"], seq([sd_writes_tac(), na])),
                      sd_fact("sd_hdr_clean_write", [s13_3, "32", word("word(1)")], ana),
                      arw([]),
                    ]),
                  ),
                  sh(
                    "LENGTH(\{s13_4}) == LENGTH(\{xs}) && sd_at(\{s13_4},0) == LENGTH(\{chunk}) && sd_at(\{s13_4},12) == 13 && " +
                    "sd_at(\{s13_4},24) == 1 && sd_at(\{s13_4},32) == 1 && sd_at(\{s13_4},36) == 1 && sd_at(\{s13_4},44) == sd_at(xs,44) && " +
                    "sd_at(\{s13_4},124) == sd_at(xs,124)+\{kv} && sd_at(\{s13_4},128) == val(\{acc13_end})",
                    seq([sd_writes_tac(), arw([@words.word_reduce_conv(tm("val((word(13) : Word[32]))")), @words.word_reduce_conv(tm("val((word(1) : Word[32]))"))])]),
                  ),
                  @logic.split_conjs(),
                  sh("sd_valid(\{s13_4})", valid_from_clean(s13_4)),
                  arw([thm("sd_zlib_step_post"), thm("sd_take_all")]),
                  @tactics.disj2_tac,
                  @tactics.disj1_tac,
                  @tactics.thenl(
                    @tactics.conj_tac,
                    @list.List([
                      seq([@tactics.mp_tac(at("sd_queue_input", [cs])), arw([arith("!(1 == 2)")])]),
                      seq([
                        rw([arith("!(1 == 2)"), thm("sd_zlib_live_n")]),
                        @tactics.disj2_tac,
                        @tactics.disj1_tac,
                        sh("\{chunk} == APPEND(\{x_pre},\{sl13})", seq([@tactics.undisch_tac(tm("take(\{c0_v}+\{kv},\{chunk}) == APPEND(\{x_pre},\{sl13})")), arw([thm("sd_take_all")])])),
                        sh(
                          "APPEND(\{c},\{chunk}) == APPEND(\{c},APPEND(\{x_pre},\{sl13}))",
                          seq([@tactics.ap_term_tac, @tactics.first_assum(u => @tactics.accept_tac(u))]),
                        ),
                        @tactics.first_assum(u => if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm("APPEND(\{c},\{chunk})")) { @tactics.subst1_tac(u) } else { @tactics.no_tac }),
                        arw([l("APPEND"), l("LENGTH_APPEND")]),
                        na,
                      ]),
                    ]),
                  ),
                ]),
              ]),
            ),
          ]),
          // Branch B: cnt13 + k == 4 -> fallthrough to sd_zh_14!
          seq([
            arw([@pair.thm("FST"), @pair.thm("SND")]),
            sh("LENGTH(APPEND(\{c},APPEND(\{x_pre},\{sl13}))) == 6 && LENGTH(APPEND(drop(2,APPEND(c,x_pre)),\{sl13})) == 4", seq([rw([l("LENGTH_APPEND"), thm("length_drop")]), na])),
            @logic.split_conjs(),
            sd_fact("sd_be_shift_len4", ["APPEND(drop(2,APPEND(\{c},\{x_pre})),\{sl13})"], arw([])),
            sh(
              "adler_trailer(APPEND(drop(2,APPEND(\{c},\{x_pre})),\{sl13}),0) == adler_trailer(APPEND(c,APPEND(x_pre,\{sl13})),2)",
              seq([
                @tactics.first_assum(u => if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm("drop(2,APPEND(\{c},APPEND(\{x_pre},\{sl13})))")) { rw([@equal.gsym(u)]) } else { @tactics.no_tac }),
                rw([thm("adler_trailer"), thm("zbyte"), a("ADD_CLAUSES")]),
                sh("2 <= LENGTH(APPEND(\{c},APPEND(\{x_pre},\{sl13})))", na),
                sd_fact("el_drop", ["APPEND(\{c},APPEND(\{x_pre},\{sl13}))", "2", "0"], na),
                sd_fact("el_drop", ["APPEND(\{c},APPEND(\{x_pre},\{sl13}))", "2", "1"], na),
                sd_fact("el_drop", ["APPEND(\{c},APPEND(\{x_pre},\{sl13}))", "2", "2"], na),
                sd_fact("el_drop", ["APPEND(\{c},APPEND(\{x_pre},\{sl13}))", "2", "3"], na),
                arw([arith("2+0 == 2"), arith("2+1 == 3"), arith("2+2 == 4"), arith("2+3 == 5")]),
              ]),
            ),
            sd_fact("zval", ["\{c0_v}+\{kv}"], na),
            sh(
              "sd_hdr_clean(\{xs13_ok}) && LENGTH(\{xs13_ok}) == LENGTH(\{xs}) && sd_at(\{xs13_ok},0) == \{c0_v}+\{kv} && " +
              "sd_at(\{xs13_ok},8) == adler_trailer(APPEND(\{c},APPEND(\{x_pre},\{sl13})),2) && " +
              "sd_at(\{xs13_ok},24) == 1 && sd_at(\{xs13_ok},36) == 1 && sd_at(\{xs13_ok},44) == sd_at(xs,44)",
              seq([
                sd_fact("sd_hdr_clean_write", [xs, "0", word("word(\{c0_v}+\{kv})")], ana),
                sd_fact("sd_write_other32", [xs, "0", word("word(\{c0_v}+\{kv})"), "24"], na),
                sd_fact("sd_hdr_clean_write", [ok13_0, "8", acc13_end], ana),
                sd_fact("sd_write_other32", [ok13_0, "8", acc13_end, "24"], seq([sd_writes_tac(), na])),
                sd_fact("sd_hdr_clean_write", [ok13_1, "124", word("word(0)")], ana),
                sd_fact("sd_write_other32", [ok13_1, "124", word("word(0)"), "24"], seq([sd_writes_tac(), na])),
                sd_fact("sd_hdr_clean_write", [ok13_2, "128", word("word(0)")], ana),
                sd_writes_tac(),
                arw([]),
              ]),
            ),
            @logic.split_conjs(),
            @tactics.mp_tac(
              at("sd_zh_14_preserves", [n, dopt, c, cs, last, size, xs13_ok, "APPEND(\{x_pre},\{sl13})"]),
            ),
            @tactics.thenl(
              @tactics.ants_tac,
              @list.List([
                seq([arw([]), @class.cond_cases_tac, na]),
                arw([]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )

  // 5. Phase 12 transition (CMF + FLG + CINFO window -> starve/EOF-reject, bad_cmf, fcheck_bad, FDICT=0->body, or FDICT=1->zh_13)
  let r12 = "sd_zh_12(\{xs},\{chunk},word(0),\{clen},sd_eof_w(\{last}))"
  let xs12 = "FST(SND(SND(\{r12})))"
  let c12 = "SND(SND(SND(\{r12})))"
  let r13_12 = "sd_zh_13(\{xs12},\{c12},\{chunk},word(0),\{clen},sd_eof_w(\{last}))"
  let out12 = "(if FST(\{r12}) { (FST(SND(\{r12})),\{xs12}) } else if FST(\{r13_12}) { (FST(SND(\{r13_12})),SND(SND(\{r13_12}))) } else { sd_zh_14(SND(SND(\{r13_12})),sd_opt_data(\{dopt}),sd_opt_has(\{dopt})) })"
  let p12_empty = "sd_write(sd_write(\{xs},12,word(12)),32,word(1))"
  let p12_badcmf = "sd_write(sd_write(sd_write(\{xs},0,word(1)),12,word(11)),32,word(4294967295))"
  let finish_2byte = (is_cnt0 : Bool) => {
    let b0 = if is_cnt0 { "EL(0,\{chunk})" } else { "EL(0,\{c})" }
    let b1 = if is_cnt0 { "EL(1,\{chunk})" } else { "EL(0,\{chunk})" }
    let ca0 = if is_cnt0 { "1" } else { "0" }
    let ca1 = if is_cnt0 { "2" } else { "1" }
    let xs_after0 = if is_cnt0 { "sd_write(sd_write(sd_write(\{xs},0,word(1)),124,word(1)),128,word_zx(EL(0,\{chunk})))" } else { xs }
    let cmf_expr = "(word_zx(\{b0}) : Word[32])"
    let hdr2 = if is_cnt0 { "take(2,\{chunk})" } else { "APPEND(\{c},take(1,\{chunk}))" }
    let xs_c2 = "sd_write(\{xs_after0},0,word(\{ca1}))"
    let win_w = "word_jshl((word(1) : Word[32]),word_add(word_jshr(\{cmf_expr},word(4)),word(8)))"
    let xs_hdr_ok = "sd_write(sd_write(sd_write(\{xs_c2},44,\{win_w}),124,word(0)),128,word(0))"
    let p12 = "sd_write(sd_write(\{xs_after0},12,word(12)),32,word(1))"
    let p_bad = "sd_write(sd_write(\{xs_c2},12,word(11)),32,word(4294967295))"
    let xs_p2 = "sd_write(\{xs_hdr_ok},12,word(2))"
    seq([
      if !is_cnt0 {
        sh(
          "(word(val(EL(0,\{c}))) : Word[32]) == word_zx(EL(0,c))",
          seq([
            @tactics.assume_tac(at("val_byte_bound", ["EL(0,\{c})"])),
            rw([@equal.gsym(w("VAL_EQ")), thm("sd_val_zx8"), w("VAL_WORD"), w("DIMINDEX_32")]),
            calc,
            @tactics.match_mp_tac(a("MOD_LT")),
            na,
          ]),
        )
      } else {
        @tactics.all_tac
      },
      @tactics.mp_tac(at("sd_zlib_flg_word", [b0, b1])),
      @tactics.disch_then(@tactics.strip_assume_tac),
      @tactics.mp_tac(at("sd_zlib_win_word", [b0])),
      @tactics.thenl(@tactics.ants_tac, @list.List([na, @tactics.disch_then(@tactics.strip_assume_tac)])),
      arw([]),
      @tactics.thenl(
        @class.asm_cases_tac(tm("LENGTH(\{chunk}) == \{ca0}")),
        @list.List([
          seq([
            sh("take(\{ca0},\{chunk}) == \{chunk}", seq([@tactics.mp_tac(at("sd_take_all", [chunk])), arw([])])),
            arw([@pair.thm("FST"), @pair.thm("SND")]),
            @tactics.thenl(
              @class.asm_cases_tac(tm(last)),
              @list.List([
                seq([
                  arw([thm("sd_eof_w")]),
                  wred,
                  rw([]),
                  wred,
                  sh("stream_flat(stream_queue(\{cs},true,\{ca0})) == NIL", seq([@tactics.mp_tac(at("sd_queue_eof_nil", [cs, last])), arw([])])),
                  sh(
                    "sd_at(sd_write(sd_write(\{xs_after0},12,word(11)),32,word(4294967295)),0) == LENGTH(\{chunk})",
                    seq([sd_writes_tac(), arw([w("VAL_WORD_1"), w("VAL_WORD_0")])]),
                  ),
                  arw([thm("sd_zlib_step_post"), thm("sd_take_all")]),
                  @tactics.disj1_tac,
                  @tactics.thenl(
                    @tactics.conj_tac,
                    @list.List([
                      seq([@tactics.mp_tac(at("sd_queue_suffix", [cs, "LENGTH(\{chunk})"])), arw([thm("sd_take_all")])]),
                      seq([
                        rw([thm("sd_zlib_final"), arith("!(4294967295 == 0)")]),
                        @tactics.disj1_tac,
                        strip,
                        arw([l("APPEND_NIL")]),
                        @tactics.match_mp_tac(thm("sd_zlib_invalid_hdr")),
                        arw([thm("zheader_valid"), l("LENGTH"), l("LENGTH_APPEND")]),
                        na,
                      ]),
                    ]),
                  ),
                ]),
                seq([
                  arw([thm("sd_eof_w")]),
                  wred,
                  rw([]),
                  wred,
                  sh(
                    "LENGTH(stream_queue(\{cs},false,\{ca0})) < LENGTH(\{cs}) && LENGTH(stream_flat(stream_queue(\{cs},false,\{ca0}))) <= LENGTH(stream_flat(\{cs}))",
                    seq([@tactics.mp_tac(at("sd_queue_starve_lt", [cs, last])), arw([]), strip, arw([])]),
                  ),
                  @logic.split_conjs(),
                  sh(
                    "sd_hdr_clean(\{p12}) && LENGTH(\{p12}) == LENGTH(\{xs}) && sd_at(\{p12},0) == LENGTH(\{chunk}) && sd_at(\{p12},12) == 12 && sd_at(\{p12},24) == 1 && sd_at(\{p12},32) == 1 && sd_at(\{p12},36) == 1 && sd_at(\{p12},124) == 1 && sd_at(\{p12},128) == val(\{b0})",
                    seq([
                      if is_cnt0 {
                        seq([
                          sd_fact("sd_hdr_clean_write", [xs, "0", word("word(1)")], ana),
                          sd_fact("sd_write_other32", [xs, "0", word("word(1)"), "24"], na),
                          sd_fact("sd_hdr_clean_write", ["sd_write(\{xs},0,word(1))", "124", word("word(1)")], ana),
                          sd_fact("sd_write_other32", ["sd_write(\{xs},0,word(1))", "124", word("word(1)"), "24"], seq([sd_writes_tac(), na])),
                          sd_fact("sd_hdr_clean_write", ["sd_write(sd_write(\{xs},0,word(1)),124,word(1))", "128", word("word_zx(EL(0,\{chunk}))")], ana),
                          sd_fact("sd_write_other32", ["sd_write(sd_write(\{xs},0,word(1)),124,word(1))", "128", word("word_zx(EL(0,\{chunk}))"), "24"], seq([sd_writes_tac(), na])),
                        ])
                      } else {
                        @tactics.all_tac
                      },
                      sd_fact("sd_hdr_clean_write12", [xs_after0, word("word(12)")], seq([wred, ana])),
                      sd_fact("sd_write_other32", [xs_after0, "12", word("word(12)"), "24"], seq([sd_writes_tac(), na])),
                      sd_fact("sd_hdr_clean_write", ["sd_write(\{xs_after0},12,word(12))", "32", word("word(1)")], ana),
                      sd_writes_tac(),
                      arw([thm("sd_val_zx8"), @words.word_reduce_conv(tm("val((word(12) : Word[32]))")), @words.word_reduce_conv(tm("val((word(1) : Word[32]))")), w("VAL_WORD_0")]),
                    ]),
                  ),
                  @logic.split_conjs(),
                  sh(
                    "sd_valid(\{p12})",
                    seq([
                      @tactics.assume_tac(at("val_byte_bound", [b0])),
                      valid_from_clean(p12),
                    ]),
                  ),
                  arw([thm("sd_zlib_step_post"), thm("sd_take_all")]),
                  @tactics.disj2_tac,
                  @tactics.disj1_tac,
                  @tactics.thenl(
                    @tactics.conj_tac,
                    @list.List([
                      seq([@tactics.mp_tac(at("sd_queue_input", [cs])), arw([arith("!(1 == 2)")])]),
                      seq([
                        rw([arith("!(1 == 2)"), thm("sd_zlib_live_n")]),
                        @tactics.disj1_tac,
                        if !is_cnt0 {
                          sh("\{chunk} == NIL", seq([@tactics.match_mp_tac(thm("sd_len_zero")), arw([])]))
                        } else {
                          @tactics.all_tac
                        },
                        arw([arith("!(1 == 0)"), l("APPEND"), l("APPEND_NIL")]),
                        na,
                      ]),
                    ]),
                  ),
                ]),
              ]),
            ),
          ]),
          seq([
            sh(
              "\{ca1} <= LENGTH(\{chunk}) && LENGTH(\{hdr2}) == 2 && EL(0,\{hdr2}) == \{b0} && EL(1,\{hdr2}) == \{b1}",
              seq([
                if is_cnt0 {
                  seq([sh("2 <= LENGTH(\{chunk})", @int.asm_arith_tac), sd_fact("sd_take2_el", [chunk], arw([])), arw([])])
                } else {
                  seq([
                    sh("1 <= LENGTH(\{chunk})", na),
                    sd_fact("sd_take1_el", [chunk], arw([])),
                    sh("0 < LENGTH(\{c}) && !(1 < LENGTH(c)) && 1-LENGTH(c) == 0", na),
                    arw([l("LENGTH_APPEND"), l("EL_APPEND"), arith("1+1 == 2")]),
                  ])
                },
              ]),
            ),
            @logic.split_conjs(),
            arw([]),
            @tactics.thenl(
              @class.asm_cases_tac(tm("!(MOD(256*val(\{b0})+val(\{b1}),31) == 0)")),
              @list.List([
                seq([
                  arw([@pair.thm("FST"), @pair.thm("SND")]),
                  wred,
                  rw([]),
                  sh("sd_at(\{p_bad},0) == \{ca1}", seq([sd_writes_tac(), arw([@words.word_reduce_conv(tm("val((word(\{ca1}) : Word[32]))"))])])),
                  arw([thm("sd_zlib_step_post")]),
                  @tactics.disj1_tac,
                  sh("LENGTH(take(\{ca1},\{chunk})) == \{ca1}", seq([sd_fact("length_take", [chunk, ca1], @int.asm_arith_tac), arw([])])),
                  @tactics.thenl(
                    @tactics.conj_tac,
                    @list.List([
                      seq([@tactics.mp_tac(at("sd_queue_suffix", [cs, ca1])), arw([])]),
                      seq([
                        rw([thm("sd_zlib_final"), arith("!(4294967295 == 0)")]),
                        @tactics.disj1_tac,
                        strip,
                        @tactics.match_mp_tac(thm("sd_zlib_invalid_hdr")),
                        arw([l("APPEND"), l("APPEND_ASSOC")]),
                        sd_fact("zheader_prefix", [hdr2, "stream_flat(stream_queue(\{cs},true,\{ca1}))"], na),
                        arw([thm("zheader_valid"), thm("zbyte")]),
                      ]),
                    ]),
                  ),
                ]),
                seq([
                  sh(
                    "zheader_valid(\{hdr2})",
                    seq([arw([thm("zheader_valid"), thm("zbyte"), @class.taut(tm("∀ p : Bool, !(!p) == p"))]), na]),
                  ),
                  sh(
                    "sd_hdr_clean(\{xs_hdr_ok}) && LENGTH(\{xs_hdr_ok}) == LENGTH(\{xs}) && sd_at(\{xs_hdr_ok},0) == \{ca1} && sd_at(\{xs_hdr_ok},24) == 1 && sd_at(\{xs_hdr_ok},36) == 1 && sd_at(\{xs_hdr_ok},44) == zwindow(\{hdr2}) && sd_at(\{xs_hdr_ok},124) == 0 && sd_at(\{xs_hdr_ok},128) == 0",
                    seq([
                      if is_cnt0 {
                        seq([
                          sd_fact("sd_hdr_clean_write", [xs, "0", word("word(1)")], ana),
                          sd_fact("sd_write_other32", [xs, "0", word("word(1)"), "24"], na),
                          sd_fact("sd_hdr_clean_write", ["sd_write(\{xs},0,word(1))", "124", word("word(1)")], ana),
                          sd_fact("sd_write_other32", ["sd_write(\{xs},0,word(1))", "124", word("word(1)"), "24"], seq([sd_writes_tac(), na])),
                          sd_fact("sd_hdr_clean_write", ["sd_write(sd_write(\{xs},0,word(1)),124,word(1))", "128", word("word_zx(EL(0,\{chunk}))")], ana),
                          sd_fact("sd_write_other32", ["sd_write(sd_write(\{xs},0,word(1)),124,word(1))", "128", word("word_zx(EL(0,\{chunk}))"), "24"], seq([sd_writes_tac(), na])),
                        ])
                      } else {
                        @tactics.all_tac
                      },
                      sd_fact("sd_hdr_clean_write", [xs_after0, "0", word("word(\{ca1})")], ana),
                      sd_fact("sd_write_other32", [xs_after0, "0", word("word(\{ca1})"), "24"], seq([sd_writes_tac(), na])),
                      sd_fact("sd_hdr_clean_write44", [xs_c2, win_w], ana),
                      sd_fact("sd_write_other32", [xs_c2, "44", win_w, "24"], seq([sd_writes_tac(), na])),
                      sd_fact("sd_hdr_clean_write", ["sd_write(\{xs_c2},44,\{win_w})", "124", word("word(0)")], ana),
                      sd_fact("sd_write_other32", ["sd_write(\{xs_c2},44,\{win_w})", "124", word("word(0)"), "24"], seq([sd_writes_tac(), na])),
                      sd_fact("sd_hdr_clean_write", ["sd_write(sd_write(\{xs_c2},44,\{win_w}),124,word(0))", "128", word("word(0)")], ana),
                      sd_writes_tac(),
                      arw([thm("zwindow"), thm("zbyte"), @words.word_reduce_conv(tm("val((word(\{ca1}) : Word[32]))")), w("VAL_WORD_0")]),
                    ]),
                  ),
                  @logic.split_conjs(),
                  arw([]),
                  @tactics.thenl(
                    @class.asm_cases_tac(tm("!(MOD(DIV(val(\{b1}),32),2) == 1)")),
                    @list.List([
                      seq([
                        arw([@pair.thm("FST"), @pair.thm("SND")]),
                        @logic.beta_goal(),
                        rw([@pair.thm("SND")]),
                        sh(
                          "sd_hdr_clean(\{xs_p2}) && LENGTH(\{xs_p2}) == LENGTH(\{xs}) && sd_at(\{xs_p2},0) == \{ca1} && sd_at(\{xs_p2},12) == 2 && sd_at(\{xs_p2},24) == 1 && sd_at(\{xs_p2},36) == 1 && sd_at(\{xs_p2},44) == zwindow(\{hdr2}) && sd_at(\{xs_p2},56) == 0",
                          seq([
                            sd_fact("sd_hdr_clean_write12", [xs_hdr_ok, word("word(2)")], seq([wred, ana])),
                            sh("sd_at(\{xs},56) == 0", seq([@tactics.first_assum(u => if @logic.head_name(@kernel.concl(u)) == "sd_hdr_clean" && @basics.aconv(@kernel.rand(@kernel.concl(u)), tm(xs)) { @tactics.mp_tac(u) } else { @tactics.no_tac }), rw([thm("sd_hdr_clean")]), strip, arw([])])),
                            sd_writes_tac(),
                            arw([thm("zwindow"), thm("zbyte"), @words.word_reduce_conv(tm("val((word(2) : Word[32]))")), w("VAL_WORD_1")]),
                          ]),
                        ),
                        @logic.split_conjs(),
                        sd_fact("sd_hdr_running_nil", [xs_p2], arw([])),
                        @tactics.first_assum(u => {
                          if @basics.aconv(@kernel.concl(u), tm("sd_at(\{xs_p2},44) == zwindow(\{hdr2})")) {
                            seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([u]))), @tactics.assume_tac(u)])
                          } else {
                            @tactics.no_tac
                          }
                        }),
                        arw([]),
                        strip,
                        sd_fact("length_take", [chunk, ca1], na),
                        @tactics.match_mp_tac(thm("sd_zlib_post_raw_preserves")),
                        sd_witness([
                          "(size : Num)",
                          xs_p2,
                          "take(\{ca1},\{chunk})",
                          "(x_raw : \{bs})",
                          hdr2,
                          "(NIL : \{bs})",
                          "(NIL : \{bs})",
                          "zwindow(\{hdr2})",
                          "dec_start_win(NIL,zwindow(\{hdr2}))",
                        ]),
                        @tactics.mp_tac(thm("sd_adler32_props")),
                        @tactics.disch_then(@tactics.strip_assume_tac),
                        @tactics.repeat_tac(@tactics.conj_tac),
                        @tactics.try_tac(@logic.solve(arw([@words.word_reduce_conv(tm("val((word(\{ca1}) : Word[32]))")), l("APPEND"), l("APPEND_NIL"), thm("dec_trace_win_start")]))),
                        @tactics.try_tac(@logic.solve(na)),
                        @tactics.try_tac(@logic.solve(seq([rw([thm("zlib_header_ok"), thm("has_dictionary"), thm("zbyte")]), arw([])]))),
                        @tactics.try_tac(@logic.solve(seq([arw([@words.word_reduce_conv(tm("val((word(\{ca1}) : Word[32]))"))]), @tactics.first_assum(u => @tactics.accept_tac(u))]))),
                        strip,
                        sd_fact("length_take", [chunk, ca1], na),
                        @tactics.mp_tac(at("sd_raw_from_hdr_rank", ["(NIL : \{bs})", "zwindow(\{hdr2})", cs, last, size, "val((code : Word[32]))", "take(\{ca1},\{chunk})", x_raw, y, "(t : StreamDecState)"])),
                        @tactics.thenl(
                          @tactics.ants_tac,
                          @list.List([
                            seq([
                              @tactics.repeat_tac(@tactics.conj_tac),
                              @tactics.try_tac(@logic.solve(arw([@words.word_reduce_conv(tm("val((word(\{ca1}) : Word[32]))"))]))),
                              @tactics.first_x_assum(u => if @logic.head_name(@kernel.concl(u)) == "dec_step" { @tactics.mp_tac(u) } else { @tactics.no_tac }),
                              arw([@words.word_reduce_conv(tm("val((word(\{ca1}) : Word[32]))"))]),
                            ]),
                            seq([arw([]), strip, na]),
                          ]),
                        ),
                      ]),
                      seq([
                        arw([@pair.thm("FST"), @pair.thm("SND")]),
                        @tactics.mp_tac(
                          at("sd_zh_13_preserves", [n, dopt, c, cs, last, size, xs_hdr_ok, ca1, "take(\{ca1},\{chunk})"]),
                        ),
                        @tactics.thenl(
                          @tactics.ants_tac,
                          @list.List([
                            seq([
                              sd_fact("length_take", [chunk, ca1], na),
                              sh("take(2,\{hdr2}) == \{hdr2}", seq([@tactics.mp_tac(at("sd_take_all", [hdr2])), arw([])])),
                              sh("drop(2,\{hdr2}) == NIL", seq([@tactics.match_mp_tac(thm("sd_len_zero")), rw([thm("length_drop")]), na])),
                              arw([l("APPEND"), thm("has_dictionary"), thm("zbyte"), thm("sd_be_shift"), w("VAL_WORD_0"), @class.taut(tm("∀ p : Bool, !(!p) == p"))]),
                              na,
                            ]),
                            arw([]),
                          ]),
                        ),
                      ]),
                    ]),
                  ),
                ]),
              ]),
            ),
          ]),
        ]),
      ),
    ])
  }
  let _ = lemma(
    "sd_zh_12_preserves",
    "∀ n : Num, ∀ dopt : Option[\{bs}], ∀ c : \{bs}, ∀ cs : \{sd_queue}, ∀ last : Bool, ∀ size : Num, ∀ xs : \{bs}, " +
    "sd_hdr_clean(xs) && sd_at(xs,24) == 1 && sd_at(xs,36) == 1 && sd_at(xs,0) == 0 && sd_at(xs,128) <= 255 && " +
    "LENGTH(\{chunk}) < 2147483648 && LENGTH(sd_opt_data(dopt)) < 2147483648 && " +
    "((sd_at(xs,124) == 0 && c == NIL) || " +
    " (sd_at(xs,124) == 1 && LENGTH(c) == 1 && sd_at(xs,128) == val(EL(0,c)) && MOD(val(EL(0,c)),16) == 8 && DIV(val(EL(0,c)),16) <= 7)) && " +
    "sd_legal(cs,last) && 0 < size && \{base}+9 < n → " +
    hdr_body_ok(out12, c),
    seq([
      gen,
      @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
      sh("40960 <= LENGTH(\{xs})", seq([@tactics.first_assum(u => if @logic.head_name(@kernel.concl(u)) == "sd_hdr_clean" { @tactics.mp_tac(u) } else { @tactics.no_tac }), rw([thm("sd_hdr_clean")]), strip, arw([])])),
      sd_fact("zval", ["LENGTH(\{chunk})"], @int.asm_arith_tac),
      // Split on cnt12 == 0 vs cnt12 == 1
      @tactics.thenl(
        @tactics.first_x_assum(u => {
          if @logic.head_name(@kernel.concl(u)) == "\\/" {
            @tactics.strip_assume_tac(u)
          } else {
            @tactics.no_tac
          }
        }),
        @list.List([
          // Subgoal 1: cnt12 == 0 && c == NIL
          seq([
            rw([thm("sd_zh_12"), w("VAL_WORD_0"), a("ADD_CLAUSES")]),
            arw([arith("1+1 == 2"), arith("0+1 == 1")]),
            @tactics.thenl(
              @class.asm_cases_tac(tm("LENGTH(\{chunk}) == 0")),
              @list.List([
                // len == 0 -> starve or EOF
                seq([
                  arw([@pair.thm("FST"), @pair.thm("SND")]),
                  @tactics.thenl(
                    @class.asm_cases_tac(tm(last)),
                    @list.List([
                      // EOF with 0 bytes -> -1
                      seq([
                        arw([thm("sd_eof_w")]),
                        wred,
                        rw([]),
                        wred,
                        sh("stream_flat(stream_queue(\{cs},true,0)) == NIL", seq([@tactics.mp_tac(at("sd_queue_eof_nil", [cs, last])), arw([])])),
                        sh("sd_at(sd_write(sd_write(\{xs},12,word(11)),32,word(4294967295)),0) == 0", seq([sd_writes_tac(), arw([])])),
                        arw([thm("sd_zlib_step_post"), @wasm.thm("take")]),
                        @tactics.disj1_tac,
                        @tactics.thenl(
                          @tactics.conj_tac,
                          @list.List([
                            seq([sh("\{chunk} == NIL", seq([@tactics.match_mp_tac(thm("sd_len_zero")), arw([])])), @tactics.mp_tac(at("sd_queue_suffix", [cs, "0"])), arw([@wasm.thm("take"), l("APPEND"), l("LENGTH")])]),
                            seq([
                              rw([thm("sd_zlib_final"), arith("!(4294967295 == 0)")]),
                              @tactics.disj1_tac,
                              strip,
                              arw([l("APPEND"), l("LENGTH")]),
                              @tactics.match_mp_tac(thm("sd_zlib_invalid_hdr")),
                              arw([thm("zheader_valid"), l("LENGTH")]),
                              na,
                            ]),
                          ]),
                        ),
                      ]),
                      // !last with 0 bytes -> rc = 1, phase = 12, cnt = 0
                      seq([
                        arw([thm("sd_eof_w")]),
                        wred,
                        rw([]),
                        wred,
                        sh(
                          "LENGTH(stream_queue(\{cs},false,0)) < LENGTH(\{cs}) && LENGTH(stream_flat(stream_queue(\{cs},false,0))) <= LENGTH(stream_flat(\{cs}))",
                          seq([@tactics.mp_tac(at("sd_queue_starve_lt", [cs, last])), arw([]), strip, arw([])]),
                        ),
                        @logic.split_conjs(),
                        sh(
                          "sd_hdr_clean(\{p12_empty}) && LENGTH(\{p12_empty}) == LENGTH(\{xs}) && sd_at(\{p12_empty},0) == 0 && sd_at(\{p12_empty},12) == 12 && sd_at(\{p12_empty},24) == 1 && sd_at(\{p12_empty},32) == 1 && sd_at(\{p12_empty},36) == 1 && sd_at(\{p12_empty},124) == 0 && sd_at(\{p12_empty},128) == sd_at(xs,128)",
                          seq([
                            sd_fact("sd_hdr_clean_write12", [xs, word("word(12)")], seq([wred, ana])),
                            sd_fact("sd_write_other32", [xs, "12", word("word(12)"), "24"], na),
                            sd_fact("sd_hdr_clean_write", ["sd_write(\{xs},12,word(12))", "32", word("word(1)")], ana),
                            sd_writes_tac(),
                            arw([@words.word_reduce_conv(tm("val((word(12) : Word[32]))")), @words.word_reduce_conv(tm("val((word(1) : Word[32]))"))]),
                          ]),
                        ),
                        @logic.split_conjs(),
                        sh("sd_valid(\{p12_empty})", valid_from_clean(p12_empty)),
                        arw([thm("sd_zlib_step_post"), @wasm.thm("take")]),
                        @tactics.disj2_tac,
                        @tactics.disj1_tac,
                        sh("\{chunk} == NIL", seq([@tactics.match_mp_tac(thm("sd_len_zero")), arw([])])),
                        @tactics.thenl(
                          @tactics.conj_tac,
                          @list.List([
                            seq([@tactics.mp_tac(at("sd_queue_input", [cs])), arw([arith("!(1 == 2)"), l("LENGTH"), l("APPEND")])]),
                            seq([
                              rw([arith("!(1 == 2)"), thm("sd_zlib_live_n")]),
                              @tactics.disj1_tac,
                              arw([l("APPEND"), l("LENGTH")]),
                              na,
                            ]),
                          ]),
                        ),
                      ]),
                    ]),
                  ),
                ]),
                // len > 0 -> check bad_cmf
                seq([
                  sh("1 <= LENGTH(\{chunk})", na),
                  @tactics.mp_tac(at("sd_zlib_cmf_word", ["EL(0,\{chunk})"])),
                  @tactics.disch_then(@tactics.strip_assume_tac),
                  arw([]),
                  @tactics.thenl(
                    @class.asm_cases_tac(tm("!(MOD(val(EL(0,\{chunk})),16) == 8) || 7 < DIV(val(EL(0,\{chunk})),16)")),
                    @list.List([
                      // bad_cmf -> rc = -1
                      seq([
                        arw([@pair.thm("FST"), @pair.thm("SND")]),
                        wred,
                        rw([]),
                        sh("sd_at(\{p12_badcmf},0) == 1", seq([sd_writes_tac(), arw([w("VAL_WORD_1")])])),
                        sd_fact("sd_take1_el", [chunk], arw([])),
                        arw([thm("sd_zlib_step_post")]),
                        @tactics.disj1_tac,
                        @tactics.thenl(
                          @tactics.conj_tac,
                          @list.List([
                            seq([@tactics.mp_tac(at("sd_queue_suffix", [cs, "1"])), arw([])]),
                            seq([
                              rw([thm("sd_zlib_final"), arith("!(4294967295 == 0)")]),
                              @tactics.disj1_tac,
                              strip,
                              @tactics.match_mp_tac(thm("sd_zlib_invalid_hdr")),
                              rw([l("APPEND"), thm("zheader_valid"), thm("zbyte")]),
                              sh("0 < LENGTH(take(1,\{chunk}))", @int.asm_arith_tac),
                              arw([l("EL_APPEND")]),
                              @int.asm_arith_tac,
                            ]),
                          ]),
                        ),
                      ]),
                      // good_cmf -> finish_2byte(true)
                      seq([
                        sh(
                          "MOD(val(EL(0,\{chunk})),16) == 8 && DIV(val(EL(0,\{chunk})),16) <= 7",
                          @tactics.first_assum(u => {
                            if @basics.aconv(@kernel.concl(u), tm("!(!(MOD(val(EL(0,\{chunk})),16) == 8) || 7 < DIV(val(EL(0,\{chunk})),16))")) {
                              seq([@tactics.mp_tac(u), @int.arith_tac])
                            } else {
                              @tactics.no_tac
                            }
                          }),
                        ),
                        @logic.split_conjs(),
                        arw([]),
                        finish_2byte(true),
                      ]),
                    ]),
                  ),
                ]),
              ]),
            ),
          ]),
          // Subgoal 2: cnt12 == 1 && LENGTH(c) == 1
          seq([
            rw([thm("sd_zh_12"), w("VAL_WORD_0"), a("ADD_CLAUSES")]),
            arw([arith("!(1 == 0)"), arith("1+1 == 2"), arith("0+1 == 1")]),
            finish_2byte(false),
          ]),
        ]),
      ),
    ]),
  )

  // 6. Unified header step preservation (phases 12, 13, 14)
  let hdr_s = "sd_zlib_hdr_step(\{s},\{dopt},\{chunk},\{last})"
  let s_clr = sd_cleared(s)
  let xs_eof = "sd_write(\{s_clr},20,sd_eof_w(\{last}))"
  let _ = lemma(
    "sd_zlib_hdr_step_preserves",
    "∀ n : Num, ∀ dopt : Option[\{bs}], ∀ c : \{bs}, ∀ cs : \{sd_queue}, ∀ last : Bool, ∀ size : Num, ∀ state : \{bs}, " +
    "sd_valid(state) && sd_hdr_clean(state) && sd_at(state,24) == 1 && sd_at(state,36) == 1 && " +
    "12 <= sd_at(state,12) && sd_at(state,12) <= 14 && " +
    "sd_zlib_live_n(SUC(n),dopt,state,c,NIL,cs) && sd_legal(cs,last) && 0 < size && " +
    "LENGTH(\{chunk}) < 2147483648 && LENGTH(sd_opt_data(dopt)) < 2147483648 → " +
    "(FST(\{hdr_s}) == word(0) → " +
    "  sd_running_rep(SND(\{hdr_s}),dec_start_win(if sd_at(SND(\{hdr_s}),56) == 0 { NIL } else { sd_opt_data(dopt) },sd_at(SND(\{hdr_s}),44))) && " +
    "  sd_at(SND(\{hdr_s}),0) <= LENGTH(\{chunk}) && LENGTH(SND(\{hdr_s})) == LENGTH(state) && " +
    "  (∀ code : Word[32], ∀ mid : \{bs}, ∀ x_raw : \{bs}, ∀ y : \{bs}, " +
    "    sd_raw_answer(sd_rep,SND(\{hdr_s}),dec_start_win(if sd_at(SND(\{hdr_s}),56) == 0 { NIL } else { sd_opt_data(dopt) },sd_at(SND(\{hdr_s}),44)),drop(sd_at(SND(\{hdr_s}),0),\{chunk}),size,last,val(code),mid,x_raw,y) → " +
    "    sd_zlib_step_post(n,dopt,c,NIL,cs,val(FST(sd_zlib_post_raw(mid,word(sd_at(SND(\{hdr_s}),0)),y,\{chunk},word(0),\{clen},sd_eof_w(last),code))),SND(sd_zlib_post_raw(mid,word(sd_at(SND(\{hdr_s}),0)),y,\{chunk},word(0),\{clen},sd_eof_w(last),code)),take(sd_at(SND(sd_zlib_post_raw(mid,word(sd_at(SND(\{hdr_s}),0)),y,\{chunk},word(0),\{clen},sd_eof_w(last),code)),0),\{chunk}),y))) && " +
    "(!(FST(\{hdr_s}) == word(0)) → sd_zlib_step_post(n,dopt,c,NIL,cs,val(FST(\{hdr_s})),SND(\{hdr_s}),take(sd_at(SND(\{hdr_s}),0),\{chunk}),NIL))",
    seq([
      gen,
      @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
      sh("40960 <= LENGTH(\{s})", seq([@tactics.first_assum(u => if @logic.head_name(@kernel.concl(u)) == "sd_hdr_clean" { @tactics.mp_tac(u) } else { @tactics.no_tac }), rw([thm("sd_hdr_clean")]), strip, arw([])])),
      // Prove xs_eof = sd_write(sd_cleared(state), 20, sd_eof_w(last)) is hdr_clean with same header cells & sd_at(_,0)==0
      sh(
        "sd_hdr_clean(\{xs_eof}) && LENGTH(\{xs_eof}) == LENGTH(\{s}) && sd_at(\{xs_eof},0) == 0 && " +
        "sd_at(\{xs_eof},8) == sd_at(state,8) && sd_at(\{xs_eof},12) == sd_at(state,12) && " +
        "sd_at(\{xs_eof},24) == 1 && sd_at(\{xs_eof},36) == 1 && sd_at(\{xs_eof},44) == sd_at(state,44) && " +
        "sd_at(\{xs_eof},124) == sd_at(state,124) && sd_at(\{xs_eof},128) == sd_at(state,128)",
        seq([
          @tactics.mp_tac(at("sd_eof_w_props", [last])),
          @tactics.disch_then(@tactics.strip_assume_tac),
          sd_fact("sd_hdr_clean_write", [s, "0", word("word(0)")], ana),
          sd_fact("sd_write_other32", [s, "0", word("word(0)"), "24"], na),
          sd_fact("sd_hdr_clean_write", ["sd_write(\{s},0,word(0))", "4", word("word(0)")], ana),
          sd_fact("sd_hdr_clean_write20", [s_clr, "sd_eof_w(\{last})"], ana),
          sd_writes_tac(),
          arw([w("VAL_WORD_0")]),
        ]),
      ),
      @logic.split_conjs(),
      rw([thm("sd_zlib_hdr_step"), thm("sd_zlib_hdr_out")]),
      arw([]),
      // Split sd_zlib_live_n(SUC(n), ...) into the 5 arms (only 12, 13, 14 survive!)
      @tactics.first_x_assum(u => {
        if @logic.head_name(@kernel.concl(u)) == "sd_zlib_live_n" {
          @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("sd_zlib_live_n")]))(u))
        } else {
          @tactics.no_tac
        }
      }),
      // Kill Body (2..9) & Trailer (21) immediately since 12 <= ph <= 14
      @tactics.try_tac(@logic.solve(contra_na)),
      // Arm 12
      @tactics.try_tac(
        @logic.solve(
          seq([
            @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("sd_at(\{s},12) == 12")) { @tactics.all_tac } else { @tactics.no_tac }),
            arw([]),
            sh("sd_at(\{s},128) <= 255", seq([@tactics.undisch_tac(tm("sd_valid(\{s})")), rw([thm("sd_valid")]), arw([]), calc, rw([]), strip, arw([])])),
            @tactics.mp_tac(at("sd_zh_12_preserves", [n, dopt, c, cs, last, size, xs_eof])),
            @tactics.thenl(
              @tactics.ants_tac,
              @list.List([
                seq([arw([]), na]),
                arw([]),
              ]),
            ),
          ]),
        ),
      ),
      // Arm 13
      @tactics.try_tac(
        @logic.solve(
          seq([
            @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("sd_at(\{s},12) == 13")) { @tactics.all_tac } else { @tactics.no_tac }),
            arw([arith("!(13 == 12)")]),
            @tactics.mp_tac(at("sd_zh_13_preserves", [n, dopt, c, cs, last, size, xs_eof, "0", "(NIL : \{bs})"])),
            @tactics.thenl(
              @tactics.ants_tac,
              @list.List([
                seq([arw([@wasm.thm("take"), l("APPEND_NIL")]), na]),
                arw([]),
              ]),
            ),
          ]),
        ),
      ),
      // Arm 14
      @tactics.try_tac(
        @logic.solve(
          seq([
            @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("sd_at(\{s},12) == 14")) { @tactics.all_tac } else { @tactics.no_tac }),
            arw([arith("!(14 == 12)"), arith("!(14 == 13)")]),
            @tactics.mp_tac(at("sd_zh_14_preserves", [n, dopt, c, cs, last, size, xs_eof, "(NIL : \{bs})"])),
            @tactics.thenl(
              @tactics.ants_tac,
              @list.List([
                seq([
                  arw([@wasm.thm("take"), l("APPEND_NIL")]),
                  @tactics.undisch_tac(tm("(if (∃ seed : \{bs}, \{dopt} == SOME(seed) && adler32(seed) == sd_at(\{s},8)) { \{base}+8 < SUC(\{n}) } else { \{base}+9 < SUC(\{n}) })")),
                  arw([]),
                  @class.cond_cases_tac,
                  na,
                ]),
                arw([]),
              ]),
            ),
          ]),
        ),
      ),
    ]),
  )

  // 7. Conditional driver induction (assumes the 3 lifted Zlib step totals!)
  let trl_s = sd_framed_trl_stmt(true)
  let body_s = sd_framed_body_stmt(true)
  let hdr_stmt = sd_framed_hdr_stmt(true)
  let lift_post = seq([
    @tactics.first_x_assum(u => {
      if @logic.head_name(@kernel.concl(u)) == "sd_zlib_step_post" {
        @tactics.mp_tac(u)
      } else {
        @tactics.no_tac
      }
    }),
    rw([thm("sd_zlib_step_post")]),
    arw([]),
    @tactics.disch_then(@tactics.strip_assume_tac),
    @tactics.try_tac(@logic.solve(seq([@tactics.disj1_tac, arw([])]))),
    @tactics.try_tac(
      @logic.solve(
        seq([
          @tactics.disj2_tac,
          @tactics.disj1_tac,
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.try_tac(@logic.solve(arw([]))),
          @tactics.try_tac(
            @logic.solve(
              seq([
                @tactics.first_x_assum(u => {
                  if @logic.head_name(@kernel.concl(u)) == "=" &&
                    @logic.head_name(@equal.lhs(@kernel.concl(u))) == "APPEND" {
                    @tactics.mp_tac(u)
                  } else {
                    @tactics.no_tac
                  }
                }),
                arw([]),
              ]),
            ),
          ),
          @tactics.first_assum(u => {
            let body = @basics.strip_forall(@kernel.concl(u)).1
            if @basics.is_imp(body) && @logic.head_name(@basics.dest_imp(body).1) == "sd_zlib_drive" {
              @tactics.match_mp_tac(u)
            } else {
              @tactics.no_tac
            }
          }),
          @tactics.first_x_assum(u => {
            if @logic.head_name(@kernel.concl(u)) == "sd_zlib_live_n" &&
              @basics.aconv(parts(@kernel.concl(u))[0], tm(n)) {
              @tactics.mp_tac(u)
            } else {
              @tactics.no_tac
            }
          }),
          arw([]),
        ]),
      ),
    ),
    @tactics.disj2_tac,
    @tactics.disj2_tac,
    @tactics.repeat_tac(@tactics.conj_tac),
    @tactics.try_tac(@logic.solve(arw([]))),
    @tactics.try_tac(@logic.solve(seq([@tactics.disch_tac, @tactics.first_assum(@tactics.match_mp_tac), arw([])]))),
    strip,
    @tactics.first_assum(u => {
      let body = @basics.strip_forall(@kernel.concl(u)).1
      if @basics.is_imp(body) && @logic.head_name(@basics.dest_imp(body).1) == "sd_zlib_drive" {
        @tactics.match_mp_tac(u)
      } else {
        @tactics.no_tac
      }
    }),
    @tactics.first_assum(u => {
      let body = @basics.strip_forall(@kernel.concl(u)).1
      if @basics.is_imp(body) && @logic.head_name(@basics.dest_imp(body).1) == "sd_zlib_live_n" {
        @tactics.match_mp_tac(u)
      } else {
        @tactics.no_tac
      }
    }),
    arw([]),
  ])
  let _ = lemma(
    "sd_zlib_driver_induction",
    "(\{trl_s}) && (\{body_s}) && (\{hdr_stmt}) → " +
    "(∀ n : Num, ∀ dopt : Option[\{bs}], ∀ c : \{bs}, ∀ out : \{bs}, ∀ cs : \{sd_queue}, ∀ state : \{bs}, " +
    "sd_zlib_live_n(n,dopt,state,c,out,cs) → sd_zlib_drive(n,dopt,c,out,cs,state))",
    seq([
      @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
      @tactics.thenl(
        @nums.induct_tac,
        @list.List([
          // Base case n = 0: impossible since every arm has ... < 0!
          seq([
            gen,
            rw([thm("sd_zlib_live_n")]),
            @tactics.disch_then(@tactics.strip_assume_tac),
            @tactics.try_tac(@logic.solve(contra_na)),
            @tactics.first_x_assum(u => if @logic.head_name(@kernel.concl(u)) == "COND" { @tactics.mp_tac(u) } else { @tactics.no_tac }),
            @class.cond_cases_tac,
            @tactics.disch_tac,
            contra_na,
          ]),
          // Inductive step SUC(n)
          seq([
            gen,
            @tactics.disch_tac,
            rw([thm("sd_zlib_drive")]),
            strip,
            @tactics.first_assum(u => {
              if @logic.head_name(@kernel.concl(u)) == "sd_zlib_live_n" {
                @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("sd_zlib_live_n")]))(u))
              } else {
                @tactics.no_tac
              }
            }),
            // Dispatch cleanly across Header (12..14), Body (2..9), and Trailer (21)
            (g => {
              let has_hdr = g.0.iter().any(p => @logic.head_name(@kernel.concl(p.1)) == "sd_hdr_clean")
              let has_body = g.0.iter().any(p => @basics.aconv(@kernel.concl(p.1), tm("sd_at(\{s},12) <= 9")))
              if has_hdr {
                seq([
                  sh("sd_zlib_live_n(SUC(\{n}),\{dopt},\{s},\{c},NIL,\{cs})", seq([@tactics.undisch_tac(tm("sd_zlib_live_n(SUC(\{n}),\{dopt},\{s},\{c},\{out},\{cs})")), arw([])])),
                  sh("40960 <= LENGTH(\{s}) && 12 <= sd_at(state,12) && sd_at(state,12) <= 14", seq([@tactics.first_assum(u => if @logic.head_name(@kernel.concl(u)) == "sd_hdr_clean" { @tactics.mp_tac(u) } else { @tactics.no_tac }), rw([thm("sd_hdr_clean")]), strip, arw([]), na])),
                  @logic.split_conjs(),
                  @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm(hdr_stmt)) { @tactics.match_mp_tac(u) } else { @tactics.no_tac }),
                  @tactics.exists_tac(tm("dec_start_win(if sd_at(SND(\{hdr_s}),56) == 0 { NIL } else { sd_opt_data(\{dopt}) },sd_at(SND(\{hdr_s}),44))")),
                  arw([]),
                  @tactics.disch_then(@tactics.strip_assume_tac),
                  sd_fact("sd_zlib_hdr_step_preserves", [n, dopt, c, cs, last, size, s], arw([])),
                  @tactics.thenl(
                    @tactics.conj_tac,
                    @list.List([
                      seq([
                        @tactics.disch_tac,
                        sh("sd_running_rep(SND(\{hdr_s}),dec_start_win(if sd_at(SND(\{hdr_s}),56) == 0 { NIL } else { sd_opt_data(\{dopt}) },sd_at(SND(\{hdr_s}),44))) && sd_at(SND(\{hdr_s}),0) <= LENGTH(\{chunk}) && LENGTH(SND(\{hdr_s})) == LENGTH(\{s}) && (∀ code : Word[32], ∀ mid : \{bs}, ∀ x_raw : \{bs}, ∀ y : \{bs}, sd_raw_answer(sd_rep,SND(\{hdr_s}),dec_start_win(if sd_at(SND(\{hdr_s}),56) == 0 { NIL } else { sd_opt_data(dopt) },sd_at(SND(\{hdr_s}),44)),drop(sd_at(SND(\{hdr_s}),0),\{chunk}),(size : Num),\{last},val(code),mid,x_raw,y) → sd_zlib_step_post(\{n},\{dopt},\{c},NIL,\{cs},val(FST(sd_zlib_post_raw(mid,word(sd_at(SND(\{hdr_s}),0)),y,\{chunk},word(0),\{clen},sd_eof_w(\{last}),code))),SND(sd_zlib_post_raw(mid,word(sd_at(SND(\{hdr_s}),0)),y,\{chunk},word(0),\{clen},sd_eof_w(\{last}),code)),take(sd_at(SND(sd_zlib_post_raw(mid,word(sd_at(SND(\{hdr_s}),0)),y,\{chunk},word(0),\{clen},sd_eof_w(\{last}),code)),0),\{chunk}),y))", seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])),
                        @logic.split_conjs(),
                        arw([]),
                        strip,
                        @logic.beta_goal(),
                        sh("sd_zlib_step_post(\{n},\{dopt},\{c},NIL,\{cs},val(FST(sd_zlib_post_raw((mid : \{bs}),word(sd_at(SND(\{hdr_s}),0)),(y : \{bs}),\{chunk},word(0),\{clen},sd_eof_w(\{last}),(code : Word[32])))),SND(sd_zlib_post_raw(mid,word(sd_at(SND(\{hdr_s}),0)),y,\{chunk},word(0),\{clen},sd_eof_w(last),code)),take(sd_at(SND(sd_zlib_post_raw(mid,word(sd_at(SND(\{hdr_s}),0)),y,\{chunk},word(0),\{clen},sd_eof_w(last),code)),0),\{chunk}),y)", seq([@tactics.first_assum(@tactics.match_mp_tac), @tactics.exists_tac(tm("(x_raw : \{bs})")), arw([])])),
                        lift_post,
                      ]),
                      seq([
                        @tactics.disch_tac,
                        @logic.beta_goal(),
                        sh("sd_zlib_step_post(\{n},\{dopt},\{c},NIL,\{cs},val(FST(\{hdr_s})),SND(\{hdr_s}),take(sd_at(SND(\{hdr_s}),0),\{chunk}),NIL)", seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])),
                        lift_post,
                      ]),
                    ]),
                  ),
                ])(g)
              } else if has_body {
                seq([
                  @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm(body_s)) { @tactics.match_mp_tac(u) } else { @tactics.no_tac }),
                  @tactics.exists_tac(tm(v)),
                  arw([]),
                  strip,
                  @logic.beta_goal(),
                  sh(
                    "LENGTH(\{xs_eof}) == LENGTH(\{s}) && sd_at(\{xs_eof},24) == 1 && sd_at(\{xs_eof},36) == adler32(\{out}) && sd_at(\{xs_eof},44) == \{win}",
                    seq([sd_writes_tac(), arw([])]),
                  ),
                  @logic.split_conjs(),
                  sh(
                    "sd_zlib_step_post(\{n},\{dopt},\{c},\{out},\{cs},val(FST(sd_zlib_post_raw((mid : \{bs}),word(0),(y : \{bs}),\{chunk},word(0),\{clen},sd_eof_w(\{last}),(code : Word[32])))),SND(sd_zlib_post_raw(mid,word(0),y,\{chunk},word(0),\{clen},sd_eof_w(last),code)),take(sd_at(SND(sd_zlib_post_raw(mid,word(0),y,\{chunk},word(0),\{clen},sd_eof_w(last),code)),0),\{chunk}),y)",
                    seq([
                      @tactics.match_mp_tac(thm("sd_zlib_post_raw_preserves")),
                      sd_witness(["(size : Num)", xs_eof, "(NIL : \{bs})", "(x_raw : \{bs})", hdr, raw, seed, win, v]),
                      @tactics.repeat_tac(@tactics.conj_tac),
                      @tactics.try_tac(@logic.solve(arw([w("VAL_WORD_0"), @wasm.thm("take"), @wasm.thm("drop"), l("APPEND_NIL"), a("LE_0")]))),
                      @tactics.try_tac(@logic.solve(seq([@tactics.undisch_tac(tm("dec_rank(\{v},\{cs})+6 < SUC(\{n})")), rw([thm("dec_rank")]), @int.arith_tac]))),
                      @tactics.try_tac(@logic.solve(na)),
                      // Rank decrease for Body -> Body
                      gen,
                      @tactics.disch_then(@tactics.strip_assume_tac),
                      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([w("VAL_WORD_0"), @wasm.thm("drop")]))),
                      rw([l("APPEND")]),
                      @tactics.thenl(
                        @tactics.conj_tac,
                        @list.List([
                          seq([
                            @tactics.first_x_assum(u => {
                              if @logic.head_name(@kernel.concl(u)) == "dec_step" {
                                seq([
                                  @tactics.mp_tac(u),
                                  rw([thm("dec_step")]),
                                  arw([arith("!(1 == 2) && !(1 == 0) && !(1 == 4294967295) && !(2 == 1) && !(2 == 0) && !(2 == 4294967295)")]),
                                  @tactics.disch_then(@tactics.strip_assume_tac),
                                ])
                              } else {
                                @tactics.no_tac
                              }
                            }),
                            @tactics.try_tac(
                              @logic.solve(
                                arw([arith("!(1 == 2)"), thm("sd_queue_input")]),
                              ),
                            ),
                            @tactics.mp_tac(at("sd_queue_suffix", [cs, "LENGTH(\{x_raw})"])),
                            arw([]),
                          ]),
                          seq([
                            sh(
                              "dec_rank((t : StreamDecState),stream_queue(\{cs},val(\{code}) == 2,LENGTH(\{x_raw}))) < dec_rank(\{v},\{cs})",
                              seq([
                                @tactics.match_mp_tac(thm("dec_rank_decreases")),
                                sd_witness([size, y]),
                                rw([thm("dec_scheduled")]),
                                @tactics.repeat_tac(@tactics.conj_tac),
                                @tactics.first(
                                  @list.List([
                                    @tactics.first_assum(u => @tactics.accept_tac(u)),
                                    @logic.solve(arw([])),
                                    @logic.solve(
                                      seq([
                                        @tactics.match_mp_tac(thm("sd_retry_step")),
                                        @tactics.exists_tac(tm(last)),
                                        @tactics.repeat_tac(@tactics.conj_tac),
                                        @tactics.first(
                                          @list.List([
                                            @tactics.first_assum(u => @tactics.accept_tac(u)),
                                            arw([]),
                                          ]),
                                        ),
                                      ]),
                                    ),
                                  ]),
                                ),
                              ]),
                            ),
                            na,
                          ]),
                        ]),
                      ),
                    ]),
                  ),
                  lift_post,
                ])(g)
              } else {
                seq([
                  @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm(trl_s)) { @tactics.match_mp_tac(u) } else { @tactics.no_tac }),
                  arw([]),
                  strip,
                  @logic.beta_goal(),
                  sh("sd_common(\{s}) && sd_private(\{s})", seq([@tactics.undisch_tac(tm("sd_valid(\{s})")), rw([thm("sd_valid")]), strip, arw([])])),
                  @logic.split_conjs(),
                  sh(
                    "LENGTH(\{xs_eof}) == LENGTH(\{s}) && sd_common(\{xs_eof}) && sd_private(\{xs_eof}) && " +
                    "sd_at(\{xs_eof},0) == 0 && sd_at(\{xs_eof},24) == 1 && sd_at(\{xs_eof},36) == adler32(\{out}) && " +
                    "sd_at(\{xs_eof},124) == LENGTH(\{trl}) && sd_at(\{xs_eof},128) == val(sd_be_shift(trl,word(0)))",
                    seq([
                      @tactics.mp_tac(at("sd_eof_w_props", [last])),
                      @tactics.disch_then(@tactics.strip_assume_tac),
                      sd_fact("sd_common_private_write", [s, "0", word("word(0)")], na),
                      sd_fact("sd_write_other32", [s, "0", word("word(0)"), "24"], na),
                      sd_fact("sd_write_len", [s, "0", word("word(0)")], na),
                      sd_fact("sd_common_private_write", ["sd_write(\{s},0,word(0))", "4", word("word(0)")], na),
                      sd_fact("sd_write_len", ["sd_write(\{s},0,word(0))", "4", word("word(0)")], na),
                      sd_fact("sd_common_private_write20", [sd_cleared(s), "sd_eof_w(\{last})"], ana),
                      sd_writes_tac(),
                      arw([w("VAL_WORD_0")]),
                    ]),
                  ),
                  @logic.split_conjs(),
                  sh(
                    "sd_zlib_step_post(\{n},\{dopt},\{c},\{out},\{cs},val(FST(sd_zlib_trl_step(\{s},\{chunk},\{last}))),SND(sd_zlib_trl_step(\{s},\{chunk},\{last})),take(sd_at(SND(sd_zlib_trl_step(\{s},\{chunk},\{last})),0),\{chunk}),NIL)",
                    seq([
                      rw([thm("sd_zlib_trl_step")]),
                      @tactics.match_mp_tac(thm("sd_zlib_trl_preserves")),
                      sd_witness(["(NIL : \{bs})", hdr, raw, trl, seed, win]),
                      arw([@wasm.thm("take"), l("APPEND_NIL"), a("LE_0")]),
                      na,
                    ]),
                  ),
                  lift_post,
                ])(g)
              }
            }),
          ]),
        ]),
      ),
    ]),
  )

  // 8. Conditional entry theorem from initial Zlib state
  let _ = lemma(
    "sd_zlib_from_steps",
    "(\{trl_s}) && (\{body_s}) && (\{hdr_stmt}) → (\{sd_zlib_driver_statement})",
    seq([
      strip,
      @tactics.mp_tac(thm("sd_zlib_driver_induction")),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          arw([]),
          @tactics.disch_then(@tactics.match_mp_tac),
        ]),
      ),
      rw([thm("sd_zlib_live_n")]),
      @tactics.disj1_tac,
      @tactics.mp_tac(at("sd_initial_zlib_valid", ["(tail : \{bs})"])),
      @tactics.mp_tac(at("sd_initial_zlib_cells", ["(tail : \{bs})"])),
      @tactics.mp_tac(thm("sd_initial_zlib_length")),
      sh("40960 <= LENGTH(APPEND(sd_initial_zlib,(tail : \{bs})))", seq([rw([l("LENGTH_APPEND"), thm("sd_initial_zlib_length")]), @int.asm_arith_tac])),
      strip,
      sh("sd_hdr_clean(APPEND(sd_initial_zlib,(tail : \{bs})))", seq([@tactics.match_mp_tac(thm("sd_hdr_clean_from_valid")), arw([]), @int.arith_tac])),
      arw([]),
      @int.arith_tac,
    ]),
    kind="theorem",
  )
}

///|
fn sd_prove_zlib_driver() -> Unit raise {
  let steps = @bool.conj(
    thm("sd_zlib_trailer_step_total"),
    @bool.conj(thm("sd_zlib_body_step_total"), thm("sd_zlib_header_step_total")),
  )
  let drv = @bool.mp(thm("sd_zlib_from_steps"), steps)
  let _ = @logic.record(
    "zlib_stream_decode_total",
    @bool.conj(thm("inflate_init_total"), drv),
    kind="theorem",
    doc="Unconditional streaming Zlib chunk-invariance theorem across arbitrary chunkings, output capacities, CINFO windows, and resumable FDICT handshakes.",
  )
}

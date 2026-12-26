// Stage 3B (part 2C): Pure HOL Gzip streaming driver bridge and unconditional
// chunk-invariance theorem `gzip_stream_decode_total` (RFC 1952 incremental
// headers + FEXTRA/FNAME/FCOMMENT/FHCRC + CRC32 + ISIZE + exact member boundary).

///|
let sd_gzip_driver_statement : String = "∀ cs : \{sd_queue}, ∀ tail : \{bs}, 40704 <= LENGTH(tail) → " +
  "sd_gzip_drive(LENGTH(cs)+2064*LENGTH(stream_flat(cs))+16,NIL,NIL,cs,APPEND(sd_initial_gzip,tail))"

///|
fn sd_gzip_driver_defs() -> Unit raise {
  let c = "(c : \{bs})"
  let out = "(out : \{bs})"
  let rc = "(rc : Num)"
  let cs = "(cs : \{sd_queue})"
  let state = "(state : \{bs})"
  let n = "(n : Num)"
  let xs = sd_xs
  let ph = word("ph")
  let flg = word("flg")
  let remain = "stream_queue(\{cs},true,LENGTH((x : \{bs})))"
  let more = "stream_queue(\{cs},\{rc} == 2,LENGTH((x : \{bs})))"
  let carry = "APPEND(\{c},(x : \{bs})),APPEND(\{out},(y : \{bs}))"

  def(
    "sd_gzip_final",
    "sd_gzip_final(\{c},\{out},\{rc},\{cs}) == (" +
    "(rc == 0 && (∀ z : \{bs}, ∀ limit : Num, spec_gzip_member_into(APPEND(c,z),LENGTH(out)+limit) == Ok(out,LENGTH(c)))) || " +
    "(rc == 4294967295 && (∀ limit : Num, spec_gzip_member_into(APPEND(c,stream_flat(cs)),LENGTH(out)+limit) == Invalid)) || " +
    "(rc == 4294967289 && (∀ z : \{bs}, ∀ limit : Num, spec_gzip_member_into(APPEND(c,z),LENGTH(out)+limit) == ChecksumMismatch)))",
    doc="Terminal outcomes for streaming Gzip: exact-member-boundary Ok (0), stream-level Invalid (-1), and exact-boundary ChecksumMismatch (-7).",
  )

  let g_answer = "(rc : Num) => (next : \{bs}) => (x : \{bs}) => (y : \{bs}) => " +
    "(APPEND(x,stream_flat(\{remain})) == stream_flat(cs) && sd_gzip_final(\{carry},rc,\{remain})) || " +
    "((rc == 1 || rc == 2) && APPEND(x,stream_flat(\{more})) == stream_flat(cs) && " +
    "sd_gzip_drive(n,\{carry},\{more},next))"
  let g_rec = "(sd_gzip_drive : (Num,\{bs},\{bs},\{sd_queue},\{bs}) -> Bool)(0,c,out,cs,state) == false && " +
    "sd_gzip_drive(SUC(n),c,out,cs,state) == (∀ last : Bool, ∀ size : Num, sd_legal(cs,last) && 0 < size → " +
    "sd_gcall(state,dec_offer(cs),size,last,\{g_answer}))"
  let g_eq = @recursion.new_recursive_definition(@nums.thm("num_RECURSION"))(tm(g_rec))
  @logic.record(
    "sd_gzip_drive",
    g_eq,
    kind="definition",
    doc="Fuel-bounded streaming Gzip member driver contract: handles arbitrary chunking, positive output offers, incremental RFC 1952 headers, and exact member-boundary stopping.",
  )

  def(
    "sd_gzip_prefix10",
    "sd_gzip_prefix10(\{c}) == (" +
    "(0 < LENGTH(c) → zbyte(c,0) == 31) && " +
    "(1 < LENGTH(c) → zbyte(c,1) == 139) && " +
    "(2 < LENGTH(c) → zbyte(c,2) == 8) && " +
    "(3 < LENGTH(c) → zbyte(c,3) < 32))",
  )

  let h15 = "(\{ph} == word(15) && LENGTH(\{c}) == sd_at(\{xs},124) && sd_at(\{xs},124) <= 9 && " +
    "sd_gzip_prefix10(\{c}) && (4 <= LENGTH(\{c}) → val(\{flg}) == zbyte(\{c},3)) && val(\{flg}) <= 31 && sd_at(\{xs},128) <= 255)"
  let h16 = "(\{ph} == word(16) && 10 <= LENGTH(\{c}) && sd_at(\{xs},124) <= 1 && LENGTH(\{c}) == 10+sd_at(\{xs},124) && " +
    "sd_gzip_prefix10(\{c}) && val(\{flg}) == zbyte(\{c},3) && val(\{flg}) <= 31 && gzip_flag(\{c},0,4) && " +
    "sd_at(\{xs},128) <= 255 && (sd_at(\{xs},124) == 1 → sd_at(\{xs},128) == zbyte(\{c},10)))"
  let h17 = "(\{ph} == word(17) && 12 <= LENGTH(\{c}) && 1 <= sd_at(\{xs},132) && sd_at(\{xs},132) <= 65535 && sd_at(\{xs},124) == 0 && " +
    "sd_gzip_prefix10(\{c}) && val(\{flg}) == zbyte(\{c},3) && val(\{flg}) <= 31 && gzip_flag(\{c},0,4) && " +
    "12+gzip_le16(\{c},10) == LENGTH(\{c})+sd_at(\{xs},132) && sd_at(\{xs},128) <= 255)"
  let h18 = "(\{ph} == word(18) && 10 <= LENGTH(\{c}) && sd_at(\{xs},124) == 0 && " +
    "val(\{flg}) == zbyte(\{c},3) && val(\{flg}) <= 31 && gzip_flag(\{c},0,8) && sd_at(\{xs},128) <= 255 && " +
    "(∃ p0 : Num, 10 <= p0 && p0 <= LENGTH(\{c}) && (∀ z : \{bs}, gzip_fixed(APPEND(\{c},z),0) == p0) && " +
    "(∀ j : Num, p0 <= j && j < LENGTH(\{c}) → !(zbyte(\{c},j) == 0))))"
  let h19 = "(\{ph} == word(19) && 10 <= LENGTH(\{c}) && sd_at(\{xs},124) == 0 && " +
    "val(\{flg}) == zbyte(\{c},3) && val(\{flg}) <= 31 && gzip_flag(\{c},0,16) && sd_at(\{xs},128) <= 255 && " +
    "(∃ p0 : Num, 10 <= p0 && p0 <= LENGTH(\{c}) && (∀ z : \{bs}, gzip_name(APPEND(\{c},z),0) == p0) && " +
    "(∀ j : Num, p0 <= j && j < LENGTH(\{c}) → !(zbyte(\{c},j) == 0))))"
  let h20 = "(\{ph} == word(20) && 10 <= LENGTH(\{c}) && sd_at(\{xs},124) <= 1 && " +
    "val(\{flg}) == zbyte(\{c},3) && val(\{flg}) <= 31 && gzip_flag(\{c},0,2) && sd_at(\{xs},128) <= 255 && " +
    "(∃ s0 : Num, 10 <= s0 && LENGTH(\{c}) == s0+sd_at(\{xs},124) && (∀ z : \{bs}, gzip_comment(APPEND(\{c},z),0) == s0) && " +
    "(sd_at(\{xs},124) == 1 → sd_at(\{xs},128) == zbyte(\{c},s0))))"
  let h2 = "(\{ph} == word(2) && 10 <= LENGTH(\{c}) && (∀ z : \{bs}, gzip_parse_header(APPEND(\{c},z),0) == Ok(NIL,LENGTH(\{c}))))"
  def(
    "sd_gzip_hdr_inv",
    "sd_gzip_hdr_inv(\{xs},\{c},\{ph},\{flg}) == (\{h15} || \{h16} || \{h17} || \{h18} || \{h19} || \{h20} || \{h2})",
  )

  let base = "LENGTH(\{cs})+2064*LENGTH(stream_flat(\{cs}))"
  let arm_hdr = "(sd_valid(\{state}) && sd_hdr_clean(\{state}) && sd_at(\{state},24) == 2 && sd_at(\{state},36) == 0 && sd_at(\{state},44) == 32768 && " +
    "\{out} == NIL && 15 <= sd_at(\{state},12) && sd_at(\{state},12) <= 20 && sd_at(\{state},120) <= 31 && " +
    "sd_gzip_hdr_inv(\{state},\{c},word(sd_at(\{state},12)),word(sd_at(\{state},120))) && " +
    "(if sd_at(\{state},12) == 20 { sd_at(\{state},136) == val(crc32(take(LENGTH(\{c})-sd_at(\{state},124),\{c}))) } else { sd_at(\{state},136) == val(crc32(\{c})) }) && " +
    "\{base}+10 < \{n})"
  let arm_body = "(40960 <= LENGTH(\{state}) && sd_valid(\{state}) && sd_at(\{state},24) == 2 && " +
    "2 <= sd_at(\{state},12) && sd_at(\{state},12) <= 9 && " +
    "(∃ hdr : \{bs}, ∃ raw : \{bs}, ∃ v : StreamDecState, " +
    "\{c} == APPEND(hdr,raw) && (∀ z : \{bs}, gzip_parse_header(APPEND(hdr,z),0) == Ok(NIL,LENGTH(hdr))) && " +
    "sd_at(\{state},44) == 32768 && sd_at(\{state},36) == val(crc32(\{out})) && " +
    "word(sd_at(\{state},40)) == (word(LENGTH(\{out})) : Word[32]) && " +
    "sd_rep(\{state},v) && dec_trace_win(NIL,32768,raw,\{out},v) && dec_rank(v,\{cs})+6 < \{n}))"
  let arm_trl = "(40960 <= LENGTH(\{state}) && sd_valid(\{state}) && sd_at(\{state},24) == 2 && " +
    "sd_at(\{state},12) == 22 && " +
    "(∃ hdr : \{bs}, ∃ raw : \{bs}, ∃ trl : \{bs}, " +
    "\{c} == APPEND(hdr,APPEND(raw,trl)) && (∀ z : \{bs}, gzip_parse_header(APPEND(hdr,z),0) == Ok(NIL,LENGTH(hdr))) && " +
    "sd_at(\{state},36) == val(crc32(\{out})) && word(sd_at(\{state},40)) == (word(LENGTH(\{out})) : Word[32]) && " +
    "sd_at(\{state},124) == LENGTH(trl) && LENGTH(trl) <= 7 && " +
    "sd_at(\{state},128) == val(FST(sd_le_shift(trl,0,word(0),word(0)))) && " +
    "sd_at(\{state},132) == val(SND(sd_le_shift(trl,0,word(0),word(0)))) && " +
    "(∀ z : \{bs}, ∀ cap : Num, spec_flate_win_into(NIL,32768,APPEND(raw,z),LENGTH(\{out})+cap) == Ok(\{out},LENGTH(raw))) && " +
    "\{base}+5 < \{n}))"
  def(
    "sd_gzip_live_n",
    "sd_gzip_live_n(\{n},\{state},\{c},\{out},\{cs}) == (\{arm_hdr} || \{arm_body} || \{arm_trl})",
  )

  let next = "(next : \{bs})"
  let x = "(x : \{bs})"
  let y = "(y : \{bs})"
  def(
    "sd_gzip_step_post",
    "sd_gzip_step_post(\{n},\{c},\{out},\{cs},\{rc},\{next},\{x},\{y}) == (" +
    "(APPEND(x,stream_flat(\{remain})) == stream_flat(cs) && sd_gzip_final(\{carry},rc,\{remain})) || " +
    "((rc == 1 || rc == 2) && APPEND(x,stream_flat(\{more})) == stream_flat(cs) && " +
    "sd_gzip_live_n(n,next,\{carry},\{more})))",
  )
}

///|
fn sd_gzip_pure_bridge() -> Unit raise {
  sd_gzip_driver_defs()
  let l = @lists.thm
  let a = @arith.thm
  let w = @words.thm
  let calc = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let wred = @tactics.conv_tac(@words.word_reduce_conv)
  let na = sd_num_arith()
  let ana = seq([arw([]), na])
  let contra_na : @tactics.Tactic = seq([
    @logic.have("F", @logic.solve(na)),
    @tactics.pop_assum(u => g => @tactics.accept_tac(@bool.contr(g.1, u))(g)),
  ])
  let sh = (stmt : String, tac : @tactics.Tactic) => {
    @logic.have(stmt, @logic.solve(tac))
  }
  let valid_from_clean = (buf : String) => {
    seq([
      @tactics.first_assum(u => {
        if @logic.head_name(@kernel.concl(u)) == "sd_hdr_clean" &&
          @basics.aconv(@kernel.rand(@kernel.concl(u)), tm(buf)) {
          @tactics.mp_tac(u)
        } else {
          @tactics.no_tac
        }
      }),
      rw([thm("sd_hdr_clean"), thm("sd_valid")]),
      strip,
      arw([]),
      wred,
      calc,
      rw([]),
      @tactics.try_tac(na),
    ])
  }
  let intro_min = (a_tm : String, b_tm : String) => {
    let min_tm = "(if \{a_tm} <= \{b_tm} { \{a_tm} } else { \{b_tm} })"
    seq([
      sh(
        "∃ k : Num, k == \{min_tm} && k <= \{a_tm} && k <= \{b_tm} && (k < \{a_tm} → k == \{b_tm})",
        seq([
          @tactics.exists_tac(tm(min_tm)),
          @class.cond_cases_tac,
          na,
        ]),
      ),
      @tactics.first_x_assum(u => {
        if @basics.is_exists(@kernel.concl(u)) {
          @tactics.strip_assume_tac(u)
        } else {
          @tactics.no_tac
        }
      }),
      @tactics.first_x_assum(u => {
        if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm("(k : Num)")) {
          rw([@equal.sym(u)])
        } else {
          @tactics.no_tac
        }
      }),
    ])
  }

  let s = "(state : \{bs})"
  let xs = sd_xs
  let c = "(c : \{bs})"
  let out = "(out : \{bs})"
  let cs = "(cs : \{sd_queue})"
  let last = "(last : Bool)"
  let size = "(size : Num)"
  let n = "(n : Num)"
  let chunk = "dec_offer(\{cs})"
  let clen = "(word(LENGTH(\{chunk})) : Word[32])"
  let base = "LENGTH(\{cs})+2064*LENGTH(stream_flat(\{cs}))"
  let x_pre = "(x_pre : \{bs})"
  let x_raw = "(x_raw : \{bs})"
  let y = "(y : \{bs})"
  let hdr = "(hdr : \{bs})"
  let raw = "(raw : \{bs})"
  let trl = "(trl : \{bs})"
  let v = "(v : StreamDecState)"
  let kv = "(k : Num)"
  let ph = word("ph")
  let flg = word("flg")

  // 0. Core Gzip helper lemmas
  let _ = lemma(
    "sd_crc32_nil",
    "crc32(NIL) == word(0) && val(crc32(NIL)) == 0",
    seq([
      rw([thm("crc32"), thm("crc_upd"), w("WORD_NOT_NOT"), w("VAL_WORD_0")]),
    ]),
  )
  let _ = lemma(
    "sd_crc32_update",
    "∀ xs : \{bs}, ∀ ys : \{bs}, crc32_public(word(val(crc32(xs))),ys) == crc32(APPEND(xs,ys))",
    seq([
      gen,
      rw([w("WORD_VAL"), @equal.gsym(thm("crc32_public_zero")), thm("crc32_public_append")]),
    ]),
  )
  let _ = lemma(
    "sd_isize_update",
    "∀ cur : Num, ∀ y : \{bs}, ∀ out : \{bs}, " +
    "(word(cur) : Word[32]) == word(LENGTH(out)) → " +
    "(word(MOD(cur+LENGTH(y),4294967296)) : Word[32]) == word(LENGTH(APPEND(out,y)))",
    seq([
      strip,
      rw([l("LENGTH_APPEND"), w("WORD_ADD")]),
      @tactics.first_x_assum(u => rw([@equal.gsym(u)])),
      rw([@equal.gsym(w("WORD_ADD")), @equal.gsym(w("VAL_EQ")), w("VAL_WORD"), w("DIMINDEX_32")]),
      calc,
      rw([a("MOD_MOD_REFL")]),
    ]),
  )
  let _ = lemma(
    "sd_gzip_flag_word",
    "∀ c : \{bs}, ∀ z : \{bs}, ∀ flg : Word[32], ∀ mask : Num, " +
    "4 <= LENGTH(c) && val(flg) == zbyte(c,3) → " +
    "(!(word_and(flg,word(mask)) == word(0)) == gzip_flag(APPEND(c,z),0,mask))",
    seq([
      strip,
      sh("3 < LENGTH(\{c})", na),
      sd_fact("zbyte_append_left", [c, "(z : \{bs})", "3"], arw([])),
      rw([thm("gzip_flag"), a("ADD_CLAUSES")]),
      arw([]),
      @tactics.first_x_assum(u => if @basics.aconv(@kernel.concl(u), tm("val(\{flg}) == zbyte(\{c},3)")) { rw([@equal.gsym(u), w("WORD_VAL")]) } else { @tactics.no_tac }),
    ]),
  )
  let _ = lemma(
    "sd_gzip_flag_self",
    "∀ c : \{bs}, ∀ z : \{bs}, ∀ mask : Num, 4 <= LENGTH(c) → gzip_flag(APPEND(c,z),0,mask) == gzip_flag(c,0,mask)",
    seq([
      strip,
      sh("3 < LENGTH(\{c})", na),
      sd_fact("zbyte_append_left", [c, "(z : \{bs})", "3"], arw([])),
      arw([thm("gzip_flag"), a("ADD_CLAUSES")]),
    ]),
  )
  let _ = lemma(
    "sd_gzip_invalid_member",
    "∀ xs : \{bs}, ∀ limit : Num, gzip_parse_header(xs,0) == Invalid → spec_gzip_member_into(xs,limit) == Invalid",
    seq([strip, arw([thm("spec_gzip_member_into"), thm("gzip_member_at"), thm("gzip_body")])]),
  )
  let _ = lemma(
    "sd_gzip_hcrc_mismatch",
    "∀ xs : \{bs}, ∀ limit : Num, gzip_parse_header(xs,0) == ChecksumMismatch → spec_gzip_member_into(xs,limit) == ChecksumMismatch",
    seq([strip, arw([thm("spec_gzip_member_into"), thm("gzip_member_at"), thm("gzip_body")])]),
  )
  let _ = lemma(
    "sd_gzip_comment_zero_invalid",
    "∀ xs : \{bs}, gzip_comment(xs,0) == 0 → gzip_parse_header(xs,0) == Invalid",
    seq([strip, arw([thm("gzip_parse_header"), thm("gzip_checked")])]),
  )
  let _ = lemma(
    "sd_gzip_name_zero_invalid",
    "∀ xs : \{bs}, gzip_name(xs,0) == 0 → gzip_parse_header(xs,0) == Invalid",
    seq([strip, @tactics.match_mp_tac(thm("sd_gzip_comment_zero_invalid")), arw([thm("gzip_comment"), thm("gzip_string")])]),
  )
  let _ = lemma(
    "sd_gzip_fixed_zero_invalid",
    "∀ xs : \{bs}, gzip_fixed(xs,0) == 0 → gzip_parse_header(xs,0) == Invalid",
    seq([strip, @tactics.match_mp_tac(thm("sd_gzip_name_zero_invalid")), arw([thm("gzip_name"), thm("gzip_string")])]),
  )
  let _ = lemma(
    "sd_gzip_le16_append",
    "∀ c : \{bs}, ∀ z : \{bs}, ∀ i : Num, i+2 <= LENGTH(c) → gzip_le16(APPEND(c,z),i) == gzip_le16(c,i)",
    seq([
      strip,
      sd_fact("zbyte_append_left", [c, "(z : \{bs})", "(i : Num)"], na),
      sd_fact("zbyte_append_left", [c, "(z : \{bs})", "(i : Num)+1"], na),
      arw([thm("gzip_le16")]),
    ]),
  )
  let _ = lemma(
    "sd_gzip_le16_drop",
    "∀ c : \{bs}, ∀ i : Num, i+2 <= LENGTH(c) → gzip_le16(drop(i,c),0) == gzip_le16(c,i)",
    seq([
      strip,
      sd_fact("el_drop", [c, "(i : Num)", "0"], na),
      sd_fact("el_drop", [c, "(i : Num)", "1"], na),
      arw([thm("gzip_le16"), thm("zbyte"), a("ADD_CLAUSES")]),
    ]),
  )
  let _ = lemma(
    "sd_gzip_prefix10_append",
    "∀ c : \{bs}, ∀ z : \{bs}, sd_gzip_prefix10(c) && 4 <= LENGTH(c) → sd_gzip_prefix10(APPEND(c,z))",
    seq([
      strip,
      @tactics.first_x_assum(u => if @logic.head_name(@kernel.concl(u)) == "sd_gzip_prefix10" { @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("sd_gzip_prefix10")]))(u)) } else { @tactics.no_tac }),
      sd_fact("zbyte_append_left", [c, "(z : \{bs})", "0"], na),
      sd_fact("zbyte_append_left", [c, "(z : \{bs})", "1"], na),
      sd_fact("zbyte_append_left", [c, "(z : \{bs})", "2"], na),
      sd_fact("zbyte_append_left", [c, "(z : \{bs})", "3"], na),
      rw([thm("sd_gzip_prefix10")]),
      strip,
      arw([]),
      @tactics.first_assum(@tactics.match_mp_tac),
      na,
    ]),
  )
  let _ = lemma(
    "sd_gzip_nul_none",
    "∀ c : \{bs}, ∀ p0 : Num, p0 <= LENGTH(c) && (∀ j : Num, p0 <= j && j < LENGTH(c) → !(zbyte(c,j) == 0)) → gzip_nul(LENGTH(c)-p0,c,p0) == 0",
    seq([
      strip,
      sd_fact("sd_scan_nul_gzip", ["LENGTH(\{c})-(p0 : Num)", c, "(p0 : Num)"], na),
      arw([]),
      @tactics.assume_tac(at("sd_scan_nul_bound", ["take(LENGTH(\{c})-(p0 : Num),drop(p0,c))"])),
      @logic.split_conjs(),
      sd_fact("length_take", ["drop((p0 : Num),\{c})", "LENGTH(\{c})-(p0 : Num)"], seq([rw([thm("length_drop")]), na])),
      @tactics.thenl(
        @class.asm_cases_tac(tm("sd_scan_nul(take(LENGTH(\{c})-(p0 : Num),drop(p0,c))) < LENGTH(c)-p0")),
        @list.List([
          seq([
            sh("EL(sd_scan_nul(take(LENGTH(\{c})-(p0 : Num),drop(p0,c))),take(LENGTH(c)-p0,drop(p0,c))) == word(0)", seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])),
            sd_fact("el_take", ["drop((p0 : Num),\{c})", "LENGTH(\{c})-(p0 : Num)", "sd_scan_nul(take(LENGTH(\{c})-(p0 : Num),drop(p0,c)))"], seq([rw([thm("length_drop")]), na])),
            sd_fact("el_drop", [c, "(p0 : Num)", "sd_scan_nul(take(LENGTH(\{c})-(p0 : Num),drop(p0,c)))"], na),
            sh("EL((p0 : Num)+sd_scan_nul(take(LENGTH(\{c})-p0,drop(p0,c))),c) == word(0)", seq([@tactics.undisch_tac(tm("EL(sd_scan_nul(take(LENGTH(\{c})-(p0 : Num),drop(p0,c))),take(LENGTH(c)-p0,drop(p0,c))) == word(0)")), arw([])])),
            sh("!(zbyte(\{c},(p0 : Num)+sd_scan_nul(take(LENGTH(c)-p0,drop(p0,c)))) == 0)", seq([@tactics.first_assum(@tactics.match_mp_tac), na])),
            @tactics.undisch_tac(tm("!(zbyte(\{c},(p0 : Num)+sd_scan_nul(take(LENGTH(c)-p0,drop(p0,c)))) == 0)")),
            arw([thm("zbyte"), w("VAL_WORD_0")]),
          ]),
          arw([]),
        ]),
      ),
    ]),
  )
  let tail_tm = "take(LENGTH(APPEND(\{c},(z : \{bs})))-(p0 : Num),drop(p0,APPEND(c,z)))"
  let _ = lemma(
    "sd_gzip_nul_hit",
    "∀ c : \{bs}, ∀ z : \{bs}, ∀ p0 : Num, " +
    "p0 < LENGTH(c) && (∀ j : Num, p0 <= j && j < LENGTH(c)-1 → !(zbyte(c,j) == 0)) && zbyte(c,LENGTH(c)-1) == 0 → " +
    "gzip_nul(LENGTH(APPEND(c,z))-p0,APPEND(c,z),p0) == LENGTH(c)",
    seq([
      strip,
      sh("LENGTH(APPEND(\{c},(z : \{bs}))) == LENGTH(c)+LENGTH(z)", rw([l("LENGTH_APPEND")])),
      sh("p0+(LENGTH(APPEND(\{c},(z : \{bs})))-p0) <= LENGTH(APPEND(c,z))", na),
      sd_fact("sd_scan_nul_gzip", ["LENGTH(APPEND(\{c},(z : \{bs})))-(p0 : Num)", "APPEND(\{c},(z : \{bs}))", "(p0 : Num)"], arw([])),
      @tactics.pop_assum(u => rw([u])),
      @tactics.assume_tac(at("sd_scan_nul_bound", [tail_tm])),
      @logic.split_conjs(),
      sd_fact("length_take", ["drop((p0 : Num),APPEND(\{c},(z : \{bs})))", "LENGTH(APPEND(\{c},(z : \{bs})))-(p0 : Num)"], seq([rw([thm("length_drop")]), na])),
      sh(
        "sd_scan_nul(\{tail_tm}) == LENGTH(\{c})-1-(p0 : Num)",
        seq([
          @tactics.thenl(
            @class.asm_cases_tac(tm("sd_scan_nul(\{tail_tm}) < LENGTH(\{c})-1-(p0 : Num)")),
            @list.List([
              seq([
                sh("sd_scan_nul(\{tail_tm}) < LENGTH(\{tail_tm})", na),
                sh("EL(sd_scan_nul(\{tail_tm}),\{tail_tm}) == word(0)", seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])),
                sd_fact("el_take", ["drop((p0 : Num),APPEND(\{c},(z : \{bs})))", "LENGTH(APPEND(\{c},(z : \{bs})))-(p0 : Num)", "sd_scan_nul(\{tail_tm})"], seq([rw([thm("length_drop")]), na])),
                sd_fact("el_drop", ["APPEND(\{c},(z : \{bs}))", "(p0 : Num)", "sd_scan_nul(\{tail_tm})"], na),
                sh("(p0 : Num)+sd_scan_nul(\{tail_tm}) < LENGTH(\{c})", na),
                sh("EL((p0 : Num)+sd_scan_nul(\{tail_tm}),\{c}) == word(0)", seq([@tactics.undisch_tac(tm("EL(sd_scan_nul(\{tail_tm}),\{tail_tm}) == word(0)")), arw([l("EL_APPEND")])])),
                sh("!(zbyte(\{c},(p0 : Num)+sd_scan_nul(\{tail_tm})) == 0)", seq([@tactics.first_assum(@tactics.match_mp_tac), na])),
                @tactics.undisch_tac(tm("!(zbyte(\{c},(p0 : Num)+sd_scan_nul(\{tail_tm})) == 0)")),
                arw([thm("zbyte"), w("VAL_WORD_0")]),
              ]),
              seq([
                @tactics.thenl(
                  @class.asm_cases_tac(tm("LENGTH(\{c})-1-(p0 : Num) < sd_scan_nul(\{tail_tm})")),
                  @list.List([
                    seq([
                      sh("!(EL(LENGTH(\{c})-1-(p0 : Num),\{tail_tm}) == word(0))", seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])),
                      sd_fact("el_take", ["drop((p0 : Num),APPEND(\{c},(z : \{bs})))", "LENGTH(APPEND(\{c},(z : \{bs})))-(p0 : Num)", "LENGTH(\{c})-1-(p0 : Num)"], seq([rw([thm("length_drop")]), na])),
                      sd_fact("el_drop", ["APPEND(\{c},(z : \{bs}))", "(p0 : Num)", "LENGTH(\{c})-1-(p0 : Num)"], na),
                      sh("(p0 : Num)+(LENGTH(\{c})-1-p0) == LENGTH(c)-1 && LENGTH(c)-1 < LENGTH(c)", na),
                      @logic.split_conjs(),
                      sh("EL(LENGTH(\{c})-1,\{c}) == word(0)", seq([@tactics.undisch_tac(tm("zbyte(\{c},LENGTH(\{c})-1) == 0")), rw([thm("zbyte"), @equal.gsym(w("VAL_EQ")), w("VAL_WORD_0")])])),
                      @tactics.undisch_tac(tm("!(EL(LENGTH(\{c})-1-(p0 : Num),\{tail_tm}) == word(0))")),
                      arw([l("EL_APPEND")]),
                    ]),
                    na,
                  ]),
                ),
              ]),
            ]),
          ),
        ]),
      ),
      sh("sd_scan_nul(\{tail_tm}) < LENGTH(APPEND(\{c},(z : \{bs})))-(p0 : Num)", na),
      @tactics.pop_assum(u1 => @tactics.pop_assum(u2 => rw([u1, u2]))),
      na,
    ]),
  )
  let _ = lemma(
    "sd_gzip_hdr_eof_invalid",
    "∀ xs : \{bs}, ∀ c : \{bs}, ∀ ph : Word[32], ∀ flg : Word[32], " +
    "sd_gzip_hdr_inv(xs,c,ph,flg) && !(ph == word(2)) → gzip_parse_header(c,0) == Invalid",
    seq([
      gen,
      rw([thm("sd_gzip_hdr_inv")]),
      @tactics.thenl(
        @tactics.disch_then(@tactics.strip_assume_tac),
        @list.List([
          // Phase 15: LENGTH(c) <= 9 < 10
          seq([
            @tactics.match_mp_tac(thm("sd_gzip_fixed_zero_invalid")),
            rw([thm("gzip_fixed"), a("ADD_CLAUSES")]),
            sh("!(10 <= LENGTH(\{c}))", na),
            arw([]),
          ]),
          // Phase 16: gzip_flag(c,0,4) && LENGTH(c) <= 11 < 12
          seq([
            @tactics.match_mp_tac(thm("sd_gzip_fixed_zero_invalid")),
            rw([thm("gzip_fixed"), a("ADD_CLAUSES")]),
            sh("!(12 <= LENGTH(\{c}))", na),
            arw([@class.thm("COND_ID")]),
            @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([@class.thm("COND_ID")])])),
          ]),
          // Phase 17: gzip_flag(c,0,4) && 12+gzip_le16(c,10) == LENGTH(c)+rem17 && 1 <= rem17
          seq([
            @tactics.match_mp_tac(thm("sd_gzip_fixed_zero_invalid")),
            rw([thm("gzip_fixed"), a("ADD_CLAUSES")]),
            sh("!(12+gzip_le16(\{c},10) <= LENGTH(c))", na),
            arw([@class.thm("COND_ID")]),
            @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([@class.thm("COND_ID")])])),
          ]),
          // Phase 18: gzip_flag(c,0,8), gzip_fixed(c,0) == p0, no NUL in [p0, LENGTH(c))
          seq([
            @tactics.match_mp_tac(thm("sd_gzip_name_zero_invalid")),
            sh("gzip_fixed(\{c},0) == (p0 : Num)", seq([@tactics.first_assum(u => if @basics.is_forall(@kernel.concl(u)) && @logic.head_name(@equal.lhs(@basics.strip_forall(@kernel.concl(u)).1)) == "gzip_fixed" { @tactics.mp_tac(@bool.ispec(tm("(NIL : \{bs})"), u)) } else { @tactics.no_tac }), rw([l("APPEND_NIL")]), @tactics.disch_then(t => @tactics.accept_tac(t))])),
            sh("!((p0 : Num) == 0)", na),
            sd_fact("sd_gzip_nul_none", [c, "(p0 : Num)"], arw([])),
            arw([thm("gzip_name"), thm("gzip_string")]),
          ]),
          // Phase 19: gzip_flag(c,0,16), gzip_name(c,0) == p0, no NUL in [p0, LENGTH(c))
          seq([
            @tactics.match_mp_tac(thm("sd_gzip_comment_zero_invalid")),
            sh("gzip_name(\{c},0) == (p0 : Num)", seq([@tactics.first_assum(u => if @basics.is_forall(@kernel.concl(u)) && @logic.head_name(@equal.lhs(@basics.strip_forall(@kernel.concl(u)).1)) == "gzip_name" { @tactics.mp_tac(@bool.ispec(tm("(NIL : \{bs})"), u)) } else { @tactics.no_tac }), rw([l("APPEND_NIL")]), @tactics.disch_then(t => @tactics.accept_tac(t))])),
            sh("!((p0 : Num) == 0)", na),
            sd_fact("sd_gzip_nul_none", [c, "(p0 : Num)"], arw([])),
            arw([thm("gzip_comment"), thm("gzip_string")]),
          ]),
          // Phase 20: gzip_flag(c,0,2), gzip_comment(c,0) == s0, LENGTH(c) <= s0+1 < s0+2
          seq([
            sh("gzip_comment(\{c},0) == (s0 : Num)", seq([@tactics.first_assum(u => if @basics.is_forall(@kernel.concl(u)) && @logic.head_name(@equal.lhs(@basics.strip_forall(@kernel.concl(u)).1)) == "gzip_comment" { @tactics.mp_tac(@bool.ispec(tm("(NIL : \{bs})"), u)) } else { @tactics.no_tac }), rw([l("APPEND_NIL")]), @tactics.disch_then(t => @tactics.accept_tac(t))])),
            sh("!((s0 : Num) == 0) && !(s0+2 <= s0+sd_at(\{xs},124)) && s0-0 == s0", na),
            @logic.split_conjs(),
            arw([thm("gzip_parse_header"), thm("gzip_checked"), thm("gzip_count")]),
          ]),
          // Phase 2: impossible since !(ph == word(2))
          seq([@tactics.undisch_tac(tm("!(\{ph} == word(2))")), arw([])]),
        ]),
      ),
    ]),
  )

  // 1. Unified Gzip trailer transition (shared by phase 22 and post-raw code == 0)
  let trl_out = "sd_trailer_gzip_out(\{xs},\{chunk},word(0),\{clen},sd_eof_w(\{last}))"
  let y_out = "(y_out : \{bs})"
  let trl_new = "APPEND(\{trl},take(\{kv},drop(sd_at(\{xs},0),\{chunk})))"
  let trl_pair = "sd_le_shift(\{trl_new},0,word(0),word(0))"
  let xs_g0 = "sd_write(\{xs},0,word(LENGTH(\{chunk})))"
  let xs_g1 = "sd_write(\{xs_g0},124,word(LENGTH(\{trl})+\{kv}))"
  let xs_g2 = "sd_write(\{xs_g1},128,FST(\{trl_pair}))"
  let xs_g3 = "sd_write(\{xs_g2},132,SND(\{trl_pair}))"
  let xs_g4 = "sd_write(\{xs_g3},12,word(22))"
  let xs_g5 = "sd_write(\{xs_g4},32,word(1))"
  let _ = lemma(
    "sd_gzip_trl_preserves",
    "∀ n : Num, ∀ c : \{bs}, ∀ out : \{bs}, ∀ y_out : \{bs}, ∀ cs : \{sd_queue}, ∀ last : Bool, " +
    "∀ xs : \{bs}, ∀ x_pre : \{bs}, ∀ hdr : \{bs}, ∀ raw : \{bs}, ∀ trl : \{bs}, " +
    "40960 <= LENGTH(xs) && sd_common(xs) && sd_private(xs) && " +
    "sd_at(xs,0) <= LENGTH(\{chunk}) && LENGTH(\{chunk}) < 2147483648 && " +
    "sd_at(xs,24) == 2 && sd_at(xs,36) == val(crc32(APPEND(out,y_out))) && " +
    "word(sd_at(xs,40)) == (word(LENGTH(APPEND(out,y_out))) : Word[32]) && " +
    "sd_at(xs,124) == LENGTH(trl) && LENGTH(trl) <= 7 && " +
    "sd_at(xs,128) == val(FST(sd_le_shift(trl,0,word(0),word(0)))) && " +
    "sd_at(xs,132) == val(SND(sd_le_shift(trl,0,word(0),word(0)))) && " +
    "x_pre == take(sd_at(xs,0),\{chunk}) && APPEND(c,x_pre) == APPEND(hdr,APPEND(raw,trl)) && " +
    "(∀ z : \{bs}, gzip_parse_header(APPEND(hdr,z),0) == Ok(NIL,LENGTH(hdr))) && " +
    "(∀ z : \{bs}, ∀ cap : Num, spec_flate_win_into(NIL,32768,APPEND(raw,z),LENGTH(APPEND(out,y_out))+cap) == Ok(APPEND(out,y_out),LENGTH(raw))) && " +
    "sd_legal(cs,last) && \{base}+4 < n → " +
    "sd_gzip_step_post(n,c,out,cs,val(FST(\{trl_out})),SND(\{trl_out}),take(sd_at(SND(\{trl_out}),0),\{chunk}),y_out)",
    seq([
      gen,
      @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
      sd_fact("zval", ["LENGTH(\{chunk})"], na),
      rw([thm("sd_trailer_gzip_out"), w("VAL_WORD_0"), a("ADD_CLAUSES")]),
      arw([]),
      intro_min("8-LENGTH(\{trl})", "LENGTH(\{chunk})-sd_at(\{xs},0)"),
      sd_fact("length_take", ["drop(sd_at(\{xs},0),\{chunk})", kv], seq([rw([thm("length_drop")]), na])),
      sh(
        "sd_le_shift(take(\{kv},drop(sd_at(\{xs},0),\{chunk})),LENGTH(\{trl}),word(val(FST(sd_le_shift(\{trl},0,word(0),word(0))))),word(val(SND(sd_le_shift(\{trl},0,word(0),word(0)))))) == \{trl_pair}",
        rw([w("WORD_VAL"), thm("sd_le_shift_append"), a("ADD_CLAUSES")]),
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
          // Branch A: LENGTH(trl) + k < 8 (starve or EOF truncate)
          seq([
            sh("sd_at(\{xs},0)+\{kv} == LENGTH(\{chunk})", seq([sh("\{kv} == LENGTH(\{chunk})-sd_at(\{xs},0)", seq([@tactics.first_assum(@tactics.match_mp_tac), na])), na])),
            rw([@pair.thm("FST"), @pair.thm("SND")]),
            @tactics.thenl(
              @class.asm_cases_tac(tm(last)),
              @list.List([
                // A1: EOF truncation -> -1
                seq([
                  arw([thm("sd_eof_w")]),
                  wred,
                  rw([]),
                  wred,
                  sd_fact("sd_queue_eof_nil", [cs, last], arw([])),
                  sh(
                    "sd_at(sd_write(sd_write(\{xs_g3},12,word(11)),32,word(4294967295)),0) == LENGTH(\{chunk})",
                    seq([sd_writes_tac(), arw([])]),
                  ),
                  arw([thm("sd_gzip_step_post"), thm("sd_take_all")]),
                  @tactics.disj1_tac,
                  @tactics.thenl(
                    @tactics.conj_tac,
                    @list.List([
                      seq([@tactics.mp_tac(at("sd_queue_suffix", [cs, "LENGTH(\{chunk})"])), arw([thm("sd_take_all")])]),
                      seq([
                        rw([thm("sd_gzip_final"), arith("!(4294967295 == 0)")]),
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
                        arw([]),
                        @tactics.match_mp_tac(thm("gzip_stream_trunc")),
                        arw([l("LENGTH_APPEND")]),
                        na,
                      ]),
                    ]),
                  ),
                ]),
                // A2: starve -> rc = 1, phase 22
                seq([
                  arw([thm("sd_eof_w")]),
                  wred,
                  rw([]),
                  wred,
                  sd_fact("sd_queue_starve_lt", [cs, last], arw([])),
                  sd_fact("zval", ["LENGTH(\{trl})+\{kv}"], na),
                  sh(
                    "sd_common(\{xs_g5}) && sd_private(\{xs_g5})",
                    seq([
                      sd_fact("sd_common_private_write", [xs, "0", word("word(LENGTH(\{chunk}))")], na),
                      sd_fact("sd_write_len", [xs, "0", word("word(LENGTH(\{chunk}))")], na),
                      sd_fact("sd_write_other32", [xs, "0", word("word(LENGTH(\{chunk}))"), "24"], na),
                      sd_fact("sd_common_private_write", [xs_g0, "124", word("word(LENGTH(\{trl})+\{kv})")], na),
                      sd_fact("sd_write_len", [xs_g0, "124", word("word(LENGTH(\{trl})+\{kv})")], na),
                      sd_fact("sd_write_other32", [xs_g0, "124", word("word(LENGTH(\{trl})+\{kv})"), "24"], na),
                      sd_fact("sd_common_private_write", [xs_g1, "128", "FST(\{trl_pair})"], na),
                      sd_fact("sd_write_len", [xs_g1, "128", "FST(\{trl_pair})"], na),
                      sd_fact("sd_write_other32", [xs_g1, "128", "FST(\{trl_pair})", "24"], na),
                      sd_fact("sd_common_private_write", [xs_g2, "132", "SND(\{trl_pair})"], na),
                      sd_fact("sd_write_len", [xs_g2, "132", "SND(\{trl_pair})"], na),
                      sd_fact("sd_write_other32", [xs_g2, "132", "SND(\{trl_pair})", "24"], na),
                      sd_fact("sd_common_private_write12", [xs_g3, word("word(22)")], seq([wred, ana])),
                      sd_fact("sd_write_len", [xs_g3, "12", word("word(22)")], na),
                      sd_fact("sd_write_other32", [xs_g3, "12", word("word(22)"), "24"], na),
                      sd_fact("sd_common_private_write", [xs_g4, "32", word("word(1)")], na),
                      arw([]),
                    ]),
                  ),
                  @logic.split_conjs(),
                  sh(
                    "LENGTH(\{xs_g5}) == LENGTH(\{xs}) && sd_at(\{xs_g5},0) == LENGTH(\{chunk}) && " +
                    "sd_at(\{xs_g5},12) == 22 && sd_at(\{xs_g5},24) == 2 && sd_at(\{xs_g5},32) == 1 && " +
                    "sd_at(\{xs_g5},36) == val(crc32(APPEND(\{out},\{y_out}))) && sd_at(\{xs_g5},40) == sd_at(xs,40) && " +
                    "sd_at(\{xs_g5},124) == LENGTH(\{trl})+\{kv} && sd_at(\{xs_g5},128) == val(FST(\{trl_pair})) && " +
                    "sd_at(\{xs_g5},132) == val(SND(\{trl_pair}))",
                    seq([sd_writes_tac(), arw([@words.word_reduce_conv(tm("val((word(22) : Word[32]))")), w("VAL_WORD_1")])]),
                  ),
                  @logic.split_conjs(),
                  sh(
                    "sd_valid(\{xs_g5})",
                    seq([rw([thm("sd_valid")]), arw([]), calc, rw([]), na]),
                  ),
                  arw([thm("sd_gzip_step_post"), thm("sd_take_all")]),
                  @tactics.disj2_tac,
                  @tactics.thenl(
                    @tactics.conj_tac,
                    @list.List([
                      rw([arith("!(1 == 2)"), thm("sd_queue_input")]),
                      seq([
                        rw([arith("!(1 == 2)"), thm("sd_gzip_live_n")]),
                        @tactics.disj2_tac,
                        @tactics.disj2_tac,
                        arw([]),
                        sd_witness([hdr, raw, trl_new]),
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
          // Branch B: LENGTH(trl) + k == 8 -> Ok (0) or ChecksumMismatch (-7)
          seq([
            sh("LENGTH(\{trl_new}) == 8", seq([rw([l("LENGTH_APPEND")]), na])),
            sd_fact("sd_le_shift_len8", [trl_new], arw([])),
            sh(
              "sd_at(sd_write(\{xs},0,word(sd_at(xs,0)+\{kv})),36) == val(crc32(APPEND(\{out},\{y_out}))) && " +
              "sd_at(sd_write(\{xs},0,word(sd_at(xs,0)+\{kv})),40) == sd_at(xs,40)",
              seq([sd_writes_tac(), arw([])]),
            ),
            @logic.split_conjs(),
            sd_fact("zval", ["sd_at(\{xs},0)+\{kv}"], na),
            rw([@pair.thm("FST"), @pair.thm("SND")]),
            arw([w("WORD_VAL")]),
            sh(
              "APPEND(\{c},APPEND(\{x_pre},take(\{kv},drop(sd_at(\{xs},0),\{chunk})))) == APPEND(\{hdr},APPEND(\{raw},\{trl_new}))",
              seq([
                rw([@equal.gsym(l("APPEND_ASSOC"))]),
                @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("APPEND(\{c},\{x_pre}) == APPEND(\{hdr},APPEND(\{raw},\{trl}))")) { rw([u, l("APPEND_ASSOC")]) } else { @tactics.no_tac }),
              ]),
            ),
            sh(
              "∀ z : \{bs}, ∀ cap : Num, spec_gzip_member_into(APPEND(APPEND(\{hdr},APPEND(\{raw},\{trl_new})),z),LENGTH(APPEND(\{out},\{y_out}))+cap) == (if crc32(APPEND(out,y_out)) == gzip_le32(\{trl_new},0) && word(LENGTH(APPEND(out,y_out))) == gzip_le32(\{trl_new},4) { Ok(APPEND(out,y_out),LENGTH(hdr)+LENGTH(raw)+8) } else { ChecksumMismatch })",
              seq([@tactics.match_mp_tac(thm("gzip_stream_ok")), arw([])]),
            ),
            sh(
              "LENGTH(APPEND(\{hdr},APPEND(\{raw},\{trl_new}))) == LENGTH(\{hdr})+LENGTH(\{raw})+8",
              seq([arw([l("LENGTH_APPEND")]), na]),
            ),
            @tactics.thenl(
              @class.asm_cases_tac(tm("crc32(APPEND(\{out},\{y_out})) == gzip_le32(\{trl_new},0) && word(LENGTH(APPEND(out,y_out))) == gzip_le32(\{trl_new},4)")),
              @list.List([
                // B1: checksum + ISIZE match -> rc = 0
                seq([
                  arw([]),
                  wred,
                  sh(
                    "sd_at(sd_write(sd_write(sd_write(\{xs},0,word(sd_at(xs,0)+\{kv})),12,word(10)),32,word(0)),0) == sd_at(xs,0)+k",
                    seq([sd_writes_tac(), arw([])]),
                  ),
                  sh("LENGTH(APPEND(\{x_pre},take(\{kv},drop(sd_at(\{xs},0),\{chunk})))) == sd_at(xs,0)+k", seq([sd_fact("length_take", [chunk, "sd_at(\{xs},0)"], na), rw([l("LENGTH_APPEND")]), arw([])])),
                  @tactics.first_x_assum(u => if @basics.aconv(@kernel.concl(u), tm("\{x_pre} == take(sd_at(\{xs},0),\{chunk})")) { @tactics.assume_tac(@equal.sym(u)) } else { @tactics.no_tac }),
                  arw([thm("sd_gzip_step_post")]),
                  @tactics.disj1_tac,
                  @tactics.thenl(
                    @tactics.conj_tac,
                    @list.List([
                      seq([@tactics.mp_tac(at("sd_queue_suffix", [cs, "sd_at(\{xs},0)+\{kv}"])), arw([])]),
                      seq([rw([thm("sd_gzip_final")]), @tactics.disj1_tac, arw([])]),
                    ]),
                  ),
                ]),
                // B2: mismatch -> rc = -7 (4294967289)
                seq([
                  arw([]),
                  wred,
                  sh(
                    "sd_at(sd_write(sd_write(sd_write(\{xs},0,word(sd_at(xs,0)+\{kv})),12,word(11)),32,word(4294967289)),0) == sd_at(xs,0)+k",
                    seq([sd_writes_tac(), arw([])]),
                  ),
                  sh("LENGTH(APPEND(\{x_pre},take(\{kv},drop(sd_at(\{xs},0),\{chunk})))) == sd_at(xs,0)+k", seq([sd_fact("length_take", [chunk, "sd_at(\{xs},0)"], na), rw([l("LENGTH_APPEND")]), arw([])])),
                  @tactics.first_x_assum(u => if @basics.aconv(@kernel.concl(u), tm("\{x_pre} == take(sd_at(\{xs},0),\{chunk})")) { @tactics.assume_tac(@equal.sym(u)) } else { @tactics.no_tac }),
                  arw([thm("sd_gzip_step_post")]),
                  @tactics.disj1_tac,
                  @tactics.thenl(
                    @tactics.conj_tac,
                    @list.List([
                      seq([@tactics.mp_tac(at("sd_queue_suffix", [cs, "sd_at(\{xs},0)+\{kv}"])), arw([])]),
                      seq([rw([thm("sd_gzip_final")]), @tactics.disj2_tac, @tactics.disj2_tac, arw([])]),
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

  // 2. Unified Gzip post-raw_body transition (shared by Header->Body and Body->Body)
  let mid = "(mid : \{bs})"
  let pre = word("pre")
  let code = word("code")
  let post_out = "sd_gzip_post_raw(\{mid},\{pre},\{y},\{chunk},word(0),\{clen},sd_eof_w(\{last}),\{code})"
  let mid0 = "sd_write(\{mid},0,word_add(\{pre},word(sd_at(\{mid},0))))"
  let g_xsc = "(if \{y} == NIL { \{mid0} } else { sd_write(\{mid0},36,crc32_public(word(sd_at(\{mid0},36)),\{y})) })"
  let xsc_v = "(xsc : \{bs})"
  let g_xst = "sd_write(sd_write(sd_write(sd_write(\{xsc_v},124,word(0)),128,word(0)),132,word(0)),12,word(22))"
  let _ = lemma(
    "sd_gzip_post_raw_preserves",
    "∀ n : Num, ∀ c : \{bs}, ∀ out : \{bs}, ∀ cs : \{sd_queue}, ∀ last : Bool, ∀ size : Num, " +
    "∀ xs_in : \{bs}, ∀ mid : \{bs}, ∀ pre : Word[32], ∀ x_pre : \{bs}, ∀ x_raw : \{bs}, ∀ y : \{bs}, ∀ code : Word[32], " +
    "∀ hdr : \{bs}, ∀ raw : \{bs}, ∀ v : StreamDecState, " +
    "40960 <= LENGTH(xs_in) && sd_at(xs_in,24) == 2 && sd_at(xs_in,36) == val(crc32(out)) && " +
    "word(sd_at(xs_in,40)) == (word(LENGTH(out)) : Word[32]) && sd_at(xs_in,44) == 32768 && " +
    "val(pre) <= LENGTH(\{chunk}) && LENGTH(\{chunk}) < 2147483648 && x_pre == take(val(pre),\{chunk}) && " +
    "APPEND(c,x_pre) == APPEND(hdr,raw) && (∀ z : \{bs}, gzip_parse_header(APPEND(hdr,z),0) == Ok(NIL,LENGTH(hdr))) && " +
    "dec_trace_win(NIL,32768,raw,out,v) && sd_legal(cs,last) && 0 < size && \{base}+5 < n && " +
    "sd_raw_answer(sd_rep,xs_in,v,drop(val(pre),\{chunk}),size,last,val(code),mid,x_raw,y) && " +
    "(∀ t : StreamDecState, dec_step(v,drop(val(pre),\{chunk}),size,last,val(code),x_raw,y,t) && (val(code) == 1 || val(code) == 2) → " +
    "  APPEND(APPEND(x_pre,x_raw),stream_flat(stream_queue(cs,val(code) == 2,LENGTH(APPEND(x_pre,x_raw))))) == stream_flat(cs) && " +
    "  dec_rank(t,stream_queue(cs,val(code) == 2,LENGTH(APPEND(x_pre,x_raw))))+6 < n) → " +
    "sd_gzip_step_post(n,c,out,cs,val(FST(\{post_out})),SND(\{post_out}),take(sd_at(SND(\{post_out}),0),\{chunk}),y)",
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
      sh(
        "LENGTH(\{x_pre}) == val(\{pre}) && LENGTH(\{x_raw}) <= LENGTH(\{chunk})-val(pre) && " +
        "LENGTH(APPEND(\{x_pre},\{x_raw})) == val(pre)+LENGTH(x_raw) && val(pre)+LENGTH(x_raw) <= LENGTH(\{chunk})",
        seq([
          sd_fact("length_take", [chunk, "val(\{pre})"], na),
          @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("length_drop")]))),
          rw([l("LENGTH_APPEND")]),
          arw([]),
          na,
        ]),
      ),
      @logic.split_conjs(),
      sh(
        "take(val(\{pre})+LENGTH(\{x_raw}),\{chunk}) == APPEND(\{x_pre},\{x_raw})",
        seq([
          rw([@equal.gsym(thm("sd_take_add"))]),
          @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("\{x_pre} == take(val(\{pre}),\{chunk})")) { rw([@equal.gsym(u)]) } else { @tactics.no_tac }),
          @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("\{x_raw} == take(LENGTH(\{x_raw}),drop(val(\{pre}),\{chunk}))")) { rw([@equal.gsym(u)]) } else { @tactics.no_tac }),
        ]),
      ),
      @tactics.first_x_assum(u => if @basics.aconv(@kernel.concl(u), tm("\{x_pre} == take(val(\{pre}),\{chunk})")) { @tactics.assume_tac(@equal.sym(u)) } else { @tactics.no_tac }),
      sd_fact("zval", ["LENGTH(\{x_raw})"], na),
      sd_fact("val_add_nowrap", [pre, word("word(LENGTH(\{x_raw}))")], na),
      sh("sd_common(\{mid}) && sd_private(\{mid})", seq([@tactics.undisch_tac(tm("sd_valid(\{mid})")), rw([thm("sd_valid")]), strip, arw([])])),
      @logic.split_conjs(),
      sh(
        "word(sd_at(\{mid},40)) == (word(LENGTH(APPEND(\{out},\{y}))) : Word[32])",
        seq([arw([]), @tactics.match_mp_tac(thm("sd_isize_update")), arw([])]),
      ),
      @tactics.first_x_assum(u => if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm("sd_at(\{mid},40)")) { @tactics.all_tac } else { @tactics.no_tac }),
      sh(
        "LENGTH(\{mid0}) == LENGTH(\{mid}) && sd_common(\{mid0}) && sd_private(\{mid0}) && " +
        "sd_at(\{mid0},0) == val(\{pre})+LENGTH(\{x_raw}) && sd_at(\{mid0},12) == sd_at(mid,12) && " +
        "sd_at(\{mid0},24) == 2 && sd_at(\{mid0},36) == val(crc32(\{out})) && sd_at(\{mid0},40) == sd_at(mid,40) && " +
        "sd_at(\{mid0},44) == 32768 && (sd_rep(\{mid},(t : StreamDecState)) → sd_rep(\{mid0},t))",
        seq([
          sd_fact("sd_common_private_write", [mid, "0", "word_add(\{pre},word(sd_at(\{mid},0)))"], ana),
          sd_writes_tac(),
          arw([]),
          strip,
          @tactics.match_mp_tac(thm("sd_rep_write_0_36")),
          ana,
        ]),
      ),
      @logic.split_conjs(),
      sh(
        "LENGTH(\{g_xsc}) == LENGTH(\{mid}) && sd_common(\{g_xsc}) && sd_private(\{g_xsc}) && " +
        "sd_at(\{g_xsc},0) == val(\{pre})+LENGTH(\{x_raw}) && sd_at(\{g_xsc},12) == sd_at(mid,12) && " +
        "sd_at(\{g_xsc},24) == 2 && sd_at(\{g_xsc},36) == val(crc32(APPEND(\{out},\{y}))) && " +
        "sd_at(\{g_xsc},40) == sd_at(mid,40) && sd_at(\{g_xsc},44) == 32768 && " +
        "(sd_rep(\{mid},(t : StreamDecState)) → sd_rep(\{g_xsc},t))",
        seq([
          @class.cond_cases_tac,
          @tactics.try_tac(@logic.solve(arw([l("APPEND_NIL")]))),
          @tactics.mp_tac(at("sd_common_private_write", [mid0, "36", "crc32_public(word(sd_at(\{mid0},36)),\{y})"])),
          @tactics.thenl(@tactics.ants_tac, @list.List([ana, @tactics.disch_then(u => rw([u]))])),
          sd_writes_tac(),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.try_tac(@logic.solve(arw([thm("sd_crc32_update")]))),
          strip,
          @tactics.match_mp_tac(thm("sd_rep_write_0_36")),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.try_tac(@logic.solve(ana)),
          @tactics.first_assum(@tactics.match_mp_tac),
          arw([]),
        ]),
      ),
      @logic.split_conjs(),
      sh("∃ xsc : \{bs}, \{g_xsc} == xsc", seq([@tactics.exists_tac(tm(g_xsc)), rw([])])),
      @tactics.first_x_assum(u => if @basics.is_exists(@kernel.concl(u)) { @tactics.strip_assume_tac(u) } else { @tactics.no_tac }),
      rw([thm("sd_gzip_post_raw")]),
      @tactics.first_x_assum(u => {
        if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.rhs(@kernel.concl(u)), tm(xsc_v)) {
          seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([u]))), rw([u])])
        } else {
          @tactics.no_tac
        }
      }),
      sd_fact("dec_trace_win_next", ["(NIL : \{bs})", "32768", raw, out, v, x_raw, y, "(t : StreamDecState)", "drop(val(\{pre}),\{chunk})", size, last, "val(\{code})"], arw([])),
      sh("APPEND(\{c},APPEND(\{x_pre},\{x_raw})) == APPEND(\{hdr},APPEND(\{raw},\{x_raw}))", arw([l("APPEND_ASSOC")])),
      @tactics.thenl(
        @class.asm_cases_tac(tm("\{code} == word(0)")),
        @list.List([
          // Case 1: code == 0 -> enter Gzip trailer (phase 22)
          seq([
            arw([]),
            sh("val(\{code}) == 0", arw([w("VAL_WORD_0")])),
            sh("dec_complete((t : StreamDecState))", seq([@tactics.first_x_assum(u => if @logic.head_name(@kernel.concl(u)) == "dec_step" { @tactics.mp_tac(@simp.rewrite_rule(ths([thm("dec_step")]))(u)) } else { @tactics.no_tac }), arw([arith("!(0 == 1) && !(0 == 2) && !(0 == 4294967295)")]), strip, arw([])])),
            sd_fact("dec_trace_win_complete", ["(NIL : \{bs})", "32768", "APPEND(\{raw},\{x_raw})", "APPEND(\{out},\{y})", "(t : StreamDecState)"], arw([])),
            sh(
              "sd_common(\{g_xst}) && sd_private(\{g_xst}) && LENGTH(\{g_xst}) == LENGTH(\{mid}) && " +
              "sd_at(\{g_xst},0) == val(\{pre})+LENGTH(\{x_raw}) && sd_at(\{g_xst},24) == 2 && " +
              "sd_at(\{g_xst},36) == val(crc32(APPEND(\{out},\{y}))) && sd_at(\{g_xst},40) == sd_at(mid,40) && " +
              "sd_at(\{g_xst},124) == 0 && sd_at(\{g_xst},128) == 0 && sd_at(\{g_xst},132) == 0",
              {
                let g1 = "sd_write(\{xsc_v},124,word(0))"
                let g2 = "sd_write(\{g1},128,word(0))"
                let g3 = "sd_write(\{g2},132,word(0))"
                seq([
                  sd_fact("sd_common_private_write", [xsc_v, "124", word("word(0)")], ana),
                  sd_fact("sd_write_len", [xsc_v, "124", word("word(0)")], na),
                  sd_fact("sd_write_other32", [xsc_v, "124", word("word(0)"), "24"], na),
                  sd_fact("sd_common_private_write", [g1, "128", word("word(0)")], ana),
                  sd_fact("sd_write_len", [g1, "128", word("word(0)")], na),
                  sd_fact("sd_write_other32", [g1, "128", word("word(0)"), "24"], na),
                  sd_fact("sd_common_private_write", [g2, "132", word("word(0)")], ana),
                  sd_fact("sd_write_len", [g2, "132", word("word(0)")], na),
                  sd_fact("sd_write_other32", [g2, "132", word("word(0)"), "24"], na),
                  sd_fact("sd_common_private_write12", [g3, word("word(22)")], seq([wred, ana])),
                  sd_writes_tac(),
                  arw([w("VAL_WORD_0")]),
                ])
              },
            ),
            @logic.split_conjs(),
            @tactics.match_mp_tac(thm("sd_gzip_trl_preserves")),
            sd_witness(["APPEND(\{x_pre},\{x_raw})", hdr, "APPEND(\{raw},\{x_raw})", "(NIL : \{bs})"]),
            arw([l("LENGTH"), l("APPEND_NIL"), thm("sd_le_shift"), @pair.thm("FST"), @pair.thm("SND"), w("VAL_WORD_0")]),
            na,
          ]),
          // Case 2: !(code == word(0)) -> return (code, xsc)
          seq([
            arw([@pair.thm("FST"), @pair.thm("SND"), thm("sd_gzip_step_post")]),
            @tactics.first_x_assum(u => if @basics.aconv(@kernel.concl(u), tm("\{x_raw} == take(LENGTH(\{x_raw}),drop(val(\{pre}),\{chunk}))")) { @tactics.assume_tac(@equal.sym(u)) } else { @tactics.no_tac }),
            sh("!(val(\{code}) == 0)", seq([@tactics.undisch_tac(tm("!(\{code} == word(0))")), rw([@equal.gsym(w("VAL_EQ")), w("VAL_WORD_0")])])),
            @tactics.first_assum(u => if @logic.head_name(@kernel.concl(u)) == "dec_step" { @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("dec_step")]))(u)) } else { @tactics.no_tac }),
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
                    @tactics.try_tac(@tactics.first_x_assum(u => if @basics.aconv(@kernel.concl(u), tm("\{x_raw} == drop(val(\{pre}),\{chunk})")) { @tactics.all_tac } else { @tactics.no_tac })),
                    sh("val(\{code}) == 1 || val(code) == 2", arw([])),
                    sh(
                      "APPEND(APPEND(\{x_pre},\{x_raw}),stream_flat(stream_queue(\{cs},val(\{code}) == 2,val(\{pre})+LENGTH(\{x_raw})))) == stream_flat(cs) && dec_rank((t : StreamDecState),stream_queue(cs,val(code) == 2,val(pre)+LENGTH(x_raw)))+6 < \{n}",
                      seq([
                        @tactics.first_assum(u => {
                          if @basics.is_forall(@kernel.concl(u)) {
                            let (vs, b) = @basics.strip_forall(@kernel.concl(u))
                            if vs.length() == 1 && @basics.is_imp(b) && @kernel.type_of(vs.to_array()[0]) == @kernel.type_of(tm("(t : StreamDecState)")) {
                              @tactics.mp_tac(@bool.ispec(tm("(t : StreamDecState)"), u))
                            } else {
                              @tactics.no_tac
                            }
                          } else {
                            @tactics.no_tac
                          }
                        }),
                        @tactics.thenl(
                          @tactics.ants_tac,
                          @list.List([
                            seq([
                              @tactics.conj_tac,
                              @tactics.try_tac(@logic.solve(@tactics.first_assum(h => @tactics.accept_tac(h)))),
                              arw([]),
                            ]),
                            arw([]),
                          ]),
                        ),
                      ]),
                    ),
                    @logic.split_conjs(),
                    @tactics.first_assum(u => {
                      if @basics.aconv(@kernel.concl(u), tm("val(\{code}) == 1")) || @basics.aconv(@kernel.concl(u), tm("val(\{code}) == 2")) {
                        seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([u]))), @tactics.assume_tac(u)])
                      } else {
                        @tactics.no_tac
                      }
                    }),
                    sh("sd_rep(\{xsc_v},(t : StreamDecState))", seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])),
                    sh("sd_valid(\{xsc_v}) && 2 <= sd_at(\{xsc_v},12) && sd_at(\{xsc_v},12) <= 9", seq([@tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("sd_rep(\{xsc_v},(t : StreamDecState))")) { @tactics.mp_tac(u) } else { @tactics.no_tac }), rw([thm("sd_rep")]), strip, arw([]), na])),
                    @logic.split_conjs(),
                    @tactics.disj2_tac,
                    @tactics.thenl(
                      @tactics.conj_tac,
                      @list.List([
                        arw([]),
                        @tactics.thenl(
                          @tactics.conj_tac,
                          @list.List([
                            arw([]),
                            seq([
                              rw([thm("sd_gzip_live_n")]),
                              @tactics.disj2_tac,
                              @tactics.disj1_tac,
                              arw([]),
                              sd_witness([hdr, "APPEND(\{raw},\{x_raw})", "(t : StreamDecState)"]),
                              arw([l("APPEND_ASSOC")]),
                            ]),
                          ]),
                        ),
                      ]),
                    ),
                  ]),
                )(g)
              }
            },
            // Subcase 3: val(code) == 0 -> impossible
            @tactics.try_tac(@logic.solve(contra_na)),
            // Subcase 4: val(code) == 4294967295 -> Invalid (-1)
            @tactics.disj1_tac,
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                seq([
                  @tactics.mp_tac(at("sd_queue_suffix", [cs, "val(\{pre})+LENGTH(\{x_raw})"])),
                  @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("take(val(\{pre})+LENGTH(\{x_raw}),\{chunk}) == APPEND(\{x_pre},\{x_raw})")) { rw([u]) } else { @tactics.no_tac }),
                  @tactics.disch_then(h => @tactics.accept_tac(h)),
                ]),
                seq([
                  rw([thm("sd_gzip_final")]),
                  @tactics.disj2_tac,
                  @tactics.disj1_tac,
                  sh(
                    "dec_reject((t : StreamDecState),stream_flat(stream_queue(\{cs},true,val(\{pre})+LENGTH(\{x_raw}))))",
                    seq([
                      @tactics.try_tac(@logic.solve(arw([]))),
                      sh("val(\{pre})+LENGTH(\{x_raw}) == LENGTH(\{chunk})", seq([arw([thm("length_drop")]), na])),
                      sd_fact("sd_queue_eof_nil", [cs, last], arw([])),
                      @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("val(\{pre})+LENGTH(\{x_raw}) == LENGTH(\{chunk})")) { rw([u]) } else { @tactics.no_tac }),
                      @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("stream_flat(stream_queue(\{cs},true,LENGTH(\{chunk}))) == NIL")) { rw([u]) } else { @tactics.no_tac }),
                      @tactics.first_assum(u => @tactics.accept_tac(u)),
                    ]),
                  ),
                  @tactics.try_tac(@tactics.first_x_assum(u => if @basics.aconv(@kernel.concl(u), tm("\{x_raw} == drop(val(\{pre}),\{chunk})")) { @tactics.all_tac } else { @tactics.no_tac })),
                  sd_fact(
                    "dec_trace_win_reject",
                    ["(NIL : \{bs})", "32768", "APPEND(\{raw},\{x_raw})", "APPEND(\{out},\{y})", "(t : StreamDecState)", "stream_flat(stream_queue(\{cs},true,val(\{pre})+LENGTH(\{x_raw})))"],
                    arw([]),
                  ),
                  arw([l("APPEND_ASSOC")]),
                  rw([@equal.gsym(l("APPEND_ASSOC"))]),
                  @tactics.match_mp_tac(thm("gzip_stream_reject")),
                  arw([l("APPEND_ASSOC")]),
                ]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )

  // 3. Phase 15 run specification (`sd_gh_15_run`)
  let bs_v = "(bs : \{bs})"
  let cnt_v = "(cnt : Num)"
  let pos_v = "(pos : Num)"
  let hcrc0 = "(hcrc0 : Num)"
  let r15 = "sd_gh_15_run(\{bs_v},\{cnt_v},\{pos_v},\{xs},\{flg})"
  let bad_h = "(cnt == 0 && !(val((h : Word[8])) == 31)) || (cnt == 1 && !(val(h) == 139)) || (cnt == 2 && !(val(h) == 8)) || (cnt == 3 && 32 <= val(h))"
  let xs_n = "(if \{cnt_v} == 3 { sd_write(\{xs},120,word_zx((h : Word[8]))) } else { \{xs} })"
  let flg_n = "(if \{cnt_v} == 3 { (word_zx((h : Word[8])) : Word[32]) } else { \{flg} })"
  let c_n = "APPEND(\{c},[(h : Word[8])])"
  let _ = lemma(
    "sd_gh_15_run_spec",
    "∀ bs : \{bs}, ∀ cnt : Num, ∀ pos : Num, ∀ xs : \{bs}, ∀ flg : Word[32], ∀ c : \{bs}, ∀ hcrc0 : Num, " +
    "sd_hdr_clean(xs) && sd_at(xs,24) == 2 && sd_at(xs,36) == 0 && sd_at(xs,44) == 32768 && " +
    "sd_at(xs,120) == val(flg) && sd_at(xs,128) <= 255 && sd_at(xs,136) == hcrc0 && val(flg) <= 31 && " +
    "LENGTH(c) == cnt && cnt+LENGTH(bs) <= 10 && sd_gzip_prefix10(c) && (4 <= LENGTH(c) → val(flg) == zbyte(c,3)) → " +
    "sd_hdr_clean(FST(SND(SND(SND(\{r15}))))) && LENGTH(FST(SND(SND(SND(\{r15}))))) == LENGTH(xs) && " +
    "sd_at(FST(SND(SND(SND(\{r15})))),24) == 2 && sd_at(FST(SND(SND(SND(\{r15})))),36) == 0 && " +
    "sd_at(FST(SND(SND(SND(\{r15})))),44) == 32768 && " +
    "sd_at(FST(SND(SND(SND(\{r15})))),120) == val(SND(SND(SND(SND(\{r15}))))) && " +
    "sd_at(FST(SND(SND(SND(\{r15})))),128) <= 255 && sd_at(FST(SND(SND(SND(\{r15})))),136) == hcrc0 && " +
    "val(SND(SND(SND(SND(\{r15}))))) <= 31 && " +
    "(FST(\{r15}) → pos < FST(SND(\{r15})) && FST(SND(\{r15})) <= pos+LENGTH(bs) && " +
    "  (∀ z : \{bs}, gzip_fixed(APPEND(APPEND(c,take(FST(SND(\{r15}))-pos,bs)),z),0) == 0)) && " +
    "(!FST(\{r15}) → FST(SND(\{r15})) == pos+LENGTH(bs) && FST(SND(SND(\{r15}))) == cnt+LENGTH(bs) && " +
    "  sd_gzip_prefix10(APPEND(c,bs)) && (4 <= LENGTH(APPEND(c,bs)) → val(SND(SND(SND(SND(\{r15}))))) == zbyte(APPEND(c,bs),3)))",
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        seq([
          gen,
          @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
          rw([thm("sd_gh_15_run"), @pair.thm("FST"), @pair.thm("SND"), l("LENGTH"), l("APPEND_NIL"), a("ADD_CLAUSES")]),
          arw([]),
        ]),
        seq([
          gen,
          @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
          sh("40960 <= LENGTH(\{xs})", seq([@tactics.first_assum(u => if @logic.head_name(@kernel.concl(u)) == "sd_hdr_clean" { @tactics.mp_tac(u) } else { @tactics.no_tac }), rw([thm("sd_hdr_clean")]), strip, arw([])])),
          rw([thm("sd_gh_15_run"), l("LENGTH")]),
          @tactics.thenl(
            @class.asm_cases_tac(tm(bad_h)),
            @list.List([
              // Bad head byte!
              seq([
                arw([@pair.thm("FST"), @pair.thm("SND")]),
                sh("SUC(\{pos_v})-pos == 1 && \{pos_v} < SUC(pos) && SUC(pos) <= pos+SUC(LENGTH((t : \{bs})))", na),
                @logic.split_conjs(),
                arw([arith("1 == SUC(0)"), @wasm.thm("take")]),
                strip,
                rw([thm("gzip_fixed"), a("ADD_CLAUSES")]),
                sh(
                  "zbyte(APPEND(APPEND(\{c},[(h : Word[8])]),(z : \{bs})),LENGTH(c)) == val(h)",
                  seq([
                    rw([thm("zbyte"), @equal.gsym(l("APPEND_ASSOC")), l("APPEND")]),
                    rw([l("EL_APPEND"), a("LT_REFL"), a("SUB_REFL"), l("EL"), l("HD")]),
                  ]),
                ),
                @tactics.first_x_assum(u => if @basics.aconv(@kernel.concl(u), tm(bad_h)) { @tactics.strip_assume_tac(u) } else { @tactics.no_tac }),
                // Each of the 4 bad byte cases: cnt = 0, 1, 2, 3
                @tactics.try_tac(@logic.solve(seq([sh("zbyte(APPEND(APPEND(\{c},[(h : Word[8])]),(z : \{bs})),0) == val(h)", seq([@tactics.undisch_tac(tm("zbyte(APPEND(APPEND(\{c},[(h : Word[8])]),(z : \{bs})),LENGTH(c)) == val(h)")), arw([])])), arw([@class.thm("COND_ID")]), @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([@class.thm("COND_ID")])]))]))),
                @tactics.try_tac(@logic.solve(seq([sh("zbyte(APPEND(APPEND(\{c},[(h : Word[8])]),(z : \{bs})),1) == val(h)", seq([@tactics.undisch_tac(tm("zbyte(APPEND(APPEND(\{c},[(h : Word[8])]),(z : \{bs})),LENGTH(c)) == val(h)")), arw([])])), arw([@class.thm("COND_ID")]), @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([@class.thm("COND_ID")])]))]))),
                @tactics.try_tac(@logic.solve(seq([sh("zbyte(APPEND(APPEND(\{c},[(h : Word[8])]),(z : \{bs})),2) == val(h)", seq([@tactics.undisch_tac(tm("zbyte(APPEND(APPEND(\{c},[(h : Word[8])]),(z : \{bs})),LENGTH(c)) == val(h)")), arw([])])), arw([@class.thm("COND_ID")]), @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([@class.thm("COND_ID")])]))]))),
                seq([sh("zbyte(APPEND(APPEND(\{c},[(h : Word[8])]),(z : \{bs})),3) == val(h) && !(val(h) < 32)", seq([@tactics.undisch_tac(tm("zbyte(APPEND(APPEND(\{c},[(h : Word[8])]),(z : \{bs})),LENGTH(c)) == val(h)")), arw([]), na])), @logic.split_conjs(), arw([@class.thm("COND_ID")]), @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([@class.thm("COND_ID")])]))]),
              ]),
              // Good head byte -> apply IH on t with c' = APPEND(c, [h])!
              seq([
                arw([]),
                sh(
                  "(cnt == 0 → val((h : Word[8])) == 31) && (cnt == 1 → val(h) == 139) && (cnt == 2 → val(h) == 8) && (cnt == 3 → val(h) < 32)",
                  seq([@tactics.undisch_tac(tm("!(\{bad_h})")), @int.arith_tac]),
                ),
                @logic.split_conjs(),
                sh(
                  "sd_hdr_clean(\{xs_n}) && LENGTH(\{xs_n}) == LENGTH(\{xs}) && sd_at(\{xs_n},24) == 2 && sd_at(\{xs_n},36) == 0 && sd_at(\{xs_n},44) == 32768 && sd_at(\{xs_n},120) == val(\{flg_n}) && sd_at(\{xs_n},128) <= 255 && sd_at(\{xs_n},136) == \{hcrc0} && val(\{flg_n}) <= 31",
                  seq([
                    @tactics.thenl(
                      @class.asm_cases_tac(tm("\{cnt_v} == 3")),
                      @list.List([
                        seq([
                          arw([]),
                          sh("val((h : Word[8])) < 32", seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])),
                          sd_fact("sd_hdr_clean_write", [xs, "120", "(word_zx((h : Word[8])) : Word[32])"], ana),
                          sd_writes_tac(),
                          arw([thm("sd_val_zx8")]),
                          na,
                        ]),
                        arw([]),
                      ]),
                    ),
                  ]),
                ),
                @logic.split_conjs(),
                sh(
                  "LENGTH(\{c_n}) == SUC(\{cnt_v}) && zbyte(\{c_n},cnt) == val((h : Word[8])) && (∀ j : Num, j < cnt → zbyte(\{c_n},j) == zbyte(\{c},j))",
                  seq([
                    rw([l("LENGTH_APPEND"), l("LENGTH"), thm("zbyte")]),
                    @tactics.repeat_tac(@tactics.conj_tac),
                    @tactics.try_tac(@logic.solve(na)),
                    @tactics.try_tac(@logic.solve(arw([l("EL_APPEND"), a("LT_REFL"), a("SUB_REFL"), l("EL"), l("HD")]))),
                    seq([strip, sh("(j : Num) < LENGTH(\{c})", na), arw([l("EL_APPEND")])]),
                  ]),
                ),
                @logic.split_conjs(),
                sh(
                  "sd_gzip_prefix10(\{c_n}) && (4 <= LENGTH(\{c_n}) → val(\{flg_n}) == zbyte(\{c_n},3))",
                  {
                    let p_arm = (idx : String) =>
                      seq([
                        strip,
                        @tactics.thenl(
                          @class.asm_cases_tac(tm("\{cnt_v} == \{idx}")),
                          @list.List([
                            seq([
                              @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("\{cnt_v} == \{idx}")) { rw([@equal.sym(u)]) } else { @tactics.no_tac }),
                              arw([]),
                              @tactics.first_assum(@tactics.match_mp_tac),
                              arw([]),
                            ]),
                            seq([
                              sh("\{idx} < \{cnt_v}", na),
                              sd_fact("zbyte_append_left", [c, "[(h : Word[8])]", idx], na),
                              arw([]),
                              @tactics.first_assum(@tactics.match_mp_tac),
                              na,
                            ]),
                          ]),
                        ),
                      ])
                    seq([
                      @tactics.first_x_assum(u => if @logic.head_name(@kernel.concl(u)) == "sd_gzip_prefix10" { @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("sd_gzip_prefix10")]))(u)) } else { @tactics.no_tac }),
                      rw([thm("sd_gzip_prefix10")]),
                      @tactics.thenl(
                        @tactics.conj_tac,
                        @list.List([
                          @tactics.thenl(
                            @tactics.conj_tac,
                            @list.List([
                              p_arm("0"),
                              @tactics.thenl(
                                @tactics.conj_tac,
                                @list.List([
                                  p_arm("1"),
                                  @tactics.thenl(
                                    @tactics.conj_tac,
                                    @list.List([p_arm("2"), p_arm("3")]),
                                  ),
                                ]),
                              ),
                            ]),
                          ),
                          seq([
                            strip,
                            @tactics.thenl(
                              @class.asm_cases_tac(tm("\{cnt_v} == 3")),
                              @list.List([
                                seq([
                                  @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("\{cnt_v} == 3")) { rw([@equal.sym(u)]) } else { @tactics.no_tac }),
                                  arw([thm("sd_val_zx8")]),
                                ]),
                                seq([
                                  sh("3 < \{cnt_v} && 4 <= LENGTH(\{c})", na),
                                  @logic.split_conjs(),
                                  sd_fact("zbyte_append_left", [c, "[(h : Word[8])]", "3"], na),
                                  arw([]),
                                  @tactics.first_assum(@tactics.match_mp_tac),
                                  arw([]),
                                ]),
                              ]),
                            ),
                          ]),
                        ]),
                      ),
                    ])
                  },
                ),
                @logic.split_conjs(),
                // Invoke IH!
                @tactics.first_x_assum(ih => {
                  if @basics.strip_forall(@kernel.concl(ih)).0.length() == 6 {
                    @tactics.mp_tac(
                      @bool.ispecl(
                        @list.List([
                          tm("SUC(\{cnt_v})"),
                          tm("SUC(\{pos_v})"),
                          tm(xs_n),
                          tm(flg_n),
                          tm(c_n),
                          tm(hcrc0),
                        ]),
                        ih,
                      ),
                    )
                  } else {
                    @tactics.no_tac
                  }
                }),
                @tactics.thenl(
                  @tactics.ants_tac,
                  @list.List([
                    seq([sh("LENGTH(CONS((h : Word[8]),(t : \{bs}))) == SUC(LENGTH(t))", rw([l("LENGTH")])), arw([]), na]),
                    seq([
                      @tactics.disch_then(@tactics.strip_assume_tac),
                      arw([]),
                      @tactics.thenl(
                        @tactics.conj_tac,
                        @list.List([
                          seq([
                            strip,
                            @tactics.first_x_assum(u => if @basics.is_imp(@kernel.concl(u)) && @logic.head_name(@basics.dest_imp(@kernel.concl(u)).0) == "FST" { @tactics.mp_tac(u) } else { @tactics.no_tac }),
                            arw([]),
                            @tactics.disch_then(@tactics.strip_assume_tac),
                            @tactics.try_tac(@logic.solve(na)),
                            sh(
                              "APPEND(\{c},take(FST(SND(sd_gh_15_run((t : \{bs}),SUC(\{cnt_v}),SUC(\{pos_v}),\{xs_n},\{flg_n})))-\{pos_v},CONS((h : Word[8]),t))) == APPEND(\{c_n},take(FST(SND(sd_gh_15_run(t,SUC(cnt),SUC(pos),\{xs_n},\{flg_n})))-SUC(pos),t))",
                              seq([
                                sh("FST(SND(sd_gh_15_run((t : \{bs}),SUC(\{cnt_v}),SUC(\{pos_v}),\{xs_n},\{flg_n})))-\{pos_v} == SUC(FST(SND(sd_gh_15_run(t,SUC(cnt),SUC(pos),\{xs_n},\{flg_n})))-SUC(pos))", na),
                                arw([@wasm.thm("take"), @equal.gsym(l("APPEND_ASSOC")), l("APPEND")]),
                              ]),
                            ),
                            arw([]),
                          ]),
                          seq([
                            strip,
                            @tactics.first_x_assum(u => if @basics.is_imp(@kernel.concl(u)) && @logic.head_name(@basics.dest_imp(@kernel.concl(u)).0) == "~" { @tactics.mp_tac(u) } else { @tactics.no_tac }),
                            arw([@equal.gsym(l("APPEND_ASSOC")), l("APPEND")]),
                            strip,
                            arw([]),
                            na,
                          ]),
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
  )

  // 4. `sd_gzip_next` transition lemmas (15/17/18/19 -> 16/18/19/20/2)
  let _ = lemma(
    "sd_gh_next_from_19",
    "∀ xs : \{bs}, ∀ c : \{bs}, ∀ flg : Word[32], " +
    "10 <= LENGTH(c) && sd_at(xs,124) == 0 && sd_at(xs,128) <= 255 && val(flg) == zbyte(c,3) && val(flg) <= 31 && " +
    "(∀ z : \{bs}, gzip_comment(APPEND(c,z),0) == LENGTH(c)) → " +
    "sd_gzip_hdr_inv(xs,c,sd_gzip_next(flg,word(19)),flg)",
    seq([
      strip,
      rw([thm("sd_gzip_next")]),
      wred,
      rw([]),
      sd_fact("sd_gzip_flag_word", [c, "(NIL : \{bs})", flg, "2"], na),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([l("APPEND_NIL")]))),
      @tactics.thenl(
        @class.asm_cases_tac(tm("gzip_flag(\{c},0,2)")),
        @list.List([
          seq([
            arw([]),
            rw([thm("sd_gzip_hdr_inv")]),
            @tactics.disj2_tac,
            @tactics.disj2_tac,
            @tactics.disj2_tac,
            @tactics.disj2_tac,
            @tactics.disj2_tac,
            @tactics.disj1_tac,
            arw([arith("0 <= 1")]),
            sd_witness(["LENGTH(\{c})"]),
            arw([a("ADD_CLAUSES"), arith("!(0 == 1)")]),
          ]),
          seq([
            arw([]),
            rw([thm("sd_gzip_hdr_inv")]),
            @tactics.disj2_tac,
            @tactics.disj2_tac,
            @tactics.disj2_tac,
            @tactics.disj2_tac,
            @tactics.disj2_tac,
            @tactics.disj2_tac,
            arw([]),
            strip,
            sd_fact("sd_gzip_flag_self", [c, "(z : \{bs})", "2"], na),
            sh("!(LENGTH(\{c}) == 0)", na),
            arw([thm("gzip_parse_header"), thm("gzip_checked"), thm("gzip_count")]),
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_gh_next_from_18",
    "∀ xs : \{bs}, ∀ c : \{bs}, ∀ flg : Word[32], " +
    "10 <= LENGTH(c) && sd_at(xs,124) == 0 && sd_at(xs,128) <= 255 && val(flg) == zbyte(c,3) && val(flg) <= 31 && " +
    "(∀ z : \{bs}, gzip_name(APPEND(c,z),0) == LENGTH(c)) → " +
    "sd_gzip_hdr_inv(xs,c,sd_gzip_next(flg,word(18)),flg)",
    seq([
      strip,
      sd_fact("sd_gzip_flag_word", [c, "(NIL : \{bs})", flg, "16"], na),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([l("APPEND_NIL")]))),
      @tactics.thenl(
        @class.asm_cases_tac(tm("gzip_flag(\{c},0,16)")),
        @list.List([
          seq([
            rw([thm("sd_gzip_next")]),
            wred,
            arw([]),
            rw([thm("sd_gzip_hdr_inv")]),
            @tactics.disj2_tac,
            @tactics.disj2_tac,
            @tactics.disj2_tac,
            @tactics.disj2_tac,
            @tactics.disj1_tac,
            arw([]),
            sd_witness(["LENGTH(\{c})"]),
            arw([a("LE_REFL")]),
            strip,
            contra_na,
          ]),
          seq([
            sh("sd_gzip_next(\{flg},word(18)) == sd_gzip_next(flg,word(19))", seq([rw([thm("sd_gzip_next")]), wred, arw([])])),
            arw([]),
            @tactics.match_mp_tac(thm("sd_gh_next_from_19")),
            arw([]),
            strip,
            sd_fact("sd_gzip_flag_self", [c, "(z : \{bs})", "16"], na),
            sh("!(LENGTH(\{c}) == 0)", na),
            arw([thm("gzip_comment"), thm("gzip_string")]),
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_gh_next_from_17",
    "∀ xs : \{bs}, ∀ c : \{bs}, ∀ flg : Word[32], " +
    "10 <= LENGTH(c) && sd_at(xs,124) == 0 && sd_at(xs,128) <= 255 && val(flg) == zbyte(c,3) && val(flg) <= 31 && " +
    "(∀ z : \{bs}, gzip_fixed(APPEND(c,z),0) == LENGTH(c)) → " +
    "sd_gzip_hdr_inv(xs,c,sd_gzip_next(flg,word(17)),flg)",
    seq([
      strip,
      sd_fact("sd_gzip_flag_word", [c, "(NIL : \{bs})", flg, "8"], na),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([l("APPEND_NIL")]))),
      @tactics.thenl(
        @class.asm_cases_tac(tm("gzip_flag(\{c},0,8)")),
        @list.List([
          seq([
            rw([thm("sd_gzip_next")]),
            wred,
            arw([]),
            rw([thm("sd_gzip_hdr_inv")]),
            @tactics.disj2_tac,
            @tactics.disj2_tac,
            @tactics.disj2_tac,
            @tactics.disj1_tac,
            arw([]),
            sd_witness(["LENGTH(\{c})"]),
            arw([a("LE_REFL")]),
            strip,
            contra_na,
          ]),
          seq([
            sh("sd_gzip_next(\{flg},word(17)) == sd_gzip_next(flg,word(18))", seq([rw([thm("sd_gzip_next")]), wred, arw([])])),
            arw([]),
            @tactics.match_mp_tac(thm("sd_gh_next_from_18")),
            arw([]),
            strip,
            sd_fact("sd_gzip_flag_self", [c, "(z : \{bs})", "8"], na),
            sh("!(LENGTH(\{c}) == 0)", na),
            arw([thm("gzip_name"), thm("gzip_string")]),
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_gh_next_from_15",
    "∀ xs : \{bs}, ∀ c : \{bs}, ∀ flg : Word[32], " +
    "LENGTH(c) == 10 && sd_gzip_prefix10(c) && sd_at(xs,124) == 0 && sd_at(xs,128) <= 255 && val(flg) == zbyte(c,3) && val(flg) <= 31 → " +
    "sd_gzip_hdr_inv(xs,c,sd_gzip_next(flg,word(15)),flg)",
    seq([
      strip,
      sd_fact("sd_gzip_flag_word", [c, "(NIL : \{bs})", flg, "4"], na),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([l("APPEND_NIL")]))),
      @tactics.thenl(
        @class.asm_cases_tac(tm("gzip_flag(\{c},0,4)")),
        @list.List([
          seq([
            rw([thm("sd_gzip_next")]),
            wred,
            arw([]),
            rw([thm("sd_gzip_hdr_inv")]),
            @tactics.disj2_tac,
            @tactics.disj1_tac,
            arw([a("ADD_CLAUSES"), arith("10 <= 10"), arith("0 <= 1"), arith("!(0 == 1)")]),
          ]),
          seq([
            sh("sd_gzip_next(\{flg},word(15)) == sd_gzip_next(flg,word(17))", seq([rw([thm("sd_gzip_next")]), wred, arw([])])),
            arw([]),
            @tactics.match_mp_tac(thm("sd_gh_next_from_17")),
            arw([arith("10 <= 10")]),
            strip,
            sd_fact("sd_gzip_flag_self", [c, "(z : \{bs})", "4"], na),
            sd_fact("sd_gzip_prefix10_append", [c, "(z : \{bs})"], ana),
            @tactics.first_x_assum(u => if @logic.head_name(@kernel.concl(u)) == "sd_gzip_prefix10" && @basics.aconv(@kernel.rand(@kernel.concl(u)), tm("APPEND(\{c},(z : \{bs}))")) { @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("sd_gzip_prefix10")]))(u)) } else { @tactics.no_tac }),
            sh("10 <= LENGTH(APPEND(\{c},(z : \{bs}))) && 0 < LENGTH(APPEND(c,z)) && 1 < LENGTH(APPEND(c,z)) && 2 < LENGTH(APPEND(c,z)) && 3 < LENGTH(APPEND(c,z))", seq([rw([l("LENGTH_APPEND")]), na])),
            @logic.split_conjs(),
            sh("zbyte(APPEND(\{c},(z : \{bs})),0) == 31 && zbyte(APPEND(c,z),1) == 139 && zbyte(APPEND(c,z),2) == 8 && zbyte(APPEND(c,z),3) < 32", seq([@tactics.repeat_tac(@tactics.conj_tac), @tactics.first_assum(@tactics.match_mp_tac), arw([])])),
            @logic.split_conjs(),
            arw([thm("gzip_fixed"), a("ADD_CLAUSES")]),
                                      na,
          ]),
        ]),
      ),
    ]),
  )

  // 5. Outer header loop preservation (`sd_gh_loop`) by induction on fuel `r`!
  let r_v = "(r : Num)"
  let ch_v = "(chunk : \{bs})"
  let lr = "sd_gh_loop(\{r_v},\{xs},\{pos_v},\{ph},\{flg},\{ch_v},word(0),(word(LENGTH(\{ch_v})) : Word[32]))"
  let lr_bad = "FST(\{lr})"
  let lr_xs = "FST(SND(\{lr}))"
  let lr_pos = "FST(SND(SND(\{lr})))"
  let lr_ph = "SND(SND(SND(\{lr})))"
  let c_cur = "APPEND(\{c},take(\{pos_v},\{ch_v}))"
  let c_end = "APPEND(\{c},take(\{lr_pos},\{ch_v}))"
  let _ = lemma(
    "sd_gh_loop_preserves",
    "∀ r : Num, ∀ xs : \{bs}, ∀ pos : Num, ∀ ph : Word[32], ∀ flg : Word[32], ∀ chunk : \{bs}, ∀ c : \{bs}, ∀ hcrc0 : Num, " +
    "sd_hdr_clean(xs) && sd_at(xs,24) == 2 && sd_at(xs,36) == 0 && sd_at(xs,44) == 32768 && " +
    "sd_at(xs,120) == val(flg) && sd_at(xs,136) == hcrc0 && pos <= LENGTH(chunk) && LENGTH(chunk) < 2147483648 && " +
    "sd_gh_rank(ph) <= r && sd_gh_valid(xs,pos,ph,flg,word(LENGTH(chunk))) && sd_gzip_hdr_inv(xs,\{c_cur},ph,flg) → " +
    "(\{lr_bad} → pos < \{lr_pos} && \{lr_pos} <= LENGTH(chunk) && LENGTH(\{lr_xs}) == LENGTH(xs) && sd_at(\{lr_xs},0) == \{lr_pos} && " +
    "  (∀ z : \{bs}, gzip_parse_header(APPEND(\{c_end},z),0) == Invalid)) && " +
    "(!\{lr_bad} → pos <= \{lr_pos} && \{lr_pos} <= LENGTH(chunk) && sd_hdr_clean(\{lr_xs}) && LENGTH(\{lr_xs}) == LENGTH(xs) && " +
    "  sd_at(\{lr_xs},24) == 2 && sd_at(\{lr_xs},36) == 0 && sd_at(\{lr_xs},44) == 32768 && sd_at(\{lr_xs},136) == hcrc0 && " +
    "  (\{lr_ph} == word(2) || \{lr_ph} == word(20) || \{lr_pos} == LENGTH(chunk)) && " +
    "  sd_gh_valid(\{lr_xs},\{lr_pos},\{lr_ph},word(sd_at(\{lr_xs},120)),word(LENGTH(chunk))) && " +
    "  sd_gzip_hdr_inv(\{lr_xs},\{c_end},\{lr_ph},word(sd_at(\{lr_xs},120))) && " +
    "  ((!(\{ph} == word(20)) || sd_at(xs,124) == 0) → (!(\{lr_ph} == word(20)) || sd_at(\{lr_xs},124) == 0)) && " +
    "  (\{lr_pos} == pos → \{lr_xs} == xs && \{lr_ph} == ph) && (ph == word(20) → \{lr_pos} == pos))",
    seq([
      @tactics.thenl(
        @nums.induct_tac,
      @list.List([
        // Base case r = 0: sd_gh_rank(ph) == 0 -> ph == word(2) || ph == word(20)
        seq([
          gen,
          @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
          rw([thm("sd_gh_loop"), @pair.thm("FST"), @pair.thm("SND")]),
          sh("\{ph} == word(2) || \{ph} == word(20)", seq([
            @tactics.undisch_tac(tm("sd_gh_rank(\{ph}) <= 0")),
            rw([thm("sd_gh_rank")]),
            @class.cond_cases_tac,
            @tactics.try_tac(@logic.solve(seq([strip, @tactics.first_x_assum(u => if @basics.aconv(@kernel.concl(u), tm("val(\{ph}) == 2 || val(ph) == 20")) { @tactics.disj_cases_tac(u) } else { @tactics.no_tac }), rw([@equal.gsym(w("VAL_EQ"))]), wred, arw([])]))),
            @tactics.undisch_tac(tm("sd_gh_valid(\{xs},\{pos_v},\{ph},\{flg},word(LENGTH(\{ch_v})))")),
            rw([thm("sd_gh_valid")]),
            strip,
            @tactics.try_tac(@logic.solve(arw([]))),
            sh("val(\{ph}) == 15 || val(ph) == 16 || val(ph) == 17 || val(ph) == 18 || val(ph) == 19", seq([@tactics.first_assum(u => if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm(ph)) { seq([rw([u]), wred, rw([])]) } else { @tactics.no_tac })])),
            @tactics.undisch_tac(tm("val(\{ph}) == 15 || val(ph) == 16 || val(ph) == 17 || val(ph) == 18 || val(ph) == 19")),
            @int.asm_arith_tac,
          ])),
          arw([w("WORD_VAL"), a("LE_REFL")]),
          @tactics.first_x_assum(u => if @basics.aconv(@kernel.concl(u), tm("\{ph} == word(2) || \{ph} == word(20)")) { @tactics.disj_cases_tac(u) } else { @tactics.no_tac }),
          arw([]),
        ]),
        // Inductive step SUC(r)
        seq([
          gen,
          @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
          sh("40960 <= LENGTH(\{xs})", seq([@tactics.first_assum(u => if @logic.head_name(@kernel.concl(u)) == "sd_hdr_clean" { @tactics.mp_tac(u) } else { @tactics.no_tac }), rw([thm("sd_hdr_clean")]), strip, arw([])])),
          sd_fact("zval", ["LENGTH(\{ch_v})"], na),
          rw([thm("sd_gh_loop"), w("VAL_WORD_0"), a("ADD_CLAUSES")]),
          arw([]),
          // Immediate stop: ph == 2 || LENGTH(chunk) == pos || ph == 20
          @tactics.thenl(
            @class.asm_cases_tac(tm("\{ph} == word(2) || LENGTH(\{ch_v}) == \{pos_v} || \{ph} == word(20)")),
            @list.List([
              seq([
                arw([@pair.thm("FST"), @pair.thm("SND"), w("WORD_VAL"), a("LE_REFL")]),
                @tactics.first_x_assum(u => if @basics.aconv(@kernel.concl(u), tm("\{ph} == word(2) || LENGTH(\{ch_v}) == \{pos_v} || \{ph} == word(20)")) { @tactics.strip_assume_tac(u) } else { @tactics.no_tac }),
                arw([]),
                @tactics.try_tac(seq([@tactics.disj2_tac, @tactics.disj2_tac, na])),
              ]),
              seq([
                arw([]),
                sh("!(\{ph} == word(2)) && !(\{ph} == word(20)) && \{pos_v} < LENGTH(\{ch_v})", seq([@tactics.undisch_tac(tm("!(\{ph} == word(2) || LENGTH(\{ch_v}) == \{pos_v} || \{ph} == word(20))")), rw([@class.thm("DE_MORGAN_THM")]), @tactics.disch_then(@tactics.strip_assume_tac), arw([]), na])),
                @logic.split_conjs(),
                // Split sd_gzip_hdr_inv into the 5 active loop phases: 15, 16, 17, 18, 19
                @tactics.first_x_assum(u => if @logic.head_name(@kernel.concl(u)) == "sd_gzip_hdr_inv" { @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("sd_gzip_hdr_inv")]))(u)) } else { @tactics.no_tac }),
                // Helper to finish any recursive IH call when next_xs has sd_at(next_xs, 124) == 0
                (g => {
                  let finish_starved = (st : String, p_end : String, c_end_s : String, ph_end : String, fl : String) =>
                    seq([
                      sh("word(sd_at(\{st},120)) == \{fl}", seq([@tactics.undisch_tac(tm("sd_at(\{st},120) == val(\{fl})")), @tactics.disch_then(u => rw([u, w("WORD_VAL")]))])),
                      @tactics.undisch_tac(tm("word(sd_at(\{st},120)) == \{fl}")),
                      @tactics.undisch_tac(tm("sd_gh_valid(\{st},\{p_end},\{ph_end},\{fl},word(LENGTH(\{ch_v})))")),
                      @tactics.undisch_tac(tm("sd_gzip_hdr_inv(\{st},\{c_end_s},\{ph_end},\{fl})")),
                      @tactics.disch_then(ui => @tactics.disch_then(uv => @tactics.disch_then(u120 => rw([u120, uv, ui])))),
                      arw([]),
                      @tactics.repeat_tac(@tactics.conj_tac),
                      @tactics.try_tac(@logic.solve(na)),
                      wred,
                      rw([]),
                    ])
                  let intro_next_rank = (f : String, p : String) =>
                    seq([
                      @tactics.mp_tac(at("sd_gh_next_rank", [f, p])),
                      @tactics.thenl(@tactics.ants_tac, @list.List([
                        rw([]),
                        @tactics.disch_then(u => seq([@tactics.assume_tac(@bool.conjunct1(u)), @tactics.assume_tac(@bool.conjunct2(u))])),
                      ])),
                    ])
                  let finish_ih = (next_xs : String, next_pos : String, next_ph : String, next_flg : String) =>
                    seq([
                      @tactics.first_x_assum(ih => {
                        if @basics.strip_forall(@kernel.concl(ih)).0.length() == 7 {
                          @tactics.mp_tac(
                            @bool.ispecl(
                              @list.List([
                                tm(next_xs),
                                tm(next_pos),
                                tm(next_ph),
                                tm(next_flg),
                                tm(ch_v),
                                tm(c),
                                tm(hcrc0),
                              ]),
                              ih,
                            ),
                          )
                        } else {
                          @tactics.no_tac
                        }
                      }),
                      @tactics.thenl(
                        @tactics.ants_tac,
                        @list.List([
                          seq([@tactics.undisch_tac(tm("sd_gh_rank(\{ph}) <= SUC(\{r_v})")), arw([]), na]),
                          seq([
                            @tactics.disch_then(@tactics.strip_assume_tac),
                            @tactics.thenl(
                              @tactics.conj_tac,
                              @list.List([
                                seq([@tactics.disch_tac, @tactics.first_x_assum(u => if @basics.is_imp(@kernel.concl(u)) && @logic.head_name(@basics.dest_imp(@kernel.concl(u)).0) == "FST" { @tactics.mp_tac(u) } else { @tactics.no_tac }), arw([]), @tactics.disch_then(@tactics.strip_assume_tac), arw([]), na]),
                                seq([
                                  @tactics.disch_tac,
                                  @tactics.first_x_assum(u => if @basics.is_imp(@kernel.concl(u)) && @logic.head_name(@basics.dest_imp(@kernel.concl(u)).0) == "~" { @tactics.mp_tac(u) } else { @tactics.no_tac }),
                                  arw([]),
                                  @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
                                  arw([]),
                                  wred,
                                  arw([]),
                                  strip,
                                  @tactics.try_tac(@logic.solve(na)),
                                  contra_na,
                                ]),
                              ]),
                            ),
                          ]),
                        ]),
                      ),
                    ])
                  let is_ph = (k : Int) => g.0.iter().any(p => @basics.aconv(@kernel.concl(p.1), tm("\{ph} == word(\{k})")))
                  if is_ph(15) {
                    // PHASE 15
                    let sl15 = "take(\{kv},drop(\{pos_v},\{ch_v}))"
                    let r15_t = "sd_gh_15_run(\{sl15},sd_at(\{xs},124),\{pos_v},\{xs},\{flg})"
                    let r15_pos = "FST(SND(\{r15_t}))"
                    let r15_xs = "FST(SND(SND(SND(\{r15_t}))))"
                    let r15_flg = "SND(SND(SND(SND(\{r15_t}))))"
                    let s15 = "sd_write(\{r15_xs},124,word(sd_at(\{xs},124)+\{kv}))"
                    let s15_0 = "sd_write(\{r15_xs},124,word(0))"
                    seq([
                      arw([]),
                      intro_min("10-sd_at(\{xs},124)", "LENGTH(\{ch_v})-\{pos_v}"),
                      sd_fact("length_take", ["drop(\{pos_v},\{ch_v})", kv], seq([rw([thm("length_drop")]), na])),
                      @tactics.mp_tac(at("sd_gh_15_run_spec", [sl15, "sd_at(\{xs},124)", pos_v, xs, flg, c_cur, hcrc0])),
                      @tactics.thenl(@tactics.ants_tac, @list.List([seq([arw([]), na]), @tactics.disch_then(@tactics.strip_assume_tac)])),
                      @tactics.thenl(
                        @class.asm_cases_tac(tm("FST(\{r15_t})")),
                        @list.List([
                          // Bad fixed header byte!
                          seq([
                            arw([@pair.thm("FST"), @pair.thm("SND")]),
                            @tactics.first_x_assum(u => if @basics.is_imp(@kernel.concl(u)) && @logic.head_name(@basics.dest_imp(@kernel.concl(u)).0) == "FST" { @tactics.mp_tac(u) } else { @tactics.no_tac }),
                            arw([]),
                            @tactics.disch_then(@tactics.strip_assume_tac),
                            sd_fact("zval", [r15_pos], na),
                            sh("LENGTH(sd_write(sd_write(sd_write(\{r15_xs},0,word(\{r15_pos})),12,word(11)),32,word(4294967295))) == LENGTH(\{xs}) && sd_at(sd_write(sd_write(sd_write(\{r15_xs},0,word(\{r15_pos})),12,word(11)),32,word(4294967295)),0) == \{r15_pos}", seq([sd_writes_tac(), arw([])])),
                            @logic.split_conjs(),
                            arw([]),
                            strip,
                            @tactics.try_tac(@logic.solve(na)),
                            @tactics.match_mp_tac(thm("sd_gzip_fixed_zero_invalid")),
                            sh(
                              "APPEND(\{c},take(\{r15_pos},\{ch_v})) == APPEND(\{c_cur},take(\{r15_pos}-\{pos_v},\{sl15}))",
                              seq([
                                sh("\{r15_pos}-\{pos_v} <= \{kv} && \{pos_v}+(\{r15_pos}-\{pos_v}) == \{r15_pos}", na),
                                @logic.split_conjs(),
                                sd_fact("sd_take_take_le", ["\{r15_pos}-\{pos_v}", kv, "drop(\{pos_v},\{ch_v})"], arw([])),
                                arw([@equal.gsym(l("APPEND_ASSOC")), thm("sd_take_add")]),
                              ]),
                            ),
                            arw([]),
                          ]),
                          // Good bytes
                          seq([
                            arw([]),
                            @tactics.first_x_assum(u => if @basics.is_imp(@kernel.concl(u)) && @logic.head_name(@basics.dest_imp(@kernel.concl(u)).0) == "~" { @tactics.mp_tac(u) } else { @tactics.no_tac }),
                            arw([]),
                            @tactics.disch_then(@tactics.strip_assume_tac),
                            sh("APPEND(\{c_cur},\{sl15}) == APPEND(\{c},take(\{pos_v}+\{kv},\{ch_v}))", rw([@equal.gsym(l("APPEND_ASSOC")), thm("sd_take_add")])),
                            @tactics.first_x_assum(u => if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm("APPEND(\{c_cur},\{sl15})")) { seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([u]))), @tactics.assume_tac(u)]) } else { @tactics.no_tac }),
                            @tactics.thenl(
                              @class.asm_cases_tac(tm("sd_at(\{xs},124)+\{kv} < 10")),
                              @list.List([
                                // Starved in phase 15
                                seq([
                                  arw([@pair.thm("FST"), @pair.thm("SND")]),
                                  sh("\{pos_v}+\{kv} == LENGTH(\{ch_v}) && !(\{pos_v}+\{kv} == \{pos_v})", seq([sh("\{kv} == LENGTH(\{ch_v})-\{pos_v}", seq([@tactics.first_assum(@tactics.match_mp_tac), na])), na])),
                                  @logic.split_conjs(),
                                  sd_fact("zval", ["sd_at(\{xs},124)+\{kv}"], na),
                                  sh(
                                    "sd_hdr_clean(\{s15}) && LENGTH(\{s15}) == LENGTH(\{xs}) && sd_at(\{s15},24) == 2 && sd_at(\{s15},36) == 0 && sd_at(\{s15},44) == 32768 && sd_at(\{s15},120) == val(\{r15_flg}) && sd_at(\{s15},124) == sd_at(\{xs},124)+\{kv} && sd_at(\{s15},128) <= 255 && sd_at(\{s15},136) == \{hcrc0}",
                                    seq([
                                      sd_fact("sd_hdr_clean_write", [r15_xs, "124", word("word(sd_at(\{xs},124)+\{kv})")], ana),
                                      sd_writes_tac(),
                                      arw([]),
                                    ]),
                                  ),
                                  @logic.split_conjs(),
                                  sh("LENGTH(APPEND(\{c},take(\{pos_v}+\{kv},\{ch_v}))) == sd_at(\{xs},124)+\{kv}", seq([@tactics.undisch_tac(tm("APPEND(\{c_cur},\{sl15}) == APPEND(\{c},take(\{pos_v}+\{kv},\{ch_v}))")), @tactics.disch_then(u => seq([rw([@equal.gsym(u)]), rw([@bool.ispecl(@list.List([tm(c_cur), tm(sl15)]), l("LENGTH_APPEND"))])])), arw([]), na])),
                                  sh("sd_gh_valid(\{s15},\{pos_v}+\{kv},word(15),\{r15_flg},word(LENGTH(\{ch_v})))", seq([arw([thm("sd_gh_valid")]), @tactics.repeat_tac(@tactics.conj_tac), @tactics.try_tac(@logic.solve(seq([@tactics.disj1_tac, arw([]), na]))), na])),
                                  sh("sd_gzip_hdr_inv(\{s15},APPEND(\{c},take(\{pos_v}+\{kv},\{ch_v})),word(15),\{r15_flg})", seq([rw([thm("sd_gzip_hdr_inv")]), @tactics.disj1_tac, arw([]), @tactics.repeat_tac(@tactics.conj_tac), @tactics.try_tac(@logic.solve(na)), strip, @tactics.first_assum(@tactics.match_mp_tac), arw([])])),
                                  finish_starved(s15, "\{pos_v}+\{kv}", "APPEND(\{c},take(\{pos_v}+\{kv},\{ch_v}))", "word(15)", r15_flg),
                                ]),
                                // Completed 10-byte fixed header -> recurse with sd_gzip_next(r15_flg, word(15))!
                                seq([
                                  arw([]),
                                  sh("sd_at(\{xs},124)+\{kv} == 10 && 1 <= \{kv}", na),
                                  @logic.split_conjs(),
                                  sh("LENGTH(APPEND(\{c},take(\{pos_v}+\{kv},\{ch_v}))) == 10", seq([@tactics.undisch_tac(tm("APPEND(\{c_cur},\{sl15}) == APPEND(\{c},take(\{pos_v}+\{kv},\{ch_v}))")), @tactics.disch_then(u => seq([rw([@equal.gsym(u)]), rw([@bool.ispecl(@list.List([tm(c_cur), tm(sl15)]), l("LENGTH_APPEND"))])])), arw([]), na])),
                                  sh(
                                    "sd_hdr_clean(\{s15_0}) && LENGTH(\{s15_0}) == LENGTH(\{xs}) && sd_at(\{s15_0},24) == 2 && sd_at(\{s15_0},36) == 0 && sd_at(\{s15_0},44) == 32768 && sd_at(\{s15_0},120) == val(\{r15_flg}) && sd_at(\{s15_0},124) == 0 && sd_at(\{s15_0},128) <= 255 && sd_at(\{s15_0},136) == \{hcrc0}",
                                    seq([
                                      sd_fact("sd_hdr_clean_write", [r15_xs, "124", word("word(0)")], ana),
                                      sd_writes_tac(),
                                      arw([w("VAL_WORD_0")]),
                                    ]),
                                  ),
                                  @logic.split_conjs(),
                                  intro_next_rank(r15_flg, word("word(15)")),
                                  sd_fact("sd_gh_valid_next", [s15_0, "\{pos_v}+\{kv}", "sd_gzip_next(\{r15_flg},word(15))", r15_flg, "(word(LENGTH(\{ch_v})) : Word[32])"], ana),
                                  sh("sd_gzip_hdr_inv(\{s15_0},APPEND(\{c},take(\{pos_v}+\{kv},\{ch_v})),sd_gzip_next(\{r15_flg},word(15)),\{r15_flg})", seq([@tactics.match_mp_tac(thm("sd_gh_next_from_15")), arw([]), @tactics.first_assum(@tactics.match_mp_tac), arw([]), na])),
                                  finish_ih(s15_0, "\{pos_v}+\{kv}", "sd_gzip_next(\{r15_flg},word(15))", r15_flg),
                                ]),
                              ]),
                            ),
                          ]),
                        ]),
                      ),
                    ])(g)
                  } else if is_ph(16) {
                    // PHASE 16 (XLEN: 2-byte LE)
                    let sl16 = "take(\{kv},drop(\{pos_v},\{ch_v}))"
                    let xlen16 = "sd_gh_le2(\{sl16},sd_at(\{xs},124),word(sd_at(\{xs},128)))"
                    let xs16_clear = "sd_write(sd_write(\{xs},124,word(0)),128,word(0))"
                    let xs16_save = "sd_write(sd_write(\{xs},124,word(sd_at(\{xs},124)+\{kv})),128,\{xlen16})"
                    let xs16_17 = "sd_write(\{xs16_clear},132,\{xlen16})"
                    let c16 = "APPEND(\{c},take(\{pos_v}+\{kv},\{ch_v}))"
                    seq([
                      arw([]),
                      wred,
                      rw([]),
                      intro_min("2-sd_at(\{xs},124)", "LENGTH(\{ch_v})-\{pos_v}"),
                      sd_fact("length_take", ["drop(\{pos_v},\{ch_v})", kv], seq([rw([thm("length_drop")]), na])),
                      sh("1 <= \{kv}", seq([@tactics.thenl(@class.asm_cases_tac(tm("\{kv} < 2-sd_at(\{xs},124)")), @list.List([seq([sh("\{kv} == LENGTH(\{ch_v})-\{pos_v}", seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])), na]), na]))])),
                      sh("APPEND(\{c_cur},\{sl16}) == \{c16} && LENGTH(\{c16}) == 10+sd_at(\{xs},124)+\{kv}", seq([
                        @tactics.thenl(@tactics.conj_tac, @list.List([rw([@equal.gsym(l("APPEND_ASSOC")), thm("sd_take_add")]), seq([rw([@equal.gsym(thm("sd_take_add"))]), rw([l("APPEND_ASSOC")]), rw([@bool.ispecl(@list.List([tm(c_cur), tm(sl16)]), l("LENGTH_APPEND"))]), arw([]), na])])),
                      ])),
                      @logic.split_conjs(),
                      sd_fact("sd_gzip_prefix10_append", [c_cur, sl16], ana),
                      sd_fact("sd_gzip_flag_self", [c_cur, sl16, "4"], na),
                      sd_fact("zbyte_append_left", [c_cur, sl16, "3"], na),
                      @tactics.first_x_assum(u => if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm("APPEND(\{c_cur},\{sl16})")) { seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([u]))), @tactics.assume_tac(u)]) } else { @tactics.no_tac }),
                      @tactics.thenl(
                        @class.asm_cases_tac(tm("sd_at(\{xs},124)+\{kv} < 2")),
                        @list.List([
                          // Starved in phase 16: cnt == 0, k == 1, pos+1 == LENGTH(chunk)
                          seq([
                            arw([@pair.thm("FST"), @pair.thm("SND")]),
                            sh("sd_at(\{xs},124) == 0 && \{kv} == 1 && \{pos_v}+1 == LENGTH(\{ch_v}) && !(\{pos_v}+1 == \{pos_v})", seq([sh("\{kv} == LENGTH(\{ch_v})-\{pos_v}", seq([@tactics.first_assum(@tactics.match_mp_tac), na])), na])),
                            @logic.split_conjs(),
                            sh("\{sl16} == [EL(\{pos_v},\{ch_v})]", seq([arw([arith("1 == SUC(0)")]), sd_fact("sd_take_suc", ["drop(\{pos_v},\{ch_v})", "0"], seq([rw([thm("length_drop")]), na])), sd_fact("el_drop", [ch_v, pos_v, "0"], na), arw([@wasm.thm("take"), l("APPEND"), a("ADD_CLAUSES")])])),
                            sh("\{xlen16} == word_zx(EL(\{pos_v},\{ch_v})) && val(\{xlen16}) == val(EL(\{pos_v},\{ch_v})) && val(\{xlen16}) < 256", seq([@tactics.assume_tac(at("val_byte_bound", ["EL(\{pos_v},\{ch_v})"])), arw([thm("sd_gh_le2"), thm("sd_val_zx8")]), na])),
                            @logic.split_conjs(),
                            sh("zbyte(\{c16},10) == val(EL(\{pos_v},\{ch_v}))", seq([@tactics.undisch_tac(tm("APPEND(\{c_cur},\{sl16}) == \{c16}")), @tactics.disch_then(u => rw([@equal.gsym(u)])), arw([thm("zbyte")]), sh("!(10 < LENGTH(\{c_cur})) && 10-LENGTH(\{c_cur}) == 0", na), arw([l("EL_APPEND"), l("EL"), l("HD")])])),
                            sh(
                              "sd_hdr_clean(\{xs16_save}) && LENGTH(\{xs16_save}) == LENGTH(\{xs}) && sd_at(\{xs16_save},24) == 2 && sd_at(\{xs16_save},36) == 0 && sd_at(\{xs16_save},44) == 32768 && sd_at(\{xs16_save},120) == val(\{flg}) && sd_at(\{xs16_save},124) == 1 && sd_at(\{xs16_save},128) == zbyte(\{c16},10) && sd_at(\{xs16_save},136) == \{hcrc0}",
                              seq([
                                sd_fact("sd_hdr_clean_write", [xs, "124", word("word(sd_at(\{xs},124)+\{kv})")], ana),
                                sd_fact("sd_write_other32", [xs, "124", word("word(sd_at(\{xs},124)+\{kv})"), "24"], na),
                                sd_fact("sd_hdr_clean_write", ["sd_write(\{xs},124,word(sd_at(\{xs},124)+\{kv}))", "128", xlen16], ana),
                                sd_writes_tac(),
                                arw([w("VAL_WORD_1"), a("ADD_CLAUSES")]),
                              ]),
                            ),
                            @logic.split_conjs(),
                            sh("sd_gh_valid(\{xs16_save},\{pos_v}+\{kv},word(16),\{flg},word(LENGTH(\{ch_v})))", seq([arw([thm("sd_gh_valid")]), @tactics.repeat_tac(@tactics.conj_tac), @tactics.try_tac(@logic.solve(seq([@tactics.disj2_tac, @tactics.disj1_tac, arw([]), na]))), na])),
                            sh("sd_gzip_hdr_inv(\{xs16_save},\{c16},word(16),\{flg})", seq([rw([thm("sd_gzip_hdr_inv")]), @tactics.disj2_tac, @tactics.disj1_tac, arw([]), na])),
                            finish_starved(xs16_save, "\{pos_v}+\{kv}", c16, "word(16)", flg),
                          ]),
                          // Completed 2-byte XLEN: LENGTH(c16) == 12
                          seq([
                            arw([]),
                            sh("sd_at(\{xs},124)+\{kv} == 2 && LENGTH(\{c16}) == 12", na),
                            @logic.split_conjs(),
                            // Show val(xlen16) == gzip_le16(c16, 10) && val(xlen16) <= 65535
                            sh(
                              "val(\{xlen16}) == gzip_le16(\{c16},10) && val(\{xlen16}) <= 65535",
                              seq([
                                sh("LENGTH(drop(10,\{c16})) == 2", seq([rw([thm("length_drop")]), na])),
                                sd_fact("sd_gh_le2_len2", ["drop(10,\{c16})", word("word(0)")], arw([])),
                                sd_fact("sd_gzip_le16_drop", [c16, "10"], na),
                                sh(
                                  "\{xlen16} == sd_gh_le2(drop(10,\{c16}),0,word(0))",
                                  seq([
                                    @tactics.thenl(
                                      @class.asm_cases_tac(tm("sd_at(\{xs},124) == 0")),
                                      @list.List([
                                        seq([
                                          sh("drop(10,\{c16}) == \{sl16}", seq([@tactics.undisch_tac(tm("APPEND(\{c_cur},\{sl16}) == \{c16}")), @tactics.disch_then(u => rw([@equal.gsym(u)])), sh("LENGTH(\{c_cur}) == 10", na), @tactics.mp_tac(at("drop_append_len", [c_cur, sl16, "0"])), arw([a("ADD_CLAUSES"), @wasm.thm("drop")])])),
                                          sh("LENGTH(\{sl16}) == 2", na),
                                          sd_fact("sd_gh_le2_len2", [sl16, word("word(sd_at(\{xs},128))")], ana),
                                          sd_fact("sd_gh_le2_len2", [sl16, word("word(0)")], ana),
                                          @tactics.undisch_tac(tm("drop(10,\{c16}) == \{sl16}")),
                                          @tactics.disch_then(u => rw([u])),
                                          rw([@equal.gsym(w("VAL_EQ"))]),
                                          arw([]),
                                        ]),
                                        seq([
                                          sh("sd_at(\{xs},124) == 1 && \{kv} == 1 && LENGTH(\{c_cur}) == 11", na),
                                          @logic.split_conjs(),
                                          sh("drop(10,\{c16}) == APPEND([EL(10,\{c_cur})],\{sl16})", seq([
                                            @tactics.undisch_tac(tm("APPEND(\{c_cur},\{sl16}) == \{c16}")),
                                            @tactics.disch_then(u => rw([@equal.gsym(u)])),
                                            sd_fact("drop_append_left", [c_cur, sl16, "10"], na),
                                            sd_fact("sd_drop_suc_cons", ["10", c_cur], na),
                                            sh("drop(11,\{c_cur}) == NIL", seq([@tactics.match_mp_tac(thm("sd_len_zero")), rw([thm("length_drop")]), na])),
                                            arw([arith("SUC(10) == 11")]),
                                          ])),
                                          sh("sd_gh_le2([EL(10,\{c_cur})],0,word(0)) == word(sd_at(\{xs},128))", seq([
                                            sh("sd_at(\{xs},128) == val(EL(10,\{c_cur}))", seq([rw([@equal.gsym(thm("zbyte"))]), @tactics.first_assum(@tactics.match_mp_tac), arw([])])),
                                            @tactics.assume_tac(at("val_byte_bound", ["EL(10,\{c_cur})"])),
                                            rw([thm("sd_gh_le2"), @equal.gsym(w("VAL_EQ")), thm("sd_val_zx8")]),
                                            sd_fact("zval", ["sd_at(\{xs},128)"], na),
                                            arw([]),
                                          ])),
                                          arw([thm("sd_gh_le2_append"), l("LENGTH"), a("ADD_CLAUSES"), arith("SUC(0) == 1")]),
                                        ]),
                                      ]),
                                    ),
                                  ]),
                                ),
                                ana,
                              ]),
                            ),
                            @logic.split_conjs(),
                            sh(
                              "sd_hdr_clean(\{xs16_clear}) && LENGTH(\{xs16_clear}) == LENGTH(\{xs}) && sd_at(\{xs16_clear},24) == 2 && sd_at(\{xs16_clear},36) == 0 && sd_at(\{xs16_clear},44) == 32768 && sd_at(\{xs16_clear},120) == val(\{flg}) && sd_at(\{xs16_clear},124) == 0 && sd_at(\{xs16_clear},128) == 0 && sd_at(\{xs16_clear},136) == \{hcrc0}",
                              seq([
                                sd_fact("sd_hdr_clean_write", [xs, "124", word("word(0)")], ana),
                                sd_fact("sd_write_other32", [xs, "124", word("word(0)"), "24"], na),
                                sd_fact("sd_hdr_clean_write", ["sd_write(\{xs},124,word(0))", "128", word("word(0)")], ana),
                                sd_writes_tac(),
                                arw([w("VAL_WORD_0")]),
                              ]),
                            ),
                            @logic.split_conjs(),
                            @tactics.thenl(
                              @class.asm_cases_tac(tm("0 < val(\{xlen16})")),
                              @list.List([
                                // Subcase B1: xlen > 0 -> Phase 17!
                                seq([
                                  arw([]),
                                  sh(
                                    "sd_hdr_clean(\{xs16_17}) && LENGTH(\{xs16_17}) == LENGTH(\{xs}) && sd_at(\{xs16_17},24) == 2 && sd_at(\{xs16_17},36) == 0 && sd_at(\{xs16_17},44) == 32768 && sd_at(\{xs16_17},120) == val(\{flg}) && sd_at(\{xs16_17},124) == 0 && sd_at(\{xs16_17},128) == 0 && sd_at(\{xs16_17},132) == val(\{xlen16}) && sd_at(\{xs16_17},136) == \{hcrc0}",
                                    seq([
                                      sd_fact("sd_hdr_clean_write", [xs16_clear, "132", xlen16], ana),
                                      sd_writes_tac(),
                                      arw([w("VAL_WORD_0")]),
                                    ]),
                                  ),
                                  @logic.split_conjs(),
                                  sh("sd_gh_rank(word(17)) <= \{r_v}", seq([@tactics.undisch_tac(tm("sd_gh_rank(\{ph}) <= SUC(\{r_v})")), arw([thm("sd_gh_rank")]), wred, calc, na])),
                                  sh("sd_gh_valid(\{xs16_17},\{pos_v}+\{kv},word(17),\{flg},word(LENGTH(\{ch_v})))", seq([arw([thm("sd_gh_valid")]), @tactics.repeat_tac(@tactics.conj_tac), @tactics.try_tac(@logic.solve(seq([@tactics.disj2_tac, @tactics.disj2_tac, @tactics.disj1_tac, arw([]), na]))), na])),
                                  sh("sd_gzip_hdr_inv(\{xs16_17},\{c16},word(17),\{flg})", seq([rw([thm("sd_gzip_hdr_inv")]), @tactics.disj2_tac, @tactics.disj2_tac, @tactics.disj1_tac, arw([]), na])),
                                  finish_ih(xs16_17, "\{pos_v}+\{kv}", word("word(17)"), flg),
                                ]),
                                // Subcase B2: xlen == 0 -> sd_gzip_next(flg, word(17))!
                                seq([
                                  arw([]),
                                  sh("gzip_le16(\{c16},10) == 0", na),
                                  sh(
                                    "∀ z : \{bs}, gzip_fixed(APPEND(\{c16},z),0) == LENGTH(\{c16})",
                                    seq([
                                      strip,
                                      sd_fact("sd_gzip_flag_self", [c16, "(z : \{bs})", "4"], na),
                                      sd_fact("sd_gzip_le16_append", [c16, "(z : \{bs})", "10"], na),
                                      sd_fact("sd_gzip_prefix10_append", [c16, "(z : \{bs})"], ana),
                                      @tactics.first_x_assum(u => if @logic.head_name(@kernel.concl(u)) == "sd_gzip_prefix10" && @basics.aconv(@kernel.rand(@kernel.concl(u)), tm("APPEND(\{c16},(z : \{bs}))")) { @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("sd_gzip_prefix10")]))(u)) } else { @tactics.no_tac }),
                                      sh("12 <= LENGTH(APPEND(\{c16},(z : \{bs}))) && 10 <= LENGTH(APPEND(\{c16},z)) && 0 < LENGTH(APPEND(\{c16},z)) && 1 < LENGTH(APPEND(\{c16},z)) && 2 < LENGTH(APPEND(\{c16},z)) && 3 < LENGTH(APPEND(\{c16},z))", seq([rw([@bool.ispecl(@list.List([tm(c16), tm("(z : \{bs})")]), l("LENGTH_APPEND"))]), na])),
                                      @logic.split_conjs(),
                                      sh("zbyte(APPEND(\{c16},(z : \{bs})),0) == 31 && zbyte(APPEND(\{c16},z),1) == 139 && zbyte(APPEND(\{c16},z),2) == 8 && zbyte(APPEND(\{c16},z),3) < 32", seq([@tactics.repeat_tac(@tactics.conj_tac), @tactics.first_assum(@tactics.match_mp_tac), arw([])])),
                                      @logic.split_conjs(),
                                      arw([thm("gzip_fixed"), a("ADD_CLAUSES")]),
                                      na,
                                    ]),
                                  ),
                                  intro_next_rank(flg, word("word(17)")),
                                  sh("sd_gh_rank(sd_gzip_next(\{flg},word(17))) <= \{r_v}", seq([@tactics.undisch_tac(tm("sd_gh_rank(\{ph}) <= SUC(\{r_v})")), @tactics.undisch_tac(tm("sd_gh_rank(sd_gzip_next(\{flg},word(17))) < sd_gh_rank(word(17))")), arw([thm("sd_gh_rank")]), wred, calc, na])),
                                  sd_fact("sd_gh_valid_next", [xs16_clear, "\{pos_v}+\{kv}", "sd_gzip_next(\{flg},word(17))", flg, "(word(LENGTH(\{ch_v})) : Word[32])"], ana),
                                  sh("sd_gzip_hdr_inv(\{xs16_clear},\{c16},sd_gzip_next(\{flg},word(17)),\{flg})", seq([@tactics.match_mp_tac(thm("sd_gh_next_from_17")), arw([]), na])),
                                  finish_ih(xs16_clear, "\{pos_v}+\{kv}", "sd_gzip_next(\{flg},word(17))", flg),
                                ]),
                              ]),
                            ),
                          ]),
                        ]),
                      ),
                    ])(g)
                  } else if is_ph(17) {
                    // PHASE 17 (FEXTRA skip: sd_at(xs, 132) bytes)
                    let min_lt = "(if sd_at(\{xs},132) < LENGTH(\{ch_v})-\{pos_v} { sd_at(\{xs},132) } else { LENGTH(\{ch_v})-\{pos_v} })"
                    let sl17 = "take(\{kv},drop(\{pos_v},\{ch_v}))"
                    let c17 = "APPEND(\{c},take(\{pos_v}+\{kv},\{ch_v}))"
                    let s17_save = "sd_write(\{xs},132,word(sd_at(\{xs},132)-\{kv}))"
                    let s17_done = "sd_write(\{xs},132,word(0))"
                    seq([
                      arw([]),
                      wred,
                      rw([]),
                      sh("∃ k : Num, k == \{min_lt} && k <= sd_at(\{xs},132) && k <= LENGTH(\{ch_v})-\{pos_v} && (k < sd_at(\{xs},132) → k == LENGTH(\{ch_v})-\{pos_v})", seq([@tactics.exists_tac(tm(min_lt)), @class.cond_cases_tac, na])),
                      @tactics.first_x_assum(u => if @basics.is_exists(@kernel.concl(u)) { @tactics.strip_assume_tac(u) } else { @tactics.no_tac }),
                      @tactics.first_x_assum(u => if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm(kv)) { rw([@equal.sym(u)]) } else { @tactics.no_tac }),
                      sh("1 <= \{kv}", seq([@tactics.thenl(@class.asm_cases_tac(tm("\{kv} < sd_at(\{xs},132)")), @list.List([seq([sh("\{kv} == LENGTH(\{ch_v})-\{pos_v}", seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])), na]), na]))])),
                      sd_fact("length_take", ["drop(\{pos_v},\{ch_v})", kv], seq([rw([thm("length_drop")]), na])),
                      sh("APPEND(\{c_cur},\{sl17}) == \{c17} && LENGTH(\{c17}) == LENGTH(\{c_cur})+\{kv}", seq([
                        @tactics.thenl(@tactics.conj_tac, @list.List([rw([@equal.gsym(l("APPEND_ASSOC")), thm("sd_take_add")]), seq([rw([@equal.gsym(thm("sd_take_add"))]), rw([l("APPEND_ASSOC")]), rw([@bool.ispecl(@list.List([tm(c_cur), tm(sl17)]), l("LENGTH_APPEND"))]), arw([])])])),
                      ])),
                      @logic.split_conjs(),
                      sd_fact("sd_gzip_prefix10_append", [c_cur, sl17], ana),
                      sd_fact("sd_gzip_flag_self", [c_cur, sl17, "4"], na),
                      sd_fact("sd_gzip_le16_append", [c_cur, sl17, "10"], na),
                      sd_fact("zbyte_append_left", [c_cur, sl17, "3"], na),
                      @tactics.first_x_assum(u => if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm("APPEND(\{c_cur},\{sl17})")) { seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([u]))), @tactics.assume_tac(u)]) } else { @tactics.no_tac }),
                      @tactics.thenl(
                        @class.asm_cases_tac(tm("\{kv} < sd_at(\{xs},132)")),
                        @list.List([
                          // Starved in phase 17
                          seq([
                            arw([@pair.thm("FST"), @pair.thm("SND")]),
                            sh("\{pos_v}+\{kv} == LENGTH(\{ch_v}) && !(\{pos_v}+\{kv} == \{pos_v})", seq([sh("\{kv} == LENGTH(\{ch_v})-\{pos_v}", seq([@tactics.first_assum(@tactics.match_mp_tac), na])), na])),
                            @logic.split_conjs(),
                            sd_fact("zval", ["sd_at(\{xs},132)-\{kv}"], na),
                            sh(
                              "sd_hdr_clean(\{s17_save}) && LENGTH(\{s17_save}) == LENGTH(\{xs}) && sd_at(\{s17_save},24) == 2 && sd_at(\{s17_save},36) == 0 && sd_at(\{s17_save},44) == 32768 && sd_at(\{s17_save},120) == val(\{flg}) && sd_at(\{s17_save},124) == 0 && sd_at(\{s17_save},128) <= 255 && sd_at(\{s17_save},132) == sd_at(\{xs},132)-\{kv} && sd_at(\{s17_save},136) == \{hcrc0}",
                              seq([
                                sd_fact("sd_hdr_clean_write", [xs, "132", word("word(sd_at(\{xs},132)-\{kv})")], ana),
                                sd_writes_tac(),
                                arw([]),
                              ]),
                            ),
                            @logic.split_conjs(),
                            sh("sd_gh_valid(\{s17_save},\{pos_v}+\{kv},word(17),\{flg},word(LENGTH(\{ch_v})))", seq([arw([thm("sd_gh_valid")]), @tactics.repeat_tac(@tactics.conj_tac), @tactics.try_tac(@logic.solve(seq([@tactics.disj2_tac, @tactics.disj2_tac, @tactics.disj1_tac, arw([]), na]))), na])),
                            sh("sd_gzip_hdr_inv(\{s17_save},\{c17},word(17),\{flg})", seq([rw([thm("sd_gzip_hdr_inv")]), @tactics.disj2_tac, @tactics.disj2_tac, @tactics.disj1_tac, arw([]), na])),
                            finish_starved(s17_save, "\{pos_v}+\{kv}", c17, "word(17)", flg),
                          ]),
                          // Completed FEXTRA -> sd_gzip_next(flg, word(17))!
                          seq([
                            arw([]),
                            sh("sd_at(\{xs},132) == \{kv} && 12+gzip_le16(\{c17},10) == LENGTH(\{c17})", na),
                            @logic.split_conjs(),
                            sh(
                              "∀ z : \{bs}, gzip_fixed(APPEND(\{c17},z),0) == LENGTH(\{c17})",
                              seq([
                                strip,
                                sd_fact("sd_gzip_flag_self", [c17, "(z : \{bs})", "4"], na),
                                sd_fact("sd_gzip_le16_append", [c17, "(z : \{bs})", "10"], na),
                                sd_fact("sd_gzip_prefix10_append", [c17, "(z : \{bs})"], ana),
                                @tactics.first_x_assum(u => if @logic.head_name(@kernel.concl(u)) == "sd_gzip_prefix10" && @basics.aconv(@kernel.rand(@kernel.concl(u)), tm("APPEND(\{c17},(z : \{bs}))")) { @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("sd_gzip_prefix10")]))(u)) } else { @tactics.no_tac }),
                                sh("12 <= LENGTH(APPEND(\{c17},(z : \{bs}))) && 10 <= LENGTH(APPEND(\{c17},z)) && 12+gzip_le16(\{c_cur},10) <= LENGTH(APPEND(\{c17},z)) && 0 < LENGTH(APPEND(\{c17},z)) && 1 < LENGTH(APPEND(\{c17},z)) && 2 < LENGTH(APPEND(\{c17},z)) && 3 < LENGTH(APPEND(\{c17},z))", seq([rw([@bool.ispecl(@list.List([tm(c17), tm("(z : \{bs})")]), l("LENGTH_APPEND"))]), na])),
                                @logic.split_conjs(),
                                sh("zbyte(APPEND(\{c17},(z : \{bs})),0) == 31 && zbyte(APPEND(\{c17},z),1) == 139 && zbyte(APPEND(\{c17},z),2) == 8 && zbyte(APPEND(\{c17},z),3) < 32", seq([@tactics.repeat_tac(@tactics.conj_tac), @tactics.first_assum(@tactics.match_mp_tac), arw([])])),
                                @logic.split_conjs(),
                                arw([thm("gzip_fixed"), a("ADD_CLAUSES")]),
                                      na,
                              ]),
                            ),
                            sh(
                              "sd_hdr_clean(\{s17_done}) && LENGTH(\{s17_done}) == LENGTH(\{xs}) && sd_at(\{s17_done},24) == 2 && sd_at(\{s17_done},36) == 0 && sd_at(\{s17_done},44) == 32768 && sd_at(\{s17_done},120) == val(\{flg}) && sd_at(\{s17_done},124) == 0 && sd_at(\{s17_done},128) <= 255 && sd_at(\{s17_done},136) == \{hcrc0}",
                              seq([
                                sd_fact("sd_hdr_clean_write", [xs, "132", word("word(0)")], ana),
                                sd_writes_tac(),
                                arw([w("VAL_WORD_0")]),
                              ]),
                            ),
                            @logic.split_conjs(),
                            intro_next_rank(flg, word("word(17)")),
                            sd_fact("sd_gh_valid_next", [s17_done, "\{pos_v}+\{kv}", "sd_gzip_next(\{flg},word(17))", flg, "(word(LENGTH(\{ch_v})) : Word[32])"], ana),
                            sh("sd_gzip_hdr_inv(\{s17_done},\{c17},sd_gzip_next(\{flg},word(17)),\{flg})", seq([@tactics.match_mp_tac(thm("sd_gh_next_from_17")), arw([]), na])),
                            finish_ih(s17_done, "\{pos_v}+\{kv}", "sd_gzip_next(\{flg},word(17))", flg),
                          ]),
                        ]),
                      ),
                    ])(g)
                  } else if is_ph(18) || is_ph(19) {
                    // PHASES 18 (FNAME) & 19 (FCOMMENT): NUL-terminated string scan!
                    let is18 = is_ph(18)
                    let ph_num = if is18 { 18 } else { 19 }
                    let flag_bit = if is18 { 8 } else { 16 }
                    let prev_fn = if is18 { "gzip_fixed" } else { "gzip_name" }
                    let cur_fn = if is18 { "gzip_name" } else { "gzip_comment" }
                    let next_lem = if is18 { "sd_gh_next_from_18" } else { "sd_gh_next_from_19" }
                    let avail = "(LENGTH(\{ch_v})-\{pos_v})"
                    let sl_n = "take(\{avail},drop(\{pos_v},\{ch_v}))"
                    let nk = "sd_scan_nul(\{sl_n})"
                    let c_all = "APPEND(\{c},take(LENGTH(\{ch_v}),\{ch_v}))"
                    let sl_hit = "take(\{nk}+1,drop(\{pos_v},\{ch_v}))"
                    let c_hit = "APPEND(\{c},take(\{pos_v}+\{nk}+1,\{ch_v}))"
                    seq([
                      arw([]),
                      wred,
                      rw([]),
                      @tactics.assume_tac(at("sd_scan_nul_bound", [sl_n])),
                      @logic.split_conjs(),
                      sd_fact("length_take", ["drop(\{pos_v},\{ch_v})", avail], seq([rw([thm("length_drop")]), na])),
                      @tactics.thenl(
                        @class.asm_cases_tac(tm("\{nk} == \{avail}")),
                        @list.List([
                          // Starved in phase 18 / 19 (no NUL in remaining chunk)
                          seq([
                            arw([@pair.thm("FST"), @pair.thm("SND")]),
                            sh("!(LENGTH(\{ch_v}) == \{pos_v})", na),
                            sh("APPEND(\{c_cur},\{sl_n}) == \{c_all}", seq([sh("\{pos_v}+\{avail} == LENGTH(\{ch_v})", na), arw([@equal.gsym(l("APPEND_ASSOC")), thm("sd_take_add")])])),
                            sh("LENGTH(\{c_all}) == LENGTH(\{c_cur})+\{avail}", seq([@tactics.undisch_tac(tm("APPEND(\{c_cur},\{sl_n}) == \{c_all}")), @tactics.disch_then(u => seq([rw([@equal.gsym(u)]), rw([@bool.ispecl(@list.List([tm(c_cur), tm(sl_n)]), l("LENGTH_APPEND"))])])), arw([])])),
                            sd_fact("sd_gzip_flag_self", [c_cur, sl_n, "\{flag_bit}"], na),
                            sd_fact("zbyte_append_left", [c_cur, sl_n, "3"], na),
                            @tactics.first_x_assum(u => if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm("APPEND(\{c_cur},\{sl_n})")) { seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([u]))), @tactics.assume_tac(u)]) } else { @tactics.no_tac }),
                            sh("sd_gh_valid(\{xs},LENGTH(\{ch_v}),word(\{ph_num}),\{flg},word(LENGTH(\{ch_v})))", seq([arw([thm("sd_gh_valid")]), @tactics.repeat_tac(@tactics.conj_tac), @tactics.try_tac(@logic.solve(seq([@tactics.disj2_tac, @tactics.disj2_tac, @tactics.disj2_tac, @tactics.disj1_tac, arw([]), na]))), na])),
                            sh(
                              "sd_gzip_hdr_inv(\{xs},\{c_all},word(\{ph_num}),\{flg})",
                              seq([
                                rw([thm("sd_gzip_hdr_inv")]),
                                @tactics.disj2_tac,
                                @tactics.disj2_tac,
                                @tactics.disj2_tac,
                                if is18 { @tactics.disj1_tac } else { seq([@tactics.disj2_tac, @tactics.disj1_tac]) },
                                arw([]),
                                @tactics.repeat_tac(@tactics.conj_tac),
                                @tactics.try_tac(@logic.solve(na)),
                                sd_witness(["(p0 : Num)"]),
                                @tactics.repeat_tac(@tactics.conj_tac),
                                @tactics.try_tac(@logic.solve(na)),
                                @tactics.try_tac(@logic.solve(seq([strip, @tactics.undisch_tac(tm("APPEND(\{c_cur},\{sl_n}) == \{c_all}")), @tactics.disch_then(u => seq([rw([@equal.gsym(u)]), rw([@bool.ispecl(@list.List([tm(c_cur), tm(sl_n), tm("(z : \{bs})")]), @equal.gsym(l("APPEND_ASSOC")))])])), arw([])]))),
                                // ∀ j, p0 <= j && j < LENGTH(c_all) -> !(zbyte(c_all, j) == 0)
                                gen,
                                @tactics.disch_then(@tactics.strip_assume_tac),
                                @tactics.thenl(
                                  @class.asm_cases_tac(tm("(j : Num) < LENGTH(\{c_cur})")),
                                  @list.List([
                                    seq([
                                      @tactics.undisch_tac(tm("APPEND(\{c_cur},\{sl_n}) == \{c_all}")),
                                      @tactics.disch_then(u => rw([@equal.gsym(u)])),
                                      sd_fact("zbyte_append_left", [c_cur, sl_n, "(j : Num)"], arw([])),
                                      arw([]),
                                      @tactics.first_assum(@tactics.match_mp_tac),
                                      na,
                                    ]),
                                    seq([
                                      sh("(j : Num)-LENGTH(\{c_cur}) < \{nk}", na),
                                      sh("!(EL((j : Num)-LENGTH(\{c_cur}),\{sl_n}) == word(0))", seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])),
                                      @tactics.undisch_tac(tm("APPEND(\{c_cur},\{sl_n}) == \{c_all}")),
                                      @tactics.disch_then(u => seq([rw([@equal.gsym(u)]), rw([thm("zbyte"), l("EL_APPEND")])])),
                                      arw([]),
                                      @tactics.undisch_tac(tm("!(EL((j : Num)-LENGTH(\{c_cur}),\{sl_n}) == word(0))")),
                                      rw([@equal.gsym(w("VAL_EQ")), w("VAL_WORD_0")]),
                                    ]),
                                  ]),
                                ),
                              ]),
                            ),
                            sh("word(zbyte(\{c_cur},3)) == \{flg}", seq([@tactics.undisch_tac(tm("val(\{flg}) == zbyte(\{c_cur},3)")), @tactics.disch_then(u => rw([@equal.gsym(u), w("WORD_VAL")]))])),
                            @tactics.undisch_tac(tm("word(zbyte(\{c_cur},3)) == \{flg}")),
                            @tactics.disch_then(u => rw([u])),
                            finish_starved(xs, "LENGTH(\{ch_v})", c_all, "word(\{ph_num})", flg),
                          ]),
                          // Found NUL at nk < avail -> recurse with sd_gzip_next(flg, word(18/19))!
                          seq([
                            arw([]),
                            sh("\{nk} < \{avail} && \{pos_v}+\{nk}+1 <= LENGTH(\{ch_v})", na),
                            @logic.split_conjs(),
                            sd_fact("length_take", ["drop(\{pos_v},\{ch_v})", "\{nk}+1"], seq([rw([thm("length_drop")]), na])),
                            sh("APPEND(\{c_cur},\{sl_hit}) == \{c_hit}", rw([@equal.gsym(l("APPEND_ASSOC")), thm("sd_take_add"), a("ADD_ASSOC")])),
                            sh("LENGTH(\{c_hit}) == LENGTH(\{c_cur})+\{nk}+1", seq([@tactics.undisch_tac(tm("APPEND(\{c_cur},\{sl_hit}) == \{c_hit}")), @tactics.disch_then(u => seq([rw([@equal.gsym(u)]), rw([@bool.ispecl(@list.List([tm(c_cur), tm(sl_hit)]), l("LENGTH_APPEND"))])])), arw([]), na])),
                            sd_fact("zbyte_append_left", [c_cur, sl_hit, "3"], na),
                            @tactics.first_x_assum(u => if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm("APPEND(\{c_cur},\{sl_hit})")) { seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([u]))), @tactics.assume_tac(u)]) } else { @tactics.no_tac }),
                            sh("EL(\{nk},\{sl_n}) == word(0)", seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])),
                            // Prove ∀ z, cur_fn(APPEND(c_hit, z), 0) == LENGTH(c_hit)
                            sh(
                              "∀ z : \{bs}, \{cur_fn}(APPEND(\{c_hit},z),0) == LENGTH(\{c_hit})",
                              seq([
                                strip,
                                sh("\{prev_fn}(APPEND(\{c_hit},(z : \{bs})),0) == (p0 : Num)", seq([@tactics.undisch_tac(tm("APPEND(\{c_cur},\{sl_hit}) == \{c_hit}")), @tactics.disch_then(u => seq([rw([@equal.gsym(u)]), rw([@bool.ispecl(@list.List([tm(c_cur), tm(sl_hit), tm("(z : \{bs})")]), @equal.gsym(l("APPEND_ASSOC")))])])), arw([])])),
                                sh("gzip_flag(APPEND(\{c_hit},(z : \{bs})),0,\{flag_bit})", seq([sd_fact("sd_gzip_flag_self", [c_cur, "APPEND(\{sl_hit},(z : \{bs}))", "\{flag_bit}"], na), @tactics.undisch_tac(tm("APPEND(\{c_cur},\{sl_hit}) == \{c_hit}")), @tactics.disch_then(u => seq([rw([@equal.gsym(u)]), rw([@bool.ispecl(@list.List([tm(c_cur), tm(sl_hit), tm("(z : \{bs})")]), @equal.gsym(l("APPEND_ASSOC")))])])), arw([])])),
                                sh("!((p0 : Num) == 0)", na),
                                arw([thm(cur_fn), thm("gzip_string")]),
                                @tactics.mp_tac(at("sd_gzip_nul_hit", [c_hit, "(z : \{bs})", "(p0 : Num)"])),
                                @tactics.thenl(
                                  @tactics.ants_tac,
                                  @list.List([
                                    seq([
                                      @tactics.repeat_tac(@tactics.conj_tac),
                                      @tactics.try_tac(@logic.solve(na)),
                                      // No NUL in [p0, LENGTH(c_hit)-1)
                                      @tactics.try_tac(
                                        @logic.solve(
                                          seq([
                                            gen,
                                            @tactics.disch_then(@tactics.strip_assume_tac),
                                            @tactics.thenl(
                                              @class.asm_cases_tac(tm("(j : Num) < LENGTH(\{c_cur})")),
                                              @list.List([
                                                seq([@tactics.undisch_tac(tm("APPEND(\{c_cur},\{sl_hit}) == \{c_hit}")), @tactics.disch_then(u => rw([@equal.gsym(u)])), sd_fact("zbyte_append_left", [c_cur, sl_hit, "(j : Num)"], arw([])), arw([]), @tactics.first_assum(@tactics.match_mp_tac), na]),
                                                seq([
                                                  sh("(j : Num)-LENGTH(\{c_cur}) < \{nk}", na),
                                                  sh("!(EL((j : Num)-LENGTH(\{c_cur}),\{sl_n}) == word(0))", seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])),
                                                  sd_fact("el_take", ["drop(\{pos_v},\{ch_v})", avail, "(j : Num)-LENGTH(\{c_cur})"], seq([rw([thm("length_drop")]), na])),
                                                  sd_fact("el_take", ["drop(\{pos_v},\{ch_v})", "\{nk}+1", "(j : Num)-LENGTH(\{c_cur})"], seq([rw([thm("length_drop")]), na])),
                                                  @tactics.undisch_tac(tm("APPEND(\{c_cur},\{sl_hit}) == \{c_hit}")),
                                                  @tactics.disch_then(u => seq([rw([@equal.gsym(u)]), rw([thm("zbyte"), l("EL_APPEND")])])),
                                                  arw([]),
                                                  @tactics.undisch_tac(tm("!(EL((j : Num)-LENGTH(\{c_cur}),\{sl_n}) == word(0))")),
                                                  arw([@equal.gsym(w("VAL_EQ")), w("VAL_WORD_0")]),
                                                ]),
                                              ]),
                                            ),
                                          ]),
                                        ),
                                      ),
                                      // zbyte(c_hit, LENGTH(c_hit) - 1) == 0
                                      sh("LENGTH(\{c_hit})-1 == LENGTH(\{c_cur})+\{nk}", na),
                                      sh("!(LENGTH(\{c_cur})+\{nk} < LENGTH(\{c_cur})) && LENGTH(\{c_cur})+\{nk}-LENGTH(\{c_cur}) == \{nk}", na),
                                      @logic.split_conjs(),
                                      sd_fact("el_take", ["drop(\{pos_v},\{ch_v})", avail, nk], seq([rw([thm("length_drop")]), na])),
                                      sd_fact("el_take", ["drop(\{pos_v},\{ch_v})", "\{nk}+1", nk], seq([rw([thm("length_drop")]), na])),
                                      sh("EL(\{nk},drop(\{pos_v},\{ch_v})) == word(0)", seq([@tactics.undisch_tac(tm("EL(\{nk},\{sl_n}) == word(0)")), arw([])])),
                                      @tactics.undisch_tac(tm("LENGTH(\{c_hit})-1 == LENGTH(\{c_cur})+\{nk}")),
                                      @tactics.disch_then(v => rw([v])),
                                      @tactics.undisch_tac(tm("APPEND(\{c_cur},\{sl_hit}) == \{c_hit}")),
                                      @tactics.disch_then(u => seq([rw([@equal.gsym(u)]), rw([thm("zbyte"), l("EL_APPEND")])])),
                                      arw([w("VAL_WORD_0")]),
                                    ]),
                                    @tactics.disch_then(u => arw([u])),
                                  ]),
                                ),
                              ]),
                            ),
                            intro_next_rank(flg, word("word(\{ph_num})")),
                            sd_fact("sd_gh_valid_next", [xs, "\{pos_v}+\{nk}+1", "sd_gzip_next(\{flg},word(\{ph_num}))", flg, "(word(LENGTH(\{ch_v})) : Word[32])"], ana),
                            sh("sd_gzip_hdr_inv(\{xs},\{c_hit},sd_gzip_next(\{flg},word(\{ph_num})),\{flg})", seq([@tactics.match_mp_tac(thm(next_lem)), arw([]), na])),
                            finish_ih(xs, "\{pos_v}+\{nk}+1", "sd_gzip_next(\{flg},word(\{ph_num}))", flg),
                          ]),
                        ]),
                      ),
                    ])(g)
                  } else {
                    // Phases 20 & 2 already eliminated above!
                    seq([@tactics.undisch_tac(tm("!(\{ph} == word(2))")), @tactics.undisch_tac(tm("!(\{ph} == word(20))")), arw([])])(g)
                  }
                }),
              ]),
            ]),
          ),
        ]),
      ]),
    ),
    ]),
  )

  let _ = lemma(
    "sd_gh_valid_of_hdr_inv",
    "∀ xs : \{bs}, ∀ c : \{bs}, ∀ ph : Word[32], ∀ flg : Word[32], ∀ len : Word[32], " +
    "40960 <= LENGTH(xs) && val(flg) == sd_at(xs,120) && sd_gzip_hdr_inv(xs,c,ph,flg) → " +
    "sd_gh_valid(xs,0,ph,flg,len)",
    seq([
      gen,
      @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
      rw([thm("sd_gh_valid")]),
      arw([a("LE_0")]),
      @tactics.first_x_assum(u => if @logic.head_name(@kernel.concl(u)) == "sd_gzip_hdr_inv" { @tactics.mp_tac(@simp.rewrite_rule(ths([thm("sd_gzip_hdr_inv")]))(u)) } else { @tactics.no_tac }),
      @tactics.thenl(
        @tactics.disch_then(@tactics.strip_assume_tac),
        @list.List([
          seq([@tactics.disj1_tac, arw([]), na]),
          seq([@tactics.disj2_tac, @tactics.disj1_tac, arw([]), strip, na]),
          seq([@tactics.disj2_tac, @tactics.disj2_tac, @tactics.disj1_tac, arw([]), na]),
          seq([@tactics.disj2_tac, @tactics.disj2_tac, @tactics.disj2_tac, @tactics.disj1_tac, arw([])]),
          seq([@tactics.disj2_tac, @tactics.disj2_tac, @tactics.disj2_tac, @tactics.disj1_tac, arw([])]),
          seq([@tactics.disj2_tac, @tactics.disj2_tac, @tactics.disj2_tac, @tactics.disj2_tac, @tactics.disj1_tac, arw([]), strip, na]),
          seq([@tactics.disj2_tac, @tactics.disj2_tac, @tactics.disj2_tac, @tactics.disj2_tac, @tactics.disj2_tac, arw([])]),
        ]),
      ),
    ]),
  )

  // 6. Full Gzip header step preservation (`sd_gzip_hdr_step`)
  let hdr_s = "sd_gzip_hdr_step(\{s},\{chunk},\{last})"
  let s_clr = sd_cleared(s)
  let xs_eof = "sd_write(\{s_clr},20,sd_eof_w(\{last}))"
  let v_gzip = "dec_start_win(NIL,32768)"
  let lr5 = "sd_gh_loop(5,\{xs_eof},0,word(sd_at(\{xs_eof},12)),word(sd_at(\{xs_eof},120)),\{chunk},word(0),\{clen})"
  let lr5_bad = "FST(\{lr5})"
  let lr5_xs1 = "FST(SND(\{lr5}))"
  let lr5_pos1 = "FST(SND(SND(\{lr5})))"
  let lr5_ph1 = "SND(SND(SND(\{lr5})))"
  let xs2_raw = "(if 0 < (pos1 : Num) { sd_write(sd_write((xs1 : \{bs}),136,crc32_public(word(sd_at(xs1,136)),take(pos1,\{chunk}))),0,word(pos1)) } else { xs1 })"
  let xs2_v = "(xs2 : \{bs})"
  let c1 = "APPEND(\{c},take((pos1 : Num),\{chunk}))"
  let sl20 = "take(\{kv},drop((pos1 : Num),\{chunk}))"
  let hcrc20 = "sd_gh_le2(\{sl20},sd_at(\{xs2_v},124),word(sd_at(\{xs2_v},128)))"
  let xs20_0 = "sd_write(\{xs2_v},0,word((pos1 : Num)+\{kv}))"
  let xs20_0_st = "sd_write(\{xs2_v},0,word(LENGTH(\{chunk})))"
  let xs20_save_st = "sd_write(sd_write(\{xs20_0_st},124,word(sd_at(\{xs2_v},124)+\{kv})),128,\{hcrc20})"
  let xs20_clr = "sd_write(sd_write(\{xs20_0},124,word(0)),128,word(0))"
  let c20 = "APPEND(\{c},take((pos1 : Num)+\{kv},\{chunk}))"
  let p20 = "sd_write(sd_write(\{xs20_save_st},12,word(20)),32,word(1))"
  let p_st = "sd_write(sd_write(\{xs2_v},12,(ph1 : Word[32])),32,word(1))"
  let finish_phase2 = (buf : String, pos_p : String, c_hdr : String) => {
    let xs_p2 = "sd_write(\{buf},12,word(2))"
    seq([
      arw([@pair.thm("FST"), @pair.thm("SND")]),
      sh(
        "sd_hdr_clean(\{xs_p2}) && LENGTH(\{xs_p2}) == LENGTH(\{s}) && sd_at(\{xs_p2},0) == \{pos_p} && " +
        "sd_at(\{xs_p2},12) == 2 && sd_at(\{xs_p2},24) == 2 && sd_at(\{xs_p2},36) == 0 && sd_at(\{xs_p2},40) == 0 && sd_at(\{xs_p2},44) == 32768",
        seq([
          sd_fact("sd_hdr_clean_write12", [buf, word("word(2)")], seq([wred, ana])),
          sh("sd_at(\{xs2_v},40) == 0", seq([@tactics.first_assum(u => if @logic.head_name(@kernel.concl(u)) == "sd_hdr_clean" && @basics.aconv(@kernel.rand(@kernel.concl(u)), tm(xs2_v)) { @tactics.mp_tac(u) } else { @tactics.no_tac }), rw([thm("sd_hdr_clean")]), strip, arw([])])),
          sd_writes_tac(),
          arw([@words.word_reduce_conv(tm("val((word(2) : Word[32]))"))]),
        ]),
      ),
      @logic.split_conjs(),
      sd_fact("sd_hdr_running_nil", [xs_p2], arw([])),
      @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm("sd_at(\{xs_p2},44) == 32768")) { seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([u]))), @tactics.assume_tac(u)]) } else { @tactics.no_tac }),
      arw([]),
      strip,
      @tactics.try_tac(@logic.solve(na)),
      sd_fact("zval", [pos_p], na),
      sd_fact("length_take", [chunk, pos_p], na),
      @tactics.mp_tac(thm("sd_crc32_nil")),
      @tactics.disch_then(@tactics.strip_assume_tac),
      @tactics.match_mp_tac(thm("sd_gzip_post_raw_preserves")),
      sd_witness(["(size : Num)", xs_p2, "take(\{pos_p},\{chunk})", x_raw, c_hdr, "(NIL : \{bs})", v_gzip]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(@logic.solve(arw([l("LENGTH"), l("APPEND_NIL"), thm("dec_trace_win_start")]))),
      @tactics.try_tac(@logic.solve(na)),
      @tactics.try_tac(@logic.solve(seq([arw([]), @tactics.first_assum(u => @tactics.accept_tac(u))]))),
      strip,
      @tactics.mp_tac(at("sd_raw_from_hdr_rank", ["(NIL : \{bs})", "32768", cs, last, size, "val(\{code})", "take(\{pos_p},\{chunk})", x_raw, y, "(t : StreamDecState)"])),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.first(
              @list.List([
                @tactics.first_assum(u => @tactics.accept_tac(u)),
                @logic.solve(arw([])),
                @logic.solve(na),
                @logic.solve(seq([@tactics.first_x_assum(u => if @logic.head_name(@kernel.concl(u)) == "dec_step" { @tactics.mp_tac(u) } else { @tactics.no_tac }), arw([]), @tactics.disch_then(u => @tactics.accept_tac(u))])),
              ]),
            ),
          ]),
          seq([arw([]), strip, na]),
        ]),
      ),
    ])
  }
  let _ = lemma(
    "sd_gzip_hdr_step_preserves",
    "∀ n : Num, ∀ c : \{bs}, ∀ cs : \{sd_queue}, ∀ last : Bool, ∀ size : Num, ∀ state : \{bs}, " +
    "sd_valid(state) && sd_hdr_clean(state) && sd_at(state,24) == 2 && sd_at(state,36) == 0 && sd_at(state,44) == 32768 && " +
    "15 <= sd_at(state,12) && sd_at(state,12) <= 20 && sd_at(state,120) <= 31 && " +
    "sd_gzip_hdr_inv(state,c,word(sd_at(state,12)),word(sd_at(state,120))) && " +
    "(if sd_at(state,12) == 20 { sd_at(state,136) == val(crc32(take(LENGTH(c)-sd_at(state,124),c))) } else { sd_at(state,136) == val(crc32(c)) }) && " +
    "sd_legal(cs,last) && 0 < size && LENGTH(\{chunk}) < 2147483648 && \{base}+9 < n → " +
    "(FST(\{hdr_s}) == word(0) → " +
    "  sd_running_rep(SND(\{hdr_s}),\{v_gzip}) && sd_at(SND(\{hdr_s}),0) <= LENGTH(\{chunk}) && LENGTH(SND(\{hdr_s})) == LENGTH(state) && " +
    "  (∀ code : Word[32], ∀ mid : \{bs}, ∀ x_raw : \{bs}, ∀ y : \{bs}, " +
    "    sd_raw_answer(sd_rep,SND(\{hdr_s}),\{v_gzip},drop(sd_at(SND(\{hdr_s}),0),\{chunk}),size,last,val(code),mid,x_raw,y) → " +
    "    sd_gzip_step_post(n,c,NIL,cs,val(FST(sd_gzip_post_raw(mid,word(sd_at(SND(\{hdr_s}),0)),y,\{chunk},word(0),\{clen},sd_eof_w(last),code))),SND(sd_gzip_post_raw(mid,word(sd_at(SND(\{hdr_s}),0)),y,\{chunk},word(0),\{clen},sd_eof_w(last),code)),take(sd_at(SND(sd_gzip_post_raw(mid,word(sd_at(SND(\{hdr_s}),0)),y,\{chunk},word(0),\{clen},sd_eof_w(last),code)),0),\{chunk}),y))) && " +
    "(!(FST(\{hdr_s}) == word(0)) → sd_gzip_step_post(n,c,NIL,cs,val(FST(\{hdr_s})),SND(\{hdr_s}),take(sd_at(SND(\{hdr_s}),0),\{chunk}),NIL))",
    seq([
      gen,
      @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
      sh("40960 <= LENGTH(\{s})", seq([@tactics.first_assum(u => if @logic.head_name(@kernel.concl(u)) == "sd_hdr_clean" { @tactics.mp_tac(u) } else { @tactics.no_tac }), rw([thm("sd_hdr_clean")]), strip, arw([])])),
      sd_fact("zval", ["LENGTH(\{chunk})"], na),
      sd_fact("zval", ["sd_at(\{s},12)"], na),
      sd_fact("zval", ["sd_at(\{s},120)"], na),
      // Prove xs_eof preserves sd_hdr_clean and all header cells
      sh(
        "sd_hdr_clean(\{xs_eof}) && LENGTH(\{xs_eof}) == LENGTH(\{s}) && sd_at(\{xs_eof},0) == 0 && " +
        "sd_at(\{xs_eof},12) == sd_at(state,12) && sd_at(\{xs_eof},24) == 2 && sd_at(\{xs_eof},36) == 0 && sd_at(\{xs_eof},44) == 32768 && " +
        "sd_at(\{xs_eof},120) == sd_at(state,120) && sd_at(\{xs_eof},124) == sd_at(state,124) && " +
        "sd_at(\{xs_eof},128) == sd_at(state,128) && sd_at(\{xs_eof},132) == sd_at(state,132) && sd_at(\{xs_eof},136) == sd_at(state,136)",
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
      sh("sd_gh_rank(word(sd_at(\{xs_eof},12))) <= 5", seq([arw([thm("sd_gh_rank")]), @class.cond_cases_tac, na])),
      sh(
        "sd_gzip_hdr_inv(\{xs_eof},APPEND(\{c},take(0,\{chunk})),word(sd_at(\{xs_eof},12)),word(sd_at(\{xs_eof},120)))",
        seq([@tactics.undisch_tac(tm("sd_gzip_hdr_inv(\{s},\{c},word(sd_at(\{s},12)),word(sd_at(\{s},120)))")), rw([thm("sd_gzip_hdr_inv"), @wasm.thm("take"), l("APPEND_NIL")]), arw([])]),
      ),
      sh(
        "sd_gh_valid(\{xs_eof},0,word(sd_at(\{xs_eof},12)),word(sd_at(\{xs_eof},120)),\{clen})",
        seq([
          @tactics.match_mp_tac(thm("sd_gh_valid_of_hdr_inv")),
          sd_witness(["APPEND(\{c},take(0,\{chunk}))"]),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.try_tac(@logic.solve(seq([@tactics.first_assum(t => @tactics.accept_tac(t))]))),
          arw([]),
          na,
        ]),
      ),
      // Apply sd_gh_loop_preserves with r = 5!
      @tactics.mp_tac(at("sd_gh_loop_preserves", ["5", xs_eof, "0", word("word(sd_at(\{xs_eof},12))"), word("word(sd_at(\{xs_eof},120))"), chunk, c, "sd_at(\{xs_eof},136)"])),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([
            @tactics.undisch_tac(tm("sd_gh_valid(\{xs_eof},0,word(sd_at(\{xs_eof},12)),word(sd_at(\{xs_eof},120)),\{clen})")),
            @tactics.undisch_tac(tm("sd_gzip_hdr_inv(\{xs_eof},APPEND(\{c},take(0,\{chunk})),word(sd_at(\{xs_eof},12)),word(sd_at(\{xs_eof},120)))")),
            @tactics.undisch_tac(tm("sd_gh_rank(word(sd_at(\{xs_eof},12))) <= 5")),
            @tactics.disch_then(ur => @tactics.disch_then(ui => @tactics.disch_then(uv => rw([ur, ui, uv])))),
            arw([a("LE_0")]),
            na,
          ]),
          @tactics.disch_then(@tactics.strip_assume_tac),
        ]),
      ),
      // Alias (lbad, xs1, pos1, ph1) to atomic variables!
      sh("∃ lbad : Bool, ∃ xs1 : \{bs}, ∃ pos1 : Num, ∃ ph1 : Word[32], \{lr5} == (lbad,xs1,pos1,ph1)", seq([sd_witness([lr5_bad, lr5_xs1, lr5_pos1, lr5_ph1]), rw([@pair.thm("PAIR")])])),
      @tactics.first_x_assum(u => if @basics.is_exists(@kernel.concl(u)) { @tactics.strip_assume_tac(u) } else { @tactics.no_tac }),
      rw([thm("sd_gzip_hdr_step"), thm("sd_gzip_hdr_out"), w("VAL_WORD_0"), @wasm.thm("drop")]),
      @tactics.first_x_assum(u => {
        if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm(lr5)) {
          seq([
            @tactics.rule_assum_tac(@simp.rewrite_rule(ths([u, @pair.thm("FST"), @pair.thm("SND")]))),
            rw([u, @pair.thm("FST"), @pair.thm("SND")]),
          ])
        } else {
          @tactics.no_tac
        }
      }),
      // Split on lbad
      @tactics.thenl(
        @class.asm_cases_tac(tm("(lbad : Bool)")),
        @list.List([
          // Branch 1: lbad == true -> Invalid (-1)
          seq([
            arw([@pair.thm("FST"), @pair.thm("SND")]),
            wred,
            rw([]),
            @tactics.first_x_assum(u => if @basics.is_imp(@kernel.concl(u)) && @basics.aconv(@basics.dest_imp(@kernel.concl(u)).0, tm("(lbad : Bool)")) { @tactics.mp_tac(u) } else { @tactics.no_tac }),
            arw([]),
            @tactics.disch_then(@tactics.strip_assume_tac),
            sd_fact("length_take", [chunk, "(pos1 : Num)"], na),
            arw([thm("sd_gzip_step_post")]),
            @tactics.disj1_tac,
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                seq([@tactics.mp_tac(at("sd_queue_suffix", [cs, "(pos1 : Num)"])), arw([])]),
                seq([
                  rw([thm("sd_gzip_final")]),
                  @tactics.disj2_tac,
                  @tactics.disj1_tac,
                  strip,
                  @tactics.match_mp_tac(thm("sd_gzip_invalid_member")),
                  arw([]),
                ]),
              ]),
            ),
          ]),
          // Branch 2: !lbad
          seq([
            arw([]),
            @tactics.first_x_assum(u => if @basics.is_imp(@kernel.concl(u)) && @basics.aconv(@basics.dest_imp(@kernel.concl(u)).0, tm("!(lbad : Bool)")) { @tactics.mp_tac(u) } else { @tactics.no_tac }),
            arw([]),
            @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
            // Show that if 0 < pos1 then initial phase != 20 (since ph == 20 implies pos1 == 0!)
            sh(
              "0 < (pos1 : Num) → !(sd_at(\{s},12) == 20)",
              seq([
                strip,
                sh("(pos1 : Num) == 0", seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])),
                na,
              ]),
            ),
            // Alias xs2_raw to atomic xs2
            sh("∃ xs2 : \{bs}, \{xs2_raw} == xs2", seq([@tactics.exists_tac(tm(xs2_raw)), rw([])])),
            @tactics.first_x_assum(u => if @basics.is_exists(@kernel.concl(u)) { @tactics.strip_assume_tac(u) } else { @tactics.no_tac }),
            sh(
              "sd_hdr_clean(\{xs2_v}) && LENGTH(\{xs2_v}) == LENGTH(\{s}) && sd_at(\{xs2_v},0) == (pos1 : Num) && " +
              "sd_at(\{xs2_v},24) == 2 && sd_at(\{xs2_v},36) == 0 && sd_at(\{xs2_v},44) == 32768 && " +
              "sd_at((xs1 : \{bs}),120) == sd_at(\{xs2_v},120) && sd_at(xs1,124) == sd_at(\{xs2_v},124) && " +
              "sd_at(xs1,128) == sd_at(\{xs2_v},128) && sd_at(xs1,132) == sd_at(\{xs2_v},132) && " +
              "(if (ph1 : Word[32]) == word(20) { sd_at(\{xs2_v},136) == val(crc32(take(LENGTH(\{c1})-sd_at(\{xs2_v},124),\{c1}))) } else { sd_at(\{xs2_v},136) == val(crc32(\{c1})) })",
              seq([
                @tactics.first_x_assum(u => if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.rhs(@kernel.concl(u)), tm(xs2_v)) { rw([@equal.gsym(u)]) } else { @tactics.no_tac }),
                @tactics.thenl(
                  @class.asm_cases_tac(tm("0 < (pos1 : Num)")),
                  @list.List([
                    seq([
                      sh("!(sd_at(\{s},12) == 20)", seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])),
                      sh("sd_at(\{s},136) == val(crc32(\{c}))", seq([@tactics.undisch_tac(tm("(if sd_at(\{s},12) == 20 { sd_at(\{s},136) == val(crc32(take(LENGTH(\{c})-sd_at(\{s},124),\{c}))) } else { sd_at(\{s},136) == val(crc32(\{c})) })")), arw([])])),
                      sh("!((ph1 : Word[32]) == word(20)) || sd_at((xs1 : \{bs}),124) == 0", seq([@tactics.first_assum(@tactics.match_mp_tac), @tactics.disj1_tac, rw([@equal.gsym(w("VAL_EQ"))]), wred, arw([])])),
                      sd_fact("zval", ["(pos1 : Num)"], na),
                      arw([thm("sd_crc32_update")]),
                      @tactics.thenl(
                        @tactics.conj_tac,
                        @list.List([
                          seq([
                            @tactics.match_mp_tac(thm("sd_hdr_clean_write")),
                            @tactics.repeat_tac(@tactics.conj_tac),
                            @tactics.try_tac(@logic.solve(seq([sd_writes_tac(), na]))),
                            @tactics.match_mp_tac(thm("sd_hdr_clean_write")),
                            arw([]),
                            na,
                          ]),
                          seq([
                            sd_writes_tac(),
                            arw([]),
                            @class.cond_cases_tac,
                            @tactics.try_tac(@logic.solve(arw([]))),
                            @tactics.undisch_tac(tm("!((ph1 : Word[32]) == word(20)) || sd_at((xs1 : \{bs}),124) == 0")),
                            arw([]),
                            @tactics.disch_then(u => rw([u, a("SUB_0"), thm("sd_take_all")])),
                          ]),
                        ]),
                      ),
                    ]),
                    seq([
                      arw([]),
                      sh("(pos1 : Num) == 0", na),
                      sh("(xs1 : \{bs}) == \{xs_eof} && (ph1 : Word[32]) == word(sd_at(\{s},12))", seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])),
                      @logic.split_conjs(),
                      arw([@wasm.thm("take"), l("APPEND_NIL"), @equal.gsym(w("VAL_EQ")), @words.word_reduce_conv(tm("val((word(20) : Word[32]))"))]),
                    ]),
                  ]),
                ),
              ]),
            ),
            @logic.split_conjs(),
            // Substitute xs2_raw -> xs2 in the goal!
            @tactics.first_x_assum(u => if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.rhs(@kernel.concl(u)), tm(xs2_v)) { rw([u]) } else { @tactics.no_tac }),
            // Transfer sd_gzip_hdr_inv from xs1 to xs2
            sh("sd_gzip_hdr_inv(\{xs2_v},\{c1},(ph1 : Word[32]),word(sd_at(\{xs2_v},120)))", seq([@tactics.undisch_tac(tm("sd_gzip_hdr_inv((xs1 : \{bs}),\{c1},(ph1 : Word[32]),word(sd_at((xs1 : \{bs}),120)))")), rw([thm("sd_gzip_hdr_inv")]), arw([])])),
            sd_fact("zval", ["sd_at(\{xs2_v},120)"], seq([@tactics.mp_tac(at("sd_at_bound", [xs2_v, "120"])), na])),
            // Split on ph1 == word(20) vs ph1 == word(2) vs other (starve/EOF)
            @tactics.thenl(
              @class.asm_cases_tac(tm("(ph1 : Word[32]) == word(20)")),
              @list.List([
                // PHASE 20 (FHCRC)
                seq([
                  arw([a("ADD_CLAUSES")]),
                  // Extract s0 from sd_gzip_hdr_inv(xs2, c1, word(20), flg)
                  @tactics.first_x_assum(u => if @logic.head_name(@kernel.concl(u)) == "sd_gzip_hdr_inv" && @basics.aconv(parts(@kernel.concl(u))[0], tm(xs2_v)) { @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("sd_gzip_hdr_inv")]))(u)) } else { @tactics.no_tac }),
                  @tactics.try_tac(@logic.solve(seq([@tactics.first_assum(u => if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm("(ph1 : Word[32])")) && !@basics.aconv(@equal.rhs(@kernel.concl(u)), tm("(word(20) : Word[32])")) { seq([@tactics.mp_tac(u), arw([@equal.gsym(w("VAL_EQ"))]), wred, calc, rw([])]) } else { @tactics.no_tac })]))),
                  intro_min("2-sd_at(\{xs2_v},124)", "LENGTH(\{chunk})-(pos1 : Num)"),
                  sd_fact("length_take", ["drop((pos1 : Num),\{chunk})", kv], seq([rw([thm("length_drop")]), na])),
                  sd_fact("zval", ["(pos1 : Num)+\{kv}"], na),
                  sh("APPEND(\{c1},\{sl20}) == \{c20} && LENGTH(\{c20}) == (s0 : Num)+sd_at(\{xs2_v},124)+\{kv}", seq([
                    @tactics.thenl(@tactics.conj_tac, @list.List([rw([@equal.gsym(l("APPEND_ASSOC")), thm("sd_take_add")]), seq([rw([@equal.gsym(thm("sd_take_add"))]), rw([l("APPEND_ASSOC")]), rw([@bool.ispecl(@list.List([tm(c1), tm(sl20)]), l("LENGTH_APPEND"))]), arw([]), na])])),
                  ])),
                  @logic.split_conjs(),
                  sh("take((s0 : Num),\{c20}) == take(s0,\{c1}) && LENGTH(\{c1})-sd_at(\{xs2_v},124) == s0", seq([
                    @tactics.thenl(@tactics.conj_tac, @list.List([seq([@tactics.undisch_tac(tm("APPEND(\{c1},\{sl20}) == \{c20}")), @tactics.disch_then(u => rw([@equal.gsym(u)])), @tactics.match_mp_tac(thm("take_append_left")), na]), na])),
                  ])),
                  @logic.split_conjs(),
                  sh(
                    "sd_at(\{xs2_v},136) == val(crc32(take((s0 : Num),\{c20})))",
                    seq([
                      @tactics.undisch_tac(tm("(if (ph1 : Word[32]) == word(20) { sd_at(\{xs2_v},136) == val(crc32(take(LENGTH(\{c1})-sd_at(\{xs2_v},124),\{c1}))) } else { sd_at(\{xs2_v},136) == val(crc32(\{c1})) })")),
                      arw([]),
                    ]),
                  ),
                  @tactics.thenl(
                    @class.asm_cases_tac(tm("sd_at(\{xs2_v},124)+\{kv} < 2")),
                    @list.List([
                      // Phase 20 starve or EOF
                      seq([
                        arw([@pair.thm("FST"), @pair.thm("SND")]),
                        sh("(pos1 : Num)+\{kv} == LENGTH(\{chunk})", seq([sh("\{kv} == LENGTH(\{chunk})-(pos1 : Num)", seq([@tactics.first_assum(@tactics.match_mp_tac), na])), na])),
                        @tactics.thenl(
                          @class.asm_cases_tac(tm(last)),
                          @list.List([
                            // Phase 20 EOF -> Invalid (-1)
                            seq([
                              arw([thm("sd_eof_w")]),
                              wred,
                              rw([]),
                              wred,
                              sd_fact("sd_queue_eof_nil", [cs, last], arw([])),
                              sh("sd_at(sd_write(sd_write(\{xs20_save_st},12,word(11)),32,word(4294967295)),0) == LENGTH(\{chunk})", seq([sd_writes_tac(), arw([])])),
                              arw([thm("sd_gzip_step_post"), thm("sd_take_all")]),
                              @tactics.disj1_tac,
                              @tactics.thenl(
                                @tactics.conj_tac,
                                @list.List([
                                  seq([@tactics.mp_tac(at("sd_queue_suffix", [cs, "LENGTH(\{chunk})"])), arw([thm("sd_take_all")])]),
                                  seq([
                                    rw([thm("sd_gzip_final"), arith("!(4294967295 == 0)")]),
                                    @tactics.disj1_tac,
                                    strip,
                                    arw([l("APPEND_NIL")]),
                                    @tactics.match_mp_tac(thm("sd_gzip_invalid_member")),
                                    sh("\{c20} == APPEND(\{c},\{chunk})", arw([thm("sd_take_all")])),
                                    sh("APPEND(\{c1},\{sl20}) == APPEND(\{c},\{chunk})", seq([@tactics.undisch_tac(tm("APPEND(\{c1},\{sl20}) == \{c20}")), @tactics.undisch_tac(tm("\{c20} == APPEND(\{c},\{chunk})")), @tactics.disch_then(u => rw([u])), @tactics.disch_then(u => @tactics.accept_tac(u))])),
                                    sh("gzip_comment(APPEND(\{c},\{chunk}),0) == (s0 : Num)", seq([@tactics.undisch_tac(tm("APPEND(\{c1},\{sl20}) == APPEND(\{c},\{chunk})")), @tactics.disch_then(u => rw([@equal.gsym(u)])), arw([])])),
                                    sh("gzip_flag(APPEND(\{c},\{chunk}),0,2)", seq([@tactics.undisch_tac(tm("APPEND(\{c1},\{sl20}) == APPEND(\{c},\{chunk})")), @tactics.disch_then(u => rw([@equal.gsym(u)])), sd_fact("sd_gzip_flag_self", [c1, sl20, "2"], na), arw([])])),
                                    sh("LENGTH(APPEND(\{c},\{chunk})) == (s0 : Num)+sd_at(\{xs2_v},124)+\{kv}", seq([@tactics.undisch_tac(tm("LENGTH(\{c20}) == (s0 : Num)+sd_at(\{xs2_v},124)+\{kv}")), @tactics.undisch_tac(tm("\{c20} == APPEND(\{c},\{chunk})")), @tactics.disch_then(u => rw([u])), @tactics.disch_then(u => @tactics.accept_tac(u))])),
                                    sh("!((s0 : Num) == 0) && !(s0+2 <= s0+sd_at(\{xs2_v},124)+\{kv}) && s0-0 == s0", na),
                                    arw([thm("gzip_parse_header"), thm("gzip_checked"), thm("gzip_count")]),
                                  ]),
                                ]),
                              ),
                            ]),
                            // Phase 20 starve -> rc = 1, phase 20
                            seq([
                              arw([thm("sd_eof_w")]),
                              wred,
                              rw([]),
                              wred,
                              sd_fact("sd_queue_starve_lt", [cs, last], arw([])),
                              sd_fact("zval", ["sd_at(\{xs2_v},124)+\{kv}"], na),
                              sh("val(\{hcrc20}) <= 255 && (sd_at(\{xs2_v},124)+\{kv} == 1 → val(\{hcrc20}) == zbyte(\{c20},(s0 : Num)))", seq([
                                @tactics.thenl(
                                  @class.asm_cases_tac(tm("\{kv} == 0")),
                                  @list.List([
                                    seq([
                                      sh("(pos1 : Num) == LENGTH(\{chunk})", na),
                                      arw([@wasm.thm("take"), thm("sd_gh_le2"), a("ADD_CLAUSES")]),
                                      sd_fact("zval", ["sd_at(\{xs2_v},128)"], na),
                                      arw([]),
                                      strip,
                                      sh("sd_at(\{xs2_v},128) == zbyte(\{c1},(s0 : Num))", seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])),
                                      arw([]),
                                    ]),
                                    seq([
                                      sh("sd_at(\{xs2_v},124) == 0 && \{kv} == 1 && LENGTH(\{c1}) == (s0 : Num)", na),
                                      @logic.split_conjs(),
                                      sh("take(1,drop((pos1 : Num),\{chunk})) == [EL((pos1 : Num),\{chunk})]", seq([rw([arith("1 == SUC(0)")]), sd_fact("sd_take_suc", ["drop((pos1 : Num),\{chunk})", "0"], seq([rw([thm("length_drop")]), na])), sd_fact("el_drop", [chunk, "(pos1 : Num)", "0"], na), arw([@wasm.thm("take"), l("APPEND"), a("ADD_CLAUSES")])])),
                                      sh(
                                        "APPEND(\{c1},[EL((pos1 : Num),\{chunk})]) == APPEND(\{c},take(LENGTH(\{chunk}),\{chunk}))",
                                        seq([
                                          sh("(pos1 : Num)+1 == LENGTH(\{chunk})", na),
                                          @tactics.undisch_tac(tm("(pos1 : Num)+1 == LENGTH(\{chunk})")),
                                          @tactics.disch_then(u => rw([@equal.gsym(u)])),
                                          @tactics.undisch_tac(tm("take(1,drop((pos1 : Num),\{chunk})) == [EL((pos1 : Num),\{chunk})]")),
                                          @tactics.disch_then(u => rw([@equal.gsym(u), @equal.gsym(l("APPEND_ASSOC")), thm("sd_take_add")])),
                                        ]),
                                      ),
                                      @tactics.assume_tac(at("val_byte_bound", ["EL((pos1 : Num),\{chunk})"])),
                                      arw([thm("sd_gh_le2"), thm("sd_val_zx8")]),
                                      strip,
                                      @tactics.try_tac(@logic.solve(na)),
                                      @tactics.undisch_tac(tm("APPEND(\{c1},[EL((pos1 : Num),\{chunk})]) == APPEND(\{c},take(LENGTH(\{chunk}),\{chunk}))")),
                                      @tactics.disch_then(u => rw([@equal.gsym(u)])),
                                      arw([thm("zbyte")]),
                                      sh("(s0 : Num) < LENGTH(APPEND(\{c1},[EL((pos1 : Num),\{chunk})]))", seq([rw([@bool.ispecl(@list.List([tm(c1), tm("[EL((pos1 : Num),\{chunk})]")]), l("LENGTH_APPEND")), l("LENGTH")]), na])),
                                      sh("!((s0 : Num) < LENGTH(\{c1})) && s0-LENGTH(\{c1}) == 0", na),
                                      arw([l("EL_APPEND"), l("EL"), l("HD")]),
                                    ]),
                                  ]),
                                ),
                              ])),
                              @logic.split_conjs(),
                              sh(
                                "sd_hdr_clean(\{p20}) && LENGTH(\{p20}) == LENGTH(\{s}) && sd_at(\{p20},0) == LENGTH(\{chunk}) && " +
                                "sd_at(\{p20},12) == 20 && sd_at(\{p20},24) == 2 && sd_at(\{p20},32) == 1 && sd_at(\{p20},36) == 0 && sd_at(\{p20},44) == 32768 && " +
                                "sd_at(\{p20},120) == sd_at(\{xs2_v},120) && sd_at(\{p20},124) == sd_at(\{xs2_v},124)+\{kv} && " +
                                "sd_at(\{p20},128) == val(\{hcrc20}) && sd_at(\{p20},136) == val(crc32(take((s0 : Num),\{c20})))",
                                seq([
                                  sd_fact("sd_hdr_clean_write", [xs2_v, "0", word("word(LENGTH(\{chunk}))")], ana),
                                  sd_fact("sd_write_other32", [xs2_v, "0", word("word(LENGTH(\{chunk}))"), "24"], na),
                                  sd_fact("sd_hdr_clean_write", [xs20_0_st, "124", word("word(sd_at(\{xs2_v},124)+\{kv})")], ana),
                                  sd_fact("sd_write_other32", [xs20_0_st, "124", word("word(sd_at(\{xs2_v},124)+\{kv})"), "24"], seq([sd_writes_tac(), na])),
                                  sd_fact("sd_hdr_clean_write", ["sd_write(\{xs20_0_st},124,word(sd_at(\{xs2_v},124)+\{kv}))", "128", hcrc20], ana),
                                  sd_fact("sd_write_other32", ["sd_write(\{xs20_0_st},124,word(sd_at(\{xs2_v},124)+\{kv}))", "128", hcrc20, "24"], seq([sd_writes_tac(), na])),
                                  sd_fact("sd_hdr_clean_write12", [xs20_save_st, word("word(20)")], seq([wred, ana])),
                                  sd_fact("sd_write_other32", [xs20_save_st, "12", word("word(20)"), "24"], seq([sd_writes_tac(), na])),
                                  sd_fact("sd_hdr_clean_write", ["sd_write(\{xs20_save_st},12,word(20))", "32", word("word(1)")], ana),
                                  sd_writes_tac(),
                                  arw([@words.word_reduce_conv(tm("val((word(20) : Word[32]))")), w("VAL_WORD_1")]),
                                ]),
                              ),
                              @logic.split_conjs(),
                              sh("sd_valid(\{p20})", valid_from_clean(p20)),
                              arw([thm("sd_gzip_step_post"), thm("sd_take_all")]),
                              @tactics.disj2_tac,
                              @tactics.thenl(
                                @tactics.conj_tac,
                                @list.List([
                                  rw([arith("!(1 == 2)"), thm("sd_queue_input")]),
                                  seq([
                                    rw([arith("!(1 == 2)"), thm("sd_gzip_live_n")]),
                                    @tactics.disj1_tac,
                                    sh("\{c20} == APPEND(\{c},\{chunk})", arw([thm("sd_take_all")])),
                                    sh("APPEND(\{c1},\{sl20}) == APPEND(\{c},\{chunk})", seq([@tactics.undisch_tac(tm("APPEND(\{c1},\{sl20}) == \{c20}")), @tactics.undisch_tac(tm("\{c20} == APPEND(\{c},\{chunk})")), @tactics.disch_then(u => rw([u])), @tactics.disch_tac, arw([])])),
                                    sh(
                                      "zbyte(APPEND(\{c},\{chunk}),3) == zbyte(\{c1},3) && gzip_flag(APPEND(\{c},\{chunk}),0,2) && " +
                                      "LENGTH(APPEND(\{c},\{chunk})) == (s0 : Num)+sd_at(\{xs2_v},124)+\{kv} && " +
                                      "sd_at(\{p20},136) == val(crc32(take((s0 : Num),APPEND(\{c},\{chunk})))) && " +
                                      "(sd_at(\{xs2_v},124)+\{kv} == 1 → val(\{hcrc20}) == zbyte(APPEND(\{c},\{chunk}),(s0 : Num)))",
                                      seq([
                                        sd_fact("zbyte_append_left", [c1, sl20, "3"], na),
                                        sd_fact("sd_gzip_flag_self", [c1, sl20, "2"], na),
                                        @tactics.undisch_tac(tm("zbyte(APPEND(\{c1},\{sl20}),3) == zbyte(\{c1},3)")),
                                        @tactics.undisch_tac(tm("gzip_flag(APPEND(\{c1},\{sl20}),0,2) == gzip_flag(\{c1},0,2)")),
                                        @tactics.undisch_tac(tm("LENGTH(\{c20}) == (s0 : Num)+sd_at(\{xs2_v},124)+\{kv}")),
                                        @tactics.undisch_tac(tm("sd_at(\{p20},136) == val(crc32(take((s0 : Num),\{c20})))")),
                                        @tactics.undisch_tac(tm("sd_at(\{xs2_v},124)+\{kv} == 1 → val(\{hcrc20}) == zbyte(\{c20},(s0 : Num))")),
                                        @tactics.undisch_tac(tm("\{c20} == APPEND(\{c},\{chunk})")),
                                        @tactics.undisch_tac(tm("APPEND(\{c1},\{sl20}) == APPEND(\{c},\{chunk})")),
                                        @tactics.disch_then(u1 => @tactics.disch_then(u2 => rw([u1, u2]))),
                                        @tactics.disch_tac,
                                        @tactics.disch_tac,
                                        @tactics.disch_tac,
                                        @tactics.disch_tac,
                                        @tactics.disch_tac,
                                        @tactics.repeat_tac(@tactics.conj_tac),
                                        @tactics.first(
                                          @list.List([
                                            @tactics.first_assum(u => @tactics.accept_tac(u)),
                                            @logic.solve(arw([])),
                                          ]),
                                        ),
                                      ]),
                                    ),
                                    @logic.split_conjs(),
                                    sh("LENGTH(APPEND(\{c},\{chunk}))-(sd_at(\{xs2_v},124)+\{kv}) == (s0 : Num)", na),
                                    sh("((s0 : Num)+sd_at(\{xs2_v},124)+\{kv})-(sd_at(\{xs2_v},124)+\{kv}) == (s0 : Num)", na),
                                    sh("take((s0 : Num),APPEND(\{c},\{chunk})) == take(s0,\{c1})", seq([@tactics.undisch_tac(tm("\{c20} == APPEND(\{c},\{chunk})")), @tactics.disch_then(u => rw([@equal.gsym(u)])), arw([])])),
                                    sh(
                                      "sd_gzip_hdr_inv(\{p20},APPEND(\{c},\{chunk}),word(20),word(sd_at(\{xs2_v},120)))",
                                      seq([
                                        rw([thm("sd_gzip_hdr_inv")]),
                                        @tactics.disj2_tac,
                                        @tactics.disj2_tac,
                                        @tactics.disj2_tac,
                                        @tactics.disj2_tac,
                                        @tactics.disj2_tac,
                                        @tactics.disj1_tac,
                                        arw([]),
                                        @tactics.repeat_tac(@tactics.conj_tac),
                                        @tactics.try_tac(@logic.solve(na)),
                                        sd_witness(["(s0 : Num)"]),
                                        arw([]),
                                        @tactics.repeat_tac(@tactics.conj_tac),
                                        @tactics.try_tac(@logic.solve(na)),
                                        strip,
                                        @tactics.undisch_tac(tm("APPEND(\{c1},\{sl20}) == APPEND(\{c},\{chunk})")),
                                        @tactics.disch_then(u => seq([rw([@equal.gsym(u)]), rw([@bool.ispecl(@list.List([tm(c1), tm(sl20), tm("(z : \{bs})")]), @equal.gsym(l("APPEND_ASSOC")))])])),
                                        arw([]),
                                      ]),
                                    ),
                                    arw([l("APPEND")]),
                                    na,
                                  ]),
                                ]),
                              ),
                            ]),
                          ]),
                        ),
                      ]),
                      // Phase 20 complete (cnt20 + k == 2): check FHCRC!
                      seq([
                        arw([]),
                        sh("sd_at(\{xs2_v},124)+\{kv} == 2 && LENGTH(\{c20}) == (s0 : Num)+2", na),
                        @logic.split_conjs(),
                        // Show hcrc20 == word(gzip_le16(c20, s0))
                        sh(
                          "\{hcrc20} == word(gzip_le16(\{c20},(s0 : Num)))",
                          seq([
                            sh("LENGTH(drop((s0 : Num),\{c20})) == 2", seq([rw([thm("length_drop")]), na])),
                            sd_fact("sd_gh_le2_len2", ["drop((s0 : Num),\{c20})", word("word(0)")], arw([])),
                            sd_fact("sd_gzip_le16_drop", [c20, "(s0 : Num)"], na),
                            sh(
                              "\{hcrc20} == sd_gh_le2(drop((s0 : Num),\{c20}),0,word(0))",
                              seq([
                                @tactics.thenl(
                                  @class.asm_cases_tac(tm("sd_at(\{xs2_v},124) == 0")),
                                  @list.List([
                                    seq([
                                      sh("drop((s0 : Num),\{c20}) == \{sl20}", seq([@tactics.undisch_tac(tm("APPEND(\{c1},\{sl20}) == \{c20}")), @tactics.disch_then(u => rw([@equal.gsym(u)])), sh("LENGTH(\{c1}) == (s0 : Num)", na), @tactics.mp_tac(at("drop_append_len", [c1, sl20, "0"])), arw([a("ADD_CLAUSES"), @wasm.thm("drop")])])),
                                      sh("LENGTH(\{sl20}) == 2", na),
                                      sd_fact("sd_gh_le2_len2", [sl20, word("word(sd_at(\{xs2_v},128))")], ana),
                                      sd_fact("sd_gh_le2_len2", [sl20, word("word(0)")], ana),
                                      @tactics.undisch_tac(tm("drop((s0 : Num),\{c20}) == \{sl20}")),
                                      @tactics.disch_then(u => rw([u])),
                                      rw([@equal.gsym(w("VAL_EQ"))]),
                                      arw([]),
                                    ]),
                                    seq([
                                      sh("sd_at(\{xs2_v},124) == 1 && \{kv} == 1 && LENGTH(\{c1}) == (s0 : Num)+1", na),
                                      @logic.split_conjs(),
                                      sh("drop((s0 : Num),\{c20}) == APPEND([EL(s0,\{c1})],\{sl20})", seq([
                                        @tactics.undisch_tac(tm("APPEND(\{c1},\{sl20}) == \{c20}")),
                                        @tactics.disch_then(u => rw([@equal.gsym(u)])),
                                        sd_fact("drop_append_left", [c1, sl20, "(s0 : Num)"], na),
                                        sd_fact("sd_drop_suc_cons", ["(s0 : Num)", c1], na),
                                        sh("drop(SUC((s0 : Num)),\{c1}) == NIL", seq([@tactics.match_mp_tac(thm("sd_len_zero")), rw([thm("length_drop")]), na])),
                                        arw([]),
                                      ])),
                                      sh("sd_gh_le2([EL((s0 : Num),\{c1})],0,word(0)) == word(sd_at(\{xs2_v},128))", seq([
                                        sh("sd_at(\{xs2_v},128) == val(EL((s0 : Num),\{c1}))", seq([rw([@equal.gsym(thm("zbyte"))]), @tactics.first_assum(@tactics.match_mp_tac), arw([])])),
                                        @tactics.assume_tac(at("val_byte_bound", ["EL((s0 : Num),\{c1})"])),
                                        rw([thm("sd_gh_le2"), @equal.gsym(w("VAL_EQ")), thm("sd_val_zx8")]),
                                        sd_fact("zval", ["sd_at(\{xs2_v},128)"], na),
                                        arw([]),
                                      ])),
                                      arw([thm("sd_gh_le2_append"), l("LENGTH"), a("ADD_CLAUSES"), arith("SUC(0) == 1")]),
                                    ]),
                                  ]),
                                ),
                              ]),
                            ),
                            rw([@equal.gsym(w("VAL_EQ"))]),
                            sd_fact("zval", ["gzip_le16(\{c20},(s0 : Num))"], na),
                            arw([]),
                          ]),
                        ),
                        sh(
                          "sd_hdr_clean(\{xs20_clr}) && LENGTH(\{xs20_clr}) == LENGTH(\{s}) && sd_at(\{xs20_clr},0) == (pos1 : Num)+\{kv} && " +
                          "sd_at(\{xs20_clr},24) == 2 && sd_at(\{xs20_clr},36) == 0 && sd_at(\{xs20_clr},44) == 32768 && " +
                          "sd_at(\{xs20_clr},136) == val(crc32(take((s0 : Num),\{c20})))",
                          seq([
                            sd_fact("sd_hdr_clean_write", [xs2_v, "0", word("word((pos1 : Num)+\{kv})")], ana),
                            sd_fact("sd_write_other32", [xs2_v, "0", word("word((pos1 : Num)+\{kv})"), "24"], na),
                            sd_fact("sd_hdr_clean_write", [xs20_0, "124", word("word(0)")], ana),
                            sd_fact("sd_write_other32", [xs20_0, "124", word("word(0)"), "24"], seq([sd_writes_tac(), na])),
                            sd_fact("sd_hdr_clean_write", ["sd_write(\{xs20_0},124,word(0))", "128", word("word(0)")], ana),
                            sd_writes_tac(),
                            arw([w("VAL_WORD_0")]),
                          ]),
                        ),
                        @logic.split_conjs(),
                        // Connect gzip_parse_header(APPEND(c20, z), 0) to word_and(crc32(take(s0, c20)), 65535) == word(gzip_le16(c20, s0))!
                        sh(
                          "∀ z : \{bs}, gzip_parse_header(APPEND(\{c20},z),0) == (if word_and(crc32(take((s0 : Num),\{c1})),word(65535)) == word(gzip_le16(\{c20},s0)) { Ok(NIL,LENGTH(\{c20})) } else { ChecksumMismatch })",
                          seq([
                            strip,
                            sh("gzip_comment(APPEND(\{c20},(z : \{bs})),0) == (s0 : Num)", seq([@tactics.undisch_tac(tm("APPEND(\{c1},\{sl20}) == \{c20}")), @tactics.disch_then(u => seq([rw([@equal.gsym(u)]), rw([@bool.ispecl(@list.List([tm(c1), tm(sl20), tm("(z : \{bs})")]), @equal.gsym(l("APPEND_ASSOC")))])])), arw([])])),
                            sh("gzip_flag(APPEND(\{c20},(z : \{bs})),0,2)", seq([@tactics.undisch_tac(tm("APPEND(\{c1},\{sl20}) == \{c20}")), @tactics.disch_then(u => seq([rw([@equal.gsym(u)]), rw([@bool.ispecl(@list.List([tm(c1), tm(sl20), tm("(z : \{bs})")]), @equal.gsym(l("APPEND_ASSOC")))])])), sd_fact("sd_gzip_flag_self", [c1, "APPEND(\{sl20},(z : \{bs}))", "2"], na), arw([])])),
                            sd_fact("sd_gzip_le16_append", [c20, "(z : \{bs})", "(s0 : Num)"], na),
                            sd_fact("take_append_left", ["(s0 : Num)", c20, "(z : \{bs})"], na),
                            sh("!((s0 : Num) == 0) && s0-0 == s0 && s0+2 <= LENGTH(APPEND(\{c20},(z : \{bs})))", seq([rw([@bool.ispecl(@list.List([tm(c20), tm("(z : \{bs})")]), l("LENGTH_APPEND"))]), na])),
                            @logic.split_conjs(),
                            sh("(s0 : Num)+sd_at(\{xs2_v},124)+\{kv} == s0+2", na),
                            arw([thm("gzip_parse_header"), thm("gzip_checked"), thm("gzip_count"), thm("gzip_hcrc"), @wasm.thm("drop")]),
                            @tactics.thenl(
                              @class.asm_cases_tac(tm("word_and(crc32(take((s0 : Num),\{c1})),word(65535)) == word(gzip_le16(\{c20},s0))")),
                              @list.List([
                                arw([]),
                                seq([
                                  sh("!(word(gzip_le16(\{c20},(s0 : Num))) == word_and(crc32(take(s0,\{c1})),word(65535)))", seq([strip, @tactics.undisch_tac(tm("!(word_and(crc32(take((s0 : Num),\{c1})),word(65535)) == word(gzip_le16(\{c20},s0)))")), arw([])])),
                                  arw([]),
                                ]),
                              ]),
                            ),
                          ]),
                        ),
                        @tactics.thenl(
                          @class.asm_cases_tac(tm("word_and(crc32(take((s0 : Num),\{c1})),word(65535)) == word(gzip_le16(\{c20},s0))")),
                          @list.List([
                            // FHCRC match -> Phase 2!
                            seq([
                              arw([w("WORD_VAL")]),
                              finish_phase2(xs20_clr, "(pos1 : Num)+\{kv}", c20),
                            ]),
                            // FHCRC mismatch -> ChecksumMismatch (-7 = 4294967289)!
                            seq([
                              arw([w("WORD_VAL"), @pair.thm("FST"), @pair.thm("SND")]),
                              wred,
                              rw([]),
                              sh("sd_at(sd_write(sd_write(\{xs20_clr},12,word(11)),32,word(4294967289)),0) == (pos1 : Num)+\{kv}", seq([sd_writes_tac(), arw([])])),
                              sd_fact("length_take", [chunk, "(pos1 : Num)+\{kv}"], na),
                              arw([thm("sd_gzip_step_post")]),
                              @tactics.disj1_tac,
                              @tactics.thenl(
                                @tactics.conj_tac,
                                @list.List([
                                  seq([@tactics.mp_tac(at("sd_queue_suffix", [cs, "(pos1 : Num)+\{kv}"])), arw([])]),
                                  seq([
                                    rw([thm("sd_gzip_final")]),
                                    @tactics.disj2_tac,
                                    @tactics.disj2_tac,
                                    arw([]),
                                    strip,
                                    @tactics.match_mp_tac(thm("sd_gzip_hcrc_mismatch")),
                                    arw([]),
                                  ]),
                                ]),
                              ),
                            ]),
                          ]),
                        ),
                      ]),
                    ]),
                  ),
                ]),
                // Not phase 20: either ph1 == word(2) or starved/EOF in phases 15..19
                seq([
                  arw([]),
                  sh(
                    "sd_at(\{xs2_v},136) == val(crc32(\{c1}))",
                    seq([
                      @tactics.undisch_tac(tm("(if (ph1 : Word[32]) == word(20) { sd_at(\{xs2_v},136) == val(crc32(take(LENGTH(\{c1})-sd_at(\{xs2_v},124),\{c1}))) } else { sd_at(\{xs2_v},136) == val(crc32(\{c1})) })")),
                      arw([]),
                    ]),
                  ),
                  @tactics.thenl(
                    @class.asm_cases_tac(tm("(ph1 : Word[32]) == word(2)")),
                    @list.List([
                      // PHASE 2 -> finish_phase2!
                      seq([
                        arw([]),
                        @tactics.first_x_assum(u => if @logic.head_name(@kernel.concl(u)) == "sd_gzip_hdr_inv" && @basics.aconv(parts(@kernel.concl(u))[0], tm(xs2_v)) { @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("sd_gzip_hdr_inv")]))(u)) } else { @tactics.no_tac }),
                        @tactics.try_tac(@logic.solve(seq([@tactics.first_assum(u => if @basics.is_eq(@kernel.concl(u)) && @basics.aconv(@equal.lhs(@kernel.concl(u)), tm("(ph1 : Word[32])")) && !@basics.aconv(@equal.rhs(@kernel.concl(u)), tm("(word(2) : Word[32])")) { seq([@tactics.mp_tac(u), arw([@equal.gsym(w("VAL_EQ"))]), wred, calc, rw([])]) } else { @tactics.no_tac })]))),
                        finish_phase2(xs2_v, "(pos1 : Num)", c1),
                      ]),
                      // Starved or EOF in phases 15..19 (pos1 == LENGTH(chunk))!
                      seq([
                        arw([@pair.thm("FST"), @pair.thm("SND")]),
                        sh("(pos1 : Num) == LENGTH(\{chunk})", seq([@tactics.first_x_assum(u => if @basics.aconv(@kernel.concl(u), tm("(ph1 : Word[32]) == word(2) || ph1 == word(20) || (pos1 : Num) == LENGTH(\{chunk})")) { @tactics.mp_tac(u) } else { @tactics.no_tac }), arw([]), @tactics.disch_then(u => @tactics.accept_tac(u))])),
                        @tactics.thenl(
                          @class.asm_cases_tac(tm(last)),
                          @list.List([
                            // EOF -> Invalid (-1) via sd_gzip_hdr_eof_invalid!
                            seq([
                              arw([thm("sd_eof_w")]),
                              wred,
                              rw([]),
                              wred,
                              sd_fact("sd_queue_eof_nil", [cs, last], arw([])),
                              sh("sd_at(sd_write(sd_write(\{xs2_v},12,word(11)),32,word(4294967295)),0) == LENGTH(\{chunk})", seq([sd_writes_tac(), arw([])])),
                              arw([thm("sd_gzip_step_post"), thm("sd_take_all")]),
                              @tactics.disj1_tac,
                              @tactics.thenl(
                                @tactics.conj_tac,
                                @list.List([
                                  seq([@tactics.mp_tac(at("sd_queue_suffix", [cs, "LENGTH(\{chunk})"])), arw([thm("sd_take_all")])]),
                                  seq([
                                    rw([thm("sd_gzip_final"), arith("!(4294967295 == 0)")]),
                                    @tactics.disj1_tac,
                                    strip,
                                    arw([l("APPEND_NIL")]),
                                    @tactics.match_mp_tac(thm("sd_gzip_invalid_member")),
                                    @tactics.match_mp_tac(thm("sd_gzip_hdr_eof_invalid")),
                                    sd_witness([xs2_v, "(ph1 : Word[32])", word("word(sd_at(\{xs2_v},120))")]),
                                    @tactics.undisch_tac(tm("sd_gzip_hdr_inv(\{xs2_v},\{c1},(ph1 : Word[32]),word(sd_at(\{xs2_v},120)))")),
                                    arw([thm("sd_take_all")]),
                                    @tactics.disch_then(u => @tactics.accept_tac(u)),
                                  ]),
                                ]),
                              ),
                            ]),
                            // Starve -> rc = 1, live_n header phase ph1!
                            seq([
                              arw([thm("sd_eof_w")]),
                              wred,
                              rw([]),
                              wred,
                              sd_fact("sd_queue_starve_lt", [cs, last], arw([])),
                              sh("15 <= val((ph1 : Word[32])) && val(ph1) <= 19 && sd_at(\{xs2_v},120) <= 31", seq([
                                @tactics.first_x_assum(u => if @logic.head_name(@kernel.concl(u)) == "sd_gzip_hdr_inv" && @basics.aconv(parts(@kernel.concl(u))[0], tm(xs2_v)) { @tactics.mp_tac(u) } else { @tactics.no_tac }),
                                arw([thm("sd_gzip_hdr_inv")]),
                                strip,
                                arw([]),
                                wred,
                                na,
                              ])),
                              @logic.split_conjs(),
                              sh(
                                "sd_hdr_clean(\{p_st}) && LENGTH(\{p_st}) == LENGTH(\{s}) && sd_at(\{p_st},0) == LENGTH(\{chunk}) && " +
                                "sd_at(\{p_st},12) == val((ph1 : Word[32])) && sd_at(\{p_st},24) == 2 && sd_at(\{p_st},32) == 1 && " +
                                "sd_at(\{p_st},36) == 0 && sd_at(\{p_st},44) == 32768 && sd_at(\{p_st},120) == sd_at(\{xs2_v},120) && " +
                                "sd_at(\{p_st},124) == sd_at(\{xs2_v},124) && sd_at(\{p_st},128) == sd_at(\{xs2_v},128) && " +
                                "sd_at(\{p_st},132) == sd_at(\{xs2_v},132) && sd_at(\{p_st},136) == val(crc32(APPEND(\{c},\{chunk})))",
                                seq([
                                  sd_fact("sd_hdr_clean_write12", [xs2_v, "(ph1 : Word[32])"], ana),
                                  sd_fact("sd_write_other32", [xs2_v, "12", "(ph1 : Word[32])", "24"], na),
                                  sd_fact("sd_hdr_clean_write", ["sd_write(\{xs2_v},12,(ph1 : Word[32]))", "32", word("word(1)")], ana),
                                  sd_writes_tac(),
                                  arw([w("VAL_WORD_1"), thm("sd_take_all")]),
                                ]),
                              ),
                              @logic.split_conjs(),
                              sh("sd_valid(\{p_st})", seq([
                                @tactics.first_assum(u => if @logic.head_name(@kernel.concl(u)) == "sd_hdr_clean" && @basics.aconv(@kernel.rand(@kernel.concl(u)), tm(p_st)) { @tactics.mp_tac(u) } else { @tactics.no_tac }),
                                rw([thm("sd_hdr_clean"), thm("sd_valid")]),
                                strip,
                                arw([]),
                                @tactics.first_x_assum(u => if @logic.head_name(@kernel.concl(u)) == "sd_gzip_hdr_inv" && @basics.aconv(parts(@kernel.concl(u))[0], tm(xs2_v)) { @tactics.mp_tac(u) } else { @tactics.no_tac }),
                                arw([thm("sd_gzip_hdr_inv")]),
                                strip,
                                arw([]),
                                wred,
                                calc,
                                rw([]),
                                na,
                              ])),
                              arw([thm("sd_gzip_step_post"), thm("sd_take_all")]),
                              @tactics.disj2_tac,
                              @tactics.thenl(
                                @tactics.conj_tac,
                                @list.List([
                                  rw([arith("!(1 == 2)"), thm("sd_queue_input")]),
                                  seq([
                                    rw([arith("!(1 == 2)"), thm("sd_gzip_live_n")]),
                                    @tactics.disj1_tac,
                                    sh("!(val((ph1 : Word[32])) == 20)", na),
                                    sh(
                                      "sd_gzip_hdr_inv(\{p_st},APPEND(\{c},\{chunk}),(ph1 : Word[32]),word(sd_at(\{xs2_v},120)))",
                                      seq([
                                        @tactics.undisch_tac(tm("sd_gzip_hdr_inv(\{xs2_v},\{c1},(ph1 : Word[32]),word(sd_at(\{xs2_v},120)))")),
                                        rw([thm("sd_gzip_hdr_inv")]),
                                        arw([thm("sd_take_all")]),
                                        @tactics.disch_then(u => @tactics.accept_tac(u)),
                                      ]),
                                    ),
                                    arw([w("WORD_VAL"), l("APPEND")]),
                                    na,
                                  ]),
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
          ]),
        ]),
      ),
    ]),
  )

  // 7. Conditional Gzip driver induction (assumes the 3 lifted Gzip step totals!)
  let trl_s = sd_framed_trl_stmt(false)
  let body_s = sd_framed_body_stmt(false)
  let hdr_stmt = sd_framed_hdr_stmt(false)
  let lift_post = seq([
    @tactics.first_x_assum(u => {
      if @logic.head_name(@kernel.concl(u)) == "sd_gzip_step_post" {
        @tactics.mp_tac(u)
      } else {
        @tactics.no_tac
      }
    }),
    rw([thm("sd_gzip_step_post")]),
    arw([]),
    @tactics.disch_then(@tactics.strip_assume_tac),
    @tactics.try_tac(@logic.solve(seq([@tactics.disj1_tac, arw([])]))),
    @tactics.disj2_tac,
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
      if @basics.is_imp(body) && @logic.head_name(@basics.dest_imp(body).1) == "sd_gzip_drive" {
        @tactics.match_mp_tac(u)
      } else {
        @tactics.no_tac
      }
    }),
    @tactics.first_x_assum(u => {
      if @logic.head_name(@kernel.concl(u)) == "sd_gzip_live_n" &&
        @basics.aconv(parts(@kernel.concl(u))[0], tm(n)) {
        @tactics.mp_tac(u)
      } else {
        @tactics.no_tac
      }
    }),
    arw([]),
  ])
  let _ = lemma(
    "sd_gzip_driver_induction",
    "(\{trl_s}) && (\{body_s}) && (\{hdr_stmt}) → " +
    "(∀ n : Num, ∀ c : \{bs}, ∀ out : \{bs}, ∀ cs : \{sd_queue}, ∀ state : \{bs}, " +
    "sd_gzip_live_n(n,state,c,out,cs) → sd_gzip_drive(n,c,out,cs,state))",
    seq([
      @tactics.disch_then(u => seq(sd_fields(u).map(t => @tactics.assume_tac(t)))),
      @tactics.thenl(
        @nums.induct_tac,
        @list.List([
          // Base case n = 0: impossible
          seq([
            gen,
            rw([thm("sd_gzip_live_n")]),
            @tactics.disch_then(@tactics.strip_assume_tac),
            contra_na,
          ]),
          // Inductive step SUC(n)
          seq([
            gen,
            @tactics.disch_tac,
            rw([thm("sd_gzip_drive")]),
            strip,
            @tactics.first_assum(u => {
              if @logic.head_name(@kernel.concl(u)) == "sd_gzip_live_n" {
                @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("sd_gzip_live_n")]))(u))
              } else {
                @tactics.no_tac
              }
            }),
            // Dispatch cleanly across Header (15..20), Body (2..9), Trailer (22)
            (g => {
              let has_hdr = g.0.iter().any(p => @logic.head_name(@kernel.concl(p.1)) == "sd_hdr_clean")
              let has_body = g.0.iter().any(p => @basics.aconv(@kernel.concl(p.1), tm("sd_at(\{s},12) <= 9")))
              if has_hdr {
                seq([
                  sh("40960 <= LENGTH(\{s})", seq([@tactics.first_assum(u => if @logic.head_name(@kernel.concl(u)) == "sd_hdr_clean" { @tactics.mp_tac(u) } else { @tactics.no_tac }), rw([thm("sd_hdr_clean")]), strip, arw([])])),
                  sh(
                    "sd_gh_valid(\{s},0,word(sd_at(\{s},12)),word(sd_at(\{s},120)),word(0))",
                    seq([
                      sd_fact("zval", ["sd_at(\{s},120)"], na),
                      @tactics.match_mp_tac(thm("sd_gh_valid_of_hdr_inv")),
                      sd_witness([c]),
                      arw([]),
                    ]),
                  ),
                  @tactics.first_assum(u => if @basics.aconv(@kernel.concl(u), tm(hdr_stmt)) { @tactics.match_mp_tac(u) } else { @tactics.no_tac }),
                  @tactics.exists_tac(tm(v_gzip)),
                  arw([]),
                  @tactics.disch_then(@tactics.strip_assume_tac),
                  sd_fact("sd_gzip_hdr_step_preserves", [n, c, cs, last, size, s], seq([arw([]), na])),
                  @tactics.thenl(
                    @tactics.conj_tac,
                    @list.List([
                      seq([
                        @tactics.disch_tac,
                        sh("sd_running_rep(SND(\{hdr_s}),\{v_gzip}) && sd_at(SND(\{hdr_s}),0) <= LENGTH(\{chunk}) && LENGTH(SND(\{hdr_s})) == LENGTH(\{s}) && (∀ code : Word[32], ∀ mid : \{bs}, ∀ x_raw : \{bs}, ∀ y : \{bs}, sd_raw_answer(sd_rep,SND(\{hdr_s}),\{v_gzip},drop(sd_at(SND(\{hdr_s}),0),\{chunk}),(size : Num),\{last},val(code),mid,x_raw,y) → sd_gzip_step_post(\{n},\{c},NIL,\{cs},val(FST(sd_gzip_post_raw(mid,word(sd_at(SND(\{hdr_s}),0)),y,\{chunk},word(0),\{clen},sd_eof_w(\{last}),code))),SND(sd_gzip_post_raw(mid,word(sd_at(SND(\{hdr_s}),0)),y,\{chunk},word(0),\{clen},sd_eof_w(\{last}),code)),take(sd_at(SND(sd_gzip_post_raw(mid,word(sd_at(SND(\{hdr_s}),0)),y,\{chunk},word(0),\{clen},sd_eof_w(\{last}),code)),0),\{chunk}),y))", seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])),
                        @logic.split_conjs(),
                        arw([]),
                        strip,
                        @logic.beta_goal(),
                        sh("sd_gzip_step_post(\{n},\{c},NIL,\{cs},val(FST(sd_gzip_post_raw((mid : \{bs}),word(sd_at(SND(\{hdr_s}),0)),(y : \{bs}),\{chunk},word(0),\{clen},sd_eof_w(\{last}),(code : Word[32])))),SND(sd_gzip_post_raw(mid,word(sd_at(SND(\{hdr_s}),0)),y,\{chunk},word(0),\{clen},sd_eof_w(last),code)),take(sd_at(SND(sd_gzip_post_raw(mid,word(sd_at(SND(\{hdr_s}),0)),y,\{chunk},word(0),\{clen},sd_eof_w(last),code)),0),\{chunk}),y)", seq([@tactics.first_assum(@tactics.match_mp_tac), @tactics.exists_tac(tm(x_raw)), arw([])])),
                        lift_post,
                      ]),
                      seq([
                        @tactics.disch_tac,
                        @logic.beta_goal(),
                        sh("sd_gzip_step_post(\{n},\{c},NIL,\{cs},val(FST(\{hdr_s})),SND(\{hdr_s}),take(sd_at(SND(\{hdr_s}),0),\{chunk}),NIL)", seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])])),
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
                    "LENGTH(\{xs_eof}) == LENGTH(\{s}) && sd_at(\{xs_eof},24) == 2 && sd_at(\{xs_eof},36) == val(crc32(\{out})) && sd_at(\{xs_eof},40) == sd_at(\{s},40) && sd_at(\{xs_eof},44) == 32768",
                    seq([sd_writes_tac(), arw([])]),
                  ),
                  @logic.split_conjs(),
                  sh(
                    "sd_gzip_step_post(\{n},\{c},\{out},\{cs},val(FST(sd_gzip_post_raw((mid : \{bs}),word(0),(y : \{bs}),\{chunk},word(0),\{clen},sd_eof_w(\{last}),(code : Word[32])))),SND(sd_gzip_post_raw(mid,word(0),y,\{chunk},word(0),\{clen},sd_eof_w(last),code)),take(sd_at(SND(sd_gzip_post_raw(mid,word(0),y,\{chunk},word(0),\{clen},sd_eof_w(last),code)),0),\{chunk}),y)",
                    seq([
                      @tactics.match_mp_tac(thm("sd_gzip_post_raw_preserves")),
                      sd_witness(["(size : Num)", xs_eof, "(NIL : \{bs})", x_raw, hdr, raw, v]),
                      @tactics.repeat_tac(@tactics.conj_tac),
                      @tactics.try_tac(@logic.solve(arw([w("VAL_WORD_0"), @wasm.thm("take"), @wasm.thm("drop"), l("APPEND_NIL"), a("LE_0")]))),
                      @tactics.try_tac(@logic.solve(seq([@tactics.undisch_tac(tm("dec_rank(\{v},\{cs})+6 < SUC(\{n})")), rw([thm("dec_rank")]), @int.arith_tac]))),
                      @tactics.try_tac(@logic.solve(na)),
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
                            @tactics.try_tac(@logic.solve(arw([arith("!(1 == 2)"), thm("sd_queue_input")]))),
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
                    "sd_at(\{xs_eof},0) == 0 && sd_at(\{xs_eof},24) == 2 && sd_at(\{xs_eof},36) == val(crc32(\{out})) && " +
                    "sd_at(\{xs_eof},40) == sd_at(\{s},40) && sd_at(\{xs_eof},124) == LENGTH(\{trl}) && " +
                    "sd_at(\{xs_eof},128) == val(FST(sd_le_shift(trl,0,word(0),word(0)))) && " +
                    "sd_at(\{xs_eof},132) == val(SND(sd_le_shift(trl,0,word(0),word(0))))",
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
                    "sd_gzip_step_post(\{n},\{c},\{out},\{cs},val(FST(sd_gzip_trl_step(\{s},\{chunk},\{last}))),SND(sd_gzip_trl_step(\{s},\{chunk},\{last})),take(sd_at(SND(sd_gzip_trl_step(\{s},\{chunk},\{last})),0),\{chunk}),NIL)",
                    seq([
                      rw([thm("sd_gzip_trl_step")]),
                      @tactics.match_mp_tac(thm("sd_gzip_trl_preserves")),
                      sd_witness(["(NIL : \{bs})", hdr, raw, trl]),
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

  // 8. Conditional entry theorem from initial Gzip state
  let _ = lemma(
    "sd_gzip_from_steps",
    "(\{trl_s}) && (\{body_s}) && (\{hdr_stmt}) → (\{sd_gzip_driver_statement})",
    seq([
      strip,
      @tactics.mp_tac(thm("sd_gzip_driver_induction")),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([arw([]), @tactics.disch_then(@tactics.match_mp_tac)]),
      ),
      rw([thm("sd_gzip_live_n")]),
      @tactics.disj1_tac,
      @tactics.mp_tac(at("sd_initial_gzip_valid", ["(tail : \{bs})"])),
      @tactics.mp_tac(at("sd_initial_gzip_cells", ["(tail : \{bs})"])),
      @tactics.mp_tac(thm("sd_initial_gzip_length")),
      @tactics.mp_tac(thm("sd_crc32_nil")),
      sh("40960 <= LENGTH(APPEND(sd_initial_gzip,(tail : \{bs})))", seq([rw([l("LENGTH_APPEND"), thm("sd_initial_gzip_length")]), @int.asm_arith_tac])),
      strip,
      sh("sd_hdr_clean(APPEND(sd_initial_gzip,(tail : \{bs})))", seq([@tactics.match_mp_tac(thm("sd_hdr_clean_from_valid")), arw([]), @int.arith_tac])),
      sh(
        "sd_gzip_hdr_inv(APPEND(sd_initial_gzip,(tail : \{bs})),NIL,word(15),word(0))",
        seq([
          rw([thm("sd_gzip_hdr_inv")]),
          @tactics.disj1_tac,
          arw([thm("sd_gzip_prefix10"), l("LENGTH"), w("VAL_WORD_0")]),
          na,
        ]),
      ),
      arw([l("LENGTH"), w("VAL_WORD_0")]),
      calc,
      rw([]),
      na,
    ]),
    kind="theorem",
  )
}

///|
fn sd_prove_gzip_driver() -> Unit raise {
  let steps = @bool.conj(
    thm("sd_gzip_trailer_step_total"),
    @bool.conj(thm("sd_gzip_body_step_total"), thm("sd_gzip_header_step_total")),
  )
  let drv = @bool.mp(thm("sd_gzip_from_steps"), steps)
  let _ = @logic.record(
    "gzip_stream_decode_total",
    @bool.conj(thm("inflate_init_total"), drv),
    kind="theorem",
    doc="Unconditional streaming Gzip chunk-invariance theorem across arbitrary chunkings, output capacities, incremental RFC 1952 headers, CRC32/ISIZE verification, and exact member-boundary stopping.",
  )
}

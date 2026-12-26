// Pure HOL framing composition, window-parameterized streaming raw traces,
// byte-prefix shift invariance for RFC 1951/1950/1952, and multi-member
// concatenated gzip composition.

///|
fn shift_state_def() -> Unit raise {
  def(
    "shift_zstate",
    "shift_zstate((k : Num),(s : ZState)) == ZState(k+cursor(s),history(s),zphase(s))",
  )
  let _ = lemma(
    "shift_zstate_fields",
    "∀ k : Num, ∀ p : Num, ∀ h : \{bs}, ∀ ph : Phase, " +
    "shift_zstate(k,ZState(p,h,ph)) == ZState(k+p,h,ph) && " +
    "cursor(shift_zstate(k,ZState(p,h,ph))) == k+p && " +
    "history(shift_zstate(k,ZState(p,h,ph))) == h && " +
    "zphase(shift_zstate(k,ZState(p,h,ph))) == ph",
    rw(["shift_zstate", "cursor", "history", "zphase"].map(thm)),
  )
  let _ = lemma(
    "shift_zstate_zero",
    "∀ s : ZState, shift_zstate(0,s) == s",
    seq([
      gz_gen,
      @tactics.struct_cases_tac(
        @bool.spec(tm("(s : ZState)"), @ind_types.cases("zState")),
      ),
      rw(["shift_zstate", "cursor", "history", "zphase"].map(thm) + [@arith.thm("ADD_CLAUSES")]),
    ]),
  )
  prim(
    "shift_result",
    "shift_result(Ok(out,k),(m : Num)) == Ok(out,m+k) && " +
    ["Invalid", "OutputFull", "UnsupportedDictionary", "Exhausted", "ChecksumMismatch",
      "NeedDictionary(id)", "WrongDictionary(id)"].map(tag => "shift_result(\{tag},m) == \{tag}").join(" && "),
    on="decodeResult",
  )
  let _ = lemma(
    "finish_flate_shift",
    "∀ r : DecodeResult, ∀ m : Num, " +
    "finish_flate(shift_result(r,8*m)) == shift_result(finish_flate(r),m)",
    seq([
      gz_gen,
      @tactics.struct_cases_tac(
        @bool.spec(tm("(r : DecodeResult)"), @ind_types.cases("decodeResult")),
      ),
      rw(["finish_flate", "shift_result"].map(thm) + result_rules()),
      @tactics.mp_tac(at("align_byte_bounds", ["(a1 : Num)"])),
      @tactics.mp_tac(at("align_byte_bounds", ["8*(m : Num)+(a1 : Num)"])),
      rw([thm("align_byte")]),
      @int.arith_tac,
    ]),
  )
}

///|
fn stream_framed_shift() -> Unit raise {
  shift_state_def()
  let a = @arith.thm
  let l = @lists.thm
  let pre = "(pre : \{bs})"
  let body = "(body : \{bs})"
  let p = "(p : Num)"
  let _ = lemma(
    "dec_shift_byte",
    "∀ pre : \{bs}, ∀ body : \{bs}, ∀ i : Num, EL(LENGTH(pre)+i,APPEND(pre,body)) == EL(i,body)",
    seq([
      gz_gen,
      have("!(LENGTH(\{pre})+(i : Num) < LENGTH(pre)) && LENGTH(pre)+i-LENGTH(pre) == i", @int.arith_tac),
      @logic.split_conjs(),
      arw([l("EL_APPEND")]),
    ]),
  )
  let div8 = lemma(
    "dec_div8_shift",
    "∀ m : Num, ∀ p : Num, DIV(8*m+p,8) == m+DIV(p,8) && MOD(8*m+p,8) == MOD(p,8)",
    seq([
      gz_gen,
      @tactics.mp_tac(@bool.ispecl(@list.List([tm(p), tm("8")]), a("DIVISION"))),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          @int.arith_tac,
          seq([
            @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                seq([
                  @tactics.match_mp_tac(a("DIV_UNIQ")),
                  @tactics.exists_tac(tm("MOD(\{p},8)")),
                  @int.asm_arith_tac,
                ]),
                seq([
                  @tactics.match_mp_tac(a("MOD_UNIQ")),
                  @tactics.exists_tac(tm("(m : Num)+DIV(\{p},8)")),
                  @int.asm_arith_tac,
                ]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "dec_shift_bit",
    "∀ pre : \{bs}, ∀ body : \{bs}, ∀ p : Num, stream_bit(APPEND(pre,body),8*LENGTH(pre)+p) == stream_bit(body,p)",
    rw([thm("stream_bit"), div8, thm("dec_shift_byte")]),
  )
  let _ = lemma(
    "dec_shift_in_bits",
    "∀ pre : \{bs}, ∀ body : \{bs}, ∀ p : Num, ∀ n : Num, in_bits(APPEND(pre,body),8*LENGTH(pre)+p,n) == in_bits(body,p,n)",
    seq([
      gz_gen,
      rw([thm("in_bits"), l("LENGTH_APPEND")]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "dec_shift_bits",
    "∀ n : Num, ∀ pre : \{bs}, ∀ body : \{bs}, ∀ p : Num, le_bits(APPEND(pre,body),8*LENGTH(pre)+p,n) == le_bits(body,p,n)",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([thm("le_bits")]),
        seq([
          gz_gen,
          rw([thm("le_bits"), @equal.gsym(a("ADD_ASSOC")), thm("dec_shift_bit")]),
          arw([@arith.thm("ADD_ASSOC")]),
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "dec_shift_align",
    "∀ m : Num, ∀ p : Num, align_byte(8*m+p) == 8*m+align_byte(p)",
    seq([
      gz_gen,
      rw([thm("align_byte"), @equal.gsym(a("ADD_ASSOC")), div8]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "dec_shift_stored",
    "∀ n : Num, ∀ pre : \{bs}, ∀ body : \{bs}, ∀ i : Num, ∀ h : \{bs}, " +
    "stored_bytes(n,APPEND(pre,body),LENGTH(pre)+i,h) == stored_bytes(n,body,i,h)",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([thm("stored_bytes")]),
        seq([
          gz_gen,
          rw([thm("stored_bytes"), thm("dec_shift_byte"), @equal.gsym(a("ADD_ASSOC"))]),
          arw([]),
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "dec_shift_huff",
    "∀ rem : Num, ∀ pre : \{bs}, ∀ body : \{bs}, ∀ p : Num, ∀ lens : \{ns}, ∀ w : Num, ∀ acc : Num, " +
    "huff_search(rem,APPEND(pre,body),8*LENGTH(pre)+p,lens,w,acc) == " +
    "(FST(huff_search(rem,body,p,lens,w,acc)),if SND(huff_search(rem,body,p,lens,w,acc)) == 0 { 0 } else { 8*LENGTH(pre)+SND(huff_search(rem,body,p,lens,w,acc)) })",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([thm("huff_search"), @pair.thm("FST"), @pair.thm("SND")]),
        seq([
          gz_gen,
          rw([
            thm("huff_search"),
            thm("dec_shift_in_bits"),
            thm("dec_shift_bit"),
            @equal.gsym(a("ADD_ASSOC")),
          ]),
          @class.cond_cases_tac,
          @tactics.try_tac(@logic.solve(rw([@pair.thm("FST"), @pair.thm("SND")]))),
          @class.cond_cases_tac,
          @tactics.try_tac(
            @logic.solve(
              seq([
                rw([@pair.thm("FST"), @pair.thm("SND")]),
                have("!((p : Num)+1 == 0)", @int.arith_tac),
                arw([a("ADD_ASSOC")]),
              ]),
            ),
          ),
          arw([a("ADD_ASSOC")]),
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "dec_shift_symbol",
    "∀ pre : \{bs}, ∀ body : \{bs}, ∀ p : Num, ∀ lens : \{ns}, ∀ cap : Num, " +
    "decode_symbol(APPEND(pre,body),8*LENGTH(pre)+p,lens,cap) == " +
    "(FST(decode_symbol(body,p,lens,cap)),if SND(decode_symbol(body,p,lens,cap)) == 0 { 0 } else { 8*LENGTH(pre)+SND(decode_symbol(body,p,lens,cap)) })",
    rw([thm("decode_symbol"), thm("dec_shift_huff")]),
  )
  let add_r = arith("∀ x : Num, ∀ y : Num, ∀ z : Num, (x+y)+z == x+(y+z)")
  let _ = lemma(
    "dec_shift_cl_width",
    "∀ ord : \{ns}, ∀ pre : \{bs}, ∀ body : \{bs}, ∀ p : Num, ∀ n : Num, ∀ sym : Num, " +
    "cl_width(ord,APPEND(pre,body),8*LENGTH(pre)+p,n,sym) == cl_width(ord,body,p,n,sym)",
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        rw([thm("cl_width")]),
        seq([
          gz_gen,
          arw([thm("cl_width"), thm("dec_shift_bits"), add_r]),
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "dec_shift_cl_lengths",
    "∀ pre : \{bs}, ∀ body : \{bs}, ∀ p : Num, ∀ n : Num, " +
    "cl_lengths(APPEND(pre,body),8*LENGTH(pre)+p,n) == cl_lengths(body,p,n)",
    rw([thm("cl_lengths"), thm("dec_shift_cl_width")]),
  )
  let _ = lemma(
    "dec_shift_run",
    "∀ pre : \{bs}, ∀ body : \{bs}, ∀ lens : \{ns}, ∀ tok : (Num,Num), " +
    "read_run(APPEND(pre,body),lens,(FST(tok),if SND(tok) == 0 { 0 } else { 8*LENGTH(pre)+SND(tok) })) == " +
    "((r : (Num,Num,Num)) => (if FST(r) == 0 { 0 } else { 8*LENGTH(pre)+FST(r) },FST(SND(r)),SND(SND(r))))(read_run(body,lens,tok))",
    seq([
      gz_gen,
      @class.asm_cases_tac(tm("SND((tok : (Num,Num))) == 0")),
      arw([
        thm("read_run"),
        thm("length_run"),
        @pair.thm("FST"),
        @pair.thm("SND"),
      ]),
      @logic.beta_goal(),
      @tactics.try_tac(@logic.solve(rw([@pair.thm("FST"), @pair.thm("SND")]))),
      have(
        "!(8*LENGTH(\{pre})+SND((tok : (Num,Num))) == 0) && !(SND(tok)+2 == 0) && !(SND(tok)+3 == 0) && !(SND(tok)+7 == 0)",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      arw([
        thm("dec_shift_in_bits"),
        thm("dec_shift_bits"),
        add_r,
      ]),
      @tactics.repeat_tac(
        seq([
          @class.cond_cases_tac,
          arw([@pair.thm("FST"), @pair.thm("SND"), add_r]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "dec_run_pos",
    "∀ body : \{bs}, ∀ lens : \{ns}, ∀ tok : (Num,Num), " +
    "!(FST(SND(read_run(body,lens,tok))) == 0) → 0 < FST(read_run(body,lens,tok))",
    seq([
      gz_gen,
      rw([thm("read_run"), thm("length_run")]),
      @tactics.repeat_tac(
        seq([@class.cond_cases_tac, arw([@pair.thm("FST"), @pair.thm("SND")])]),
      ),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "dec_shift_expand",
    "∀ rem : Num, ∀ target : Num, ∀ tree : \{ns}, ∀ pre : \{bs}, ∀ body : \{bs}, ∀ p : Num, ∀ lens : \{ns}, " +
    "0 < p → expand(rem,target,tree,APPEND(pre,body),8*LENGTH(pre)+p,lens) == " +
    "(if FST(expand(rem,target,tree,body,p,lens)) == 0 { 0 } else { 8*LENGTH(pre)+FST(expand(rem,target,tree,body,p,lens)) },SND(expand(rem,target,tree,body,p,lens)))",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([
          gz_strip,
          rw([thm("expand")]),
          @class.cond_cases_tac,
          arw([@pair.thm("FST"), @pair.thm("SND")]),
          have("!(\{p} == 0)", @int.asm_arith_tac),
          arw([]),
        ]),
        seq([
          gz_strip,
          rw([thm("expand"), thm("dec_shift_symbol"), thm("dec_shift_run")]),
          @logic.beta_goal(),
          rw([@pair.thm("FST"), @pair.thm("SND")]),
          @class.cond_cases_tac,
          @tactics.try_tac(
            @logic.solve(
              seq([
                have("!(\{p} == 0)", @int.asm_arith_tac),
                arw([@pair.thm("FST"), @pair.thm("SND")]),
              ]),
            ),
          ),
          @class.cond_cases_tac,
          @tactics.try_tac(@logic.solve(rw([@pair.thm("FST"), @pair.thm("SND")]))),
          have(
            "0 < FST(read_run(\{body},(lens : \{ns}),decode_symbol(\{body},\{p},(tree : \{ns}),7)))",
            seq([@tactics.match_mp_tac(thm("dec_run_pos")), @int.asm_arith_tac]),
          ),
          have(
            "!(FST(read_run(\{body},(lens : \{ns}),decode_symbol(\{body},\{p},(tree : \{ns}),7))) == 0)",
            @int.asm_arith_tac,
          ),
          @tactics.first_assum(u => {
            if @basics.is_forall(@kernel.concl(u)) {
              @tactics.mp_tac(
                @bool.ispecl(
                  @list.List([
                    tm("(target : Num)"),
                    tm("(tree : \{ns})"),
                    tm(pre),
                    tm(body),
                    tm("FST(read_run(\{body},(lens : \{ns}),decode_symbol(\{body},\{p},(tree : \{ns}),7)))"),
                    tm("APPEND((lens : \{ns}),REPLICATE(FST(SND(read_run(\{body},lens,decode_symbol(\{body},\{p},(tree : \{ns}),7)))),SND(SND(read_run(\{body},lens,decode_symbol(\{body},\{p},(tree : \{ns}),7))))))"),
                  ]),
                  u,
                ),
              )
            } else {
              @tactics.no_tac
            }
          }),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              arw([]),
              @tactics.disch_then(t => arw([t])),
            ]),
          ),
        ]),
      ]),
    ),
  )
  // For commands, any cursor > 0 shifts by 8*LENGTH(pre); bad_command stays bad_command.
  def(
    "shift_cmd",
    "shift_cmd((k : Num),(cmd : (Bool,ZState))) == " +
    "(if cursor(SND(cmd)) == 0 { bad_command } else { (FST(cmd),shift_zstate(k,SND(cmd))) })",
  )
  // Split command shift into modular 5-line helpers to keep terms small.
  let _ = lemma(
    "dec_shift_stored_cmd",
    "∀ pre : \{bs}, ∀ body : \{bs}, ∀ q : Num, ∀ h : \{bs}, ∀ last : Bool, ∀ n : Num, " +
    "stored_command(APPEND(pre,body),8*LENGTH(pre)+q,h,last,n) == " +
    "shift_cmd(8*LENGTH(pre),stored_command(body,q,h,last,n))",
    seq([
      gz_gen,
      rw([
        thm("stored_command"),
        thm("dec_shift_in_bits"),
        thm("dec_shift_bits"),
        add_r,
      ]),
      @class.cond_cases_tac,
      arw([
        thm("shift_cmd"),
        thm("bad_command"),
        thm("initial_state"),
        thm("cursor"),
        thm("history"),
        thm("zphase"),
        thm("shift_zstate"),
        thm("dec_div8_shift"),
        thm("dec_shift_stored"),
        @pair.thm("FST"),
        @pair.thm("SND"),
        add_r,
      ]),
      have("!((q : Num)+(32+8*(n : Num)) == 0)", @int.arith_tac),
      arw([add_r]),
    ]),
  )
  let _ = lemma(
    "dec_shift_dyn_header",
    "∀ pre : \{bs}, ∀ body : \{bs}, ∀ p : Num, ∀ ncl : Num, " +
    "dynamic_header(APPEND(pre,body),8*LENGTH(pre)+p,ncl) == " +
    "((t : (Num,\{ns},\{ns})) => (if FST(t) == 0 { 0 } else { 8*LENGTH(pre)+FST(t) },SND(t)))(dynamic_header(body,p,ncl))",
    seq([
      gz_gen,
      rw([
        thm("dynamic_header"),
        thm("dec_shift_in_bits"),
        thm("dec_shift_bits"),
        thm("dec_shift_cl_lengths"),
        add_r,
      ]),
      @logic.beta_goal(),
      @class.cond_cases_tac,
      @tactics.try_tac(@logic.solve(rw([@pair.thm("FST"), @pair.thm("SND")]))),
      rw([thm("expand_trees"), thm("dynamic_trees"), add_r]),
      @class.cond_cases_tac,
      @tactics.try_tac(@logic.solve(rw([@pair.thm("FST"), @pair.thm("SND")]))),
      have("0 < \{p}+(14+3*(ncl : Num))", @int.arith_tac),
      @tactics.mp_tac(
        at("dec_shift_expand", [
          "257+(le_bits(\{body},\{p},5)+(1+le_bits(body,p+5,5)))",
          "257+(le_bits(\{body},\{p},5)+(1+le_bits(body,p+5,5)))",
          "cl_lengths(\{body},\{p}+14,(ncl : Num))",
          pre,
          body,
          "\{p}+(14+3*(ncl : Num))",
          "(NIL : \{ns})",
        ]),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          arw([]),
          @tactics.disch_then(t => seq([
            rw([t, @pair.thm("FST"), @pair.thm("SND")]),
            @class.asm_cases_tac(
              tm("FST(expand(257+(le_bits(\{body},\{p},5)+(1+le_bits(body,p+5,5))),257+(le_bits(body,p,5)+(1+le_bits(body,p+5,5))),cl_lengths(body,p+14,(ncl : Num)),body,p+(14+3*ncl),NIL)) == 0"),
            ),
            arw([@pair.thm("FST"), @pair.thm("SND")]),
            have(
              "!(8*LENGTH(\{pre})+FST(expand(257+(le_bits(\{body},\{p},5)+(1+le_bits(body,p+5,5))),257+(le_bits(body,p,5)+(1+le_bits(body,p+5,5))),cl_lengths(body,p+14,(ncl : Num)),body,p+(14+3*ncl),NIL)) == 0)",
              @int.asm_arith_tac,
            ),
            arw([@pair.thm("FST"), @pair.thm("SND")]),
          ])),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "dec_shift_dyn_cmd",
    "∀ pre : \{bs}, ∀ h : \{bs}, ∀ last : Bool, ∀ t : (Num,\{ns},\{ns}), " +
    "dynamic_command(h,last,(if FST(t) == 0 { 0 } else { 8*LENGTH(pre)+FST(t) },SND(t))) == " +
    "shift_cmd(8*LENGTH(pre),dynamic_command(h,last,t))",
    seq([
      gz_gen,
      @class.asm_cases_tac(tm("FST((t : (Num,\{ns},\{ns}))) == 0")),
      arw([
        thm("dynamic_command"),
        thm("shift_cmd"),
        thm("bad_command"),
        thm("initial_state"),
        thm("cursor"),
        thm("history"),
        thm("zphase"),
        thm("shift_zstate"),
        @pair.thm("FST"),
        @pair.thm("SND"),
      ]),
      have("!(8*LENGTH(\{pre})+FST((t : (Num,\{ns},\{ns}))) == 0)", @int.asm_arith_tac),
      arw([]),
      @class.cond_cases_tac,
      arw([
        thm("cursor"),
        thm("history"),
        thm("zphase"),
        @pair.thm("FST"),
        @pair.thm("SND"),
      ]),
    ]),
  )
  let _ = lemma(
    "dec_shift_dist_cmd",
    "∀ seed : \{bs}, ∀ win : Num, ∀ pre : \{bs}, ∀ body : \{bs}, ∀ h : \{bs}, ∀ ph : Phase, ∀ n : Num, ∀ tok : (Num,Num), " +
    "distance_command(seed,win,APPEND(pre,body),h,ph,n,(FST(tok),if SND(tok) == 0 { 0 } else { 8*LENGTH(pre)+SND(tok) })) == " +
    "shift_cmd(8*LENGTH(pre),distance_command(seed,win,body,h,ph,n,tok))",
    seq([
      gz_gen,
      @class.asm_cases_tac(tm("SND((tok : (Num,Num))) == 0")),
      arw([
        thm("distance_command"),
        thm("match_command"),
        thm("shift_cmd"),
        thm("bad_command"),
        thm("initial_state"),
        thm("cursor"),
        thm("history"),
        thm("zphase"),
        thm("shift_zstate"),
        @pair.thm("FST"),
        @pair.thm("SND"),
      ]),
      have("!(8*LENGTH(\{pre})+SND((tok : (Num,Num))) == 0) && !(SND(tok)+EL(FST(tok),dist_extra) == 0)", @int.asm_arith_tac),
      @logic.split_conjs(),
      arw([thm("dec_shift_in_bits"), thm("dec_shift_bits"), add_r]),
      @logic.beta_goal(),
      @tactics.repeat_tac(
        seq([
          @class.cond_cases_tac,
          arw([
            thm("cursor"),
            thm("history"),
            thm("zphase"),
            @pair.thm("FST"),
            @pair.thm("SND"),
            add_r,
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "dec_shift_len_cmd",
    "∀ seed : \{bs}, ∀ win : Num, ∀ pre : \{bs}, ∀ body : \{bs}, ∀ q : Num, ∀ h : \{bs}, ∀ ph : Phase, ∀ dlens : \{ns}, ∀ i : Num, " +
    "length_command(seed,win,APPEND(pre,body),8*LENGTH(pre)+q,h,ph,dlens,i) == " +
    "shift_cmd(8*LENGTH(pre),length_command(seed,win,body,q,h,ph,dlens,i))",
    seq([
      gz_gen,
      rw([thm("length_command")]),
      @logic.beta_goal(),
      rw([
        thm("dec_shift_in_bits"),
        thm("dec_shift_bits"),
        thm("dec_shift_symbol"),
        add_r,
      ]),
      @class.cond_cases_tac,
      arw([
        thm("dec_shift_dist_cmd"),
        thm("shift_cmd"),
        thm("bad_command"),
        thm("initial_state"),
        thm("cursor"),
        @pair.thm("SND"),
      ]),
    ]),
  )
  let _ = lemma(
    "dec_shift_command",
    "∀ seed : \{bs}, ∀ win : Num, ∀ pre : \{bs}, ∀ body : \{bs}, ∀ p : Num, ∀ h : \{bs}, ∀ ph : Phase, " +
    "seed_command(seed,win,APPEND(pre,body),ZState(8*LENGTH(pre)+p,h,ph)) == " +
    "shift_cmd(8*LENGTH(pre),seed_command(seed,win,body,ZState(p,h,ph)))",
    seq([
      gz_gen,
      @tactics.thenl(
        @tactics.struct_cases_tac(
          @bool.spec(tm("(ph : Phase)"), @ind_types.cases("phase")),
        ),
        @list.List([
          // Header case
          seq([
            have("!(\{p}+3 == 0)", @int.arith_tac),
            rw([
              "seed_command", "zphase", "cursor", "history", "phase_command",
              "dec_shift_in_bits", "dec_shift_bit", "dec_shift_bits", "block_command",
              "dec_shift_align", "dec_shift_stored_cmd", "dec_shift_dyn_header",
            ].map(thm) + [add_r]),
            @logic.beta_goal(),
            rw([thm("dec_shift_dyn_cmd")]),
            @tactics.repeat_tac(
              seq([
                @class.cond_cases_tac,
                arw([
                  thm("dec_shift_dyn_cmd"),
                  thm("dynamic_command"),
                  thm("shift_cmd"),
                  thm("bad_command"),
                  thm("initial_state"),
                  thm("cursor"),
                  thm("history"),
                  thm("zphase"),
                  thm("shift_zstate"),
                  @pair.thm("FST"),
                  @pair.thm("SND"),
                  add_r,
                ]),
              ]),
            ),
          ]),
          // Tokens case
          seq([
            rw([
              "seed_command", "zphase", "cursor", "history", "phase_command",
              "dec_shift_symbol",
            ].map(thm)),
            @tactics.thenl(
              @class.asm_cases_tac(
                tm("SND(decode_symbol(\{body},\{p},(a1 : \{ns}),15)) == 0"),
              ),
              @list.List([
                arw([
                  thm("token_command"),
                  thm("shift_cmd"),
                  thm("bad_command"),
                  thm("initial_state"),
                  thm("cursor"),
                  thm("history"),
                  thm("zphase"),
                  thm("shift_zstate"),
                  @pair.thm("FST"),
                  @pair.thm("SND"),
                ]),
                seq([
                  have(
                    "!(8*LENGTH(\{pre})+SND(decode_symbol(\{body},\{p},(a1 : \{ns}),15)) == 0)",
                    @int.asm_arith_tac,
                  ),
                  arw([
                    thm("token_command"),
                    thm("dec_shift_len_cmd"),
                    thm("shift_cmd"),
                    thm("bad_command"),
                    thm("initial_state"),
                    thm("cursor"),
                    thm("history"),
                    thm("zphase"),
                    thm("shift_zstate"),
                    @pair.thm("FST"),
                    @pair.thm("SND"),
                  ]),
                  @tactics.repeat_tac(
                    seq([
                      @class.cond_cases_tac,
                      arw([
                        thm("cursor"),
                        thm("history"),
                        thm("zphase"),
                        @pair.thm("FST"),
                        @pair.thm("SND"),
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
  let _ = lemma(
    "dec_shift_walk",
    "∀ rem : Num, ∀ seed : \{bs}, ∀ limit : Option[Num], ∀ win : Num, ∀ pre : \{bs}, ∀ body : \{bs}, ∀ s : ZState, " +
    "seed_walk(rem,seed,limit,win,APPEND(pre,body),shift_zstate(8*LENGTH(pre),s)) == " +
    "shift_result(seed_walk(rem,seed,limit,win,body,s),8*LENGTH(pre))",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([thm("seed_walk"), thm("shift_result")]),
        seq([
          gz_gen,
          @tactics.struct_cases_tac(
            @bool.spec(tm("(s : ZState)"), @ind_types.cases("zState")),
          ),
          rw([
            "seed_walk", "seed_step", "shift_zstate_fields", "dec_shift_command",
            "shift_cmd",
          ].map(thm)),
          @logic.beta_goal(),
          @tactics.thenl(
            @class.asm_cases_tac(
              tm("cursor(SND(seed_command((seed : \{bs}),(win : Num),\{body},ZState((a0 : Num),(a1 : \{bs}),(a2 : Phase))))) == 0"),
            ),
            @list.List([
              seq([
                have("!(8*LENGTH(\{pre})+(a0 : Num) < 0) && !((a0 : Num) < 0)", @int.arith_tac),
                arw([
                  thm("commit_command"),
                  thm("advances"),
                  thm("bad_command"),
                  thm("initial_state"),
                  thm("cursor"),
                  thm("resume_walk"),
                  thm("shift_result"),
                  @pair.thm("FST"),
                  @pair.thm("SND"),
                ]),
              ]),
              seq([
                arw([
                  thm("commit_command"),
                  thm("advances"),
                  thm("within_limit"),
                  thm("produced"),
                  thm("shift_zstate"),
                  thm("cursor"),
                  thm("history"),
                  thm("zphase"),
                  l("LENGTH_APPEND"),
                  @pair.thm("FST"),
                  @pair.thm("SND"),
                ]),
                have(
                  "(8*LENGTH(\{pre})+(a0 : Num) < 8*LENGTH(pre)+cursor(SND(seed_command((seed : \{bs}),(win : Num),\{body},ZState(a0,(a1 : \{bs}),(a2 : Phase)))))) == " +
                  "(a0 < cursor(SND(seed_command(seed,win,body,ZState(a0,a1,a2))))) && " +
                  "(8*LENGTH(pre)+cursor(SND(seed_command(seed,win,body,ZState(a0,a1,a2)))) <= 8*(LENGTH(pre)+LENGTH(body))) == " +
                  "(cursor(SND(seed_command(seed,win,body,ZState(a0,a1,a2)))) <= 8*LENGTH(body))",
                  @int.arith_tac,
                ),
                @logic.split_conjs(),
                arw([]),
                @tactics.repeat_tac(
                  seq([
                    @class.cond_cases_tac,
                    arw([thm("resume_walk"), thm("shift_result")]),
                    @logic.beta_goal(),
                  ]),
                ),
                @tactics.first_x_assum(u => {
                  @tactics.mp_tac(
                    @bool.ispecl(
                      @list.List([
                        tm("(seed : \{bs})"),
                        tm("(limit : Option[Num])"),
                        tm("(win : Num)"),
                        tm(pre),
                        tm(body),
                        tm("SND(seed_command((seed : \{bs}),(win : Num),\{body},ZState((a0 : Num),(a1 : \{bs}),(a2 : Phase))))"),
                      ]),
                      u,
                    ),
                  )
                }),
                rw([thm("shift_zstate")]),
                @tactics.disch_then(t => arw([t])),
              ]),
            ]),
          ),
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "dec_shift_inflate_raw_seeded",
    "∀ seed : \{bs}, ∀ limit : Option[Num], ∀ win : Num, ∀ pre : \{bs}, ∀ body : \{bs}, " +
    "finish_flate(inflate_raw_seeded(seed,limit,win,APPEND(pre,body),8*LENGTH(pre))) == " +
    "shift_result(finish_flate(inflate_raw_seeded(seed,limit,win,body,0)),LENGTH(pre))",
    seq([
      gz_gen,
      rw([
        thm("inflate_raw_seeded"),
        thm("initial_state"),
        l("LENGTH_APPEND"),
      ]),
      have("8*(LENGTH(\{pre})+LENGTH(\{body}))-8*LENGTH(pre) == 8*LENGTH(body)-0", @int.arith_tac),
      have(
        "ZState(8*LENGTH(\{pre}),(NIL : \{bs}),Header) == shift_zstate(8*LENGTH(pre),ZState(0,NIL,Header))",
        rw([thm("shift_zstate_fields"), a("ADD_CLAUSES")]),
      ),
      arw([thm("dec_shift_walk"), thm("finish_flate_shift")]),
    ]),
    kind="theorem",
  )
}

///|
fn stream_framed_specs() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let seed = "(seed : \{bs})"
  let win = "(win : Num)"
  let input = "(input : \{bs})"
  let cap = "(cap : Num)"
  let c = "(c : \{bs})"
  let out = "(out : \{bs})"
  let s = "(s : StreamDecState)"
  let z = "(z : \{bs})"
  def(
    "spec_flate_win_into",
    "spec_flate_win_into(\{seed},\{win},\{input},\{cap}) == finish_flate(inflate_raw_seeded(seed,SOME(cap),win,input,0))",
  )
  let _ = lemma(
    "spec_flate_win_32768",
    "∀ seed : \{bs}, ∀ input : \{bs}, ∀ cap : Num, spec_flate_win_into(seed,32768,input,cap) == spec_flate_dict_into(seed,input,cap)",
    rw([thm("spec_flate_win_into"), thm("spec_flate_dict_into")]),
  )
  def(
    "dec_start_win",
    "dec_start_win(\{seed},\{win}) == DecCont((z : \{bs}) => (lim : Num) => spec_flate_win_into(seed,win,z,lim),0,0,0,0)",
  )
  def(
    "dec_agrees_win",
    "dec_agrees_win(\{seed},\{win},\{c},\{out},\{s}) == (dec_exact(s,LENGTH(c)) && " +
    "(∀ z : \{bs}, ∀ cap : Num, spec_flate_win_into(seed,win,APPEND(c,z),LENGTH(out)+cap) == dec_lift(dec_resume(s,z,cap),c,out)))",
  )
  let _ = lemma(
    "dec_initial_agrees_win",
    "∀ seed : \{bs}, ∀ win : Num, dec_agrees_win(seed,win,NIL,NIL,dec_start_win(seed,win))",
    seq([
      rw(
        [
          "dec_agrees_win", "dec_start_win", "dec_resume", "dec_exact", "dec_bits",
          "dec_width", "dec_hold", "dec_lift_empty",
        ].map(thm) +
        [l("LENGTH"), l("APPEND"), a("ADD_CLAUSES")],
      ),
      store_calc,
      rw([]),
    ]),
  )
  let next = "dec_next(s,x,y,p,v,n,a)"
  let _ = lemma(
    "dec_preserve_win",
    "∀ seed : \{bs}, ∀ win : Num, ∀ c : \{bs}, ∀ out : \{bs}, ∀ s : StreamDecState, " +
    "∀ x : \{bs}, ∀ y : \{bs}, ∀ p : Num, ∀ v : Num, ∀ n : Num, ∀ a : Num, " +
    "dec_agrees_win(seed,win,c,out,s) && dec_demand(s,x,y) && dec_exact(\{next},LENGTH(c)+LENGTH(x)) → " +
    "dec_agrees_win(seed,win,APPEND(c,x),APPEND(out,y),\{next})",
    seq([
      rw([thm("dec_agrees_win"), thm("dec_demand"), l("LENGTH_APPEND")]),
      gz_strip,
      @tactics.try_tac(@logic.solve(arw([]))),
      rw([
        thm("dec_next"),
        thm("dec_resume"),
        @equal.gsym(l("APPEND_ASSOC")),
        @equal.gsym(a("ADD_ASSOC")),
      ]),
      store_simp([@equal.gsym(thm("dec_lift_compose")), thm("dec_lift_cut")]),
    ]),
    kind="theorem",
  )
  let t = "(t : StreamDecState)"
  let x = "(x : \{bs})"
  let y = "(y : \{bs})"
  let more = "∀ x : \{bs}, ∀ y : \{bs}, ∀ t : StreamDecState, "
  let offer = "∀ chunk : \{bs}, ∀ cap : Num, ∀ eof : Bool, ∀ rc : Num, "
  let step = "dec_step(s,chunk,cap,eof,rc,x,y,t)"
  let dec_pred = "(\{bs},\{bs},StreamDecState) -> Bool"
  let append = "APPEND(c,x),APPEND(out,y),t"
  let _ = lemma(
    "dec_update_agrees_win",
    "∀ seed : \{bs}, ∀ win : Num, ∀ c : \{bs}, ∀ out : \{bs}, ∀ s : StreamDecState, " +
    more +
    "dec_agrees_win(seed,win,c,out,s) && dec_update(s,x,y,t) → dec_agrees_win(seed,win,\{append})",
    seq([
      rw([thm("dec_update")]),
      gz_strip,
      @tactics.mp_tac(
        at("dec_preserve_win", [
          seed,
          win,
          c,
          out,
          s,
          x,
          y,
          "dec_bits(\{t})",
          "dec_hold(\{t})",
          "dec_width(\{t})",
          "dec_credit(\{t})",
        ]),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.try_tac(
              @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
            ),
            @tactics.undisch_tac(
              tm("dec_agrees_win(\{seed},\{win},\{c},\{out},\{s})"),
            ),
            rw(
              [
                "dec_agrees_win", "dec_exact", "dec_next", "dec_bits", "dec_hold",
                "dec_width",
              ].map(thm),
            ),
            gz_strip,
            @tactics.first(
              @list.List([
                @tactics.first_assum(u => @tactics.accept_tac(u)),
                @int.asm_arith_tac,
              ]),
            ),
          ]),
          seq([
            @tactics.first_assum(u => @tactics.subst1_tac(@equal.gsym(u))),
            rw([]),
          ]),
        ]),
      ),
    ]),
  )
  def(
    "dec_trace_win",
    "dec_trace_win(\{seed},\{win},\{c},\{out},\{s}) == (∀ pred : \{dec_pred}, pred(NIL,NIL,dec_start_win(seed,win)) && " +
    "(∀ c : \{bs}, ∀ out : \{bs}, ∀ s : StreamDecState, " +
    more +
    offer +
    "pred(c,out,s) && \{step} → pred(\{append})) → pred(c,out,s))",
  )
  let _ = lemma(
    "dec_trace_win_start",
    "∀ seed : \{bs}, ∀ win : Num, dec_trace_win(seed,win,NIL,NIL,dec_start_win(seed,win))",
    seq([rw([thm("dec_trace_win")]), gz_strip, arw([])]),
  )
  let _ = lemma(
    "dec_trace_win_next",
    "∀ seed : \{bs}, ∀ win : Num, ∀ c : \{bs}, ∀ out : \{bs}, ∀ s : StreamDecState, " +
    more +
    offer +
    "dec_trace_win(seed,win,c,out,s) && \{step} → dec_trace_win(seed,win,\{append})",
    seq([
      rw([thm("dec_trace_win")]),
      gz_strip,
      @tactics.first_assum(@tactics.match_mp_tac),
      @tactics.map_every(
        @tactics.exists_tac,
        @list.List(
          [s, "(chunk : \{bs})", "(cap : Num)", "(eof : Bool)", "(rc : Num)"].map(
            tm,
          ),
        ),
      ),
      arw([]),
      @tactics.first_assum(u => {
        @tactics.match_mp_tac(@bool.spec(tm("(pred : \{dec_pred})"), u))
      }),
      arw([]),
    ]),
  )
  let _ = lemma(
    "dec_trace_win_agrees",
    "∀ seed : \{bs}, ∀ win : Num, ∀ c : \{bs}, ∀ out : \{bs}, ∀ s : StreamDecState, " +
    "dec_trace_win(seed,win,c,out,s) → dec_agrees_win(seed,win,c,out,s)",
    seq([
      rw([thm("dec_trace_win")]),
      gz_gen,
      @tactics.disch_then(u => {
        @tactics.match_mp_tac(@bool.spec(tm("dec_agrees_win(\{seed},\{win})"), u))
      }),
      rw([thm("dec_initial_agrees_win")]),
      gz_gen,
      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
      @tactics.match_mp_tac(thm("dec_update_agrees_win")),
      @tactics.exists_tac(tm(s)),
      arw([]),
      @tactics.first_assum(u => {
        @tactics.accept_tac(
          @bool.conjunct1(@simp.rewrite_rule(ths([thm("dec_step")]))(u)),
        )
      }),
    ]),
  )
  let _ = lemma(
    "dec_chunk_invariance_win",
    "∀ seed : \{bs}, ∀ win : Num, ∀ c : \{bs}, ∀ out : \{bs}, ∀ s : StreamDecState, " +
    "dec_trace_win(seed,win,c,out,s) → dec_width(s) < 8 && dec_hold(s) < EXP(2,dec_width(s)) && " +
    "DIV(dec_bits(s)+7,8) == LENGTH(c) && (∀ z : \{bs}, ∀ cap : Num, " +
    "spec_flate_win_into(seed,win,APPEND(c,z),LENGTH(out)+cap) == dec_lift(dec_resume(s,z,cap),c,out))",
    seq([
      gz_strip,
      fixed_fact("dec_trace_win_agrees", [seed, win, c, out, s], arw([])),
      @tactics.mp_tac(at("dec_exact_bytes", [s, "LENGTH(\{c})"])),
      @tactics.undisch_tac(tm("dec_agrees_win(\{seed},\{win},\{c},\{out},\{s})")),
      rw([thm("dec_agrees_win"), thm("dec_exact")]),
      gz_strip,
      arw([]),
      @tactics.first_assum(@tactics.match_mp_tac),
      arw([]),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "dec_trace_win_complete",
    "∀ seed : \{bs}, ∀ win : Num, ∀ c : \{bs}, ∀ out : \{bs}, ∀ s : StreamDecState, " +
    "dec_trace_win(seed,win,c,out,s) && dec_complete(s) → (∀ z : \{bs}, ∀ cap : Num, " +
    "spec_flate_win_into(seed,win,APPEND(c,z),LENGTH(out)+cap) == Ok(out,LENGTH(c)))",
    seq([
      rw([thm("dec_complete")]),
      gz_strip,
      fixed_fact("dec_chunk_invariance_win", [seed, win, c, out, s], arw([])),
      arw([thm("dec_lift"), l("APPEND_NIL"), a("ADD_CLAUSES")]),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "dec_trace_win_reject",
    "∀ seed : \{bs}, ∀ win : Num, ∀ c : \{bs}, ∀ out : \{bs}, ∀ s : StreamDecState, ∀ z : \{bs}, " +
    "dec_trace_win(seed,win,c,out,s) && dec_reject(s,z) → (∀ cap : Num, " +
    "spec_flate_win_into(seed,win,APPEND(c,z),LENGTH(out)+cap) == Invalid)",
    seq([
      rw([thm("dec_reject")]),
      gz_strip,
      fixed_fact("dec_chunk_invariance_win", [seed, win, c, out, s], arw([])),
      arw([thm("dec_lift")]),
    ]),
    kind="theorem",
  )
  // Zlib framing composition lemmas
  let hdr = "(hdr : \{bs})"
  let raw = "(raw : \{bs})"
  let trl = "(trl : \{bs})"
  let dopt = "(dopt : Option[\{bs}])"
  def(
    "zlib_header_ok",
    "zlib_header_ok(\{hdr},\{dopt},\{seed},\{win}) == " +
    "(zheader_valid(hdr) && win == zwindow(hdr) && " +
    "((LENGTH(hdr) == 2 && !has_dictionary(hdr) && seed == NIL) || " +
    "(LENGTH(hdr) == 6 && has_dictionary(hdr) && dopt == SOME(seed) && adler_trailer(hdr,2) == adler32(seed))))",
  )
  let _ = lemma(
    "zbyte_append_left",
    "∀ xs : \{bs}, ∀ ys : \{bs}, ∀ i : Num, i < LENGTH(xs) → zbyte(APPEND(xs,ys),i) == zbyte(xs,i)",
    seq([gz_strip, arw([thm("zbyte"), l("EL_APPEND")])]),
  )
  let _ = lemma(
    "zheader_prefix",
    "∀ hdr : \{bs}, ∀ z : \{bs}, 2 <= LENGTH(hdr) → " +
    "(zheader_valid(APPEND(hdr,z)) == zheader_valid(hdr)) && " +
    "(zwindow(APPEND(hdr,z)) == zwindow(hdr)) && " +
    "(has_dictionary(APPEND(hdr,z)) == has_dictionary(hdr))",
    seq([
      gz_strip,
      have("0 < LENGTH(\{hdr}) && 1 < LENGTH(hdr) && 2 <= LENGTH(hdr)+LENGTH(\{z})", @int.asm_arith_tac),
      @logic.split_conjs(),
      @simp.asm_simp_tac(
        ths([
          thm("zheader_valid"),
          thm("zwindow"),
          thm("has_dictionary"),
          thm("zbyte_append_left"),
          l("LENGTH_APPEND"),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "adler_trailer_append_left",
    "∀ xs : \{bs}, ∀ ys : \{bs}, ∀ i : Num, i+4 <= LENGTH(xs) → adler_trailer(APPEND(xs,ys),i) == adler_trailer(xs,i)",
    seq([
      gz_strip,
      have("(i : Num) < LENGTH((xs : \{bs})) && i+1 < LENGTH(xs) && i+2 < LENGTH(xs) && i+3 < LENGTH(xs)", @int.asm_arith_tac),
      @logic.split_conjs(),
      @simp.asm_simp_tac(ths([thm("adler_trailer"), thm("zbyte_append_left")])),
    ]),
  )
  let add_r = arith("∀ x : Num, ∀ y : Num, ∀ z : Num, (x+y)+z == x+(y+z)")
  let _ = lemma(
    "adler_trailer_shift",
    "∀ pre : \{bs}, ∀ body : \{bs}, ∀ i : Num, adler_trailer(APPEND(pre,body),LENGTH(pre)+i) == adler_trailer(body,i)",
    seq([
      gz_gen,
      rw([thm("adler_trailer"), thm("zbyte"), add_r, thm("dec_shift_byte")]),
    ]),
  )
  let _ = lemma(
    "adler_trailer_shift2",
    "∀ hdr : \{bs}, ∀ raw : \{bs}, ∀ trl : \{bs}, ∀ z : \{bs}, 4 <= LENGTH(trl) → " +
    "adler_trailer(APPEND(hdr,APPEND(raw,APPEND(trl,z))),LENGTH(hdr)+LENGTH(raw)) == adler_trailer(trl,0)",
    seq([
      gz_strip,
      have("0+4 <= LENGTH(\{trl}) && LENGTH(\{raw})+0 == LENGTH(raw)", @int.asm_arith_tac),
      @logic.split_conjs(),
      @tactics.mp_tac(
        at("adler_trailer_shift", [hdr, "APPEND(\{raw},APPEND(\{trl},\{z}))", "LENGTH(\{raw})"]),
      ),
      @tactics.mp_tac(at("adler_trailer_shift", [raw, "APPEND(\{trl},\{z})", "0"])),
      @tactics.mp_tac(at("adler_trailer_append_left", [trl, z, "0"])),
      arw([]),
      gz_strip,
      arw([]),
    ]),
  )
  let _ = lemma(
    "zlib_stream_ok",
    "∀ hdr : \{bs}, ∀ raw : \{bs}, ∀ trl : \{bs}, ∀ out : \{bs}, ∀ dopt : Option[\{bs}], ∀ seed : \{bs}, ∀ win : Num, " +
    "zlib_header_ok(hdr,dopt,seed,win) && LENGTH(trl) == 4 && " +
    "(∀ z : \{bs}, ∀ cap : Num, spec_flate_win_into(seed,win,APPEND(raw,z),LENGTH(out)+cap) == Ok(out,LENGTH(raw))) → " +
    "(∀ z : \{bs}, ∀ cap : Num, spec_zlib_dict_into(dopt,APPEND(APPEND(hdr,APPEND(raw,trl)),z),LENGTH(out)+cap) == " +
    "(if adler_trailer(trl,0) == adler32(out) { Ok(out,LENGTH(hdr)+LENGTH(raw)+4) } else { ChecksumMismatch }))",
    seq([
      rw([thm("zlib_header_ok")]),
      @tactics.thenl(
        gz_strip,
        @list.List([
          // Case 1: LENGTH(hdr) == 2, !has_dictionary(hdr)
          seq([
            have("2 <= LENGTH(\{hdr}) && 4 <= LENGTH(\{trl})", @int.asm_arith_tac),
            @logic.split_conjs(),
            rw([thm("spec_zlib_dict_into"), @equal.gsym(l("APPEND_ASSOC"))]),
            @simp.asm_simp_tac(ths([thm("zheader_prefix"), thm("dict_payload")])),
            @tactics.mp_tac(
              at("dec_shift_inflate_raw_seeded", [
                seed,
                "SOME(LENGTH(\{out})+\{cap})",
                win,
                hdr,
                "APPEND(\{raw},APPEND(\{trl},\{z}))",
              ]),
            ),
            rw([@equal.gsym(thm("spec_flate_win_into"))]),
            @tactics.first_assum(u => {
              if @basics.is_forall(@kernel.concl(u)) {
                rw([u])
              } else {
                @tactics.no_tac
              }
            }),
            arw([thm("shift_result")]),
            @tactics.disch_then(u => rw([u])),
            rw([thm("finish_dict"), thm("check_dict_trailer"), l("LENGTH_APPEND")]),
            have(
              "2+LENGTH(\{raw})+4 <= 2+(LENGTH(raw)+(4+LENGTH(\{z})))",
              @int.arith_tac,
            ),
            @tactics.mp_tac(at("adler_trailer_shift2", [hdr, raw, trl, z])),
            arw([a("LE_REFL")]),
            @tactics.disch_then(u => arw([u])),
            @int.asm_arith_tac,
          ]),
          // Case 2: LENGTH(hdr) == 6, has_dictionary(hdr)
          seq([
            have(
              "2 <= LENGTH(\{hdr}) && 2+4 <= LENGTH(hdr) && 4 <= LENGTH(\{trl}) && !(LENGTH(hdr)+(LENGTH(\{raw})+(LENGTH(trl)+LENGTH(\{z}))) < 6)",
              @int.asm_arith_tac,
            ),
            @logic.split_conjs(),
            rw([thm("spec_zlib_dict_into"), @equal.gsym(l("APPEND_ASSOC"))]),
            @simp.asm_simp_tac(
              ths([
                thm("zheader_prefix"),
                l("LENGTH_APPEND"),
                thm("dict_request"),
                thm("adler_trailer_append_left"),
                thm("dict_payload"),
              ]),
            ),
            @tactics.mp_tac(
              at("dec_shift_inflate_raw_seeded", [
                seed,
                "SOME(LENGTH(\{out})+\{cap})",
                win,
                hdr,
                "APPEND(\{raw},APPEND(\{trl},\{z}))",
              ]),
            ),
            rw([@equal.gsym(thm("spec_flate_win_into"))]),
            @tactics.first_assum(u => {
              if @basics.is_forall(@kernel.concl(u)) {
                rw([u])
              } else {
                @tactics.no_tac
              }
            }),
            arw([thm("shift_result")]),
            @tactics.disch_then(u => rw([u])),
            rw([thm("finish_dict"), thm("check_dict_trailer"), l("LENGTH_APPEND")]),
            have(
              "6+LENGTH(\{raw})+4 <= 6+(LENGTH(raw)+(4+LENGTH(\{z})))",
              @int.arith_tac,
            ),
            @tactics.mp_tac(at("adler_trailer_shift2", [hdr, raw, trl, z])),
            arw([a("LE_REFL")]),
            @tactics.disch_then(u => arw([u])),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "zlib_need_wrong_dict",
    "∀ hdr : \{bs}, ∀ dict : \{bs}, ∀ z : \{bs}, ∀ cap : Num, " +
    "LENGTH(hdr) == 6 && zheader_valid(hdr) && has_dictionary(hdr) → " +
    "spec_zlib_dict_into(NONE,APPEND(hdr,z),cap) == NeedDictionary(adler_trailer(hdr,2)) && " +
    "(!(adler_trailer(hdr,2) == adler32(dict)) → spec_zlib_dict_into(SOME(dict),APPEND(hdr,z),cap) == WrongDictionary(adler_trailer(hdr,2)))",
    seq([
      gz_strip,
      have("2 <= LENGTH(\{hdr}) && 2+4 <= LENGTH(hdr) && !(6+LENGTH(\{z}) < 6)", @int.asm_arith_tac),
      @logic.split_conjs(),
      rw([thm("spec_zlib_dict_into")]),
      @simp.asm_simp_tac(
        ths([
          thm("zheader_prefix"),
          l("LENGTH_APPEND"),
          thm("dict_request"),
          thm("adler_trailer_append_left"),
        ]),
      ),
    ]),
    kind="theorem",
  )
  // Gzip header prefix stability & single-member + concatenated composition
  let _ = lemma(
    "gzip_flag_append",
    "∀ hdr : \{bs}, ∀ z : \{bs}, ∀ p : Num, ∀ mask : Num, p+4 <= LENGTH(hdr) → " +
    "gzip_flag(APPEND(hdr,z),p,mask) == gzip_flag(hdr,p,mask)",
    seq([
      gz_strip,
      have("(p : Num)+3 < LENGTH(\{hdr})", @int.asm_arith_tac),
      @simp.asm_simp_tac(ths([thm("gzip_flag"), thm("zbyte_append_left")])),
    ]),
  )
  let _ = lemma(
    "gzip_le16_append",
    "∀ hdr : \{bs}, ∀ z : \{bs}, ∀ i : Num, i+2 <= LENGTH(hdr) → " +
    "gzip_le16(APPEND(hdr,z),i) == gzip_le16(hdr,i)",
    seq([
      gz_strip,
      have("(i : Num) < LENGTH(\{hdr}) && i+1 < LENGTH(hdr)", @int.asm_arith_tac),
      @logic.split_conjs(),
      @simp.asm_simp_tac(ths([thm("gzip_le16"), thm("zbyte_append_left")])),
    ]),
  )
  let _ = lemma(
    "gzip_nul_append",
    "∀ n : Num, ∀ m : Num, ∀ hdr : \{bs}, ∀ z : \{bs}, ∀ i : Num, " +
    "i+n <= LENGTH(hdr) && !(gzip_nul(n,hdr,i) == 0) → " +
    "gzip_nul(n+m,APPEND(hdr,z),i) == gzip_nul(n,hdr,i)",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([thm("gzip_nul")]),
        seq([
          gz_strip,
          have("(i : Num) < LENGTH(\{hdr}) && i+1+(n : Num) <= LENGTH(hdr)", @int.asm_arith_tac),
          @logic.split_conjs(),
          rw([a("ADD_CLAUSES"), thm("gzip_nul")]),
          @simp.asm_simp_tac(ths([thm("zbyte_append_left")])),
          @class.cond_cases_tac,
          arw([]),
          @tactics.first_x_assum(@tactics.match_mp_tac),
          arw([]),
          @tactics.undisch_tac(tm("!(gzip_nul(SUC((n : Num)),\{hdr},(i : Num)) == 0)")),
          arw([thm("gzip_nul")]),
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "drop_append_len",
    "∀ pre : \{bs}, ∀ ys : \{bs}, ∀ i : Num, drop(LENGTH(pre)+i,APPEND(pre,ys)) == drop(i,ys)",
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        rw([l("LENGTH"), l("APPEND"), a("ADD_CLAUSES")]),
        seq([
          gz_gen,
          rw([l("LENGTH"), l("APPEND"), a("ADD_CLAUSES"), @wasm.thm("drop")]),
          arw([]),
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "drop_append_left",
    "∀ xs : \{bs}, ∀ ys : \{bs}, ∀ i : Num, i <= LENGTH(xs) → drop(i,APPEND(xs,ys)) == APPEND(drop(i,xs),ys)",
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        seq([
          gz_strip,
          have("(i : Num) == 0", seq([@tactics.undisch_tac(tm("(i : Num) <= LENGTH((NIL : \{bs}))")), rw([l("LENGTH")]), @int.arith_tac])),
          arw([@wasm.thm("drop"), l("APPEND")]),
        ]),
        seq([
          gz_gen,
          @tactics.struct_cases_tac(
            @bool.ispec(tm("(i : Num)"), @ind_types.cases("num")),
          ),
          rw([l("LENGTH"), l("APPEND"), @wasm.thm("drop")]),
          gz_strip,
          @tactics.first_x_assum(@tactics.match_mp_tac),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "take_append_left",
    "∀ n : Num, ∀ xs : \{bs}, ∀ ys : \{bs}, n <= LENGTH(xs) → take(n,APPEND(xs,ys)) == take(n,xs)",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([@wasm.thm("take")]),
        seq([
          gz_gen,
          @tactics.struct_cases_tac(
            @bool.ispec(tm("(xs : \{bs})"), @ind_types.cases("list")),
          ),
          rw([l("LENGTH"), l("APPEND"), @wasm.thm("take"), l("CONS_11")]),
          gz_strip,
          @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
          @tactics.first_x_assum(@tactics.match_mp_tac),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "gzip_le32_shift",
    "∀ pre : \{bs}, ∀ trl : \{bs}, ∀ z : \{bs}, ∀ i : Num, i+4 <= LENGTH(trl) → " +
    "gzip_le32(APPEND(APPEND(pre,trl),z),LENGTH(pre)+i) == gzip_le32(trl,i)",
    seq([
      gz_strip,
      rw([
        thm("gzip_le32"),
        @equal.gsym(l("APPEND_ASSOC")),
        thm("drop_append_len"),
      ]),
      have("(i : Num) <= LENGTH(\{trl}) && 4 <= LENGTH(drop(i,trl))", seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
      @logic.split_conjs(),
      @simp.asm_simp_tac(ths([thm("drop_append_left"), thm("take_append_left")])),
    ]),
  )
  let _ = lemma(
    "gzip_le32_shift2",
    "∀ hdr : \{bs}, ∀ raw : \{bs}, ∀ trl : \{bs}, ∀ z : \{bs}, ∀ i : Num, i+4 <= LENGTH(trl) → " +
    "gzip_le32(APPEND(hdr,APPEND(raw,APPEND(trl,z))),LENGTH(hdr)+LENGTH(raw)+i) == gzip_le32(trl,i)",
    seq([
      gz_strip,
      @tactics.mp_tac(at("gzip_le32_shift", ["APPEND(\{hdr},\{raw})", trl, z, "(i : Num)"])),
      arw([l("APPEND_ASSOC"), l("LENGTH_APPEND")]),
    ]),
  )
  let _ = lemma(
    "gzip_stream_ok",
    "∀ hdr : \{bs}, ∀ raw : \{bs}, ∀ trl : \{bs}, ∀ out : \{bs}, " +
    "(∀ z : \{bs}, gzip_parse_header(APPEND(hdr,z),0) == Ok(NIL,LENGTH(hdr))) && LENGTH(trl) == 8 && " +
    "(∀ z : \{bs}, ∀ cap : Num, spec_flate_win_into(NIL,32768,APPEND(raw,z),LENGTH(out)+cap) == Ok(out,LENGTH(raw))) → " +
    "(∀ z : \{bs}, ∀ cap : Num, spec_gzip_member_into(APPEND(APPEND(hdr,APPEND(raw,trl)),z),LENGTH(out)+cap) == " +
    "(if crc32(out) == gzip_le32(trl,0) && word(LENGTH(out)) == gzip_le32(trl,4) { Ok(out,LENGTH(hdr)+LENGTH(raw)+8) } else { ChecksumMismatch }))",
    seq([
      gz_strip,
      rw([
        thm("spec_gzip_member_into"),
        thm("gzip_member_at"),
        @equal.gsym(l("APPEND_ASSOC")),
      ]),
      arw([thm("gzip_body")]),
      @tactics.mp_tac(
        at("dec_shift_inflate_raw_seeded", [
          "(NIL : \{bs})",
          "SOME(LENGTH(\{out})+\{cap})",
          "32768",
          hdr,
          "APPEND(\{raw},APPEND(\{trl},\{z}))",
        ]),
      ),
      rw([@equal.gsym(thm("spec_flate_win_into"))]),
      rw([thm("inflate_raw_seeded_empty")]),
      arw([thm("shift_result")]),
      @tactics.disch_then(u => rw([u])),
      rw([
        thm("gzip_finish"),
        thm("gzip_trailer"),
        l("LENGTH_APPEND"),
      ]),
      have(
        "LENGTH(\{hdr})+LENGTH(\{raw})+8 <= LENGTH(hdr)+(LENGTH(raw)+(8+LENGTH(\{z}))) && " +
        "4 <= 8 && 4+4 <= 8",
        @int.arith_tac,
      ),
      @logic.split_conjs(),
      @tactics.mp_tac(at("gzip_le32_shift2", [hdr, raw, trl, z, "0"])),
      @tactics.mp_tac(at("gzip_le32_shift2", [hdr, raw, trl, z, "4"])),
      arw([a("ADD_CLAUSES")]),
      gz_strip,
      arw([]),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
  // Concatenated multi-member Gzip composition from exact-boundary single members!
  let c1 = "(c1 : \{bs})"
  let o1 = "(o1 : \{bs})"
  let o2 = "(o2 : \{bs})"
  let rest = "(rest : \{bs})"
  let _ = lemma(
    "gzip_concat_stream_step",
    "∀ c1 : \{bs}, ∀ rest : \{bs}, ∀ o1 : \{bs}, ∀ o2 : \{bs}, ∀ cap : Num, " +
    "0 < LENGTH(rest) && " +
    "(∀ z : \{bs}, ∀ lim : Num, spec_gzip_member_into(APPEND(c1,z),LENGTH(o1)+lim) == Ok(o1,LENGTH(c1))) && " +
    "gzip_walk(LENGTH(APPEND(c1,rest)),SOME(cap),APPEND(c1,rest),LENGTH(c1)) == Ok(o2,LENGTH(APPEND(c1,rest))) → " +
    "spec_gzip_into(APPEND(c1,rest),LENGTH(o1)+cap) == Ok(APPEND(o1,o2),LENGTH(c1)+LENGTH(rest))",
    seq([
      gz_strip,
      @tactics.mp_tac(
        at("gzip_concat_append", [
          "APPEND(\{c1},\{rest})",
          "LENGTH(\{o1})+\{cap}",
          o1,
          "LENGTH(\{c1})",
          o2,
        ]),
      ),
      have(
        "LENGTH(\{c1}) < LENGTH(APPEND(c1,\{rest})) && LENGTH(\{o1})+\{cap}-LENGTH(o1) == cap",
        seq([rw([l("LENGTH_APPEND")]), @int.asm_arith_tac]),
      ),
      @logic.split_conjs(),
      arw([]),
      @tactics.disch_then(u => rw([u, l("LENGTH_APPEND")])),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "gzip_concat_single",
    "∀ c1 : \{bs}, ∀ o1 : \{bs}, ∀ cap : Num, " +
    "spec_gzip_member_into(c1,cap) == Ok(o1,LENGTH(c1)) → spec_gzip_into(c1,cap) == Ok(o1,LENGTH(c1))",
    seq([
      gz_strip,
      rw([thm("spec_gzip_into"), thm("gzip_walk"), @equal.gsym(thm("spec_gzip_member_into"))]),
      arw([thm("gzip_join")]),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "zlib_stream_reject",
    "∀ hdr : \{bs}, ∀ raw : \{bs}, ∀ out : \{bs}, ∀ dopt : Option[\{bs}], ∀ seed : \{bs}, ∀ win : Num, " +
    "zlib_header_ok(hdr,dopt,seed,win) && " +
    "(∀ cap : Num, spec_flate_win_into(seed,win,raw,LENGTH(out)+cap) == Invalid) → " +
    "(∀ cap : Num, spec_zlib_dict_into(dopt,APPEND(hdr,raw),LENGTH(out)+cap) == Invalid)",
    seq([
      rw([thm("zlib_header_ok")]),
      @tactics.thenl(
        gz_strip,
        @list.List([
          seq([
            have("2 <= LENGTH(\{hdr})", @int.asm_arith_tac),
            rw([thm("spec_zlib_dict_into")]),
            @simp.asm_simp_tac(ths([thm("zheader_prefix"), thm("dict_payload")])),
            @tactics.mp_tac(
              at("dec_shift_inflate_raw_seeded", [
                seed,
                "SOME(LENGTH(\{out})+\{cap})",
                win,
                hdr,
                raw,
              ]),
            ),
            rw([@equal.gsym(thm("spec_flate_win_into"))]),
            @tactics.first_assum(u => {
              if @basics.is_forall(@kernel.concl(u)) {
                rw([u])
              } else {
                @tactics.no_tac
              }
            }),
            arw([thm("shift_result")]),
            @tactics.disch_then(u => rw([u])),
            rw([thm("finish_dict")]),
          ]),
          seq([
            have(
              "2 <= LENGTH(\{hdr}) && 2+4 <= LENGTH(hdr) && !(6+LENGTH(\{raw}) < 6)",
              @int.asm_arith_tac,
            ),
            @logic.split_conjs(),
            rw([thm("spec_zlib_dict_into")]),
            @simp.asm_simp_tac(
              ths([
                thm("zheader_prefix"),
                l("LENGTH_APPEND"),
                thm("dict_request"),
                thm("adler_trailer_append_left"),
                thm("dict_payload"),
              ]),
            ),
            @tactics.mp_tac(
              at("dec_shift_inflate_raw_seeded", [
                seed,
                "SOME(LENGTH(\{out})+\{cap})",
                win,
                hdr,
                raw,
              ]),
            ),
            rw([@equal.gsym(thm("spec_flate_win_into"))]),
            @tactics.first_assum(u => {
              if @basics.is_forall(@kernel.concl(u)) {
                rw([u])
              } else {
                @tactics.no_tac
              }
            }),
            arw([thm("shift_result")]),
            @tactics.disch_then(u => rw([u])),
            rw([thm("finish_dict")]),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "zlib_stream_trunc",
    "∀ hdr : \{bs}, ∀ raw : \{bs}, ∀ trl : \{bs}, ∀ out : \{bs}, ∀ dopt : Option[\{bs}], ∀ seed : \{bs}, ∀ win : Num, " +
    "zlib_header_ok(hdr,dopt,seed,win) && LENGTH(trl) < 4 && " +
    "(∀ z : \{bs}, ∀ cap : Num, spec_flate_win_into(seed,win,APPEND(raw,z),LENGTH(out)+cap) == Ok(out,LENGTH(raw))) → " +
    "(∀ cap : Num, spec_zlib_dict_into(dopt,APPEND(hdr,APPEND(raw,trl)),LENGTH(out)+cap) == Invalid)",
    seq([
      rw([thm("zlib_header_ok")]),
      @tactics.thenl(
        gz_strip,
        @list.List([
          seq([
            have("2 <= LENGTH(\{hdr})", @int.asm_arith_tac),
            rw([thm("spec_zlib_dict_into")]),
            @simp.asm_simp_tac(ths([thm("zheader_prefix"), thm("dict_payload")])),
            @tactics.mp_tac(
              at("dec_shift_inflate_raw_seeded", [
                seed,
                "SOME(LENGTH(\{out})+\{cap})",
                win,
                hdr,
                "APPEND(\{raw},\{trl})",
              ]),
            ),
            rw([@equal.gsym(thm("spec_flate_win_into"))]),
            @tactics.first_assum(u => {
              if @basics.is_forall(@kernel.concl(u)) {
                rw([u])
              } else {
                @tactics.no_tac
              }
            }),
            arw([thm("shift_result")]),
            @tactics.disch_then(u => rw([u])),
            rw([thm("finish_dict"), thm("check_dict_trailer"), l("LENGTH_APPEND")]),
            have("!(2+LENGTH(\{raw})+4 <= 2+(LENGTH(raw)+LENGTH(\{trl})))", @int.asm_arith_tac),
            arw([]),
          ]),
          seq([
            have(
              "2 <= LENGTH(\{hdr}) && 2+4 <= LENGTH(hdr) && !(6+(LENGTH(\{raw})+LENGTH(\{trl})) < 6)",
              @int.asm_arith_tac,
            ),
            @logic.split_conjs(),
            rw([thm("spec_zlib_dict_into")]),
            @simp.asm_simp_tac(
              ths([
                thm("zheader_prefix"),
                l("LENGTH_APPEND"),
                thm("dict_request"),
                thm("adler_trailer_append_left"),
                thm("dict_payload"),
              ]),
            ),
            @tactics.mp_tac(
              at("dec_shift_inflate_raw_seeded", [
                seed,
                "SOME(LENGTH(\{out})+\{cap})",
                win,
                hdr,
                "APPEND(\{raw},\{trl})",
              ]),
            ),
            rw([@equal.gsym(thm("spec_flate_win_into"))]),
            @tactics.first_assum(u => {
              if @basics.is_forall(@kernel.concl(u)) {
                rw([u])
              } else {
                @tactics.no_tac
              }
            }),
            arw([thm("shift_result")]),
            @tactics.disch_then(u => rw([u])),
            rw([thm("finish_dict"), thm("check_dict_trailer"), l("LENGTH_APPEND")]),
            have("!(6+LENGTH(\{raw})+4 <= 6+(LENGTH(raw)+LENGTH(\{trl})))", @int.asm_arith_tac),
            arw([]),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "gzip_stream_reject",
    "∀ hdr : \{bs}, ∀ raw : \{bs}, ∀ out : \{bs}, " +
    "(∀ z : \{bs}, gzip_parse_header(APPEND(hdr,z),0) == Ok(NIL,LENGTH(hdr))) && " +
    "(∀ cap : Num, spec_flate_win_into(NIL,32768,raw,LENGTH(out)+cap) == Invalid) → " +
    "(∀ cap : Num, spec_gzip_member_into(APPEND(hdr,raw),LENGTH(out)+cap) == Invalid)",
    seq([
      gz_strip,
      rw([thm("spec_gzip_member_into"), thm("gzip_member_at")]),
      arw([thm("gzip_body")]),
      @tactics.mp_tac(
        at("dec_shift_inflate_raw_seeded", [
          "(NIL : \{bs})",
          "SOME(LENGTH(\{out})+\{cap})",
          "32768",
          hdr,
          raw,
        ]),
      ),
      rw([@equal.gsym(thm("spec_flate_win_into"))]),
      rw([thm("inflate_raw_seeded_empty")]),
      arw([thm("shift_result")]),
      @tactics.disch_then(u => rw([u])),
      rw([thm("gzip_finish")]),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "gzip_stream_trunc",
    "∀ hdr : \{bs}, ∀ raw : \{bs}, ∀ trl : \{bs}, ∀ out : \{bs}, " +
    "(∀ z : \{bs}, gzip_parse_header(APPEND(hdr,z),0) == Ok(NIL,LENGTH(hdr))) && LENGTH(trl) < 8 && " +
    "(∀ z : \{bs}, ∀ cap : Num, spec_flate_win_into(NIL,32768,APPEND(raw,z),LENGTH(out)+cap) == Ok(out,LENGTH(raw))) → " +
    "(∀ cap : Num, spec_gzip_member_into(APPEND(hdr,APPEND(raw,trl)),LENGTH(out)+cap) == Invalid)",
    seq([
      gz_strip,
      rw([thm("spec_gzip_member_into"), thm("gzip_member_at")]),
      arw([thm("gzip_body")]),
      @tactics.mp_tac(
        at("dec_shift_inflate_raw_seeded", [
          "(NIL : \{bs})",
          "SOME(LENGTH(\{out})+\{cap})",
          "32768",
          hdr,
          "APPEND(\{raw},\{trl})",
        ]),
      ),
      rw([@equal.gsym(thm("spec_flate_win_into"))]),
      rw([thm("inflate_raw_seeded_empty")]),
      arw([thm("shift_result")]),
      @tactics.disch_then(u => rw([u])),
      rw([thm("gzip_finish"), thm("gzip_trailer"), l("LENGTH_APPEND")]),
      have(
        "!(LENGTH(\{hdr})+LENGTH(\{raw})+8 <= LENGTH(hdr)+(LENGTH(raw)+LENGTH(\{trl})))",
        @int.asm_arith_tac,
      ),
      arw([]),
    ]),
    kind="theorem",
  )
}

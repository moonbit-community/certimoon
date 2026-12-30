// Pure mathematical lemmas for `fast_loop` (func 3) and `fast_tokens` (func 25):
// - Multi-token fast trace (`sd_fast_step`, `sd_fast_trace`)
// - Pure-i32 32-bit bit-buffer refill, 32-bit peek, commit, and byte putback
// - RFC 1951 length/distance formula equivalence
// - Contiguous doubling `memory.copy` and wrap-around byte-copy equivalence to `sd_emit_run`
// - Lifting `sd_fast_trace` to `sd_point_continue` with strict rank decrease.

///|
fn sd_fast_math_rules() -> Unit raise {
  let a = @arith.thm
  let l = @lists.thm
  let w = @words.thm
  let calc = @tactics.conv_tac(@calc_num.num_reduce_conv)
  // 1. Binaryen lowers `p + 8192` as `p - 4294959104`.
  @logic.record(
    "sd_fl_ring_sub",
    @bool.gen_all(
      @words.bitblast_rule(
        tm("word_sub((p : Word[32]),word(4294959104)) == word_add(p,word(8192))"),
      ),
    ),
  )
  // 2. General disjoint word_or for variable shift g (0 <= g < 32):
  //    val(a) < EXP(2, val(g)) && val(y) * EXP(2, val(g)) < 4294967296 →
  //    val(word_or(a, word_jshl(y, g))) == val(a) + val(y) * EXP(2, val(g))
  //    AND when val(y) * EXP(2, val(g)) may wrap mod 2^32 (for 32-bit peek):
  //    val(word_or(a, word_jshl(y, g))) == val(a) + MOD(val(y), EXP(2, 32 - val(g))) * EXP(2, val(g)).
  let _ = lemma(
    "sd_fl_or_shl",
    "∀ a : Word[32], ∀ y : Word[32], ∀ g : Word[32], " +
    "val(g) < 32 && val(a) < EXP(2,val(g)) → " +
    "val(word_or(a,word_jshl(y,g))) == val(a)+MOD(val(y),EXP(2,32-val(g)))*EXP(2,val(g))",
    seq([
      strip,
      sd_fact("sd_acc_disjoint", [word("a"), word("y"), word("g")], @int.asm_arith_tac),
      sd_fact("val_jshl", [word("y"), word("g")], @int.asm_arith_tac),
      @logic.have(
        "EXP(2,val(\{word("g")}))*EXP(2,32-val(g)) == 4294967296",
        seq([
          rw([@equal.gsym(a("EXP_ADD"))]),
          @logic.have("val(\{word("g")})+(32-val(g)) == 32", @int.asm_arith_tac),
          arw([]),
          calc,
        ]),
      ),
      @logic.have(
        "MOD(EXP(2,val(\{word("g")}))*val(\{word("y")}),4294967296) == MOD(val(y),EXP(2,32-val(g)))*EXP(2,val(g))",
        seq([
          @tactics.first_assum(t => rw([@equal.sym(t)])),
          @tactics.match_mp_tac(a("MOD_UNIQ")),
          @tactics.exists_tac(tm("DIV(val(\{word("y")}),EXP(2,32-val(\{word("g")})))")),
          @logic.have(
            "!(EXP(2,32-val(\{word("g")})) == 0) && !(EXP(2,val(g)) == 0)",
            rw([a("EXP_EQ_0"), arith("!(2 == 0)")]),
          ),
          @logic.split_conjs(),
          @tactics.mp_tac(
            @bool.ispecl(
              @list.List([tm("val(\{word("y")})"), tm("EXP(2,32-val(\{word("g")}))")]),
              a("DIVISION"),
            ),
          ),
          arw([]),
          @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([
              seq([
                @tactics.first_assum(t => {
                  guard @basics.is_eq(@kernel.concl(t)) &&
                    @basics.aconv(@equal.lhs(@kernel.concl(t)), tm("val(\{word("y")})")) else {
                    return @tactics.no_tac
                  }
                  @tactics.conv_tac(@equal.land_conv(@equal.rand_conv(_ => t)))
                }),
                rw([a("LEFT_ADD_DISTRIB")]),
                @tactics.match_mp_tac(
                  arith("∀ a : Num, ∀ b : Num, ∀ c : Num, ∀ d : Num, a == c && b == d → a+b == c+d"),
                ),
                @tactics.thenl(
                  @tactics.conj_tac,
                  @list.List([
                    seq([
                      @tactics.conv_tac(@equal.land_conv(@simp.rewr_conv(a("MULT_SYM")))),
                      rw([@equal.gsym(a("MULT_ASSOC"))]),
                      @tactics.conv_tac(
                        @equal.land_conv(@equal.rand_conv(@simp.rewr_conv(a("MULT_SYM")))),
                      ),
                      arw([]),
                    ]),
                    seq([
                      @tactics.conv_tac(@equal.land_conv(@simp.rewr_conv(a("MULT_SYM")))),
                      @tactics.refl_tac,
                    ]),
                  ]),
                ),
              ]),
              seq([
                @tactics.first_assum(t => {
                  guard @basics.is_eq(@kernel.concl(t)) &&
                    @basics.aconv(@equal.rhs(@kernel.concl(t)), tm("4294967296")) else {
                    return @tactics.no_tac
                  }
                  @tactics.conv_tac(@equal.rand_conv(@simp.rewr_conv(@equal.sym(t))))
                }),
                @tactics.conv_tac(@equal.land_conv(@simp.rewr_conv(a("MULT_SYM")))),
                rw([a("LT_MULT_LCANCEL")]),
                arw([]),
              ]),
            ]),
          ),
        ]),
      ),
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List([tm(word("a")), tm("word_jshl(\{word("y")},\{word("g")})")]),
          w("VAL_WORD_OR_DISJOINT"),
        ),
      ),
      arw([]),
      @tactics.disch_then(t => @tactics.accept_tac(t)),
    ]),
  )
  // 3. Bit-buffer refill: 2-byte load16_u when nbits < 16.
  let c = "APPEND((base : \{bs}),(input : \{bs}))"
  let q = "(q : Num)"
  let _ = lemma(
    "sd_fl_refill",
    "∀ base : \{bs}, ∀ input : \{bs}, ∀ q : Num, ∀ bitbuf : Word[32], ∀ nbits : Word[32], ∀ used : Word[32], ∀ w16 : Word[32], " +
    "val(nbits) < 16 && val(bitbuf) == le_bits(\{c},q,val(nbits)) && " +
    "q+val(nbits) == 8*(LENGTH(base)+val(used)) && val(used)+2 <= LENGTH(input) && " +
    "val(w16) == le_bits(input,8*val(used),16) → " +
    "val(word_or(bitbuf,word_jshl(w16,nbits))) == le_bits(\{c},q,val(nbits)+16)",
    seq([
      strip,
      @logic.have(
        "le_bits(\{c},\{q}+val(\{word("nbits")}),16) == le_bits((input : \{bs}),8*val(\{word("used")}),16)",
        seq([
          arw([a("LEFT_ADD_DISTRIB")]),
          rw([
            at("dec_shift_bits", [
              "16",
              "(base : \{bs})",
              "(input : \{bs})",
              "8*val(\{word("used")})",
            ]),
          ]),
        ]),
      ),
      @logic.have(
        "val(\{word("bitbuf")}) < EXP(2,val(\{word("nbits")}))",
        arw([thm("le_bits_bound")]),
      ),
      @logic.have(
        "EXP(2,16) <= EXP(2,32-val(\{word("nbits")}))",
        seq([rw([a("LE_EXP")]), @int.asm_arith_tac]),
      ),
      @logic.have(
        "val(\{word("w16")}) < EXP(2,32-val(\{word("nbits")}))",
        seq([
          @tactics.mp_tac(at("le_bits_bound", ["16", "(input : \{bs})", "8*val(\{word("used")})"])),
          @int.asm_arith_tac,
        ]),
      ),
      sd_fact("sd_fl_or_shl", [word("bitbuf"), word("w16"), word("nbits")], @int.asm_arith_tac),
      @logic.have(
        "MOD(val(\{word("w16")}),EXP(2,32-val(\{word("nbits")}))) == val(w16)",
        seq([@tactics.match_mp_tac(a("MOD_LT")), @int.asm_arith_tac]),
      ),
      rw([at("store_read_split", ["val(\{word("nbits")})", c, q, "16"])]),
      arw([]),
      @tactics.conv_tac(@equal.land_conv(@equal.rand_conv(@simp.rewr_conv(a("MULT_SYM"))))),
      @tactics.refl_tac,
    ]),
  )
  // 4. 32-bit peek after LL+lk: (nextw << (nbits - w1)) | (bitbuf >> w1) == le_bits(c, q + w1, 32)
  let _ = lemma(
    "sd_fl_peek32",
    "∀ base : \{bs}, ∀ input : \{bs}, ∀ q : Num, ∀ bitbuf : Word[32], ∀ nbits : Word[32], ∀ w1 : Word[32], ∀ used : Word[32], ∀ nextw : Word[32], " +
    "16 <= val(nbits) && val(nbits) <= 31 && 1 <= val(w1) && val(w1) <= 14 && " +
    "val(bitbuf) == le_bits(\{c},q,val(nbits)) && " +
    "q+val(nbits) == 8*(LENGTH(base)+val(used)) && val(used)+4 <= LENGTH(input) && " +
    "val(nextw) == le_bits(input,8*val(used),32) → " +
    "val(word_or(word_jshl(nextw,word_sub(nbits,w1)),word_jushr(bitbuf,w1))) == le_bits(\{c},q+val(w1),32)",
    seq([
      strip,
      @logic.have(
        "word_or(word_jshl(\{word("nextw")},word_sub(\{word("nbits")},\{word("w1")})),word_jushr(\{word("bitbuf")},w1)) == " +
        "word_or(word_jushr(bitbuf,w1),word_jshl(nextw,word_sub(nbits,w1)))",
        seq([
          @tactics.conv_tac(
            @equal.land_conv(
              @simp.rewr_conv(
                @words.bitblast_rule(
                  tm("word_or((a : Word[32]),(b : Word[32])) == word_or(b,a)"),
                ),
              ),
            ),
          ),
          @tactics.refl_tac,
        ]),
      ),
      arw([]),
      @logic.have(
        "val(word_sub(\{word("nbits")},\{word("w1")})) == val(nbits)-val(w1)",
        seq([@tactics.match_mp_tac(thm("val_sub_nowrap")), @int.asm_arith_tac]),
      ),
      @logic.have(
        "val(word_jushr(\{word("bitbuf")},\{word("w1")})) == le_bits(\{c},\{q}+val(w1),val(\{word("nbits")})-val(w1))",
        seq([
          sd_fact("val_jushr", [word("bitbuf"), word("w1")], @int.asm_arith_tac),
          sd_fact("sd_le_cut", [c, q, "val(\{word("nbits")})", "val(\{word("w1")})"], @int.asm_arith_tac),
          arw([]),
        ]),
      ),
      @logic.have(
        "val(word_jushr(\{word("bitbuf")},\{word("w1")})) < EXP(2,val(word_sub(\{word("nbits")},w1)))",
        arw([thm("le_bits_bound")]),
      ),
      sd_fact(
        "sd_fl_or_shl",
        [
          "word_jushr(\{word("bitbuf")},\{word("w1")})",
          word("nextw"),
          "word_sub(\{word("nbits")},\{word("w1")})",
        ],
        @int.asm_arith_tac,
      ),
      @logic.have(
        "MOD(le_bits((input : \{bs}),8*val(\{word("used")}),32),EXP(2,32-(val(\{word("nbits")})-val(\{word("w1")})))) == " +
        "le_bits(\{c},8*(LENGTH((base : \{bs}))+val(used)),32-(val(nbits)-val(w1)))",
        seq([
          sd_fact(
            "sd_le_cut",
            [
              "(input : \{bs})",
              "8*val(\{word("used")})",
              "32",
              "32-(val(\{word("nbits")})-val(\{word("w1")}))",
            ],
            @int.asm_arith_tac,
          ),
          rw([a("LEFT_ADD_DISTRIB")]),
          rw([
            at("dec_shift_bits", [
              "32-(val(\{word("nbits")})-val(\{word("w1")}))",
              "(base : \{bs})",
              "(input : \{bs})",
              "8*val(\{word("used")})",
            ]),
          ]),
          arw([]),
        ]),
      ),
      @logic.have(
        "val(\{word("nbits")})-val(\{word("w1")})+(32-(val(nbits)-val(w1))) == 32 && " +
        "(\{q}+val(w1))+(val(nbits)-val(w1)) == q+val(nbits)",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      @logic.have(
        "le_bits(\{c},\{q}+val(\{word("w1")}),32) == " +
        "le_bits(\{c},\{q}+val(w1),val(\{word("nbits")})-val(w1)) + " +
        "EXP(2,val(nbits)-val(w1))*le_bits(\{c},\{q}+val(nbits),32-(val(nbits)-val(w1)))",
        seq([
          @tactics.mp_tac(
            at("store_read_split", [
              "val(\{word("nbits")})-val(\{word("w1")})",
              c,
              "\{q}+val(\{word("w1")})",
              "32-(val(\{word("nbits")})-val(\{word("w1")}))",
            ]),
          ),
          arw([]),
          @tactics.disch_then(t => @tactics.accept_tac(t)),
        ]),
      ),
      arw([]),
      @tactics.conv_tac(@equal.land_conv(@equal.rand_conv(@simp.rewr_conv(a("MULT_SYM"))))),
      @tactics.refl_tac,
    ]),
  )
  // 5. Bit-buffer shift commit (both in-buffer and crossing into nextw).
  let _ = lemma(
    "sd_fl_shift",
    "∀ c : \{bs}, ∀ q : Num, ∀ x : Word[32], ∀ m : Num, ∀ k : Word[32], " +
    "val(k) <= m && m <= 32 && val(k) < 32 && val(x) == le_bits(c,q,m) → " +
    "val(word_jushr(x,k)) == le_bits(c,q+val(k),m-val(k))",
    seq([
      strip,
      sd_fact("val_jushr", [word("x"), word("k")], @int.asm_arith_tac),
      sd_fact("sd_le_cut", ["(c : \{bs})", q, "(m : Num)", "val(\{word("k")})"], @int.asm_arith_tac),
      arw([]),
    ]),
  )
  // 6. Low k-bit mask: val(x & ((1 << k) - 1)) == le_bits(c, q, val(k)) when val(k) <= m.
  let _ = lemma(
    "sd_fl_mask_bits",
    "∀ c : \{bs}, ∀ q : Num, ∀ x : Word[32], ∀ m : Num, ∀ k : Word[32], " +
    "val(k) <= m && val(k) <= 13 && val(x) == le_bits(c,q,m) → " +
    "val(word_and(x,word_sub(word_jshl(word(1),k),word(1)))) == le_bits(c,q,val(k))",
    seq([
      strip,
      sd_fact("sd_shl1_val", [word("k")], @int.asm_arith_tac),
      @logic.have(
        "0 < EXP(2,val(\{word("k")}))",
        seq([
          @tactics.mp_tac(@bool.ispecl(@list.List([tm("2"), tm("val(\{word("k")})")]), a("EXP_EQ_0"))),
          @int.arith_tac,
        ]),
      ),
      @logic.have(
        "word_sub(word_jshl(word(1),\{word("k")}),word(1)) == word(EXP(2,val(k))-1)",
        seq([
          @logic.have("EXP(2,val(\{word("k")})) <= EXP(2,13)", seq([rw([a("LE_EXP")]), @int.asm_arith_tac])),
          @tactics.pop_assum(t => @tactics.mp_tac(t)),
          calc,
          @tactics.disch_tac,
          sd_fact("val_sub_nowrap", ["word_jshl(word(1),\{word("k")})", word("word(1)")], seq([arw([w("VAL_WORD_1")]), @int.asm_arith_tac])),
          rw([@equal.gsym(w("VAL_EQ"))]),
          arw([w("VAL_WORD"), w("VAL_WORD_1"), w("DIMINDEX_32")]),
          calc,
          @logic.have(
            "MOD(EXP(2,val(\{word("k")}))-1,4294967296) == EXP(2,val(k))-1",
            seq([@tactics.match_mp_tac(a("MOD_LT")), @int.asm_arith_tac]),
          ),
          arw([]),
        ]),
      ),
      arw([at("val_low_mask", [word("x"), "val(\{word("k")})"])]),
      sd_fact("sd_le_cut", ["(c : \{bs})", q, "(m : Num)", "val(\{word("k")})"], @int.asm_arith_tac),
      arw([]),
    ]),
  )
  // 7. Putback arithmetic when >= 1 token was consumed (q0 < q1):
  //    used1 = used - DIV(nbits, 8) >= used0, nbits1 = MOD(nbits, 8) < 8.
  let _ = lemma(
    "sd_fl_putback",
    "∀ B : Num, ∀ used0 : Num, ∀ nbits0 : Num, ∀ q0 : Num, ∀ used : Num, ∀ nbits : Num, ∀ q1 : Num, " +
    "nbits0 < 8 && q0+nbits0 == 8*(B+used0) && q0 < q1 && q1+nbits == 8*(B+used) && nbits <= 31 → " +
    "used0 <= used-DIV(nbits,8) && DIV(nbits,8) <= used && " +
    "q1+MOD(nbits,8) == 8*(B+(used-DIV(nbits,8))) && MOD(nbits,8) < 8",
    seq([
      strip,
      @tactics.mp_tac(
        @bool.ispecl(@list.List([tm("(nbits : Num)"), tm("8")]), a("DIVISION")),
      ),
      @int.asm_arith_tac,
    ]),
  )
  // 8. RFC 1951 length/distance formula equivalence for fast_loop's select expressions.
  let sym_i = "(i : Num)"
  let w_i = "(word(\{sym_i}) : Word[32])"
  let lk_expr = "(if word_or(wasm_bool(\{w_i} == word(28)),wasm_bool(word_ult(\{w_i},word(8)))) == word(0) { word_sub(word_jushr(\{w_i},word(2)),word(1)) } else { word(0) })"
  let lbase_expr = "(if !(\{w_i} == word(28)) { if !(word_ult(\{w_i},word(8))) { word_add(word_jshl(word_add(word_and(\{w_i},word(3)),word(4)),word(EL(\{sym_i},len_extra))),word(3)) } else { word_add(\{w_i},word(3)) } } else { word(258) })"
  let _ = lemma(
    "sd_fl_len_decode",
    "∀ i : Num, i < 29 → \{lk_expr} == word(EL(i,len_extra)) && \{lbase_expr} == word(EL(i,len_base)) && EL(i,len_extra) <= 5 && 3 <= EL(i,len_base) && EL(i,len_base)+EXP(2,EL(i,len_extra)) <= 259",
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
  let dk_expr = "(if !(word_uge(\{w_i},word(4))) { word(0) } else { word_sub(word_jushr(\{w_i},word(1)),word(1)) })"
  let dbase_expr = "(if !(word_ult(\{w_i},word(4))) { word_add(word_jshl(word_add(word_and(\{w_i},word(1)),word(2)),word(EL(\{sym_i},dist_extra))),word(1)) } else { word_add(\{w_i},word(1)) })"
  let _ = lemma(
    "sd_fl_dist_decode",
    "∀ i : Num, i < 30 → \{dk_expr} == word(EL(i,dist_extra)) && \{dbase_expr} == word(EL(i,dist_base)) && EL(i,dist_extra) <= 13 && 1 <= EL(i,dist_base) && EL(i,dist_base)+EXP(2,EL(i,dist_extra)) <= 32769",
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
  // 9. Contiguous doubling memory.copy equivalence to sd_emit_run.
  sd_fast_dup_rules()
  // 10. Multi-token fast trace definition and lift to sd_point_continue.
  sd_fast_trace_rules()
}

///|
fn sd_fast_dup_rules() -> Unit raise {
  let a = @arith.thm
  let l = @lists.thm
  let w = @words.thm
  let calc = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let ring = "(ring : \{bs})"
  let buf = "(buf : \{bs})"
  let out = "(out : Num)"
  let pos = "(pos : Num)"
  let mdist = "(mdist : Num)"
  let k = "(k : Num)"
  let run_x = "sd_emit_run(\{k},word(\{out}),word(\{pos}),word(\{mdist}),(xv : Word[32]),\{ring},\{buf})"
  let run = "sd_emit_run(\{k},word(\{out}),word(\{pos}),word(\{mdist}),word(0),\{ring},\{buf})"
  let zx_id = @bool.gen_all(
    @words.bitblast_rule(
      tm("(word_zx((word_zx((b : Word[8])) : Word[32])) : Word[8]) == b"),
    ),
  )
  // Characterize FST/SND of sd_emit_run for contiguous in-ring match (mdist <= pos && pos + k <= 32768).
  let _ = lemma(
    "sd_dup_emit_spec",
    "∀ k : Num, ∀ out : Num, ∀ pos : Num, ∀ mdist : Num, ∀ xv : Word[32], ∀ ring : \{bs}, ∀ buf : \{bs}, " +
    "1 <= mdist && mdist <= pos && pos+k <= 32768 && LENGTH(ring) == 32768 && out+k <= LENGTH(buf) && LENGTH(buf) < 4294967296 → " +
    "LENGTH(FST(\{run_x})) == 32768 && LENGTH(SND(\{run_x})) == LENGTH(buf) && " +
    "(∀ j : Num, j < pos → EL(j,FST(\{run_x})) == EL(j,ring)) && " +
    "(∀ j : Num, pos+k <= j && j < 32768 → EL(j,FST(\{run_x})) == EL(j,ring)) && " +
    "(∀ t : Num, t < k → EL(pos+t,FST(\{run_x})) == EL(pos+t-mdist,FST(\{run_x})) && EL(out+t,SND(\{run_x})) == EL(pos+t,FST(\{run_x}))) && " +
    "(∀ j : Num, j < out || (out+k <= j && j < LENGTH(buf)) → EL(j,SND(\{run_x})) == EL(j,buf))",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([
          rw([thm("sd_emit_run"), @pair.thm("FST"), @pair.thm("SND")]),
          strip,
          @int.asm_arith_tac,
        ]),
        seq([
          gen,
          @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
          @logic.have(
            "val((word(\{pos}) : Word[32])) == pos && val((word(\{mdist}) : Word[32])) == mdist && val((word(\{out}) : Word[32])) == out && val((word(\{pos}-\{mdist}) : Word[32])) == pos-mdist",
            seq([
              rw([w("VAL_WORD"), w("DIMINDEX_32")]),
              calc,
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.match_mp_tac(a("MOD_LT")),
              @int.asm_arith_tac,
            ]),
          ),
          @logic.split_conjs(),
          @logic.have(
            "word_and(word_sub((word(\{pos}) : Word[32]),word(\{mdist})),word(32767)) == word(pos-mdist)",
            seq([
              rw([@equal.gsym(w("VAL_EQ"))]),
              sd_fact("sd_ring_index", ["(word(\{pos}) : Word[32])", "(word(\{mdist}) : Word[32])"], @int.asm_arith_tac),
              arw([thm("ring_slot"), w("VAL_WORD"), w("DIMINDEX_32")]),
              calc,
              @logic.have("MOD(\{pos}-\{mdist},4294967296) == pos-mdist", seq([@tactics.match_mp_tac(a("MOD_LT")), @int.asm_arith_tac])),
              arw([]),
              @int.asm_arith_tac,
            ]),
          ),
          @logic.have(
            "!((word(\{mdist}) : Word[32]) == word(0))",
            seq([rw([@equal.gsym(w("VAL_EQ")), w("VAL_WORD_0")]), @int.asm_arith_tac]),
          ),
          @tactics.thenl(
            @class.asm_cases_tac(tm("\{k} == 0")),
            @list.List([
              seq([
                arw([thm("sd_emit_run"), thm("sd_emit_byte"), zx_id, @pair.thm("FST"), @pair.thm("SND"), thm("length_list_update")]),
                @tactics.thenl(
                  @tactics.repeat_tac(@tactics.conj_tac),
                  @list.List([
                    seq([strip, sd_fact("el_list_update_other", [ring, pos, "(j : Num)", "EL(\{pos}-\{mdist},\{ring})"], @int.asm_arith_tac), arw([])]),
                    seq([strip, sd_fact("el_list_update_other", [ring, pos, "(j : Num)", "EL(\{pos}-\{mdist},\{ring})"], @int.asm_arith_tac), arw([])]),
                    seq([
                      strip,
                      @logic.have("(t : Num) == 0", @int.asm_arith_tac),
                      arw([a("ADD_CLAUSES")]),
                      sd_fact("el_list_update", [ring, pos, "EL(\{pos}-\{mdist},\{ring})"], @int.asm_arith_tac),
                      sd_fact("el_list_update_other", [ring, pos, "\{pos}-\{mdist}", "EL(\{pos}-\{mdist},\{ring})"], @int.asm_arith_tac),
                      sd_fact("el_list_update", [buf, out, "EL(\{pos}-\{mdist},\{ring})"], @int.asm_arith_tac),
                      arw([]),
                    ]),
                    seq([strip, sd_fact("el_list_update_other", [buf, out, "(j : Num)", "EL(\{pos}-\{mdist},\{ring})"], @int.asm_arith_tac), arw([])]),
                  ]),
                ),
              ]),
              seq([
                @logic.have(
                  "word_and(word_add((word(\{pos}) : Word[32]),word(1)),word(32767)) == word(pos+1)",
                  seq([
                    rw([@equal.gsym(w("VAL_EQ"))]),
                    sd_fact("sd_ring_advance", ["(word(\{pos}) : Word[32])"], @int.asm_arith_tac),
                    arw([thm("ring_next"), w("VAL_WORD"), w("DIMINDEX_32")]),
                    calc,
                    @logic.have("MOD(\{pos}+1,4294967296) == pos+1", seq([@tactics.match_mp_tac(a("MOD_LT")), @int.asm_arith_tac])),
                    arw([]),
                    @int.asm_arith_tac,
                  ]),
                ),
                @logic.have(
                  "word_add((word(\{out}) : Word[32]),word(1)) == word(out+1)",
                  seq([
                    rw([@equal.gsym(w("VAL_EQ"))]),
                    sd_fact("val_add_nowrap", ["(word(\{out}) : Word[32])", word("word(1)")], seq([arw([w("VAL_WORD_1")]), @int.asm_arith_tac])),
                    arw([w("VAL_WORD"), w("VAL_WORD_1"), w("DIMINDEX_32")]),
                    calc,
                    @logic.have("MOD(\{out}+1,4294967296) == out+1", seq([@tactics.match_mp_tac(a("MOD_LT")), @int.asm_arith_tac])),
                    arw([]),
                  ]),
                ),
                @tactics.first_x_assum(t => {
                  @tactics.mp_tac(
                    @bool.ispecl(
                      @list.List([
                        tm("\{out}+1"),
                        tm("\{pos}+1"),
                        tm(mdist),
                        tm("(word_zx(EL(\{pos}-\{mdist},\{ring})) : Word[32])"),
                        tm("list_update(\{ring},\{pos},EL(\{pos}-\{mdist},\{ring}))"),
                        tm("list_update(\{buf},\{out},EL(\{pos}-\{mdist},\{ring}))"),
                      ]),
                      t,
                    ),
                  )
                }),
                @tactics.thenl(
                  @tactics.ants_tac,
                  @list.List([
                    seq([arw([thm("length_list_update")]), @int.asm_arith_tac]),
                    @tactics.disch_then(ih => {
                      let fs = sd_fields(ih)
                      let (ih_lr, ih_lb, ih_lo, ih_hi, ih_per, ih_buf) = (
                        fs[0], fs[1], fs[2], fs[3], fs[4], fs[5],
                      )
                      let b_val = "EL(\{pos}-\{mdist},\{ring})"
                      seq([
                        rw([thm("sd_emit_run"), thm("sd_emit_byte")]),
                        arw([zx_id, ih_lr, ih_lb, thm("length_list_update")]),
                        @tactics.thenl(
                          @tactics.repeat_tac(@tactics.conj_tac),
                          @list.List([
                            // 1. j < pos
                            seq([
                              strip,
                              @tactics.mp_tac(@bool.spec(tm("(j : Num)"), ih_lo)),
                              sd_fact("el_list_update_other", [ring, pos, "(j : Num)", b_val], @int.asm_arith_tac),
                              @logic.have("(j : Num) < \{pos}+1", @int.asm_arith_tac),
                              arw([]),
                              @tactics.disch_tac,
                              arw([]),
                            ]),
                            // 2. pos + SUC k <= j < 32768
                            seq([
                              strip,
                              @tactics.mp_tac(@bool.spec(tm("(j : Num)"), ih_hi)),
                              sd_fact("el_list_update_other", [ring, pos, "(j : Num)", b_val], @int.asm_arith_tac),
                              @logic.have("(\{pos}+1)+\{k} <= (j : Num)", @int.asm_arith_tac),
                              arw([]),
                              @tactics.disch_tac,
                              arw([]),
                            ]),
                            // 3. t < SUC k
                            seq([
                              strip,
                              @tactics.thenl(
                                @class.asm_cases_tac(tm("(t : Num) == 0")),
                                @list.List([
                                  seq([
                                    arw([a("ADD_CLAUSES")]),
                                    @tactics.mp_tac(@bool.spec(tm(pos), ih_lo)),
                                    @tactics.mp_tac(@bool.spec(tm("\{pos}-\{mdist}"), ih_lo)),
                                    @tactics.mp_tac(@bool.spec(tm(out), ih_buf)),
                                    sd_fact("el_list_update", [ring, pos, b_val], @int.asm_arith_tac),
                                    sd_fact("el_list_update_other", [ring, pos, "\{pos}-\{mdist}", b_val], @int.asm_arith_tac),
                                    sd_fact("el_list_update", [buf, out, b_val], @int.asm_arith_tac),
                                    @logic.have("\{pos} < \{pos}+1 && \{pos}-\{mdist} < \{pos}+1 && \{out} < \{out}+1", @int.asm_arith_tac),
                                    @logic.split_conjs(),
                                    arw([]),
                                    @tactics.disch_tac,
                                    @tactics.disch_tac,
                                    @tactics.disch_tac,
                                    arw([]),
                                  ]),
                                  seq([
                                    @tactics.mp_tac(@bool.spec(tm("(t : Num)-1"), ih_per)),
                                    @logic.have("(t : Num)-1 < \{k} && (\{pos}+1)+(t-1) == pos+t && (\{out}+1)+(t-1) == out+t", @int.asm_arith_tac),
                                    @logic.split_conjs(),
                                    arw([]),
                                    @tactics.disch_tac,
                                    arw([]),
                                  ]),
                                ]),
                              ),
                            ]),
                            // 4. j < out || (out + SUC k <= j < LENGTH buf)
                            seq([
                              strip,
                              @tactics.mp_tac(@bool.spec(tm("(j : Num)"), ih_buf)),
                              @tactics.thenl(
                                @tactics.ants_tac,
                                @list.List([
                                  seq([rw([thm("length_list_update")]), @int.asm_arith_tac]),
                                  seq([
                                    sd_fact("el_list_update_other", [buf, out, "(j : Num)", b_val], @int.asm_arith_tac),
                                    @tactics.disch_then(t => arw([t])),
                                  ]),
                                ]),
                              ),
                            ]),
                          ]),
                        ),
                      ])
                    }),
                  ]),
                ),
              ]),
            ]),
          ),
        ]),
      ]),
    ),
  )
  // Periodicity: when written == mult * mdist, EL(pos - mdist + t, r) == EL(pos + written + t - mdist, r)
  // assuming periodicity holds for all u with u + mdist <= mult * mdist + t.
  let _ = lemma(
    "sd_dup_periodic",
    "∀ mult : Num, ∀ pos : Num, ∀ mdist : Num, ∀ r : \{bs}, ∀ t : Num, " +
    "1 <= mdist && mdist <= pos && (∀ u : Num, u+mdist <= mult*mdist+t → EL(pos+u,r) == EL(pos+u-mdist,r)) → " +
    "EL(pos+mult*mdist+t-mdist,r) == EL(pos-mdist+t,r)",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([strip, @logic.have("(\{pos})+0*\{mdist}+(t : Num)-mdist == pos-mdist+t", @int.asm_arith_tac), arw([])]),
        seq([
          gen,
          @tactics.disch_then(h => {
            let fs = sd_fields(h)
            let per = fs[2]
            seq([
              @tactics.assume_tac(fs[0]),
              @tactics.assume_tac(fs[1]),
              @logic.have(
                "(\{pos})+SUC((mult : Num))*\{mdist}+(t : Num)-mdist == pos+(mult*mdist+t)",
                seq([rw([a("MULT")]), @int.asm_arith_tac]),
              ),
              arw([]),
              @logic.have(
                "((mult : Num)*\{mdist}+(t : Num))+mdist <= SUC(mult)*mdist+t",
                seq([rw([a("MULT")]), @int.asm_arith_tac]),
              ),
              @tactics.mp_tac(@bool.spec(tm("(mult : Num)*\{mdist}+(t : Num)"), per)),
              arw([]),
              @tactics.disch_tac,
              @tactics.first_x_assum(ih => {
                @tactics.mp_tac(@bool.ispecl(@list.List([tm(pos), tm(mdist), tm("(r : \{bs})"), tm("(t : Num)")]), ih))
              }),
              @tactics.thenl(
                @tactics.ants_tac,
                @list.List([
                  seq([
                    arw([]),
                    strip,
                    @tactics.mp_tac(@bool.spec(tm("(u : Num)"), per)),
                    @logic.have("(u : Num)+\{mdist} <= SUC((mult : Num))*\{mdist}+(t : Num)", seq([rw([a("MULT")]), @int.asm_arith_tac])),
                    arw([]),
                    @tactics.disch_then(t => @tactics.accept_tac(t)),
                  ]),
                  @tactics.disch_tac,
                ]),
              ),
              @logic.have(
                "(\{pos}+((mult : Num)*\{mdist}+(t : Num)))-mdist == pos+mult*mdist+t-mdist",
                @int.asm_arith_tac,
              ),
              arw([]),
            ])
          }),
        ]),
      ]),
    ),
  )
  let wf_nat = lemma(
    "sd_wf_nat",
    "∀ P : (Num) -> Bool, (∀ n : Num, (∀ m : Num, m < n → P(m)) → P(n)) → (∀ n : Num, P(n))",
    seq([
      gen,
      @tactics.disch_then(step => {
        seq([
          @logic.have(
            "∀ b : Num, ∀ m : Num, m < b → (P : (Num) -> Bool)(m)",
            @tactics.thenl(
              @nums.induct_tac,
              @list.List([
                seq([strip, @int.asm_arith_tac]),
                seq([
                  gen,
                  @tactics.disch_tac,
                  @tactics.thenl(
                    @class.asm_cases_tac(tm("(m : Num) < (b : Num)")),
                    @list.List([
                      seq([
                        @tactics.first_x_assum(ih => @tactics.mp_tac(@bool.spec(tm("(m : Num)"), ih))),
                        arw([]),
                        @tactics.disch_then(t => @tactics.accept_tac(t)),
                      ]),
                      seq([
                        @logic.have("(m : Num) == (b : Num)", @int.asm_arith_tac),
                        arw([]),
                        @tactics.match_mp_tac(step),
                        arw([]),
                      ]),
                    ]),
                  ),
                ]),
              ]),
            ),
          ),
          @tactics.pop_assum(all => {
            seq([
              gen,
              @tactics.mp_tac(@bool.ispecl(@list.List([tm("SUC((n : Num))"), tm("(n : Num)")]), all)),
              @logic.have("(n : Num) < SUC(n)", @int.arith_tac),
              arw([]),
              @tactics.disch_then(t => @tactics.accept_tac(t)),
            ])
          }),
        ])
      }),
    ]),
  )
  // Doubling memory.copy step: splicing take(chunk, drop(pos - mdist, ring_w)) into ring_w at pos + written
  // yields the exact same ring as sd_emit_run(written + chunk, ...).
  let ring_w = "FST(sd_emit_run((mult : Num)*\{mdist},word(\{out}),word(\{pos}),word(\{mdist}),word(0),\{ring},\{buf}))"
  let ring_next = "FST(sd_emit_run((mult : Num)*\{mdist}+(chunk : Num),word(\{out}),word(\{pos}),word(\{mdist}),word(0),\{ring},\{buf}))"
  let spliced = "APPEND(take(\{pos}+(mult : Num)*\{mdist},\{ring_w}),APPEND(take((chunk : Num),drop(\{pos}-\{mdist},\{ring_w})),drop(chunk,drop(pos+mult*mdist,\{ring_w}))))"
  let _ = lemma(
    "sd_dup_splice",
    "∀ mult : Num, ∀ chunk : Num, ∀ out : Num, ∀ pos : Num, ∀ mdist : Num, ∀ ring : \{bs}, ∀ buf : \{bs}, " +
    "1 <= mdist && mdist <= pos && chunk <= (mult+1)*mdist && pos+mult*mdist+chunk <= 32768 && " +
    "LENGTH(ring) == 32768 && out+mult*mdist+chunk <= LENGTH(buf) && LENGTH(buf) < 4294967296 → \{spliced} == \{ring_next}",
    seq([
      strip,
      @tactics.mp_tac(at("sd_dup_emit_spec", ["(mult : Num)*\{mdist}", out, pos, mdist, word("word(0)"), ring, buf])),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          @int.asm_arith_tac,
          @tactics.disch_then(sw => {
            let fw = sd_fields(sw)
            let (fw_lr, _, fw_lo, fw_hi, fw_per, _) = (fw[0], fw[1], fw[2], fw[3], fw[4], fw[5])
            seq([
              @tactics.mp_tac(at("sd_dup_emit_spec", ["(mult : Num)*\{mdist}+(chunk : Num)", out, pos, mdist, word("word(0)"), ring, buf])),
              @tactics.thenl(
                @tactics.ants_tac,
                @list.List([
                  @int.asm_arith_tac,
                  @tactics.disch_then(sn => {
                    let fn_ = sd_fields(sn)
                    let (fn_lr, _, fn_lo, fn_hi, fn_per, _) = (fn_[0], fn_[1], fn_[2], fn_[3], fn_[4], fn_[5])
                    let wlen = "(\{pos}+(mult : Num)*\{mdist})"
                    seq([
                      @tactics.assume_tac(fw_lr),
                      @tactics.assume_tac(fn_lr),
                      @logic.have(
                        "LENGTH(take(\{wlen},\{ring_w})) == \{wlen}",
                        seq([@tactics.match_mp_tac(thm("length_take")), @int.asm_arith_tac]),
                      ),
                      @logic.have(
                        "LENGTH(take((chunk : Num),drop(\{pos}-\{mdist},\{ring_w}))) == chunk",
                        seq([@tactics.match_mp_tac(thm("length_take")), rw([thm("length_drop")]), @int.asm_arith_tac]),
                      ),
                      rw([l("LIST_EQ")]),
                      @logic.have(
                        "LENGTH(\{spliced}) == 32768",
                        seq([
                          arw([l("LENGTH_APPEND"), thm("length_drop")]),
                          @int.asm_arith_tac,
                        ]),
                      ),
                      arw([]),
                      @tactics.match_mp_tac(wf_nat),
                      gen,
                      @tactics.disch_then(ih => {
                        seq([
                          @tactics.disch_tac,
                          @tactics.thenl(
                            @class.asm_cases_tac(tm("(n : Num) < \{pos}")),
                            @list.List([
                              // n < pos: both equal EL(n, ring)
                              seq([
                                @logic.have("(n : Num) < \{wlen}", @int.asm_arith_tac),
                                sd_fact("el_take", [ring_w, wlen, "(n : Num)"], @int.asm_arith_tac),
                                @tactics.mp_tac(@bool.spec(tm("(n : Num)"), fw_lo)),
                                @tactics.mp_tac(@bool.spec(tm("(n : Num)"), fn_lo)),
                                arw([l("EL_APPEND")]),
                                @tactics.disch_tac,
                                @tactics.disch_tac,
                                arw([]),
                              ]),
                              @tactics.thenl(
                                @class.asm_cases_tac(tm("(n : Num) < \{wlen}")),
                                @list.List([
                                  // pos <= n < pos + mult*mdist: use IH on n - mdist < n
                                  seq([
                                    @logic.have(
                                      "EL((n : Num),\{spliced}) == EL(n,\{ring_w})",
                                      seq([
                                        sd_fact("el_take", [ring_w, wlen, "(n : Num)"], @int.asm_arith_tac),
                                        arw([l("EL_APPEND")]),
                                      ]),
                                    ),
                                    @logic.have(
                                      "EL((n : Num),\{ring_w}) == EL(n-\{mdist},\{ring_w}) && EL(n,\{ring_next}) == EL(n-mdist,\{ring_next})",
                                      seq([
                                        @tactics.mp_tac(@bool.spec(tm("(n : Num)-\{pos}"), fw_per)),
                                        @tactics.mp_tac(@bool.spec(tm("(n : Num)-\{pos}"), fn_per)),
                                        @logic.have("(n : Num)-\{pos} < (mult : Num)*\{mdist} && n-\{pos} < mult*mdist+(chunk : Num) && \{pos}+(n-pos) == n", @int.asm_arith_tac),
                                        @logic.split_conjs(),
                                        arw([]),
                                        @tactics.disch_tac,
                                        @tactics.disch_tac,
                                        arw([]),
                                      ]),
                                    ),
                                    @logic.split_conjs(),
                                    @logic.have(
                                      "EL((n : Num)-\{mdist},\{spliced}) == EL(n-mdist,\{ring_w})",
                                      seq([
                                        @logic.have("(n : Num)-\{mdist} < \{wlen}", @int.asm_arith_tac),
                                        sd_fact("el_take", [ring_w, wlen, "(n : Num)-\{mdist}"], @int.asm_arith_tac),
                                        arw([l("EL_APPEND")]),
                                      ]),
                                    ),
                                    @tactics.mp_tac(@bool.spec(tm("(n : Num)-\{mdist}"), ih)),
                                    @logic.have("(n : Num)-\{mdist} < n && n-mdist < 32768", @int.asm_arith_tac),
                                    @logic.split_conjs(),
                                    arw([]),
                                    @tactics.disch_tac,
                                    arw([]),
                                  ]),
                                  @tactics.thenl(
                                    @class.asm_cases_tac(tm("(n : Num) < \{wlen}+(chunk : Num)")),
                                    @list.List([
                                      // pos + mult*mdist <= n < pos + mult*mdist + chunk
                                      seq([
                                        @logic.have(
                                          "EL((n : Num),\{spliced}) == EL(\{pos}-\{mdist}+(n-\{wlen}),\{ring_w})",
                                          seq([
                                            @logic.have("!((n : Num) < \{wlen}) && n-\{wlen} < (chunk : Num)", @int.asm_arith_tac),
                                            @logic.split_conjs(),
                                            sd_fact("sd_slice_byte", [ring_w, "\{pos}-\{mdist}", "(chunk : Num)", "(n : Num)-\{wlen}"], @int.asm_arith_tac),
                                            arw([l("EL_APPEND")]),
                                          ]),
                                        ),
                                        @logic.have(
                                          "EL((n : Num),\{ring_next}) == EL(\{pos}-\{mdist}+(n-\{wlen}),\{ring_next})",
                                          seq([
                                            @tactics.mp_tac(
                                              at("sd_dup_periodic", [
                                                "SUC((mult : Num))",
                                                pos,
                                                mdist,
                                                ring_next,
                                                "(n : Num)-\{wlen}",
                                              ]),
                                            ),
                                            @tactics.thenl(
                                              @tactics.ants_tac,
                                              @list.List([
                                                seq([
                                                  arw([]),
                                                  strip,
                                                  @tactics.mp_tac(@bool.spec(tm("(u : Num)"), fn_per)),
                                                  @logic.have("(u : Num) < (mult : Num)*\{mdist}+(chunk : Num)", seq([@tactics.undisch_tac(tm("(u : Num)+\{mdist} <= SUC((mult : Num))*\{mdist}+((n : Num)-\{wlen})")), rw([a("MULT")]), @int.asm_arith_tac])),
                                                  arw([]),
                                                  @tactics.disch_then(t => @tactics.accept_tac(@bool.conjunct1(t))),
                                                ]),
                                                seq([
                                                  @logic.have(
                                                    "(\{pos})+SUC((mult : Num))*\{mdist}+((n : Num)-\{wlen})-mdist == n",
                                                    seq([rw([a("MULT")]), @int.asm_arith_tac]),
                                                  ),
                                                  arw([]),
                                                  @tactics.disch_then(t => @tactics.accept_tac(t)),
                                                ]),
                                              ]),
                                            ),
                                          ]),
                                        ),
                                        @logic.have(
                                          "EL(\{pos}-\{mdist}+((n : Num)-\{wlen}),\{spliced}) == EL(pos-mdist+(n-\{wlen}),\{ring_w})",
                                          seq([
                                            @logic.have("\{pos}-\{mdist}+((n : Num)-\{wlen}) < \{wlen}", seq([rw([a("RIGHT_ADD_DISTRIB"), a("MULT_CLAUSES")]), @int.asm_arith_tac])),
                                            sd_fact("el_take", [ring_w, wlen, "\{pos}-\{mdist}+((n : Num)-\{wlen})"], @int.asm_arith_tac),
                                            arw([l("EL_APPEND")]),
                                          ]),
                                        ),
                                        @tactics.mp_tac(
                                          @bool.spec(
                                            tm("\{pos}-\{mdist}+((n : Num)-\{wlen})"),
                                            ih,
                                          ),
                                        ),
                                        @logic.have("\{pos}-\{mdist}+((n : Num)-\{wlen}) < n && pos-mdist+(n-\{wlen}) < 32768", seq([rw([a("RIGHT_ADD_DISTRIB"), a("MULT_CLAUSES")]), @int.asm_arith_tac])),
                                        @logic.split_conjs(),
                                        arw([]),
                                        @tactics.disch_tac,
                                        arw([]),
                                      ]),
                                      // n >= pos + mult*mdist + chunk: both equal EL(n, ring)
                                      seq([
                                        @logic.have("!((n : Num) < \{wlen}) && !(n-\{wlen} < (chunk : Num))", @int.asm_arith_tac),
                                        @logic.split_conjs(),
                                        sd_fact("el_drop", [ring_w, "\{wlen}+(chunk : Num)", "(n : Num)-\{wlen}-chunk"], @int.asm_arith_tac),
                                        @logic.have("\{wlen}+(chunk : Num)+((n : Num)-\{wlen}-chunk) == n", @int.asm_arith_tac),
                                        @tactics.mp_tac(@bool.spec(tm("(n : Num)"), fw_hi)),
                                        @tactics.mp_tac(@bool.spec(tm("(n : Num)"), fn_hi)),
                                        @logic.have("\{pos}+(mult : Num)*\{mdist} <= (n : Num) && \{pos}+((mult : Num)*\{mdist}+(chunk : Num)) <= n", @int.asm_arith_tac),
                                        @logic.split_conjs(),
                                        arw([l("EL_APPEND"), thm("sd_drop_twice")]),
                                        @tactics.disch_tac,
                                        @tactics.disch_tac,
                                        arw([]),
                                      ]),
                                    ]),
                                  ),
                                ]),
                              ),
                            ]),
                          ),
                        ])
                      }),
                    ])
                  }),
                ]),
              ),
            ])
          }),
        ]),
      ),
    ]),
    kind="theorem",
  )
  // Final dst copy: copying take(k, drop(pos, FST(run))) into buf at out equals SND(run).
  let buf_spliced = "APPEND(take(\{out},\{buf}),APPEND(take(\{k},drop(\{pos},FST(\{run}))),drop(\{k},drop(\{out},\{buf}))))"
  let _ = lemma(
    "sd_dup_dst_copy",
    "∀ k : Num, ∀ out : Num, ∀ pos : Num, ∀ mdist : Num, ∀ ring : \{bs}, ∀ buf : \{bs}, " +
    "1 <= mdist && mdist <= pos && pos+k <= 32768 && LENGTH(ring) == 32768 && out+k <= LENGTH(buf) && LENGTH(buf) < 4294967296 → " +
    "\{buf_spliced} == SND(\{run})",
    seq([
      strip,
      @tactics.mp_tac(at("sd_dup_emit_spec", [k, out, pos, mdist, word("word(0)"), ring, buf])),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          @int.asm_arith_tac,
          @tactics.disch_then(sp => {
            let fs = sd_fields(sp)
            let (f_lr, f_lb, _, _, f_per, f_buf) = (fs[0], fs[1], fs[2], fs[3], fs[4], fs[5])
            seq([
              @tactics.assume_tac(f_lr),
              @tactics.assume_tac(f_lb),
              @logic.have(
                "LENGTH(take(\{out},\{buf})) == \{out}",
                seq([@tactics.match_mp_tac(thm("length_take")), @int.asm_arith_tac]),
              ),
              @logic.have(
                "LENGTH(take(\{k},drop(\{pos},FST(\{run})))) == \{k}",
                seq([@tactics.match_mp_tac(thm("length_take")), rw([thm("length_drop")]), @int.asm_arith_tac]),
              ),
              rw([l("LIST_EQ")]),
              @logic.have(
                "LENGTH(\{buf_spliced}) == LENGTH(\{buf})",
                seq([arw([l("LENGTH_APPEND"), thm("length_drop")]), @int.asm_arith_tac]),
              ),
              arw([]),
              strip,
              @tactics.thenl(
                @class.asm_cases_tac(tm("(n : Num) < \{out}")),
                @list.List([
                  seq([
                    sd_fact("el_take", [buf, out, "(n : Num)"], @int.asm_arith_tac),
                    @tactics.mp_tac(@bool.spec(tm("(n : Num)"), f_buf)),
                    arw([l("EL_APPEND")]),
                    @tactics.disch_tac,
                    arw([]),
                  ]),
                  @tactics.thenl(
                    @class.asm_cases_tac(tm("(n : Num)-\{out} < \{k}")),
                    @list.List([
                      seq([
                        sd_fact("sd_slice_byte", ["FST(\{run})", pos, k, "(n : Num)-\{out}"], @int.asm_arith_tac),
                        @tactics.mp_tac(@bool.spec(tm("(n : Num)-\{out}"), f_per)),
                        @logic.have("\{out}+((n : Num)-out) == n", @int.asm_arith_tac),
                        arw([l("EL_APPEND")]),
                        @tactics.disch_tac,
                        arw([]),
                      ]),
                      seq([
                        sd_fact("el_drop", [buf, "\{out}+\{k}", "(n : Num)-\{out}-\{k}"], @int.asm_arith_tac),
                        @logic.have("\{out}+\{k}+((n : Num)-out-k) == n", @int.asm_arith_tac),
                        @tactics.mp_tac(@bool.spec(tm("(n : Num)"), f_buf)),
                        @tactics.thenl(
                          @tactics.ants_tac,
                          @list.List([
                            @int.asm_arith_tac,
                            @tactics.disch_then(t => arw([l("EL_APPEND"), thm("sd_drop_twice"), t])),
                          ]),
                        ),
                      ]),
                    ]),
                  ),
                ]),
              ),
            ])
          }),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

///|
fn sd_fast_trace_rules() -> Unit raise {
  let a = @arith.thm
  let l = @lists.thm
  let ll = "(ll : \{sd_ns})"
  let dd = "(dd : \{sd_ns})"
  let c = "(c : \{bs})"
  let win = "(win : Num)"
  let q0 = "(q0 : Num)"
  let h0 = "(h0 : Num)"
  let p0 = "(p0 : Num)"
  let o0 = "(o0 : Num)"
  let r0 = "(r0 : \{bs})"
  let b0 = "(b0 : \{bs})"
  let q1 = "(q1 : Num)"
  let h1 = "(h1 : Num)"
  let p1 = "(p1 : Num)"
  let o1 = "(o1 : Num)"
  let r1 = "(r1 : \{bs})"
  let b1 = "(b1 : \{bs})"
  let lit_step = "sym < 256 && q1 == q0+w && " +
    "h1 == (if 32768 < h0+1 { 32768 } else { h0+1 }) && " +
    "p1 == MOD(p0+1,32768) && o1 == o0+1 && " +
    "(r1,b1) == sd_emit_run(1,word(o0),word(p0),word(0),word(sym),r0,b0)"
  let match_step = "∃ li : Num, ∃ lk : Num, ∃ mlen : Num, ∃ di : Num, ∃ d : Num, ∃ dk : Num, ∃ mdist : Num, " +
    "li < 29 && sym == 257+li && lk == EL(li,len_extra) && " +
    "mlen == EL(li,len_base)+le_bits(c,q0+w,lk) && 1 <= d && d <= 6 && " +
    "(∀ z : \{bs}, decode_symbol(APPEND(c,z),q0+w+lk,dd,15) == (di,q0+w+lk+d)) && " +
    "di < 30 && dk == EL(di,dist_extra) && " +
    "mdist == EL(di,dist_base)+le_bits(c,q0+w+lk+d,dk) && " +
    "1 <= mdist && mdist <= h0 && mdist <= win && 3 <= mlen && mlen <= 258 && " +
    "q1 == q0+w+lk+d+dk && q1 <= 8*LENGTH(c) && " +
    "h1 == (if 32768 < h0+mlen { 32768 } else { h0+mlen }) && " +
    "p1 == MOD(p0+mlen,32768) && o1 == o0+mlen && " +
    "(r1,b1) == sd_emit_run(mlen,word(o0),word(p0),word(mdist),word(0),r0,b0)"
  def(
    "sd_fast_step",
    "sd_fast_step(\{ll},\{dd},\{c},\{win},\{q0},\{h0},\{p0},\{o0},\{r0},\{b0},\{q1},\{h1},\{p1},\{o1},\{r1},\{b1}) == (" +
    "∃ sym : Num, ∃ w : Num, 1 <= w && w <= 9 && q0+w <= 8*LENGTH(c) && " +
    "(∀ z : \{bs}, decode_symbol(APPEND(c,z),q0,ll,15) == (sym,q0+w)) && " +
    "((\{lit_step}) || (\{match_step})))",
    doc="One validated RFC 1951 literal or match token executed by the streaming fast path.",
  )
  let tr_ty = "(Num,\{sd_ns},\{sd_ns},\{bs},Num,Num,Num,Num,Num,\{bs},\{bs},Num,Num,Num,Num,\{bs},\{bs}) -> Bool"
  let trace_eq = "(sd_fast_trace : \{tr_ty})(0,ll,dd,c,win,q0,h0,p0,o0,r0,b0,q1,h1,p1,o1,r1,b1) == " +
    "(q1 == q0 && h1 == h0 && p1 == p0 && o1 == o0 && r1 == r0 && b1 == b0) && " +
    "sd_fast_trace(SUC(k),ll,dd,c,win,q0,h0,p0,o0,r0,b0,q1,h1,p1,o1,r1,b1) == (" +
    "∃ qm : Num, ∃ hm : Num, ∃ pm : Num, ∃ om : Num, ∃ rm : \{bs}, ∃ bm : \{bs}, " +
    "sd_fast_trace(k,ll,dd,c,win,q0,h0,p0,o0,r0,b0,qm,hm,pm,om,rm,bm) && " +
    "sd_fast_step(ll,dd,c,win,qm,hm,pm,om,rm,bm,q1,h1,p1,o1,r1,b1))"
  @logic.record(
    "sd_fast_trace",
    @recursion.new_recursive_definition(@nums.thm("num_RECURSION"))(tm(trace_eq)),
    kind="definition",
  )
  // Monotonicity: if o1 == o0 then k == 0 (all fields unchanged); if o0 < o1 then q0 < q1.
  let _ = lemma(
    "sd_fast_trace_progress",
    "∀ k : Num, ∀ ll : \{sd_ns}, ∀ dd : \{sd_ns}, ∀ c : \{bs}, ∀ win : Num, " +
    "∀ q0 : Num, ∀ h0 : Num, ∀ p0 : Num, ∀ o0 : Num, ∀ r0 : \{bs}, ∀ b0 : \{bs}, " +
    "∀ q1 : Num, ∀ h1 : Num, ∀ p1 : Num, ∀ o1 : Num, ∀ r1 : \{bs}, ∀ b1 : \{bs}, " +
    "sd_fast_trace(k,ll,dd,c,win,q0,h0,p0,o0,r0,b0,q1,h1,p1,o1,r1,b1) → " +
    "q0+k <= q1 && o0+k <= o1 && (o1 == o0 → k == 0 && q1 == q0 && h1 == h0 && p1 == p0 && r1 == r0 && b1 == b0)",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([rw([thm("sd_fast_trace")]), strip, arw([]), @int.asm_arith_tac]),
        seq([
          rw([thm("sd_fast_trace"), thm("sd_fast_step")]),
          strip,
          @tactics.first_x_assum(ih => {
            @tactics.mp_tac(
              @bool.ispecl(
                @list.List([
                  ll, dd, c, win, q0, h0, p0, o0, r0, b0,
                  "(qm : Num)", "(hm : Num)", "(pm : Num)", "(om : Num)", "(rm : \{bs})", "(bm : \{bs})",
                ].map(tm)),
                ih,
              ),
            )
          }),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              @tactics.first_assum(t => @tactics.accept_tac(t)),
              @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
            ]),
          ),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
  )
  // Step-by-step lift of sd_fast_step to seed_command, sd_history, and dst buffer.
  let _ = lemma(
    "sd_fast_step_command",
    "∀ ll : \{sd_ns}, ∀ dd : \{sd_ns}, ∀ c : \{bs}, ∀ seed : \{bs}, ∀ out : \{bs}, ∀ win : Num, ∀ last : Bool, " +
    "∀ q0 : Num, ∀ h0 : Num, ∀ p0 : Num, ∀ o0 : Num, ∀ r0 : \{bs}, ∀ b0 : \{bs}, " +
    "∀ q1 : Num, ∀ h1 : Num, ∀ p1 : Num, ∀ o1 : Num, ∀ r1 : \{bs}, ∀ b1 : \{bs}, " +
    "LENGTH(r0) == 32768 && p0 < 32768 && o1 <= LENGTH(b0) && LENGTH(b0) < 4294967296 && " +
    "h0 == ring_len(LENGTH(APPEND(REVERSE(out),REVERSE(seed)))) && " +
    "ring_tracks(sd_slots(r0),p0,APPEND(REVERSE(out),REVERSE(seed))) && " +
    "sd_fast_step(ll,dd,c,win,q0,h0,p0,o0,r0,b0,q1,h1,p1,o1,r1,b1) → " +
    "(∃ dy : \{bs}, LENGTH(dy) == o1-o0 && 0 < LENGTH(dy) && LENGTH(r1) == 32768 && p1 < 32768 && LENGTH(b1) == LENGTH(b0) && " +
    "h1 == ring_len(LENGTH(APPEND(REVERSE(APPEND(out,dy)),REVERSE(seed)))) && " +
    "ring_tracks(sd_slots(r1),p1,APPEND(REVERSE(APPEND(out,dy)),REVERSE(seed))) && " +
    "b1 == APPEND(take(o0,b0),APPEND(dy,drop(o1,b0))) && " +
    "(∀ z : \{bs}, seed_command(seed,win,APPEND(c,z),ZState(q0,REVERSE(out),Tokens(last,ll,dd))) == " +
    "(false,ZState(q1,REVERSE(APPEND(out,dy)),Tokens(last,ll,dd)))))",
    seq([
      rw([thm("sd_fast_step")]),
      gen,
      @tactics.disch_then(h => {
        let fs = sd_fields(h)
        seq([
          @tactics.map_every(t => @tactics.assume_tac(t), @list.List(fs[:6].to_owned())),
          @tactics.mp_tac(fs[6]),
        ])
      }),
      @tactics.thenl(
        strip,
        @list.List([
          // Literal case
          seq([
            @tactics.exists_tac(tm("[(word((sym : Num)) : Word[8])]")),
            @logic.have(
              "val((word((sym : Num)) : Word[32])) == sym && val((word(\{p0}) : Word[32])) == p0 && val((word(\{o0}) : Word[32])) == o0",
              seq([
                rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
                @tactics.conv_tac(@calc_num.num_reduce_conv),
                @tactics.repeat_tac(@tactics.conj_tac),
                @tactics.match_mp_tac(a("MOD_LT")),
                @int.asm_arith_tac,
              ]),
            ),
            @logic.split_conjs(),
            @logic.have(
              "word_zx((word((sym : Num)) : Word[32])) == (word(sym) : Word[8])",
              arw([@words.thm("word_zx")]),
            ),
            @tactics.undisch_tac(tm("(\{r1},\{b1}) == sd_emit_run(1,word(\{o0}),word(\{p0}),word(0),word((sym : Num)),\{r0},\{b0})")),
            rw([arith("1 == SUC(0)"), thm("sd_emit_run"), thm("sd_emit_byte"), @pair.thm("PAIR_EQ")]),
            arw([l("LENGTH"), l("APPEND"), l("REVERSE"), a("ADD_CLAUSES"), thm("length_list_update"), thm("ring_len")]),
            @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.first(
              @list.List([
                @logic.solve(seq([arw([thm("length_list_update")]), @int.asm_arith_tac])),
                @logic.solve(seq([arw([]), rw([a("MOD_LT_EQ"), arith("!(32768 == 0)")])])),
                @logic.solve(seq([arw([thm("ring_len"), l("LENGTH_APPEND"), l("LENGTH_REVERSE"), l("LENGTH")]), @int.asm_arith_tac])),
                @logic.solve(
                  seq([
                    sd_fact(
                      "sd_ring_store",
                      [r0, p0, "(word((sym : Num)) : Word[8])"],
                      @int.asm_arith_tac,
                    ),
                    sd_fact(
                      "ring_push_tracks",
                      [
                        "sd_slots(\{r0})",
                        p0,
                        "APPEND(REVERSE((out : \{bs})),REVERSE((seed : \{bs})))",
                        "(word((sym : Num)) : Word[8])",
                      ],
                      arw([]),
                    ),
                    @logic.have(
                      "MOD(\{p0}+1,32768) == ring_next(\{p0})",
                      seq([
                        rw([thm("ring_next")]),
                        @tactics.thenl(
                          @class.cond_cases_tac,
                          @list.List([
                            seq([
                              @tactics.match_mp_tac(a("MOD_UNIQ")),
                              @tactics.exists_tac(tm("1")),
                              @int.asm_arith_tac,
                            ]),
                            seq([
                              @tactics.match_mp_tac(a("MOD_UNIQ")),
                              @tactics.exists_tac(tm("0")),
                              @int.asm_arith_tac,
                            ]),
                          ]),
                        ),
                      ]),
                    ),
                    arw([l("REVERSE_APPEND"), l("REVERSE"), l("APPEND")]),
                  ]),
                ),
                @logic.solve(
                  seq([
                    @logic.have("LENGTH(take(\{o0},\{b0})) == \{o0}", seq([@tactics.match_mp_tac(thm("length_take")), @int.asm_arith_tac])),
                    sd_fact(
                      "sd_head_byte",
                      ["drop(\{o0},\{b0})", "LENGTH(\{b0})-(\{o0}+1)"],
                      seq([rw([thm("length_drop")]), @int.asm_arith_tac]),
                    ),
                    @logic.have(
                      "drop(\{o0}+1,\{b0}) == (tail : \{bs})",
                      seq([
                        @tactics.conv_tac(@equal.land_conv(@simp.rewr_conv(@equal.gsym(at("sd_drop_twice", ["1", b0, o0]))))),
                        arw([arith("1 == SUC(0)"), @wasm.thm("drop")]),
                      ]),
                    ),
                    @logic.have(
                      "\{b0} == APPEND(take(\{o0},\{b0}),CONS((b : Word[8]),(tail : \{bs})))",
                      seq([
                        @tactics.conv_tac(@equal.land_conv(@simp.rewr_conv(@equal.gsym(at("bulk_join", [b0, o0]))))),
                        arw([]),
                      ]),
                    ),
                    @tactics.mp_tac(
                      at("list_update_split", [
                        "take(\{o0},\{b0})",
                        "(b : Word[8])",
                        "(tail : \{bs})",
                        "(word((sym : Num)) : Word[8])",
                      ]),
                    ),
                    @tactics.first_assum(t => {
                      guard @basics.is_eq(@kernel.concl(t)) &&
                        @basics.aconv(@equal.lhs(@kernel.concl(t)), tm(b0)) else {
                        return @tactics.no_tac
                      }
                      rw([@equal.sym(t)])
                    }),
                    arw([]),
                  ]),
                ),
                @logic.solve(
                  seq([
                    gen,
                    @logic.have("!(\{q0}+(w : Num) == 0) && !(285 < (sym : Num))", @int.asm_arith_tac),
                    @logic.split_conjs(),
                    arw(
                      [
                        "seed_command", "zphase", "cursor", "history", "phase_command", "token_command",
                      ].map(thm) +
                      [@pair.thm("FST"), @pair.thm("SND"), l("REVERSE_APPEND"), l("REVERSE"), l("APPEND")],
                    ),
                  ]),
                ),
              ]),
            ),
          ]),
          // Match case: directly invoke sd_emit_match from ring_machine.mbt!
          seq([
            @logic.have(
              "\{h0} <= 32768",
              seq([
                @tactics.undisch_tac(tm("\{h0} == ring_len(LENGTH(APPEND(REVERSE((out : \{bs})),REVERSE((seed : \{bs})))))")),
                rw([thm("ring_len")]),
                @class.cond_cases_tac,
                @int.asm_arith_tac,
              ]),
            ),
            @logic.have(
              "val((word(\{p0}) : Word[32])) == p0 && val((word(\{o0}) : Word[32])) == o0 && val((word((mdist : Num)) : Word[32])) == mdist",
              seq([
                rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
                @tactics.conv_tac(@calc_num.num_reduce_conv),
                @tactics.repeat_tac(@tactics.conj_tac),
                @tactics.match_mp_tac(a("MOD_LT")),
                @int.asm_arith_tac,
              ]),
            ),
            @logic.split_conjs(),
            @logic.have(
              "LENGTH(take(\{o0},\{b0})) == \{o0}",
              seq([@tactics.match_mp_tac(thm("length_take")), @int.asm_arith_tac]),
            ),
            @logic.have(
              "(mlen : Num) <= LENGTH(drop(\{o0},\{b0}))",
              seq([rw([thm("length_drop")]), @int.asm_arith_tac]),
            ),
            @tactics.mp_tac(
              at("sd_emit_match", [
                "(mlen : Num)",
                r0,
                "(word(\{o0}) : Word[32])",
                "(word(\{p0}) : Word[32])",
                "(word((mdist : Num)) : Word[32])",
                "(word(0) : Word[32])",
                "REVERSE((out : \{bs}))",
                "(seed : \{bs})",
                "take(\{o0},\{b0})",
                "drop(\{o0},\{b0})",
              ]),
            ),
            @tactics.thenl(
              @tactics.ants_tac,
              @list.List([
                seq([
                  @logic.have(
                    "\{h0} <= LENGTH(REVERSE((out : \{bs})))+LENGTH((seed : \{bs}))",
                    seq([
                      @tactics.undisch_tac(tm("\{h0} == ring_len(LENGTH(APPEND(REVERSE((out : \{bs})),REVERSE((seed : \{bs})))))")),
                      rw([thm("ring_len"), l("LENGTH_APPEND"), l("LENGTH_REVERSE")]),
                      @class.cond_cases_tac,
                      @int.asm_arith_tac,
                    ]),
                  ),
                  @tactics.repeat_tac(@tactics.conj_tac),
                  @tactics.first(
                    @list.List([
                      @logic.solve(@int.asm_arith_tac),
                      @logic.solve(
                        seq([
                          @tactics.first_assum(t => {
                            guard @basics.is_eq(@kernel.concl(t)) &&
                              @basics.aconv(@equal.lhs(@kernel.concl(t)), tm("val((word(\{p0}) : Word[32]))")) else {
                              return @tactics.no_tac
                            }
                            rw([t])
                          }),
                          @tactics.first_assum(t => @tactics.accept_tac(t)),
                        ]),
                      ),
                    ]),
                  ),
                ]),
                @tactics.disch_then(t => {
                  seq([
                    @tactics.undisch_tac(tm("val((word(\{p0}) : Word[32])) == \{p0}")),
                    @tactics.undisch_tac(tm("val((word((mdist : Num)) : Word[32])) == mdist")),
                    @tactics.undisch_tac(tm("(\{r1},\{b1}) == sd_emit_run((mlen : Num),word(\{o0}),word(\{p0}),word((mdist : Num)),word(0),\{r0},\{b0})")),
                    @tactics.disch_then(u => @tactics.disch_then(vd => @tactics.disch_then(vp => {
                      let t2 = @simp.pure_rewrite_rule(ths([vp, vd]))(t)
                      let em = sd_fields(t2)
                      let (em0, em1, em2) = (em[0], em[1], em[2])
                      let b0_join = @equal.sym(at("bulk_join", [b0, o0]))
                      let u2 = @equal.subs(ths([b0_join]), u)
                      let fst_c = @kernel.rator(tm("FST((\{r1},\{b1}))"))
                      let snd_c = @kernel.rator(tm("SND((\{r1},\{b1}))"))
                      let r1_eq = @simp.pure_rewrite_rule(ths([@pair.thm("FST")]))(@equal.ap_term(fst_c, u2))
                      let b1_eq = @simp.pure_rewrite_rule(ths([@pair.thm("SND")]))(@equal.ap_term(snd_c, u2))
                      seq([
                        @tactics.assume_tac(vp),
                        @tactics.assume_tac(vd),
                        @tactics.mp_tac(em2),
                        @tactics.disch_then(ez => @tactics.choose_tac(ez)),
                        @tactics.pop_assum(zb => {
                          let zf = sd_fields(zb)
                          let (z_len, z_copy, z_snd) = (zf[0], zf[1], zf[2])
                          seq([
                            @tactics.assume_tac(z_len),
                            @tactics.exists_tac(tm("(z : \{bs})")),
                            @tactics.repeat_tac(@tactics.conj_tac),
                            @tactics.first(
                              @list.List([
                                @logic.solve(@int.asm_arith_tac),
                                @logic.solve(rw([r1_eq, em0])),
                                @logic.solve(seq([
                                  @tactics.undisch_tac(tm("\{p1} == MOD(\{p0}+(mlen : Num),32768)")),
                                  @tactics.disch_then(pe => rw([pe, a("MOD_LT_EQ"), arith("!(32768 == 0)")])),
                                ])),
                                @logic.solve(seq([
                                  rw([b1_eq, z_snd, l("LENGTH_APPEND"), thm("length_drop")]),
                                  @int.asm_arith_tac,
                                ])),
                                @logic.solve(seq([
                                  rw([thm("ring_len"), l("LENGTH_APPEND"), l("LENGTH_REVERSE")]),
                                  @tactics.undisch_tac(tm("\{h0} == ring_len(LENGTH(APPEND(REVERSE((out : \{bs})),REVERSE((seed : \{bs})))))")),
                                  rw([thm("ring_len"), l("LENGTH_APPEND"), l("LENGTH_REVERSE")]),
                                  @tactics.repeat_tac(@class.cond_cases_tac),
                                  @int.asm_arith_tac,
                                ])),
                                @logic.solve(seq([
                                  @tactics.undisch_tac(tm("\{p1} == MOD(\{p0}+(mlen : Num),32768)")),
                                  @tactics.disch_then(pe => rw([r1_eq, pe, l("REVERSE_APPEND"), @equal.sym(z_copy)])),
                                  @tactics.accept_tac(em1),
                                ])),
                                @logic.solve(seq([
                                  @tactics.undisch_tac(tm("\{o1} == \{o0}+(mlen : Num)")),
                                  @tactics.disch_then(oe => rw([b1_eq, z_snd, thm("sd_drop_twice"), oe])),
                                ])),
                                seq([
                                  gen,
                                  @tactics.undisch_tac(tm("(lk : Num) == EL((li : Num),len_extra)")),
                                  @tactics.undisch_tac(tm("(dk : Num) == EL((di : Num),dist_extra)")),
                                  @tactics.undisch_tac(tm("(mlen : Num) == EL((li : Num),len_base)+le_bits(\{c},\{q0}+(w : Num),(lk : Num))")),
                                  @tactics.undisch_tac(tm("(mdist : Num) == EL((di : Num),dist_base)+le_bits(\{c},\{q0}+(w : Num)+(lk : Num)+(d : Num),(dk : Num))")),
                                  @tactics.disch_then(md_eq => @tactics.disch_then(ml_eq => @tactics.disch_then(dk_eq => @tactics.disch_then(lk_eq => {
                                    let lk_e = "EL((li : Num),len_extra)"
                                    let dk_e = "EL((di : Num),dist_extra)"
                                    let md_e = "EL((di : Num),dist_base)+le_bits(\{c},\{q0}+(w : Num)+\{lk_e}+(d : Num),\{dk_e})"
                                    let z_copy2 = @simp.pure_rewrite_rule(ths([ml_eq, md_eq, lk_eq, dk_eq]))(z_copy)
                                    let ml_eq2 = @simp.pure_rewrite_rule(ths([lk_eq]))(ml_eq)
                                    let md_eq2 = @simp.pure_rewrite_rule(ths([lk_eq, dk_eq]))(md_eq)
                                    seq([
                                      @tactics.assume_tac(lk_eq),
                                      @tactics.assume_tac(dk_eq),
                                      @tactics.assume_tac(ml_eq2),
                                      @tactics.assume_tac(md_eq2),
                                      @logic.have(
                                        "!(\{q0}+(w : Num) == 0) && !(257+(li : Num) < 256) && !(257+li == 256) && !(285 < 257+li) && (257+li)-257 == li && " +
                                        "!(\{q0}+(w : Num)+\{lk_e}+(d : Num) == 0) && !(30 <= (di : Num))",
                                        @int.asm_arith_tac,
                                      ),
                                      @logic.split_conjs(),
                                      @logic.have(
                                        "decode_symbol(APPEND(\{c},(z' : \{bs})),\{q0}+(w : Num)+\{lk_e},\{dd},15) == ((di : Num),q0+w+\{lk_e}+(d : Num))",
                                        seq([
                                          @tactics.first_assum(t => {
                                            guard @basics.is_forall(@kernel.concl(t)) &&
                                              @logic.show(@kernel.concl(t)).contains("dd") else {
                                              return @tactics.no_tac
                                            }
                                            @tactics.mp_tac(@bool.ispec(tm("(z' : \{bs})"), t))
                                          }),
                                          rw([lk_eq]),
                                          @tactics.disch_then(t => @tactics.accept_tac(t)),
                                        ]),
                                      ),
                                      @logic.have(
                                        "in_bits(APPEND(\{c},(z' : \{bs})),\{q0}+(w : Num),\{lk_e}) && " +
                                        "le_bits(APPEND(c,z'),q0+w,\{lk_e}) == le_bits(c,q0+w,\{lk_e}) && " +
                                        "in_bits(APPEND(c,z'),q0+w+\{lk_e}+(d : Num),\{dk_e}) && " +
                                        "le_bits(APPEND(c,z'),q0+w+\{lk_e}+d,\{dk_e}) == le_bits(c,q0+w+\{lk_e}+d,\{dk_e})",
                                        seq([
                                          rw([thm("in_bits"), l("LENGTH_APPEND")]),
                                          sd_fact("dec_prefix_bits", [lk_e, c, "(z' : \{bs})", "\{q0}+(w : Num)"], @int.asm_arith_tac),
                                          sd_fact("dec_prefix_bits", [dk_e, c, "(z' : \{bs})", "\{q0}+(w : Num)+\{lk_e}+(d : Num)"], @int.asm_arith_tac),
                                          @tactics.repeat_tac(@tactics.conj_tac),
                                          @tactics.first(
                                            @list.List([
                                              @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                                              @logic.solve(@int.asm_arith_tac),
                                            ]),
                                          ),
                                        ]),
                                      ),
                                      @logic.split_conjs(),
                                      @logic.have(
                                        "1 <= \{md_e} && \{md_e} <= LENGTH((out : \{bs}))+LENGTH((seed : \{bs})) && \{md_e} <= \{win}",
                                        seq([
                                          @tactics.undisch_tac(tm("\{h0} == ring_len(LENGTH(APPEND(REVERSE((out : \{bs})),REVERSE((seed : \{bs})))))")),
                                          rw([thm("ring_len"), l("LENGTH_APPEND"), l("LENGTH_REVERSE")]),
                                          @class.cond_cases_tac,
                                          @int.asm_arith_tac,
                                        ]),
                                      ),
                                      @logic.split_conjs(),
                                      rw([l("REVERSE_APPEND"), @equal.sym(z_copy2)]),
                                      arw(
                                        [
                                          "seed_command", "zphase", "cursor", "history", "phase_command", "token_command",
                                          "length_command", "distance_command", "match_command",
                                        ].map(thm) +
                                        [@pair.thm("FST"), @pair.thm("SND"), l("LENGTH_REVERSE")],
                                      ),
                                    ])
                                  })))),
                                ]),
                              ]),
                            ),
                          ])
                        }),
                      ])
                    }))),
                  ])
                }),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  // Lift a full k-step sd_fast_trace to sd_boundary + ring_tracks + dst buffer + credit/rank!
  let _ = lemma(
    "sd_fast_trace_walk",
    "∀ k : Num, ∀ ll : \{sd_ns}, ∀ dd : \{sd_ns}, ∀ c : \{bs}, ∀ seed : \{bs}, ∀ out : \{bs}, ∀ win : Num, ∀ last : Bool, " +
    "∀ q0 : Num, ∀ h0 : Num, ∀ p0 : Num, ∀ o0 : Num, ∀ r0 : \{bs}, ∀ b0 : \{bs}, " +
    "∀ q1 : Num, ∀ h1 : Num, ∀ p1 : Num, ∀ o1 : Num, ∀ r1 : \{bs}, ∀ b1 : \{bs}, " +
    "LENGTH(r0) == 32768 && p0 < 32768 && o1 <= LENGTH(b0) && LENGTH(b0) < 4294967296 && " +
    "h0 == ring_len(LENGTH(APPEND(REVERSE(out),REVERSE(seed)))) && " +
    "ring_tracks(sd_slots(r0),p0,APPEND(REVERSE(out),REVERSE(seed))) && " +
    "sd_fast_trace(k,ll,dd,c,win,q0,h0,p0,o0,r0,b0,q1,h1,p1,o1,r1,b1) → " +
    "(∃ dy : \{bs}, LENGTH(dy) == o1-o0 && LENGTH(dy) <= 258*(q1-q0) && " +
    "LENGTH(r1) == 32768 && p1 < 32768 && LENGTH(b1) == LENGTH(b0) && " +
    "h1 == ring_len(LENGTH(APPEND(REVERSE(APPEND(out,dy)),REVERSE(seed)))) && " +
    "ring_tracks(sd_slots(r1),p1,APPEND(REVERSE(APPEND(out,dy)),REVERSE(seed))) && " +
    "b1 == APPEND(take(o0,b0),APPEND(dy,drop(o1,b0))) && " +
    "(∀ z : \{bs}, ∀ limit : Option[Num], within_limit(limit,LENGTH(out)+(o1-o0)) → " +
    "seed_walk(1+(8*LENGTH(APPEND(c,z))-q0),seed,limit,win,APPEND(c,z),ZState(q0,REVERSE(out),Tokens(last,ll,dd))) == " +
    "seed_walk(1+(8*LENGTH(APPEND(c,z))-q1),seed,limit,win,APPEND(c,z),ZState(q1,REVERSE(APPEND(out,dy)),Tokens(last,ll,dd)))))",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([
          rw([thm("sd_fast_trace")]),
          strip,
          @tactics.exists_tac(tm("(NIL : \{bs})")),
          arw([l("LENGTH"), l("APPEND"), l("APPEND_NIL"), a("SUB_REFL"), thm("bulk_join")]),
          @int.asm_arith_tac,
        ]),
        seq([
          rw([thm("sd_fast_trace")]),
          strip,
          sd_fact(
            "sd_fast_trace_progress",
            [
              "(k : Num)", ll, dd, c, win, q0, h0, p0, o0, r0, b0,
              "(qm : Num)", "(hm : Num)", "(pm : Num)", "(om : Num)", "(rm : \{bs})", "(bm : \{bs})",
            ],
            @tactics.first_assum(t => @tactics.accept_tac(t)),
          ),
          @logic.have(
            "(om : Num) <= (o1 : Num) && (qm : Num) < \{q1} && \{o1}-om <= 258 && \{q1} <= 8*LENGTH(\{c})",
            seq([
              @tactics.first_assum(t => {
                if @logic.head_name(@kernel.concl(t)) == "sd_fast_step" {
                  @tactics.mp_tac(t)
                } else {
                  @tactics.no_tac
                }
              }),
              rw([thm("sd_fast_step")]),
              strip,
              @int.asm_arith_tac,
            ]),
          ),
          @logic.split_conjs(),
          @tactics.first_x_assum(ih => {
            @tactics.mp_tac(
              @bool.ispecl(
                @list.List([
                  ll, dd, c, "(seed : \{bs})", "(out : \{bs})", win, "(last : Bool)",
                  q0, h0, p0, o0, r0, b0,
                  "(qm : Num)", "(hm : Num)", "(pm : Num)", "(om : Num)", "(rm : \{bs})", "(bm : \{bs})",
                ].map(tm)),
                ih,
              ),
            )
          }),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              seq([arw([]), @int.asm_arith_tac]),
              @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
            ]),
          ),
          @tactics.mp_tac(
            at("sd_fast_step_command", [
              ll, dd, c, "(seed : \{bs})", "APPEND((out : \{bs}),(dy : \{bs}))", win, "(last : Bool)",
              "(qm : Num)", "(hm : Num)", "(pm : Num)", "(om : Num)", "(rm : \{bs})", "(bm : \{bs})",
              q1, h1, p1, o1, r1, b1,
            ]),
          ),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              seq([arw([]), @int.asm_arith_tac]),
              @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
            ]),
          ),
          @tactics.exists_tac(tm("APPEND((dy : \{bs}),(dy' : \{bs}))")),
          arw([l("LENGTH_APPEND"), l("APPEND_ASSOC")]),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.first(
            @list.List([
              @logic.solve(@int.asm_arith_tac),
              @logic.solve({
                let pref = "APPEND(take(\{o0},\{b0}),(dy : \{bs}))"
                let mid = "APPEND(\{pref},drop((om : Num),\{b0}))"
                seq([
                  @logic.have(
                    "LENGTH(\{pref}) == (om : Num) && LENGTH(\{mid}) == LENGTH(\{b0})",
                    seq([
                      @logic.have("LENGTH(take(\{o0},\{b0})) == \{o0}", seq([@tactics.match_mp_tac(thm("length_take")), @int.asm_arith_tac])),
                      rw([l("LENGTH_APPEND"), thm("length_drop")]),
                      @int.asm_arith_tac,
                    ]),
                  ),
                  @logic.split_conjs(),
                  @logic.have(
                    "take((om : Num),\{mid}) == \{pref}",
                    seq([
                      rw([l("LIST_EQ")]),
                      @logic.have("LENGTH(take((om : Num),\{mid})) == om", seq([@tactics.match_mp_tac(thm("length_take")), @int.asm_arith_tac])),
                      arw([]),
                      strip,
                      sd_fact("el_take", [mid, "(om : Num)", "(n : Num)"], @int.asm_arith_tac),
                      arw([l("EL_APPEND")]),
                    ]),
                  ),
                  @logic.have(
                    "drop(\{o1},\{mid}) == drop(\{o1},\{b0})",
                    seq([
                      rw([l("LIST_EQ"), thm("length_drop")]),
                      arw([]),
                      strip,
                      sd_fact("el_drop", [mid, o1, "(n : Num)"], @int.asm_arith_tac),
                      sd_fact("el_drop", [b0, o1, "(n : Num)"], @int.asm_arith_tac),
                      sd_fact("el_drop", [b0, "(om : Num)", "\{o1}+(n : Num)-om"], @int.asm_arith_tac),
                      @logic.have("!(\{o1}+(n : Num) < (om : Num)) && om+(o1+n-om) == o1+n", @int.asm_arith_tac),
                      @logic.split_conjs(),
                      arw([l("EL_APPEND")]),
                    ]),
                  ),
                  arw([]),
                ])
              }),
              seq([
                strip,
                @logic.have(
                  "within_limit((limit : Option[Num]),LENGTH((out : \{bs}))+((om : Num)-\{o0}))",
                  seq([
                    @tactics.strip_assume_tac(
                      @bool.ispec(
                        tm("(limit : Option[Num])"),
                        @ind_types.cases("option"),
                      ),
                    ),
                    arw([thm("within_limit")]),
                    @tactics.first_x_assum(t => {
                      if @logic.head_name(@kernel.concl(t)) == "within_limit" {
                        @tactics.mp_tac(t)
                      } else {
                        @tactics.no_tac
                      }
                    }),
                    arw([thm("within_limit")]),
                    @int.asm_arith_tac,
                  ]),
                ),
                @tactics.first_assum(w_th => {
                  guard @basics.aconv(
                    @kernel.concl(w_th),
                    tm("within_limit((limit : Option[Num]),LENGTH((out : \{bs}))+((om : Num)-\{o0}))"),
                  ) else {
                    return @tactics.no_tac
                  }
                  @tactics.first_assum(t => {
                    guard @basics.is_forall(@kernel.concl(t)) &&
                      @logic.show(@kernel.concl(t)).contains("seed_walk") else {
                      return @tactics.no_tac
                    }
                    let eq_th = @bool.mp(
                      @bool.ispecl(@list.List([tm("(z : \{bs})"), tm("(limit : Option[Num])")]), t),
                      w_th,
                    )
                    rw([@simp.pure_rewrite_rule(ths([l("LENGTH_APPEND")]))(eq_th)])
                  })
                }),
                @tactics.mp_tac(
                  at("sd_seed_walk_next", [
                    "(seed : \{bs})",
                    "(limit : Option[Num])",
                    win,
                    "APPEND(\{c},(z : \{bs}))",
                    "ZState((qm : Num),REVERSE(APPEND((out : \{bs}),(dy : \{bs}))),Tokens((last : Bool),\{ll},\{dd}))",
                    "ZState(\{q1},REVERSE(APPEND(APPEND((out : \{bs}),(dy : \{bs})),(dy' : \{bs}))),Tokens((last : Bool),\{ll},\{dd}))",
                  ]),
                ),
                @tactics.thenl(
                  @tactics.ants_tac,
                  @list.List([
                    seq([
                      rw([thm("seed_step"), thm("commit_command"), thm("advances"), thm("cursor"), thm("history"), @pair.thm("FST"), @pair.thm("SND")]),
                      @logic.have(
                        "within_limit((limit : Option[Num]),LENGTH(REVERSE(APPEND(APPEND((out : \{bs}),(dy : \{bs})),(dy' : \{bs})))))",
                        seq([
                          rw([l("LENGTH_REVERSE"), l("LENGTH_APPEND")]),
                          @logic.have("LENGTH((out : \{bs}))+LENGTH((dy : \{bs}))+LENGTH((dy' : \{bs})) == LENGTH(out)+(\{o1}-\{o0})", @int.asm_arith_tac),
                          arw([]),
                        ]),
                      ),
                      @logic.have(
                        "(qm : Num) < \{q1} && \{q1} <= 8*LENGTH(APPEND(\{c},(z : \{bs}))) && LENGTH(REVERSE(APPEND((out : \{bs}),(dy : \{bs})))) <= LENGTH(REVERSE(APPEND(APPEND(out,dy),(dy' : \{bs}))))",
                        seq([rw([l("LENGTH_REVERSE"), l("LENGTH_APPEND")]), @int.asm_arith_tac]),
                      ),
                      @logic.split_conjs(),
                      arw([thm("cursor"), thm("produced"), thm("history")]),
                    ]),
                    @tactics.disch_then(t => rw([@simp.pure_rewrite_rule(ths([thm("cursor"), l("LENGTH_APPEND")]))(t)])),
                  ]),
                ),
              ]),
            ]),
          ),
        ]),
      ]),
    ),
    kind="theorem",
  )
  // Prefix invariance for huff_search and sd_fast_trace:
  // If huff_search / sd_fast_trace reads strictly within the first 8*LENGTH(c1) bits,
  // truncating APPEND(c1, c2) to c1 preserves every decoded symbol and extra-bit value.
  let _ = lemma(
    "sd_huff_search_bound",
    "∀ k : Num, ∀ c : \{bs}, ∀ p : Num, ∀ lens : \{sd_ns}, ∀ d : Num, ∀ acc : Num, ∀ sym : Num, ∀ end_ : Num, " +
    "huff_search(k,c,p,lens,d,acc) == (sym,end_) && 0 < end_ → p < end_",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([rw([thm("huff_search"), @pair.thm("PAIR_EQ")]), strip, @int.asm_arith_tac]),
        seq([
          gen,
          rw([thm("huff_search")]),
          @class.cond_cases_tac,
          @tactics.try_tac(@logic.solve(seq([rw([@pair.thm("PAIR_EQ")]), strip, @int.asm_arith_tac]))),
          @class.cond_cases_tac,
          @tactics.try_tac(@logic.solve(seq([rw([@pair.thm("PAIR_EQ")]), strip, @int.asm_arith_tac]))),
          strip,
          @tactics.first_x_assum(ih => {
            @tactics.mp_tac(
              @bool.ispecl(
                @list.List([
                  tm("(c : \{bs})"), tm("(p : Num)+1"), tm("(lens : \{sd_ns})"), tm("(d : Num)+1"),
                  tm("2*(acc : Num)+stream_bit((c : \{bs}),(p : Num))"), tm("(sym : Num)"), tm("(end_ : Num)"),
                ]),
                ih,
              ),
            )
          }),
          arw([]),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "sd_huff_search_prefix",
    "∀ k : Num, ∀ c1 : \{bs}, ∀ c2 : \{bs}, ∀ z : \{bs}, ∀ p : Num, ∀ lens : \{sd_ns}, ∀ d : Num, ∀ acc : Num, ∀ sym : Num, ∀ end_ : Num, " +
    "huff_search(k,APPEND(c1,c2),p,lens,d,acc) == (sym,end_) && 0 < end_ && end_ <= 8*LENGTH(c1) → " +
    "huff_search(k,APPEND(c1,z),p,lens,d,acc) == (sym,end_)",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([rw([thm("huff_search"), @pair.thm("PAIR_EQ")]), strip, @int.asm_arith_tac]),
        seq([
          gen,
          @tactics.disch_then(t => {
            let (h0, rest) = @bool.conj_pair(t)
            let (hpos, hle) = @bool.conj_pair(rest)
            seq([
              @tactics.assume_tac(hpos),
              @tactics.assume_tac(hle),
              @tactics.assume_tac(@bool.mp(@bool.ispecl(@list.List([tm("SUC((k : Num))"), tm("APPEND((c1 : \{bs}),(c2 : \{bs}))"), tm("(p : Num)"), tm("(lens : \{sd_ns})"), tm("(d : Num)"), tm("(acc : Num)"), tm("(sym : Num)"), tm("(end_ : Num)")]), thm("sd_huff_search_bound")), @bool.conj(h0, hpos))),
              @logic.have("(p : Num) < 8*LENGTH((c1 : \{bs}))", @int.asm_arith_tac),
              @logic.have("in_bits(APPEND((c1 : \{bs}),(c2 : \{bs})),(p : Num),1) && in_bits(APPEND(c1,(z : \{bs})),p,1)", seq([rw([thm("in_bits"), l("LENGTH_APPEND")]), @int.asm_arith_tac])),
              @logic.split_conjs(),
              sd_fact("dec_prefix_bit", ["(c1 : \{bs})", "(c2 : \{bs})", "(p : Num)"], arw([])),
              sd_fact("dec_prefix_bit", ["(c1 : \{bs})", "(z : \{bs})", "(p : Num)"], arw([])),
              @tactics.mp_tac(h0),
              arw([thm("huff_search")]),
              @logic.beta_goal(),
              @tactics.thenl(
                @class.cond_cases_tac,
                @list.List([
                  rw([]),
                  seq([
                    @tactics.disch_tac,
                    @tactics.first_x_assum(ih => {
                      guard @basics.is_forall(@kernel.concl(ih)) else { return @tactics.no_tac }
                      @tactics.mp_tac(
                        @bool.ispecl(
                          @list.List([
                            tm("(c1 : \{bs})"), tm("(c2 : \{bs})"), tm("(z : \{bs})"), tm("(p : Num)+1"),
                            tm("(lens : \{sd_ns})"), tm("(d : Num)+1"),
                            tm("2*(acc : Num)+stream_bit((c1 : \{bs}),(p : Num))"), tm("(sym : Num)"), tm("(end_ : Num)"),
                          ]),
                          ih,
                        ),
                      )
                    }),
                    arw([]),
                  ]),
                ]),
              ),
            ])
          }),
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "sd_fast_trace_prefix",
    "∀ k : Num, ∀ ll : \{sd_ns}, ∀ dd : \{sd_ns}, ∀ c1 : \{bs}, ∀ c2 : \{bs}, ∀ win : Num, " +
    "∀ q0 : Num, ∀ h0 : Num, ∀ p0 : Num, ∀ o0 : Num, ∀ r0 : \{bs}, ∀ b0 : \{bs}, " +
    "∀ q1 : Num, ∀ h1 : Num, ∀ p1 : Num, ∀ o1 : Num, ∀ r1 : \{bs}, ∀ b1 : \{bs}, " +
    "q1 <= 8*LENGTH(c1) && sd_fast_trace(k,ll,dd,APPEND(c1,c2),win,q0,h0,p0,o0,r0,b0,q1,h1,p1,o1,r1,b1) → " +
    "sd_fast_trace(k,ll,dd,c1,win,q0,h0,p0,o0,r0,b0,q1,h1,p1,o1,r1,b1)",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([rw([thm("sd_fast_trace")]), strip, arw([])]),
        seq([
          rw([thm("sd_fast_trace")]),
          strip,
          sd_fact(
            "sd_fast_trace_progress",
            [
              "(k : Num)", ll, dd, "APPEND((c1 : \{bs}),(c2 : \{bs}))", win, q0, h0, p0, o0, r0, b0,
              "(qm : Num)", "(hm : Num)", "(pm : Num)", "(om : Num)", "(rm : \{bs})", "(bm : \{bs})",
            ],
            @tactics.first_assum(t => @tactics.accept_tac(t)),
          ),
          @tactics.undisch_tac(
            tm("sd_fast_step(\{ll},\{dd},APPEND((c1 : \{bs}),(c2 : \{bs})),\{win},(qm : Num),(hm : Num),(pm : Num),(om : Num),(rm : \{bs}),(bm : \{bs}),\{q1},\{h1},\{p1},\{o1},\{r1},\{b1})"),
          ),
          rw([thm("sd_fast_step")]),
          @tactics.thenl(
            strip,
            @list.List([
              // First disjunct (literal step):
              seq([
                sd_witness(["(qm : Num)", "(hm : Num)", "(pm : Num)", "(om : Num)", "(rm : \{bs})", "(bm : \{bs})"]),
                @tactics.thenl(
                  @tactics.conj_tac,
                  @list.List([
                    seq([
                      @tactics.first_x_assum(ih => {
                        guard @basics.is_forall(@kernel.concl(ih)) && @logic.show(@kernel.concl(ih)).contains("sd_fast_trace") else { return @tactics.no_tac }
                        @tactics.match_mp_tac(
                          @bool.ispecl(
                            @list.List([
                              ll, dd, "(c1 : \{bs})", "(c2 : \{bs})", win,
                              q0, h0, p0, o0, r0, b0,
                              "(qm : Num)", "(hm : Num)", "(pm : Num)", "(om : Num)", "(rm : \{bs})", "(bm : \{bs})",
                            ].map(tm)),
                            ih,
                          ),
                        )
                      }),
                      arw([]),
                      @int.asm_arith_tac,
                    ]),
                    seq([
                      rw([thm("sd_fast_step")]),
                      sd_witness(["(sym : Num)", "(w : Num)"]),
                      @tactics.repeat_tac(@tactics.conj_tac),
                      @tactics.first(
                        @list.List([
                          @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                          @logic.solve(@int.asm_arith_tac),
                          @logic.solve(
                            seq([
                              gen,
                              @tactics.first_assum(t => {
                                guard @basics.is_forall(@kernel.concl(t)) && @logic.show(@kernel.concl(t)).contains("decode_symbol") else { return @tactics.no_tac }
                                let h_nil = @simp.pure_rewrite_rule(ths([l("APPEND_NIL"), thm("decode_symbol")]))(@bool.spec(tm("(NIL : \{bs})"), t))
                                seq([
                                  rw([thm("decode_symbol")]),
                                  @tactics.match_mp_tac(
                                    @bool.ispecl(
                                      @list.List([
                                        tm("15"), tm("(c1 : \{bs})"), tm("(c2 : \{bs})"), tm("(z : \{bs})"),
                                        tm("(qm : Num)"), tm(ll), tm("1"), tm("0"), tm("(sym : Num)"), tm("(qm : Num)+(w : Num)"),
                                      ]),
                                      thm("sd_huff_search_prefix"),
                                    ),
                                  ),
                                  arw([h_nil]),
                                  @int.asm_arith_tac,
                                ])
                              }),
                            ]),
                          ),
                          @logic.solve(seq([@tactics.disj1_tac, arw([])])),
                        ]),
                      ),
                    ]),
                  ]),
                ),
              ]),
              // Second disjunct (match step):
              seq([
                sd_witness(["(qm : Num)", "(hm : Num)", "(pm : Num)", "(om : Num)", "(rm : \{bs})", "(bm : \{bs})"]),
                @tactics.thenl(
                  @tactics.conj_tac,
                  @list.List([
                    seq([
                      @tactics.first_x_assum(ih => {
                        guard @basics.is_forall(@kernel.concl(ih)) && @logic.show(@kernel.concl(ih)).contains("sd_fast_trace") else { return @tactics.no_tac }
                        @tactics.match_mp_tac(
                          @bool.ispecl(
                            @list.List([
                              ll, dd, "(c1 : \{bs})", "(c2 : \{bs})", win,
                              q0, h0, p0, o0, r0, b0,
                              "(qm : Num)", "(hm : Num)", "(pm : Num)", "(om : Num)", "(rm : \{bs})", "(bm : \{bs})",
                            ].map(tm)),
                            ih,
                          ),
                        )
                      }),
                      arw([]),
                      @int.asm_arith_tac,
                    ]),
                    seq([
                      rw([thm("sd_fast_step")]),
                      sd_witness(["(sym : Num)", "(w : Num)"]),
                      @tactics.repeat_tac(@tactics.conj_tac),
                      @tactics.first(
                        @list.List([
                          @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                          @logic.solve(@int.asm_arith_tac),
                          @logic.solve(
                            seq([
                              gen,
                              @tactics.first_assum(t => {
                                guard @basics.is_forall(@kernel.concl(t)) && @logic.show(@kernel.concl(t)).contains("decode_symbol") && @logic.show(@kernel.concl(t)).contains("ll") else { return @tactics.no_tac }
                                let h_nil = @simp.pure_rewrite_rule(ths([l("APPEND_NIL"), thm("decode_symbol")]))(@bool.spec(tm("(NIL : \{bs})"), t))
                                seq([
                                  rw([thm("decode_symbol")]),
                                  @tactics.match_mp_tac(
                                    @bool.ispecl(
                                      @list.List([
                                        tm("15"), tm("(c1 : \{bs})"), tm("(c2 : \{bs})"), tm("(z : \{bs})"),
                                        tm("(qm : Num)"), tm(ll), tm("1"), tm("0"), tm("(sym : Num)"), tm("(qm : Num)+(w : Num)"),
                                      ]),
                                      thm("sd_huff_search_prefix"),
                                    ),
                                  ),
                                  arw([h_nil]),
                                  @int.asm_arith_tac,
                                ])
                              }),
                            ]),
                          ),
                          seq([
                            @tactics.disj2_tac,
                            sd_witness(["(li : Num)", "(lk : Num)", "(mlen : Num)", "(di : Num)", "(d : Num)", "(dk : Num)", "(mdist : Num)"]),
                            @tactics.repeat_tac(@tactics.conj_tac),
                            @tactics.first(
                              @list.List([
                                @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                                @logic.solve(@int.asm_arith_tac),
                                @logic.solve(seq([sd_fact("dec_prefix_bits", ["(lk : Num)", "(c1 : \{bs})", "(c2 : \{bs})", "(qm : Num)+(w : Num)"], @int.asm_arith_tac), arw([])])),
                                @logic.solve(seq([sd_fact("dec_prefix_bits", ["(dk : Num)", "(c1 : \{bs})", "(c2 : \{bs})", "(qm : Num)+(w : Num)+(lk : Num)+(d : Num)"], @int.asm_arith_tac), arw([])])),
                                @logic.solve(
                                  seq([
                                    gen,
                                    @tactics.first_assum(t => {
                                      guard @basics.is_forall(@kernel.concl(t)) && @logic.show(@kernel.concl(t)).contains("decode_symbol") && @logic.show(@kernel.concl(t)).contains("dd") else { return @tactics.no_tac }
                                      let h_nil = @simp.pure_rewrite_rule(ths([l("APPEND_NIL"), thm("decode_symbol")]))(@bool.spec(tm("(NIL : \{bs})"), t))
                                      seq([
                                        rw([thm("decode_symbol")]),
                                        @tactics.match_mp_tac(
                                          @bool.ispecl(
                                            @list.List([
                                              tm("15"), tm("(c1 : \{bs})"), tm("(c2 : \{bs})"), tm("(z : \{bs})"),
                                              tm("(qm : Num)+(w : Num)+(lk : Num)"), tm(dd), tm("1"), tm("0"), tm("(di : Num)"), tm("(qm : Num)+(w : Num)+(lk : Num)+(d : Num)"),
                                            ]),
                                            thm("sd_huff_search_prefix"),
                                          ),
                                        ),
                                        arw([h_nil]),
                                        @int.asm_arith_tac,
                                      ])
                                    }),
                                  ]),
                                ),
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
  )
  sd_fast_heap_bundles()
}

///|
fn sd_fast_heap_bundles() -> Unit raise {
  let a = @arith.thm
  // Compact cell/buffer heap bundles for fast_loop (keeps star chains short).
  def(
    "sd_fl_cells_only",
    "sd_fl_cells_only((p : Word[32]),(c0 : Word[32]),(c4 : Word[32]),(c40 : Word[32]),(c44 : Word[32]),(c48 : Word[32]),(c52 : Word[32]),(c56 : Word[32]),(c60 : Word[32])) == " +
    "star(pts(val(p)+0,serialise_i32(c0)),star(pts(val(p)+4,serialise_i32(c4))," +
    "star(pts(val(p)+40,serialise_i32(c40)),star(pts(val(p)+44,serialise_i32(c44))," +
    "star(pts(val(p)+48,serialise_i32(c48)),star(pts(val(p)+52,serialise_i32(c52))," +
    "star(pts(val(p)+56,serialise_i32(c56)),pts(val(p)+60,serialise_i32(c60)))))))))",
  )
  def(
    "sd_fl_cells_tail",
    "sd_fl_cells_tail((p : Word[32]),(c40 : Word[32]),(c44 : Word[32]),(c48 : Word[32]),(c52 : Word[32]),(c56 : Word[32]),(c60 : Word[32])) == " +
    "star(pts(val(p)+40,serialise_i32(c40)),star(pts(val(p)+44,serialise_i32(c44))," +
    "star(pts(val(p)+48,serialise_i32(c48)),star(pts(val(p)+52,serialise_i32(c52))," +
    "star(pts(val(p)+56,serialise_i32(c56)),pts(val(p)+60,serialise_i32(c60)))))))",
  )
  let _ = lemma(
    "sd_fl_cells_04",
    "∀ p : Word[32], ∀ c0 : Word[32], ∀ c4 : Word[32], ∀ c40 : Word[32], ∀ c44 : Word[32], ∀ c48 : Word[32], ∀ c52 : Word[32], ∀ c56 : Word[32], ∀ c60 : Word[32], " +
    "sd_fl_cells_only(p,c0,c4,c40,c44,c48,c52,c56,c60) == star(pts(val(p)+0,serialise_i32(c0)),star(pts(val(p)+4,serialise_i32(c4)),sd_fl_cells_tail(p,c40,c44,c48,c52,c56,c60)))",
    rw([thm("sd_fl_cells_only"), thm("sd_fl_cells_tail")]),
  )
  def(
    "sd_ft_chk",
    "sd_ft_chk((p : Word[32]),(c68 : Word[32]),(c76 : Word[32]),(c108 : Word[32])) == " +
    "star(pts(val(word_add(p,word(68))),serialise_i32(c68)),star(pts(val(word_add(p,word(76))),serialise_i32(c76)),pts(val(word_add(p,word(108))),serialise_i32(c108))))",
  )
  def(
    "sd_ft_io",
    "sd_ft_io((p : Word[32]),(src : Word[32]),(i : Word[32]),(dst : Word[32]),(off : Word[32]),(input : \{bs}),(ring : \{bs}),(buf : \{bs})) == " +
    "star(pts(val(word_add(src,i)),input),star(pts(val(word_add(p,word(8192))),ring),pts(val(word_add(dst,off)),buf)))",
  )
  def(
    "sd_ft_rest",
    "sd_ft_rest((p : Word[32]),(src : Word[32]),(i : Word[32]),(dst : Word[32]),(off : Word[32])," +
    "(c40 : Word[32]),(c44 : Word[32]),(c48 : Word[32]),(c52 : Word[32]),(c56 : Word[32]),(c60 : Word[32])," +
    "(input : \{bs}),(llroot : \{bs}),(droot : \{bs}),(left : \{bs}),(right : \{bs}),(ring : \{bs}),(buf : \{bs})) == " +
    "star(sd_fl_cells_tail(p,c40,c44,c48,c52,c56,c60),star(pts(val(word_add(p,word(2048))),llroot)," +
    "star(pts(val(word_add(p,word(3072))),droot),star(pts(val(word_add(p,word(4096))),left)," +
    "star(pts(val(word_add(p,word(5120))),right),sd_ft_io(p,src,i,dst,off,input,ring,buf))))))",
  )
  let _ = lemma(
    "sd_ft_phase_swap",
    "∀ p : Word[32], ∀ src : Word[32], ∀ i : Word[32], ∀ dst : Word[32], ∀ off : Word[32], " +
    "∀ c0 : Word[32], ∀ c4 : Word[32], ∀ c40 : Word[32], ∀ c44 : Word[32], ∀ c48 : Word[32], ∀ c52 : Word[32], ∀ c56 : Word[32], ∀ c60 : Word[32], " +
    "∀ c68 : Word[32], ∀ c76 : Word[32], ∀ c108 : Word[32], " +
    "∀ input : \{bs}, ∀ llroot : \{bs}, ∀ droot : \{bs}, ∀ left : \{bs}, ∀ right : \{bs}, ∀ ring : \{bs}, ∀ buf : \{bs}, " +
    "∀ fp : \{rty}, ∀ gs : List[Value], ∀ ms : Num, " +
    "val(p)+40960 <= 4294967296 → " +
    "star(pts(val(word_add(p,word(0))),serialise_i32(c0)),star(pts(val(word_add(p,word(4))),serialise_i32(c4))," +
    "star(pts(val(word_add(p,word(68))),serialise_i32(c68)),star(pts(val(word_add(p,word(76))),serialise_i32(c76))," +
    "star(pts(val(word_add(p,word(108))),serialise_i32(c108)),star(sd_ft_rest(p,src,i,dst,off,c40,c44,c48,c52,c56,c60,input,llroot,droot,left,right,ring,buf),fp(gs,ms))))))) == " +
    "star(sd_fl_cells_only(p,c0,c4,c40,c44,c48,c52,c56,c60),star(sd_ft_chk(p,c68,c76,c108)," +
    "star(pts(val(word_add(p,word(2048))),llroot),star(pts(val(word_add(p,word(3072))),droot)," +
    "star(pts(val(word_add(p,word(4096))),left),star(pts(val(word_add(p,word(5120))),right)," +
    "star(sd_ft_io(p,src,i,dst,off,input,ring,buf),fp(gs,ms))))))))",
    seq([
      strip,
      @logic.have(
        "val(word_add((p : Word[32]),word(4))) == val(p)+4",
        seq([
          sd_fact(
            "val_add_nowrap",
            [word("p"), word("word(4)")],
            seq([rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]), @tactics.conv_tac(@calc_num.num_reduce_conv), @int.asm_arith_tac]),
          ),
          @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]))),
          @tactics.rule_assum_tac(t => @equal.conv_rule(@calc_num.num_reduce_conv, t)),
          @int.asm_arith_tac,
        ]),
      ),
      arw([thm("sd_ft_rest"), thm("sd_ft_chk"), thm("sd_fl_cells_04"), @words.thm("WORD_ADD_0"), @arith.thm("ADD_CLAUSES")] + sd_stars()),
    ]),
  )
  def(
    "sd_fl_bufs_only",
    "sd_fl_bufs_only((p : Word[32]),(src : Word[32]),(i : Word[32]),(dst : Word[32]),(off : Word[32]),(input : \{bs}),(llroot : \{bs}),(droot : \{bs}),(ring : \{bs}),(buf : \{bs})) == " +
    "star(pts(val(word_add(src,i)),input),star(pts(val(word_add(p,word(2048))),llroot)," +
    "star(pts(val(word_add(p,word(3072))),droot),star(pts(val(word_add(p,word(8192))),ring)," +
    "pts(val(word_add(dst,off)),buf)))))",
  )
  let _ = lemma(
    "sd_fl_mem_swap",
    "∀ p : Word[32], ∀ src : Word[32], ∀ i : Word[32], ∀ dst : Word[32], ∀ off : Word[32], " +
    "∀ input : \{bs}, ∀ llroot : \{bs}, ∀ droot : \{bs}, ∀ ring : \{bs}, ∀ buf : \{bs}, " +
    "∀ c0 : Word[32], ∀ c4 : Word[32], ∀ c40 : Word[32], ∀ c44 : Word[32], ∀ c48 : Word[32], ∀ c52 : Word[32], ∀ c56 : Word[32], ∀ c60 : Word[32], " +
    "∀ fp : \{rty}, ∀ gs : List[Value], ∀ ms : Num, " +
    "star(pts(val(word_add(src,i)),input),star(pts(val(word_add(p,word(2048))),llroot)," +
    "star(pts(val(word_add(p,word(3072))),droot),star(pts(val(word_add(p,word(8192))),ring)," +
    "star(pts(val(word_add(dst,off)),buf),star(sd_fl_cells_only(p,c0,c4,c40,c44,c48,c52,c56,c60),fp(gs,ms))))))) == " +
    "star(pts(val(p)+0,serialise_i32(c0)),star(pts(val(p)+4,serialise_i32(c4))," +
    "star(pts(val(p)+40,serialise_i32(c40)),star(pts(val(p)+44,serialise_i32(c44))," +
    "star(pts(val(p)+48,serialise_i32(c48)),star(pts(val(p)+52,serialise_i32(c52))," +
    "star(pts(val(p)+56,serialise_i32(c56)),star(pts(val(p)+60,serialise_i32(c60))," +
    "star(sd_fl_bufs_only(p,src,i,dst,off,input,llroot,droot,ring,buf),fp(gs,ms))))))))))",
    seq([
      gen,
      @logic.have(
        "star(sd_fl_bufs_only((p : Word[32]),(src : Word[32]),(i : Word[32]),(dst : Word[32]),(off : Word[32]),(input : \{bs}),(llroot : \{bs}),(droot : \{bs}),(ring : \{bs}),(buf : \{bs}))," +
        "star(sd_fl_cells_only(p,(c0 : Word[32]),(c4 : Word[32]),(c40 : Word[32]),(c44 : Word[32]),(c48 : Word[32]),(c52 : Word[32]),(c56 : Word[32]),(c60 : Word[32])),(fp : \{rty})((gs : List[Value]),(ms : Num)))) == " +
        "star(pts(val(word_add(src,i)),input),star(pts(val(word_add(p,word(2048))),llroot)," +
        "star(pts(val(word_add(p,word(3072))),droot),star(pts(val(word_add(p,word(8192))),ring)," +
        "star(pts(val(word_add(dst,off)),buf),star(sd_fl_cells_only(p,c0,c4,c40,c44,c48,c52,c56,c60),fp(gs,ms)))))))",
        rw([thm("sd_fl_bufs_only"), thm("star_assoc")]),
      ),
      @logic.have(
        "star(sd_fl_cells_only((p : Word[32]),(c0 : Word[32]),(c4 : Word[32]),(c40 : Word[32]),(c44 : Word[32]),(c48 : Word[32]),(c52 : Word[32]),(c56 : Word[32]),(c60 : Word[32]))," +
        "star(sd_fl_bufs_only(p,(src : Word[32]),(i : Word[32]),(dst : Word[32]),(off : Word[32]),(input : \{bs}),(llroot : \{bs}),(droot : \{bs}),(ring : \{bs}),(buf : \{bs})),(fp : \{rty})((gs : List[Value]),(ms : Num)))) == " +
        "star(pts(val(p)+0,serialise_i32(c0)),star(pts(val(p)+4,serialise_i32(c4))," +
        "star(pts(val(p)+40,serialise_i32(c40)),star(pts(val(p)+44,serialise_i32(c44))," +
        "star(pts(val(p)+48,serialise_i32(c48)),star(pts(val(p)+52,serialise_i32(c52))," +
        "star(pts(val(p)+56,serialise_i32(c56)),star(pts(val(p)+60,serialise_i32(c60))," +
        "star(sd_fl_bufs_only(p,src,i,dst,off,input,llroot,droot,ring,buf),fp(gs,ms))))))))))",
        rw([thm("sd_fl_cells_only"), thm("star_assoc")]),
      ),
      @tactics.pop_assum(rhs_eq => {
        @tactics.pop_assum(lhs_eq => {
          seq([
            @simp.pure_once_rewrite_tac(ths([@equal.sym(lhs_eq), @equal.sym(rhs_eq)])),
            @tactics.conv_tac(@equal.land_conv(@simp.pure_once_rewrite_conv(ths([thm("star_left_comm")])))),
            @tactics.refl_tac,
          ])
        })
      }),
    ]),
  )
  // Token-pass heap bundles for sd_token_fast_pass (keeps OutputPath star chains <= 6 factors).
  def(
    "sd_fl_cells_40_56",
    "sd_fl_cells_40_56((p : Word[32]),(c40 : Word[32]),(c44 : Word[32]),(c48 : Word[32]),(c52 : Word[32]),(c56 : Word[32])) == " +
    "star(pts(val(p)+40,serialise_i32(c40)),star(pts(val(p)+44,serialise_i32(c44))," +
    "star(pts(val(p)+48,serialise_i32(c48)),star(pts(val(p)+52,serialise_i32(c52))," +
    "pts(val(p)+56,serialise_i32(c56))))))",
  )
  def(
    "sd_tok_extra",
    "sd_tok_extra((p : Word[32]),(acc0 : Word[32]),(code0 : Word[32]),(last : Word[32]),(count0 : Word[32]),(dist0 : Word[32]),(base0 : Word[32]),(extra0 : Word[32])) == " +
    "star(pts(val(p)+64,serialise_i32(acc0)),star(pts(val(p)+72,serialise_i32(code0))," +
    "star(pts(val(word_add(p,word(16))),serialise_i32(last)),star(pts(val(word_add(p,word(80))),serialise_i32(count0))," +
    "star(pts(val(word_add(p,word(84))),serialise_i32(dist0)),star(pts(val(word_add(p,word(112))),serialise_i32(base0))," +
    "pts(val(word_add(p,word(116))),serialise_i32(extra0))))))))",
  )
  def(
    "sd_ft_tok_rest",
    "sd_ft_tok_rest((p : Word[32]),(src : Word[32]),(i : Word[32]),(dst : Word[32]),(off : Word[32])," +
    "(c40 : Word[32]),(win0 : Word[32]),(hold0 : Word[32]),(bits0 : Word[32]),(hist0 : Word[32])," +
    "(got0 : Word[32]),(depth0 : Word[32]),(acc0 : Word[32]),(code0 : Word[32]),(last : Word[32])," +
    "(count0 : Word[32]),(dist0 : Word[32]),(base0 : Word[32]),(extra0 : Word[32])," +
    "(input : \{bs}),(llroot : \{bs}),(droot : \{bs}),(left : \{bs}),(right : \{bs}),(ring : \{bs}),(buf : \{bs})) == " +
    "star(sd_fl_cells_40_56(p,c40,win0,hold0,bits0,hist0)," +
    "star(pts(val(word_add(p,word(68))),serialise_i32(got0))," +
    "star(pts(val(word_add(p,word(76))),serialise_i32(depth0))," +
    "star(sd_tok_extra(p,acc0,code0,last,count0,dist0,base0,extra0)," +
    "star(pts(val(word_add(p,word(2048))),llroot)," +
    "star(pts(val(word_add(p,word(3072))),droot)," +
    "star(pts(val(word_add(p,word(4096))),left)," +
    "star(pts(val(word_add(p,word(5120))),right)," +
    "sd_ft_io(p,src,i,dst,off,input,ring,buf)))))))))",
  )
  let _ = lemma(
    "sd_ft_tok_to_fast",
    "∀ p : Word[32], ∀ src : Word[32], ∀ i : Word[32], ∀ dst : Word[32], ∀ off : Word[32], " +
    "∀ used0 : Word[32], ∀ c4 : Word[32], ∀ c40 : Word[32], ∀ win0 : Word[32], ∀ hold0 : Word[32], ∀ bits0 : Word[32], ∀ hist0 : Word[32], ∀ c60 : Word[32], " +
    "∀ got0 : Word[32], ∀ depth0 : Word[32], ∀ sub : Word[32], " +
    "∀ acc0 : Word[32], ∀ code0 : Word[32], ∀ last : Word[32], ∀ count0 : Word[32], ∀ dist0 : Word[32], ∀ base0 : Word[32], ∀ extra0 : Word[32], " +
    "∀ input : \{bs}, ∀ llroot : \{bs}, ∀ droot : \{bs}, ∀ left : \{bs}, ∀ right : \{bs}, ∀ ring : \{bs}, ∀ buf : \{bs}, " +
    "∀ fp : \{rty}, ∀ gs : List[Value], ∀ ms : Num, " +
    "val(p)+40960 <= 4294967296 → " +
    "star(pts(val(word_add(p,word(0))),serialise_i32(used0)),star(pts(val(word_add(p,word(4))),serialise_i32(c4))," +
    "star(pts(val(word_add(p,word(60))),serialise_i32(c60)),star(pts(val(word_add(p,word(108))),serialise_i32(sub))," +
    "star(sd_ft_tok_rest(p,src,i,dst,off,c40,win0,hold0,bits0,hist0,got0,depth0,acc0,code0,last,count0,dist0,base0,extra0,input,llroot,droot,left,right,ring,buf),fp(gs,ms)))))) == " +
    "star(pts(val(word_add(p,word(0))),serialise_i32(used0)),star(pts(val(word_add(p,word(4))),serialise_i32(c4))," +
    "star(pts(val(word_add(p,word(68))),serialise_i32(got0)),star(pts(val(word_add(p,word(76))),serialise_i32(depth0))," +
    "star(pts(val(word_add(p,word(108))),serialise_i32(sub)),star(sd_ft_rest(p,src,i,dst,off,c40,win0,hold0,bits0,hist0,c60,input,llroot,droot,left,right,ring,buf)," +
    "star(sd_tok_extra(p,acc0,code0,last,count0,dist0,base0,extra0),fp(gs,ms))))))))",
    seq([
      strip,
      @logic.have(
        "val(word_add((p : Word[32]),word(60))) == val(p)+60",
        seq([
          sd_fact("val_add_nowrap", [word("p"), word("word(60)")], seq([rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]), @tactics.conv_tac(@calc_num.num_reduce_conv), @int.asm_arith_tac])),
          @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]))),
          @tactics.rule_assum_tac(t => @equal.conv_rule(@calc_num.num_reduce_conv, t)),
          @int.asm_arith_tac,
        ]),
      ),
      @logic.have(
        "sd_fl_cells_tail((p : Word[32]),(c40 : Word[32]),(win0 : Word[32]),(hold0 : Word[32]),(bits0 : Word[32]),(hist0 : Word[32]),(c60 : Word[32])) == " +
        "star(sd_fl_cells_40_56(p,c40,win0,hold0,bits0,hist0),pts(val(p)+60,serialise_i32(c60)))",
        rw([thm("sd_fl_cells_tail"), thm("sd_fl_cells_40_56"), thm("star_assoc")]),
      ),
      arw([thm("sd_ft_tok_rest"), thm("sd_ft_rest")] + sd_stars()),
    ]),
  )
  def(
    "sd_tok_keep_fast",
    "sd_tok_keep_fast((p : Word[32]),(dst : Word[32]),(off : Word[32]),(c4 : Word[32]),(c40 : Word[32]),(c60 : Word[32]),(llroot : \{bs}),(droot : \{bs}),(ring : \{bs}),(buf : \{bs})) == " +
    "star(pts(val(word_add(p,word(4))),serialise_i32(c4)),star(pts(val(p)+40,serialise_i32(c40))," +
    "star(pts(val(p)+60,serialise_i32(c60)),star(pts(val(word_add(p,word(2048))),llroot)," +
    "star(pts(val(word_add(p,word(3072))),droot),star(pts(val(word_add(p,word(8192))),ring)," +
    "pts(val(word_add(dst,off)),buf)))))))",
  )
  let _ = lemma(
    "sd_ft_tok_to_slow",
    "∀ p : Word[32], ∀ src : Word[32], ∀ i : Word[32], ∀ dst : Word[32], ∀ off : Word[32], " +
    "∀ used0 : Word[32], ∀ c4 : Word[32], ∀ c40 : Word[32], ∀ win0 : Word[32], ∀ hold0 : Word[32], ∀ bits0 : Word[32], ∀ hist0 : Word[32], ∀ c60 : Word[32], " +
    "∀ got0 : Word[32], ∀ depth0 : Word[32], ∀ sub : Word[32], " +
    "∀ acc0 : Word[32], ∀ code0 : Word[32], ∀ last : Word[32], ∀ count0 : Word[32], ∀ dist0 : Word[32], ∀ base0 : Word[32], ∀ extra0 : Word[32], " +
    "∀ input : \{bs}, ∀ llroot : \{bs}, ∀ droot : \{bs}, ∀ left : \{bs}, ∀ right : \{bs}, ∀ ring : \{bs}, ∀ buf : \{bs}, " +
    "∀ fp : \{rty}, ∀ gs : List[Value], ∀ ms : Num, " +
    "val(p)+40960 <= 4294967296 → " +
    "star(pts(val(word_add(p,word(0))),serialise_i32(used0)),star(pts(val(word_add(p,word(4))),serialise_i32(c4))," +
    "star(pts(val(word_add(p,word(68))),serialise_i32(got0)),star(pts(val(word_add(p,word(76))),serialise_i32(depth0))," +
    "star(pts(val(word_add(p,word(108))),serialise_i32(sub)),star(sd_ft_rest(p,src,i,dst,off,c40,win0,hold0,bits0,hist0,c60,input,llroot,droot,left,right,ring,buf)," +
    "star(sd_tok_extra(p,acc0,code0,last,count0,dist0,base0,extra0),fp(gs,ms)))))))) == " +
    "star(pts(val(p)+0,serialise_i32(used0)),star(pts(val(p)+48,serialise_i32(hold0))," +
    "star(pts(val(p)+52,serialise_i32(bits0)),star(pts(val(p)+64,serialise_i32(acc0))," +
    "star(pts(val(p)+68,serialise_i32(got0)),star(pts(val(p)+72,serialise_i32(code0))," +
    "star(pts(val(p)+76,serialise_i32(depth0)),star(pts(val(word_add(p,word(16))),serialise_i32(last))," +
    "star(pts(val(word_add(p,word(56))),serialise_i32(hist0)),star(pts(val(word_add(p,word(80))),serialise_i32(count0))," +
    "star(pts(val(word_add(p,word(84))),serialise_i32(dist0)),star(pts(val(word_add(p,word(108))),serialise_i32(sub))," +
    "star(pts(val(word_add(p,word(112))),serialise_i32(base0)),star(pts(val(word_add(p,word(116))),serialise_i32(extra0))," +
    "star(pts(val(word_add(p,word(44))),serialise_i32(win0)),star(pts(val(word_add(src,i)),input)," +
    "star(pts(val(word_add(p,word(4096))),left),star(pts(val(word_add(p,word(5120))),right)," +
    "star(sd_tok_keep_fast(p,dst,off,c4,c40,c60,llroot,droot,ring,buf),fp(gs,ms))))))))))))))))))))",
    seq([
      strip,
      seq(
        [44, 56, 68, 76].map(k =>
          @logic.have(
            "val(word_add((p : Word[32]),word(\{k}))) == val(p)+\{k}",
            seq([
              sd_fact("val_add_nowrap", [word("p"), word("word(\{k})")], seq([rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]), @tactics.conv_tac(@calc_num.num_reduce_conv), @int.asm_arith_tac])),
              @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]))),
              @tactics.rule_assum_tac(t => @equal.conv_rule(@calc_num.num_reduce_conv, t)),
              @int.asm_arith_tac,
            ]),
          ),
        ),
      ),
      @logic.have(
        "sd_ft_rest((p : Word[32]),(src : Word[32]),(i : Word[32]),(dst : Word[32]),(off : Word[32])," +
        "(c40 : Word[32]),(win0 : Word[32]),(hold0 : Word[32]),(bits0 : Word[32]),(hist0 : Word[32]),(c60 : Word[32])," +
        "(input : \{bs}),(llroot : \{bs}),(droot : \{bs}),(left : \{bs}),(right : \{bs}),(ring : \{bs}),(buf : \{bs})) == " +
        "star(pts(val(p)+44,serialise_i32(win0)),star(pts(val(p)+48,serialise_i32(hold0))," +
        "star(pts(val(p)+52,serialise_i32(bits0)),star(pts(val(p)+56,serialise_i32(hist0))," +
        "star(pts(val(word_add(src,i)),input),star(pts(val(word_add(p,word(4096))),left)," +
        "star(pts(val(word_add(p,word(5120))),right)," +
        "star(pts(val(p)+40,serialise_i32(c40)),star(pts(val(p)+60,serialise_i32(c60))," +
        "star(pts(val(word_add(p,word(2048))),llroot),star(pts(val(word_add(p,word(3072))),droot)," +
        "star(pts(val(word_add(p,word(8192))),ring),pts(val(word_add(dst,off)),buf)))))))))))))",
        rw([thm("sd_ft_rest"), thm("sd_fl_cells_tail"), thm("sd_ft_io")] + sd_stars()),
      ),
      arw([thm("sd_tok_extra"), thm("sd_tok_keep_fast"), @words.thm("WORD_ADD_0"), a("ADD_CLAUSES")] + sd_stars()),
    ]),
  )
  def(
    "sd_ft_tok_guard",
    "sd_ft_tok_guard((p : Word[32]),(src : Word[32]),(i : Word[32]),(n : Word[32]),(dst : Word[32]),(off : Word[32]),(cap : Word[32])," +
    "(used0 : Word[32]),(c4 : Word[32]),(win0 : Word[32]),(hold0 : Word[32]),(bits0 : Word[32]),(hist0 : Word[32]),(c60 : Word[32])," +
    "(got0 : Word[32]),(depth0 : Word[32]),(sub : Word[32])," +
    "(base : \{bs}),(input : \{bs}),(buf : \{bs}),(llroot : \{bs}),(droot : \{bs}),(left : \{bs}),(right : \{bs}),(ring : \{bs})," +
    "(ll : \{sd_ns}),(dd : \{sd_ns}),(q0 : Num)) == (" +
    "val(used0) <= val(n) && val(c4) <= val(cap) && " +
    "val(bits0) < 8 && val(hist0) <= 32768 && val(c60) < 32768 && val(win0) <= 32768 && " +
    "LENGTH(input) == val(n) && LENGTH(buf) == val(cap) && " +
    "LENGTH(llroot) == 1024 && LENGTH(droot) == 128 && " +
    "LENGTH(left) == 768 && LENGTH(right) == 256 && LENGTH(ring) == 32768 && " +
    "val(p)+40960 <= 4294967296 && val(src)+val(i)+val(n) <= 4294967296 && " +
    "val(dst)+val(off)+val(cap) <= 4294967296 && " +
    "LENGTH(ll) <= 288 && LENGTH(dd) <= 32 && " +
    "sd_alphabet(ll,15) && sd_alphabet(dd,15) && " +
    "sd_canonical(left,0,ll,15) && sd_canonical(right,0,dd,15) && " +
    "((sub == word(0) && got0 == word(0) && depth0 == word(0)) → q0+val(bits0) == 8*(LENGTH(base)+val(used0)) && " +
    "val(hold0) == le_bits(APPEND(base,input),q0,val(bits0))))",
  )
}

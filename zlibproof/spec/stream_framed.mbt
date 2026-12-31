// Pure HOL framing composition, window-parameterized streaming raw traces,
// byte-prefix shift invariance for RFC 1951/1950/1952, and multi-member
// concatenated gzip composition.

///|
fn shift_state_def() -> Unit raise {
  lift_shift_zstate()
  let _ = lemma_q(
    "shift_zstate_fields",
    q(
      (
        #|∀ k : Num, ∀ p : Num, ∀ h : List[Word[8]], ∀ ph : Phase,
        #|  shift_zstate(k, ZState(p, h, ph)) == ZState(k + p, h, ph) &&
        #|    cursor(shift_zstate(k, ZState(p, h, ph))) == k + p &&
        #|    history(shift_zstate(k, ZState(p, h, ph))) == h &&
        #|    zphase(shift_zstate(k, ZState(p, h, ph))) == ph
      ),
    ),
    rw(["shift_zstate", "cursor", "history", "zphase"].map(thm)),
  )
  let _ = lemma_q(
    "shift_zstate_zero",
    q("∀ s : ZState, shift_zstate(0, s) == s"),
    seq([
      gz_gen,
      @quote.with_inst(@ind_types.cases("zState"), [q("s")], t0 => {
        @tactics.struct_cases_tac(t0)
      }),
      rw(
        ["shift_zstate", "cursor", "history", "zphase"].map(thm) +
        [@arith.thm("ADD_CLAUSES")],
      ),
    ]),
  )
  lift_shift_result()
  let _ = lemma_q(
    "finish_flate_shift",
    q(
      (
        #|∀ r : DecodeResult, ∀ m : Num,
        #|  finish_flate(shift_result(r, 8 * m)) == shift_result(finish_flate(r), m)
      ),
    ),
    seq([
      gz_gen,
      @quote.with_inst(@ind_types.cases("decodeResult"), [q("r")], t0 => {
        @tactics.struct_cases_tac(t0)
      }),
      rw(["finish_flate", "shift_result"].map(thm) + result_rules()),
      mp_at(thm("align_byte_bounds"), [q("a1")]),
      mp_at(thm("align_byte_bounds"), [q("8 * m + a1")]),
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
  let _ = lemma_q(
    "dec_shift_byte",
    q(
      (
        #|∀ pre : List[Word[8]], ∀ body : List[Word[8]], ∀ i : Num,
        #|  EL(LENGTH(pre) + i, APPEND(pre, body)) == EL(i, body)
      ),
    ),
    seq([
      gz_gen,
      have_q(
        q(
          "!(LENGTH(pre) + i < LENGTH(pre)) && LENGTH(pre) + i - LENGTH(pre) == i",
        ),
        @int.arith_tac,
      ),
      @logic.split_conjs(),
      arw([l("EL_APPEND")]),
    ]),
  )
  let div8 = lemma_q(
    "dec_div8_shift",
    q(
      (
        #|∀ m : Num, ∀ p : Num,
        #|  DIV(8 * m + p, 8) == m + DIV(p, 8) && MOD(8 * m + p, 8) == MOD(p, 8)
      ),
    ),
    seq([
      gz_gen,
      mp_at(a("DIVISION"), [q("p"), q("8")]),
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
                  exists_q(q("MOD(p, 8)")),
                  @int.asm_arith_tac,
                ]),
                seq([
                  @tactics.match_mp_tac(a("MOD_UNIQ")),
                  exists_q(q("m + DIV(p, 8)")),
                  @int.asm_arith_tac,
                ]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma_q(
    "dec_shift_bit",
    q(
      (
        #|∀ pre : List[Word[8]], ∀ body : List[Word[8]], ∀ p : Num,
        #|  stream_bit(APPEND(pre, body), 8 * LENGTH(pre) + p) == stream_bit(body, p)
      ),
    ),
    rw([thm("stream_bit"), div8, thm("dec_shift_byte")]),
  )
  let _ = lemma_q(
    "dec_shift_in_bits",
    q(
      (
        #|∀ pre : List[Word[8]], ∀ body : List[Word[8]], ∀ p : Num, ∀ n : Num,
        #|  in_bits(APPEND(pre, body), 8 * LENGTH(pre) + p, n) == in_bits(body, p, n)
      ),
    ),
    seq([gz_gen, rw([thm("in_bits"), l("LENGTH_APPEND")]), @int.arith_tac]),
  )
  let _ = lemma_q(
    "dec_shift_bits",
    q(
      (
        #|∀ n : Num, ∀ pre : List[Word[8]], ∀ body : List[Word[8]], ∀ p : Num,
        #|  le_bits(APPEND(pre, body), 8 * LENGTH(pre) + p, n) == le_bits(body, p, n)
      ),
    ),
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
  let _ = lemma_q(
    "dec_shift_align",
    q(
      "∀ m : Num, ∀ p : Num, align_byte(8 * m + p) == 8 * m + align_byte(p)",
    ),
    seq([
      gz_gen,
      rw([thm("align_byte"), @equal.gsym(a("ADD_ASSOC")), div8]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma_q(
    "dec_shift_stored",
    q(
      (
        #|∀ n : Num, ∀ pre : List[Word[8]], ∀ body : List[Word[8]], ∀ i : Num,
        #|∀ h : List[Word[8]],
        #|  stored_bytes(n, APPEND(pre, body), LENGTH(pre) + i, h) ==
        #|    stored_bytes(n, body, i, h)
      ),
    ),
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([thm("stored_bytes")]),
        seq([
          gz_gen,
          rw([
            thm("stored_bytes"),
            thm("dec_shift_byte"),
            @equal.gsym(a("ADD_ASSOC")),
          ]),
          arw([]),
        ]),
      ]),
    ),
  )
  let _ = lemma_q(
    "dec_shift_huff",
    q(
      (
        #|∀ rem : Num, ∀ pre : List[Word[8]], ∀ body : List[Word[8]], ∀ p : Num,
        #|∀ lens : List[Num], ∀ w : Num, ∀ acc : Num,
        #|  huff_search(rem, APPEND(pre, body), 8 * LENGTH(pre) + p, lens, w, acc) ==
        #|    (FST(huff_search(rem, body, p, lens, w, acc)),
        #|    if SND(huff_search(rem, body, p, lens, w, acc)) ==
        #|    0 { 0 } else { 8 * LENGTH(pre) + SND(huff_search(rem, body, p, lens, w, acc)) })
      ),
    ),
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
          @tactics.try_tac(
            @logic.solve(rw([@pair.thm("FST"), @pair.thm("SND")])),
          ),
          @class.cond_cases_tac,
          @tactics.try_tac(
            @logic.solve(
              seq([
                rw([@pair.thm("FST"), @pair.thm("SND")]),
                have_q(q("!(p + 1 == 0)"), @int.arith_tac),
                arw([a("ADD_ASSOC")]),
              ]),
            ),
          ),
          arw([a("ADD_ASSOC")]),
        ]),
      ]),
    ),
  )
  let _ = lemma_q(
    "dec_shift_symbol",
    q(
      (
        #|∀ pre : List[Word[8]], ∀ body : List[Word[8]], ∀ p : Num, ∀ lens : List[Num],
        #|∀ cap : Num,
        #|  decode_symbol(APPEND(pre, body), 8 * LENGTH(pre) + p, lens, cap) ==
        #|    (FST(decode_symbol(body, p, lens, cap)),
        #|    if SND(decode_symbol(body, p, lens, cap)) ==
        #|    0 { 0 } else { 8 * LENGTH(pre) + SND(decode_symbol(body, p, lens, cap)) })
      ),
    ),
    rw([thm("decode_symbol"), thm("dec_shift_huff")]),
  )
  let add_r = arith_q(
    q("∀ x : Num, ∀ y : Num, ∀ z : Num, (x + y) + z == x + (y + z)"),
  )
  let _ = lemma_q(
    "dec_shift_cl_width",
    q(
      (
        #|∀ ord : List[Num], ∀ pre : List[Word[8]], ∀ body : List[Word[8]], ∀ p : Num,
        #|∀ n : Num, ∀ sym : Num,
        #|  cl_width(ord, APPEND(pre, body), 8 * LENGTH(pre) + p, n, sym) ==
        #|    cl_width(ord, body, p, n, sym)
      ),
    ),
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        rw([thm("cl_width")]),
        seq([gz_gen, arw([thm("cl_width"), thm("dec_shift_bits"), add_r])]),
      ]),
    ),
  )
  let _ = lemma_q(
    "dec_shift_cl_lengths",
    q(
      (
        #|∀ pre : List[Word[8]], ∀ body : List[Word[8]], ∀ p : Num, ∀ n : Num,
        #|  cl_lengths(APPEND(pre, body), 8 * LENGTH(pre) + p, n) == cl_lengths(body, p, n)
      ),
    ),
    rw([thm("cl_lengths"), thm("dec_shift_cl_width")]),
  )
  let _ = lemma_q(
    "dec_shift_run",
    q(
      (
        #|∀ pre : List[Word[8]], ∀ body : List[Word[8]], ∀ lens : List[Num],
        #|  ∀ tok : (Num, Num), read_run(APPEND(pre, body), lens,
        #|    (FST(tok), if SND(tok) == 0 { 0 } else { 8 * LENGTH(pre) + SND(tok) })) ==
        #|    ((r : (Num, Num, Num)) =>
        #|    (if FST(r) ==
        #|    0 { 0 } else { 8 * LENGTH(pre) + FST(r) }, FST(SND(r)),
        #|    SND(SND(r))))(read_run(body, lens, tok))
      ),
    ),
    seq([
      gz_gen,
      cases_q(q("SND((tok : (Num, Num))) == 0")),
      arw([
        thm("read_run"),
        thm("length_run"),
        @pair.thm("FST"),
        @pair.thm("SND"),
      ]),
      @logic.beta_goal(),
      @tactics.try_tac(@logic.solve(rw([@pair.thm("FST"), @pair.thm("SND")]))),
      have_q(
        q(
          (
            #|!(8 * LENGTH(pre) + SND((tok : (Num, Num))) == 0) && !(SND(tok) + 2 == 0) &&
            #|  !(SND(tok) + 3 == 0) && !(SND(tok) + 7 == 0)
          ),
        ),
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      arw([thm("dec_shift_in_bits"), thm("dec_shift_bits"), add_r]),
      @tactics.repeat_tac(
        seq([
          @class.cond_cases_tac,
          arw([@pair.thm("FST"), @pair.thm("SND"), add_r]),
        ]),
      ),
    ]),
  )
  let _ = lemma_q(
    "dec_run_pos",
    q(
      (
        #|∀ body : List[Word[8]], ∀ lens : List[Num],
        #|  ∀ tok : (Num, Num), !(FST(SND(read_run(body, lens, tok))) == 0) →
        #|    0 < FST(read_run(body, lens, tok))
      ),
    ),
    seq([
      gz_gen,
      rw([thm("read_run"), thm("length_run")]),
      @tactics.repeat_tac(
        seq([@class.cond_cases_tac, arw([@pair.thm("FST"), @pair.thm("SND")])]),
      ),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma_q(
    "dec_shift_expand",
    q(
      (
        #|∀ rem : Num, ∀ target : Num, ∀ tree : List[Num], ∀ pre : List[Word[8]],
        #|∀ body : List[Word[8]], ∀ p : Num, ∀ lens : List[Num],
        #|  0 < p →
        #|  expand(rem, target, tree, APPEND(pre, body), 8 * LENGTH(pre) + p, lens) ==
        #|    (if FST(expand(rem, target, tree, body, p, lens)) ==
        #|    0 { 0 } else { 8 * LENGTH(pre) +
        #|    FST(expand(rem, target, tree, body, p, lens)) },
        #|    SND(expand(rem, target, tree, body, p, lens)))
      ),
    ),
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([
          gz_strip,
          rw([thm("expand")]),
          @class.cond_cases_tac,
          arw([@pair.thm("FST"), @pair.thm("SND")]),
          have_q(q("!(p == 0)"), @int.asm_arith_tac),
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
                have_q(q("!(p == 0)"), @int.asm_arith_tac),
                arw([@pair.thm("FST"), @pair.thm("SND")]),
              ]),
            ),
          ),
          @class.cond_cases_tac,
          @tactics.try_tac(
            @logic.solve(rw([@pair.thm("FST"), @pair.thm("SND")])),
          ),
          have_q(
            q("0 < FST(read_run(body, lens, decode_symbol(body, p, tree, 7)))"),
            seq([@tactics.match_mp_tac(thm("dec_run_pos")), @int.asm_arith_tac]),
          ),
          have_q(
            q(
              "!(FST(read_run(body, lens, decode_symbol(body, p, tree, 7))) == 0)",
            ),
            @int.asm_arith_tac,
          ),
          @tactics.first_assum(u => {
            if @basics.is_forall(@kernel.concl(u)) {
              mp_at(u, [
                q("target"),
                q("tree"),
                q("pre"),
                q("body"),
                q("FST(read_run(body, lens, decode_symbol(body, p, tree, 7)))"),
                q(
                  (
                    #|APPEND(lens,
                    #|  REPLICATE(FST(SND(read_run(body, lens, decode_symbol(body, p, tree, 7)))),
                    #|  SND(SND(read_run(body, lens, decode_symbol(body, p, tree, 7))))))
                  ),
                ),
              ])
            } else {
              @tactics.no_tac
            }
          }),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([arw([]), @tactics.disch_then(t => arw([t]))]),
          ),
        ]),
      ]),
    ),
  )
  // For commands, any cursor > 0 shifts by 8*LENGTH(pre); bad_command stays bad_command.
  lift_shift_cmd()
  // Split command shift into modular 5-line helpers to keep terms small.
  let _ = lemma_q(
    "dec_shift_stored_cmd",
    q(
      (
        #|∀ pre : List[Word[8]], ∀ body : List[Word[8]], ∀ q : Num, ∀ h : List[Word[8]],
        #|∀ last : Bool, ∀ n : Num,
        #|  stored_command(APPEND(pre, body), 8 * LENGTH(pre) + q, h, last, n) ==
        #|    shift_cmd(8 * LENGTH(pre), stored_command(body, q, h, last, n))
      ),
    ),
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
      have_q(q("!(q + (32 + 8 * n) == 0)"), @int.arith_tac),
      arw([add_r]),
    ]),
  )
  let _ = lemma_q(
    "dec_shift_dyn_header",
    q(
      (
        #|∀ pre : List[Word[8]], ∀ body : List[Word[8]], ∀ p : Num, ∀ ncl : Num,
        #|  dynamic_header(APPEND(pre, body), 8 * LENGTH(pre) + p, ncl) ==
        #|    ((t : (Num, List[Num], List[Num])) =>
        #|    (if FST(t) ==
        #|    0 { 0 } else { 8 * LENGTH(pre) + FST(t) }, SND(t)))(dynamic_header(body, p,
        #|    ncl))
      ),
    ),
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
      have_q(q("0 < p + (14 + 3 * ncl)"), @int.arith_tac),
      mp_at(thm("dec_shift_expand"), [
        q("257 + (le_bits(body, p, 5) + (1 + le_bits(body, p + 5, 5)))"),
        q("257 + (le_bits(body, p, 5) + (1 + le_bits(body, p + 5, 5)))"),
        q("cl_lengths(body, p + 14, ncl)"),
        q("pre"),
        q("body"),
        q("p + (14 + 3 * ncl)"),
        q("(NIL : List[Num])"),
      ]),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          arw([]),
          @tactics.disch_then(t => {
            seq([
              rw([t, @pair.thm("FST"), @pair.thm("SND")]),
              cases_q(
                q(
                  (
                    #|FST(expand(257 + (le_bits(body, p, 5) + (1 + le_bits(body, p + 5, 5))),
                    #|  257 + (le_bits(body, p, 5) + (1 + le_bits(body, p + 5, 5))),
                    #|  cl_lengths(body, p + 14, ncl), body, p + (14 + 3 * ncl), NIL)) == 0
                  ),
                ),
              ),
              arw([@pair.thm("FST"), @pair.thm("SND")]),
              have_q(
                q(
                  (
                    #|!(8 * LENGTH(pre) + FST(expand(257 +
                    #|  (le_bits(body, p, 5) + (1 + le_bits(body, p + 5, 5))),
                    #|  257 + (le_bits(body, p, 5) + (1 + le_bits(body, p + 5, 5))),
                    #|  cl_lengths(body, p + 14, ncl), body, p + (14 + 3 * ncl), NIL)) == 0)
                  ),
                ),
                @int.asm_arith_tac,
              ),
              arw([@pair.thm("FST"), @pair.thm("SND")]),
            ])
          }),
        ]),
      ),
    ]),
  )
  let _ = lemma_q(
    "dec_shift_dyn_cmd",
    q(
      (
        #|∀ pre : List[Word[8]], ∀ h : List[Word[8]], ∀ last : Bool,
        #|  ∀ t : (Num, List[Num], List[Num]),
        #|    dynamic_command(h, last,
        #|    (if FST(t) == 0 { 0 } else { 8 * LENGTH(pre) + FST(t) }, SND(t))) ==
        #|    shift_cmd(8 * LENGTH(pre), dynamic_command(h, last, t))
      ),
    ),
    seq([
      gz_gen,
      cases_q(q("FST((t : (Num, List[Num], List[Num]))) == 0")),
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
      have_q(
        q("!(8 * LENGTH(pre) + FST((t : (Num, List[Num], List[Num]))) == 0)"),
        @int.asm_arith_tac,
      ),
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
  let _ = lemma_q(
    "dec_shift_dist_cmd",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ win : Num, ∀ pre : List[Word[8]],
        #|∀ body : List[Word[8]], ∀ h : List[Word[8]], ∀ ph : Phase, ∀ n : Num,
        #|  ∀ tok : (Num, Num), distance_command(seed, win, APPEND(pre, body), h, ph, n,
        #|    (FST(tok), if SND(tok) == 0 { 0 } else { 8 * LENGTH(pre) + SND(tok) })) ==
        #|    shift_cmd(8 * LENGTH(pre), distance_command(seed, win, body, h, ph, n, tok))
      ),
    ),
    seq([
      gz_gen,
      cases_q(q("SND((tok : (Num, Num))) == 0")),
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
      have_q(
        q(
          (
            #|!(8 * LENGTH(pre) + SND((tok : (Num, Num))) == 0) &&
            #|  !(SND(tok) + EL(FST(tok), dist_extra) == 0)
          ),
        ),
        @int.asm_arith_tac,
      ),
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
  let _ = lemma_q(
    "dec_shift_len_cmd",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ win : Num, ∀ pre : List[Word[8]],
        #|∀ body : List[Word[8]], ∀ q : Num, ∀ h : List[Word[8]], ∀ ph : Phase,
        #|∀ dlens : List[Num], ∀ i : Num,
        #|  length_command(seed, win, APPEND(pre, body), 8 * LENGTH(pre) + q, h, ph, dlens,
        #|    i) == shift_cmd(8 * LENGTH(pre),
        #|    length_command(seed, win, body, q, h, ph, dlens, i))
      ),
    ),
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
  let _ = lemma_q(
    "dec_shift_command",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ win : Num, ∀ pre : List[Word[8]],
        #|∀ body : List[Word[8]], ∀ p : Num, ∀ h : List[Word[8]], ∀ ph : Phase,
        #|  seed_command(seed, win, APPEND(pre, body), ZState(8 * LENGTH(pre) + p, h, ph)) ==
        #|    shift_cmd(8 * LENGTH(pre), seed_command(seed, win, body, ZState(p, h, ph)))
      ),
    ),
    seq([
      gz_gen,
      @tactics.thenl(
        @quote.with_inst(@ind_types.cases("phase"), [q("ph")], t0 => {
          @tactics.struct_cases_tac(t0)
        }),
        @list.List([
          // Header case
          seq([
            have_q(q("!(p + 3 == 0)"), @int.arith_tac),
            rw(
              [
                "seed_command", "zphase", "cursor", "history", "phase_command", "dec_shift_in_bits",
                "dec_shift_bit", "dec_shift_bits", "block_command", "dec_shift_align",
                "dec_shift_stored_cmd", "dec_shift_dyn_header",
              ].map(thm) +
              [add_r],
            ),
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
            rw(
              [
                "seed_command", "zphase", "cursor", "history", "phase_command", "dec_shift_symbol",
              ].map(thm),
            ),
            @tactics.thenl(
              cases_q(q("SND(decode_symbol(body, p, a1, 15)) == 0")),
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
                  have_q(
                    q(
                      "!(8 * LENGTH(pre) + SND(decode_symbol(body, p, a1, 15)) == 0)",
                    ),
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
  let _ = lemma_q(
    "dec_shift_walk",
    q(
      (
        #|∀ rem : Num, ∀ seed : List[Word[8]], ∀ limit : Option[Num], ∀ win : Num,
        #|∀ pre : List[Word[8]], ∀ body : List[Word[8]], ∀ s : ZState,
        #|  seed_walk(rem, seed, limit, win, APPEND(pre, body),
        #|    shift_zstate(8 * LENGTH(pre), s)) ==
        #|    shift_result(seed_walk(rem, seed, limit, win, body, s), 8 * LENGTH(pre))
      ),
    ),
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([thm("seed_walk"), thm("shift_result")]),
        seq([
          gz_gen,
          @quote.with_inst(@ind_types.cases("zState"), [q("s")], t0 => {
            @tactics.struct_cases_tac(t0)
          }),
          rw(
            [
              "seed_walk", "seed_step", "shift_zstate_fields", "dec_shift_command",
              "shift_cmd",
            ].map(thm),
          ),
          @logic.beta_goal(),
          @tactics.thenl(
            cases_q(
              q(
                "cursor(SND(seed_command(seed, win, body, ZState(a0, a1, a2)))) == 0",
              ),
            ),
            @list.List([
              seq([
                have_q(
                  q("!(8 * LENGTH(pre) + a0 < 0) && !(a0 < 0)"),
                  @int.arith_tac,
                ),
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
                have_q(
                  q(
                    (
                      #|(8 * LENGTH(pre) + a0 < 8 * LENGTH(pre) +
                      #|  cursor(SND(seed_command(seed, win, body, ZState(a0, a1, a2))))) ==
                      #|  (a0 < cursor(SND(seed_command(seed, win, body, ZState(a0, a1, a2))))) &&
                      #|  (8 * LENGTH(pre) + cursor(SND(seed_command(seed, win, body,
                      #|  ZState(a0, a1, a2)))) <= 8 * (LENGTH(pre) + LENGTH(body))) ==
                      #|  (cursor(SND(seed_command(seed, win, body, ZState(a0, a1, a2)))) <= 8 *
                      #|  LENGTH(body))
                    ),
                  ),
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
                  mp_at(u, [
                    q("seed"),
                    q("limit"),
                    q("win"),
                    q("pre"),
                    q("body"),
                    q("SND(seed_command(seed, win, body, ZState(a0, a1, a2)))"),
                  ])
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
  let _ = lemma_q(
    "dec_shift_inflate_raw_seeded",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ limit : Option[Num], ∀ win : Num, ∀ pre : List[Word[8]],
        #|∀ body : List[Word[8]],
        #|  finish_flate(inflate_raw_seeded(seed, limit, win, APPEND(pre, body),
        #|    8 * LENGTH(pre))) ==
        #|    shift_result(finish_flate(inflate_raw_seeded(seed, limit, win, body, 0)),
        #|    LENGTH(pre))
      ),
    ),
    seq([
      gz_gen,
      rw([thm("inflate_raw_seeded"), thm("initial_state"), l("LENGTH_APPEND")]),
      have_q(
        q(
          "8 * (LENGTH(pre) + LENGTH(body)) - 8 * LENGTH(pre) == 8 * LENGTH(body) - 0",
        ),
        @int.arith_tac,
      ),
      have_q(
        q(
          (
            #|ZState(8 * LENGTH(pre), (NIL : List[Word[8]]), Header) ==
            #|  shift_zstate(8 * LENGTH(pre), ZState(0, NIL, Header))
          ),
        ),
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
  def_q(
    "spec_flate_win_into",
    q(
      (
        #|spec_flate_win_into((seed : List[Word[8]]), (win : Num), (input : List[Word[8]]),
        #|  (cap : Num)) == finish_flate(inflate_raw_seeded(seed, SOME(cap), win, input, 0))
      ),
    ),
  )
  let _ = lemma_q(
    "spec_flate_win_32768",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ input : List[Word[8]], ∀ cap : Num,
        #|  spec_flate_win_into(seed, 32768, input, cap) ==
        #|    spec_flate_dict_into(seed, input, cap)
      ),
    ),
    rw([thm("spec_flate_win_into"), thm("spec_flate_dict_into")]),
  )
  def_q(
    "dec_start_win",
    q(
      (
        #|dec_start_win((seed : List[Word[8]]), (win : Num)) ==
        #|  DecCont((z : List[Word[8]]) => (lim : Num) =>
        #|  spec_flate_win_into(seed, win, z, lim), 0, 0, 0, 0)
      ),
    ),
  )
  def_q(
    "dec_agrees_win",
    q(
      (
        #|dec_agrees_win((seed : List[Word[8]]), (win : Num), (c : List[Word[8]]),
        #|  (out : List[Word[8]]), (s : StreamDecState)) ==
        #|  (dec_exact(s, LENGTH(c)) &&
        #|  (∀ z : List[Word[8]], ∀ cap : Num,
        #|  spec_flate_win_into(seed, win, APPEND(c, z), LENGTH(out) + cap) ==
        #|  dec_lift(dec_resume(s, z, cap), c, out)))
      ),
    ),
  )
  let _ = lemma_q(
    "dec_initial_agrees_win",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ win : Num,
        #|  dec_agrees_win(seed, win, NIL, NIL, dec_start_win(seed, win))
      ),
    ),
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
  let _ = lemma_q(
    "dec_preserve_win",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ win : Num, ∀ c : List[Word[8]], ∀ out : List[Word[8]],
        #|∀ s : StreamDecState, ∀ x : List[Word[8]], ∀ y : List[Word[8]], ∀ p : Num,
        #|∀ v : Num, ∀ n : Num, ∀ a : Num,
        #|  dec_agrees_win(seed, win, c, out, s) && dec_demand(s, x, y) &&
        #|    dec_exact(dec_next(s, x, y, p, v, n, a), LENGTH(c) + LENGTH(x)) →
        #|  dec_agrees_win(seed, win, APPEND(c, x), APPEND(out, y),
        #|    dec_next(s, x, y, p, v, n, a))
      ),
    ),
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
  let _ = lemma_q(
    "dec_update_agrees_win",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ win : Num, ∀ c : List[Word[8]], ∀ out : List[Word[8]],
        #|∀ s : StreamDecState, ∀ x : List[Word[8]], ∀ y : List[Word[8]],
        #|∀ t : StreamDecState,
        #|  dec_agrees_win(seed, win, c, out, s) && dec_update(s, x, y, t) →
        #|  dec_agrees_win(seed, win, APPEND(c, x), APPEND(out, y), t)
      ),
    ),
    seq([
      rw([thm("dec_update")]),
      gz_strip,
      mp_at(thm("dec_preserve_win"), [
        q("seed"),
        q("win"),
        q("c"),
        q("out"),
        q("s"),
        q("x"),
        q("y"),
        q("dec_bits(t)"),
        q("dec_hold(t)"),
        q("dec_width(t)"),
        q("dec_credit(t)"),
      ]),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.try_tac(
              @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
            ),
            undisch_q(q("dec_agrees_win(seed, win, c, out, s)")),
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
  def_q(
    "dec_trace_win",
    q(
      (
        #|dec_trace_win((seed : List[Word[8]]), (win : Num), (c : List[Word[8]]),
        #|  (out : List[Word[8]]), (s : StreamDecState)) ==
        #|  (∀ pred : (List[Word[8]], List[Word[8]], StreamDecState) -> Bool,
        #|  pred(NIL, NIL, dec_start_win(seed, win)) &&
        #|  (∀ c : List[Word[8]], ∀ out : List[Word[8]], ∀ s : StreamDecState,
        #|  ∀ x : List[Word[8]], ∀ y : List[Word[8]], ∀ t : StreamDecState,
        #|  ∀ chunk : List[Word[8]], ∀ cap : Num, ∀ eof : Bool, ∀ rc : Num, pred(c, out, s) &&
        #|  dec_step(s, chunk, cap, eof, rc, x, y, t) →
        #|  pred(APPEND(c, x), APPEND(out, y), t)) → pred(c, out, s))
      ),
    ),
  )
  let _ = lemma_q(
    "dec_trace_win_start",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ win : Num,
        #|  dec_trace_win(seed, win, NIL, NIL, dec_start_win(seed, win))
      ),
    ),
    seq([rw([thm("dec_trace_win")]), gz_strip, arw([])]),
  )
  let _ = lemma_q(
    "dec_trace_win_next",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ win : Num, ∀ c : List[Word[8]], ∀ out : List[Word[8]],
        #|∀ s : StreamDecState, ∀ x : List[Word[8]], ∀ y : List[Word[8]],
        #|∀ t : StreamDecState, ∀ chunk : List[Word[8]], ∀ cap : Num, ∀ eof : Bool,
        #|∀ rc : Num,
        #|  dec_trace_win(seed, win, c, out, s) && dec_step(s, chunk, cap, eof, rc, x, y, t) →
        #|  dec_trace_win(seed, win, APPEND(c, x), APPEND(out, y), t)
      ),
    ),
    seq([
      rw([thm("dec_trace_win")]),
      gz_strip,
      @tactics.first_assum(@tactics.match_mp_tac),
      @quote.exists_l_tac([q("s"), q("chunk"), q("cap"), q("eof"), q("rc")]),
      arw([]),
      @tactics.first_assum(u => {
        @quote.with_inst(
          u,
          [q("(pred : (List[Word[8]], List[Word[8]], StreamDecState) -> Bool)")],
          t0 => @tactics.match_mp_tac(t0),
        )
      }),
      arw([]),
    ]),
  )
  let _ = lemma_q(
    "dec_trace_win_agrees",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ win : Num, ∀ c : List[Word[8]], ∀ out : List[Word[8]],
        #|∀ s : StreamDecState,
        #|  dec_trace_win(seed, win, c, out, s) →
        #|  dec_agrees_win(seed, win, c, out, s)
      ),
    ),
    seq([
      rw([thm("dec_trace_win")]),
      gz_gen,
      @tactics.disch_then(u => {
        @quote.with_inst(u, [q("dec_agrees_win(seed, win)")], t0 => {
          @tactics.match_mp_tac(t0)
        })
      }),
      rw([thm("dec_initial_agrees_win")]),
      gz_gen,
      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
      @tactics.match_mp_tac(thm("dec_update_agrees_win")),
      exists_q(q("s")),
      arw([]),
      @tactics.first_assum(u => {
        @tactics.accept_tac(
          @bool.conjunct1(@simp.rewrite_rule(ths([thm("dec_step")]))(u)),
        )
      }),
    ]),
  )
  let _ = lemma_q(
    "dec_chunk_invariance_win",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ win : Num, ∀ c : List[Word[8]], ∀ out : List[Word[8]],
        #|∀ s : StreamDecState,
        #|  dec_trace_win(seed, win, c, out, s) →
        #|    dec_width(s) < 8 && dec_hold(s) < EXP(2, dec_width(s)) &&
        #|    DIV(dec_bits(s) + 7, 8) == LENGTH(c) &&
        #|    (∀ z : List[Word[8]], ∀ cap : Num,
        #|    spec_flate_win_into(seed, win, APPEND(c, z), LENGTH(out) + cap) ==
        #|    dec_lift(dec_resume(s, z, cap), c, out))
      ),
    ),
    seq([
      gz_strip,
      fixed_fact(
        "dec_trace_win_agrees",
        [q("seed"), q("win"), q("c"), q("out"), q("s")],
        arw([]),
      ),
      mp_at(thm("dec_exact_bytes"), [q("s"), q("LENGTH(c)")]),
      undisch_q(q("dec_agrees_win(seed, win, c, out, s)")),
      rw([thm("dec_agrees_win"), thm("dec_exact")]),
      gz_strip,
      arw([]),
      @tactics.first_assum(@tactics.match_mp_tac),
      arw([]),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "dec_trace_win_complete",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ win : Num, ∀ c : List[Word[8]], ∀ out : List[Word[8]],
        #|∀ s : StreamDecState,
        #|  dec_trace_win(seed, win, c, out, s) && dec_complete(s) →
        #|    (∀ z : List[Word[8]], ∀ cap : Num,
        #|    spec_flate_win_into(seed, win, APPEND(c, z), LENGTH(out) + cap) ==
        #|    Ok(out, LENGTH(c)))
      ),
    ),
    seq([
      rw([thm("dec_complete")]),
      gz_strip,
      fixed_fact(
        "dec_chunk_invariance_win",
        [q("seed"), q("win"), q("c"), q("out"), q("s")],
        arw([]),
      ),
      arw([thm("dec_lift"), l("APPEND_NIL"), a("ADD_CLAUSES")]),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "dec_trace_win_reject",
    q(
      (
        #|∀ seed : List[Word[8]], ∀ win : Num, ∀ c : List[Word[8]], ∀ out : List[Word[8]],
        #|∀ s : StreamDecState, ∀ z : List[Word[8]],
        #|  dec_trace_win(seed, win, c, out, s) && dec_reject(s, z) →
        #|    (∀ cap : Num, spec_flate_win_into(seed, win, APPEND(c, z), LENGTH(out) + cap) ==
        #|    Invalid)
      ),
    ),
    seq([
      rw([thm("dec_reject")]),
      gz_strip,
      fixed_fact(
        "dec_chunk_invariance_win",
        [q("seed"), q("win"), q("c"), q("out"), q("s")],
        arw([]),
      ),
      arw([thm("dec_lift")]),
    ]),
    kind="theorem",
  )
  // Zlib framing composition lemmas
  def_q(
    "zlib_header_ok",
    q(
      (
        #|zlib_header_ok((hdr : List[Word[8]]), (dopt : Option[List[Word[8]]]),
        #|  (seed : List[Word[8]]), (win : Num)) ==
        #|  (zheader_valid(hdr) && win == zwindow(hdr) &&
        #|  ((LENGTH(hdr) == 2 && !has_dictionary(hdr) && seed == NIL) ||
        #|  (LENGTH(hdr) == 6 && has_dictionary(hdr) && dopt == SOME(seed) &&
        #|  adler_trailer(hdr, 2) == adler32(seed))))
      ),
    ),
  )
  let _ = lemma_q(
    "zbyte_append_left",
    q(
      (
        #|∀ xs : List[Word[8]], ∀ ys : List[Word[8]], ∀ i : Num,
        #|  i < LENGTH(xs) →
        #|  zbyte(APPEND(xs, ys), i) == zbyte(xs, i)
      ),
    ),
    seq([gz_strip, arw([thm("zbyte"), l("EL_APPEND")])]),
  )
  let _ = lemma_q(
    "zheader_prefix",
    q(
      (
        #|∀ hdr : List[Word[8]], ∀ z : List[Word[8]],
        #|  2 <= LENGTH(hdr) →
        #|  (zheader_valid(APPEND(hdr, z)) == zheader_valid(hdr)) &&
        #|    (zwindow(APPEND(hdr, z)) == zwindow(hdr)) &&
        #|    (has_dictionary(APPEND(hdr, z)) == has_dictionary(hdr))
      ),
    ),
    seq([
      gz_strip,
      have_q(
        q("0 < LENGTH(hdr) && 1 < LENGTH(hdr) && 2 <= LENGTH(hdr) + LENGTH(z)"),
        @int.asm_arith_tac,
      ),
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
  let _ = lemma_q(
    "adler_trailer_append_left",
    q(
      (
        #|∀ xs : List[Word[8]], ∀ ys : List[Word[8]], ∀ i : Num,
        #|  i + 4 <= LENGTH(xs) →
        #|  adler_trailer(APPEND(xs, ys), i) == adler_trailer(xs, i)
      ),
    ),
    seq([
      gz_strip,
      have_q(
        q(
          (
            #|i < LENGTH(xs) && i + 1 < LENGTH(xs) && i + 2 < LENGTH(xs) && i + 3 < LENGTH(xs)
          ),
        ),
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      @simp.asm_simp_tac(ths([thm("adler_trailer"), thm("zbyte_append_left")])),
    ]),
  )
  let add_r = arith_q(
    q("∀ x : Num, ∀ y : Num, ∀ z : Num, (x + y) + z == x + (y + z)"),
  )
  let _ = lemma_q(
    "adler_trailer_shift",
    q(
      (
        #|∀ pre : List[Word[8]], ∀ body : List[Word[8]], ∀ i : Num,
        #|  adler_trailer(APPEND(pre, body), LENGTH(pre) + i) == adler_trailer(body, i)
      ),
    ),
    seq([
      gz_gen,
      rw([thm("adler_trailer"), thm("zbyte"), add_r, thm("dec_shift_byte")]),
    ]),
  )
  let _ = lemma_q(
    "adler_trailer_shift2",
    q(
      (
        #|∀ hdr : List[Word[8]], ∀ raw : List[Word[8]], ∀ trl : List[Word[8]],
        #|∀ z : List[Word[8]],
        #|  4 <= LENGTH(trl) →
        #|  adler_trailer(APPEND(hdr, APPEND(raw, APPEND(trl, z))),
        #|    LENGTH(hdr) + LENGTH(raw)) == adler_trailer(trl, 0)
      ),
    ),
    seq([
      gz_strip,
      have_q(
        q("0 + 4 <= LENGTH(trl) && LENGTH(raw) + 0 == LENGTH(raw)"),
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      mp_at(thm("adler_trailer_shift"), [
        q("hdr"),
        q("APPEND(raw, APPEND(trl, z))"),
        q("LENGTH(raw)"),
      ]),
      mp_at(thm("adler_trailer_shift"), [q("raw"), q("APPEND(trl, z)"), q("0")]),
      mp_at(thm("adler_trailer_append_left"), [q("trl"), q("z"), q("0")]),
      arw([]),
      gz_strip,
      arw([]),
    ]),
  )
  let _ = lemma_q(
    "zlib_stream_ok",
    q(
      (
        #|∀ hdr : List[Word[8]], ∀ raw : List[Word[8]], ∀ trl : List[Word[8]],
        #|∀ out : List[Word[8]], ∀ dopt : Option[List[Word[8]]], ∀ seed : List[Word[8]],
        #|∀ win : Num,
        #|  zlib_header_ok(hdr, dopt, seed, win) && LENGTH(trl) == 4 &&
        #|    (∀ z : List[Word[8]], ∀ cap : Num,
        #|    spec_flate_win_into(seed, win, APPEND(raw, z), LENGTH(out) + cap) ==
        #|    Ok(out, LENGTH(raw))) →
        #|    (∀ z : List[Word[8]], ∀ cap : Num,
        #|    spec_zlib_dict_into(dopt, APPEND(APPEND(hdr, APPEND(raw, trl)), z),
        #|    LENGTH(out) + cap) ==
        #|    (if adler_trailer(trl, 0) ==
        #|    adler32(out) { Ok(out,
        #|    LENGTH(hdr) + LENGTH(raw) + 4) } else { ChecksumMismatch }))
      ),
    ),
    seq([
      rw([thm("zlib_header_ok")]),
      @tactics.thenl(
        gz_strip,
        @list.List([
          // Case 1: LENGTH(hdr) == 2, !has_dictionary(hdr)
          seq([
            have_q(
              q("2 <= LENGTH(hdr) && 4 <= LENGTH(trl)"),
              @int.asm_arith_tac,
            ),
            @logic.split_conjs(),
            rw([thm("spec_zlib_dict_into"), @equal.gsym(l("APPEND_ASSOC"))]),
            @simp.asm_simp_tac(
              ths([thm("zheader_prefix"), thm("dict_payload")]),
            ),
            mp_at(thm("dec_shift_inflate_raw_seeded"), [
              q("seed"),
              q("SOME(LENGTH(out) + cap)"),
              q("win"),
              q("hdr"),
              q("APPEND(raw, APPEND(trl, z))"),
            ]),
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
            rw([
              thm("finish_dict"),
              thm("check_dict_trailer"),
              l("LENGTH_APPEND"),
            ]),
            have_q(
              q("2 + LENGTH(raw) + 4 <= 2 + (LENGTH(raw) + (4 + LENGTH(z)))"),
              @int.arith_tac,
            ),
            mp_at(thm("adler_trailer_shift2"), [
              q("hdr"),
              q("raw"),
              q("trl"),
              q("z"),
            ]),
            arw([a("LE_REFL")]),
            @tactics.disch_then(u => arw([u])),
            @int.asm_arith_tac,
          ]),
          // Case 2: LENGTH(hdr) == 6, has_dictionary(hdr)
          seq([
            have_q(
              q(
                (
                  #|2 <= LENGTH(hdr) && 2 + 4 <= LENGTH(hdr) && 4 <= LENGTH(trl) &&
                  #|  !(LENGTH(hdr) + (LENGTH(raw) + (LENGTH(trl) + LENGTH(z))) < 6)
                ),
              ),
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
            mp_at(thm("dec_shift_inflate_raw_seeded"), [
              q("seed"),
              q("SOME(LENGTH(out) + cap)"),
              q("win"),
              q("hdr"),
              q("APPEND(raw, APPEND(trl, z))"),
            ]),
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
            rw([
              thm("finish_dict"),
              thm("check_dict_trailer"),
              l("LENGTH_APPEND"),
            ]),
            have_q(
              q("6 + LENGTH(raw) + 4 <= 6 + (LENGTH(raw) + (4 + LENGTH(z)))"),
              @int.arith_tac,
            ),
            mp_at(thm("adler_trailer_shift2"), [
              q("hdr"),
              q("raw"),
              q("trl"),
              q("z"),
            ]),
            arw([a("LE_REFL")]),
            @tactics.disch_then(u => arw([u])),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "zlib_need_wrong_dict",
    q(
      (
        #|∀ hdr : List[Word[8]], ∀ dict : List[Word[8]], ∀ z : List[Word[8]], ∀ cap : Num,
        #|  LENGTH(hdr) == 6 && zheader_valid(hdr) && has_dictionary(hdr) →
        #|  spec_zlib_dict_into(NONE, APPEND(hdr, z), cap) ==
        #|    NeedDictionary(adler_trailer(hdr, 2)) &&
        #|    (!(adler_trailer(hdr, 2) == adler32(dict)) →
        #|  spec_zlib_dict_into(SOME(dict), APPEND(hdr, z), cap) ==
        #|    WrongDictionary(adler_trailer(hdr, 2)))
      ),
    ),
    seq([
      gz_strip,
      have_q(
        q("2 <= LENGTH(hdr) && 2 + 4 <= LENGTH(hdr) && !(6 + LENGTH(z) < 6)"),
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
        ]),
      ),
    ]),
    kind="theorem",
  )
  // Gzip header prefix stability & single-member + concatenated composition
  let _ = lemma_q(
    "gzip_flag_append",
    q(
      (
        #|∀ hdr : List[Word[8]], ∀ z : List[Word[8]], ∀ p : Num, ∀ mask : Num,
        #|  p + 4 <= LENGTH(hdr) →
        #|  gzip_flag(APPEND(hdr, z), p, mask) == gzip_flag(hdr, p, mask)
      ),
    ),
    seq([
      gz_strip,
      have_q(q("p + 3 < LENGTH(hdr)"), @int.asm_arith_tac),
      @simp.asm_simp_tac(ths([thm("gzip_flag"), thm("zbyte_append_left")])),
    ]),
  )
  let _ = lemma_q(
    "gzip_le16_append",
    q(
      (
        #|∀ hdr : List[Word[8]], ∀ z : List[Word[8]], ∀ i : Num,
        #|  i + 2 <= LENGTH(hdr) →
        #|  gzip_le16(APPEND(hdr, z), i) == gzip_le16(hdr, i)
      ),
    ),
    seq([
      gz_strip,
      have_q(q("i < LENGTH(hdr) && i + 1 < LENGTH(hdr)"), @int.asm_arith_tac),
      @logic.split_conjs(),
      @simp.asm_simp_tac(ths([thm("gzip_le16"), thm("zbyte_append_left")])),
    ]),
  )
  let _ = lemma_q(
    "gzip_nul_append",
    q(
      (
        #|∀ n : Num, ∀ m : Num, ∀ hdr : List[Word[8]], ∀ z : List[Word[8]], ∀ i : Num,
        #|  i + n <= LENGTH(hdr) && !(gzip_nul(n, hdr, i) == 0) →
        #|  gzip_nul(n + m, APPEND(hdr, z), i) == gzip_nul(n, hdr, i)
      ),
    ),
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([thm("gzip_nul")]),
        seq([
          gz_strip,
          have_q(
            q("i < LENGTH(hdr) && i + 1 + n <= LENGTH(hdr)"),
            @int.asm_arith_tac,
          ),
          @logic.split_conjs(),
          rw([a("ADD_CLAUSES"), thm("gzip_nul")]),
          @simp.asm_simp_tac(ths([thm("zbyte_append_left")])),
          @class.cond_cases_tac,
          arw([]),
          @tactics.first_x_assum(@tactics.match_mp_tac),
          arw([]),
          undisch_q(q("!(gzip_nul(SUC(n), hdr, i) == 0)")),
          arw([thm("gzip_nul")]),
        ]),
      ]),
    ),
  )
  let _ = lemma_q(
    "drop_append_len",
    q(
      (
        #|∀ pre : List[Word[8]], ∀ ys : List[Word[8]], ∀ i : Num,
        #|  drop(LENGTH(pre) + i, APPEND(pre, ys)) == drop(i, ys)
      ),
    ),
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
  let _ = lemma_q(
    "drop_append_left",
    q(
      (
        #|∀ xs : List[Word[8]], ∀ ys : List[Word[8]], ∀ i : Num,
        #|  i <= LENGTH(xs) →
        #|  drop(i, APPEND(xs, ys)) == APPEND(drop(i, xs), ys)
      ),
    ),
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        seq([
          gz_strip,
          have_q(
            q("i == 0"),
            seq([
              undisch_q(q("i <= LENGTH((NIL : List[Word[8]]))")),
              rw([l("LENGTH")]),
              @int.arith_tac,
            ]),
          ),
          arw([@wasm.thm("drop"), l("APPEND")]),
        ]),
        seq([
          gz_gen,
          @quote.with_inst(@ind_types.cases("num"), [q("i")], t0 => {
            @tactics.struct_cases_tac(t0)
          }),
          rw([l("LENGTH"), l("APPEND"), @wasm.thm("drop")]),
          gz_strip,
          @tactics.first_x_assum(@tactics.match_mp_tac),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
  )
  let _ = lemma_q(
    "take_append_left",
    q(
      (
        #|∀ n : Num, ∀ xs : List[Word[8]], ∀ ys : List[Word[8]],
        #|  n <= LENGTH(xs) →
        #|  take(n, APPEND(xs, ys)) == take(n, xs)
      ),
    ),
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([@wasm.thm("take")]),
        seq([
          gz_gen,
          @quote.with_inst(@ind_types.cases("list"), [q("xs")], t0 => {
            @tactics.struct_cases_tac(t0)
          }),
          rw([l("LENGTH"), l("APPEND"), @wasm.thm("take"), l("CONS_11")]),
          gz_strip,
          @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
          @tactics.first_x_assum(@tactics.match_mp_tac),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
  )
  let _ = lemma_q(
    "gzip_le32_shift",
    q(
      (
        #|∀ pre : List[Word[8]], ∀ trl : List[Word[8]], ∀ z : List[Word[8]], ∀ i : Num,
        #|  i + 4 <= LENGTH(trl) →
        #|  gzip_le32(APPEND(APPEND(pre, trl), z), LENGTH(pre) + i) == gzip_le32(trl, i)
      ),
    ),
    seq([
      gz_strip,
      rw([
        thm("gzip_le32"),
        @equal.gsym(l("APPEND_ASSOC")),
        thm("drop_append_len"),
      ]),
      have_q(
        q("i <= LENGTH(trl) && 4 <= LENGTH(drop(i, trl))"),
        seq([rw([thm("length_drop")]), @int.asm_arith_tac]),
      ),
      @logic.split_conjs(),
      @simp.asm_simp_tac(
        ths([thm("drop_append_left"), thm("take_append_left")]),
      ),
    ]),
  )
  let _ = lemma_q(
    "gzip_le32_shift2",
    q(
      (
        #|∀ hdr : List[Word[8]], ∀ raw : List[Word[8]], ∀ trl : List[Word[8]],
        #|∀ z : List[Word[8]], ∀ i : Num,
        #|  i + 4 <= LENGTH(trl) →
        #|  gzip_le32(APPEND(hdr, APPEND(raw, APPEND(trl, z))),
        #|    LENGTH(hdr) + LENGTH(raw) + i) == gzip_le32(trl, i)
      ),
    ),
    seq([
      gz_strip,
      mp_at(thm("gzip_le32_shift"), [
        q("APPEND(hdr, raw)"),
        q("trl"),
        q("z"),
        q("i"),
      ]),
      arw([l("APPEND_ASSOC"), l("LENGTH_APPEND")]),
    ]),
  )
  let _ = lemma_q(
    "gzip_stream_ok",
    q(
      (
        #|∀ hdr : List[Word[8]], ∀ raw : List[Word[8]], ∀ trl : List[Word[8]],
        #|∀ out : List[Word[8]],
        #|  (∀ z : List[Word[8]], gzip_parse_header(APPEND(hdr, z), 0) ==
        #|    Ok(NIL, LENGTH(hdr))) && LENGTH(trl) == 8 &&
        #|    (∀ z : List[Word[8]], ∀ cap : Num,
        #|    spec_flate_win_into(NIL, 32768, APPEND(raw, z), LENGTH(out) + cap) ==
        #|    Ok(out, LENGTH(raw))) →
        #|    (∀ z : List[Word[8]], ∀ cap : Num,
        #|    spec_gzip_member_into(APPEND(APPEND(hdr, APPEND(raw, trl)), z),
        #|    LENGTH(out) + cap) ==
        #|    (if crc32(out) == gzip_le32(trl, 0) &&
        #|    word(LENGTH(out)) ==
        #|    gzip_le32(trl, 4) { Ok(out,
        #|    LENGTH(hdr) + LENGTH(raw) + 8) } else { ChecksumMismatch }))
      ),
    ),
    seq([
      gz_strip,
      rw([
        thm("spec_gzip_member_into"),
        thm("gzip_member_at"),
        @equal.gsym(l("APPEND_ASSOC")),
      ]),
      arw([thm("gzip_body")]),
      mp_at(thm("dec_shift_inflate_raw_seeded"), [
        q("(NIL : List[Word[8]])"),
        q("SOME(LENGTH(out) + cap)"),
        q("32768"),
        q("hdr"),
        q("APPEND(raw, APPEND(trl, z))"),
      ]),
      rw([@equal.gsym(thm("spec_flate_win_into"))]),
      rw([thm("inflate_raw_seeded_empty")]),
      arw([thm("shift_result")]),
      @tactics.disch_then(u => rw([u])),
      rw([thm("gzip_finish"), thm("gzip_trailer"), l("LENGTH_APPEND")]),
      have_q(
        q(
          (
            #|LENGTH(hdr) + LENGTH(raw) + 8 <= LENGTH(hdr) + (LENGTH(raw) + (8 + LENGTH(z))) &&
            #|  4 <= 8 && 4 + 4 <= 8
          ),
        ),
        @int.arith_tac,
      ),
      @logic.split_conjs(),
      mp_at(thm("gzip_le32_shift2"), [
        q("hdr"),
        q("raw"),
        q("trl"),
        q("z"),
        q("0"),
      ]),
      mp_at(thm("gzip_le32_shift2"), [
        q("hdr"),
        q("raw"),
        q("trl"),
        q("z"),
        q("4"),
      ]),
      arw([a("ADD_CLAUSES")]),
      gz_strip,
      arw([]),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
  // Concatenated multi-member Gzip composition from exact-boundary single members!
  let _ = lemma_q(
    "gzip_concat_stream_step",
    q(
      (
        #|∀ c1 : List[Word[8]], ∀ rest : List[Word[8]], ∀ o1 : List[Word[8]],
        #|∀ o2 : List[Word[8]], ∀ cap : Num,
        #|  0 < LENGTH(rest) &&
        #|    (∀ z : List[Word[8]], ∀ lim : Num,
        #|    spec_gzip_member_into(APPEND(c1, z), LENGTH(o1) + lim) == Ok(o1, LENGTH(c1))) &&
        #|    gzip_walk(LENGTH(APPEND(c1, rest)), SOME(cap), APPEND(c1, rest), LENGTH(c1)) ==
        #|    Ok(o2, LENGTH(APPEND(c1, rest))) →
        #|    spec_gzip_into(APPEND(c1, rest), LENGTH(o1) + cap) ==
        #|    Ok(APPEND(o1, o2), LENGTH(c1) + LENGTH(rest))
      ),
    ),
    seq([
      gz_strip,
      mp_at(thm("gzip_concat_append"), [
        q("APPEND(c1, rest)"),
        q("LENGTH(o1) + cap"),
        q("o1"),
        q("LENGTH(c1)"),
        q("o2"),
      ]),
      have_q(
        q(
          "LENGTH(c1) < LENGTH(APPEND(c1, rest)) && LENGTH(o1) + cap - LENGTH(o1) == cap",
        ),
        seq([rw([l("LENGTH_APPEND")]), @int.asm_arith_tac]),
      ),
      @logic.split_conjs(),
      arw([]),
      @tactics.disch_then(u => rw([u, l("LENGTH_APPEND")])),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "gzip_concat_single",
    q(
      (
        #|∀ c1 : List[Word[8]], ∀ o1 : List[Word[8]], ∀ cap : Num,
        #|  spec_gzip_member_into(c1, cap) == Ok(o1, LENGTH(c1)) →
        #|  spec_gzip_into(c1, cap) == Ok(o1, LENGTH(c1))
      ),
    ),
    seq([
      gz_strip,
      rw([
        thm("spec_gzip_into"),
        thm("gzip_walk"),
        @equal.gsym(thm("spec_gzip_member_into")),
      ]),
      arw([thm("gzip_join")]),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "zlib_stream_reject",
    q(
      (
        #|∀ hdr : List[Word[8]], ∀ raw : List[Word[8]], ∀ out : List[Word[8]],
        #|∀ dopt : Option[List[Word[8]]], ∀ seed : List[Word[8]], ∀ win : Num,
        #|  zlib_header_ok(hdr, dopt, seed, win) &&
        #|    (∀ cap : Num, spec_flate_win_into(seed, win, raw, LENGTH(out) + cap) ==
        #|    Invalid) →
        #|    (∀ cap : Num, spec_zlib_dict_into(dopt, APPEND(hdr, raw), LENGTH(out) + cap) ==
        #|    Invalid)
      ),
    ),
    seq([
      rw([thm("zlib_header_ok")]),
      @tactics.thenl(
        gz_strip,
        @list.List([
          seq([
            have_q(q("2 <= LENGTH(hdr)"), @int.asm_arith_tac),
            rw([thm("spec_zlib_dict_into")]),
            @simp.asm_simp_tac(
              ths([thm("zheader_prefix"), thm("dict_payload")]),
            ),
            mp_at(thm("dec_shift_inflate_raw_seeded"), [
              q("seed"),
              q("SOME(LENGTH(out) + cap)"),
              q("win"),
              q("hdr"),
              q("raw"),
            ]),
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
            have_q(
              q(
                "2 <= LENGTH(hdr) && 2 + 4 <= LENGTH(hdr) && !(6 + LENGTH(raw) < 6)",
              ),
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
            mp_at(thm("dec_shift_inflate_raw_seeded"), [
              q("seed"),
              q("SOME(LENGTH(out) + cap)"),
              q("win"),
              q("hdr"),
              q("raw"),
            ]),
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
  let _ = lemma_q(
    "zlib_stream_trunc",
    q(
      (
        #|∀ hdr : List[Word[8]], ∀ raw : List[Word[8]], ∀ trl : List[Word[8]],
        #|∀ out : List[Word[8]], ∀ dopt : Option[List[Word[8]]], ∀ seed : List[Word[8]],
        #|∀ win : Num,
        #|  zlib_header_ok(hdr, dopt, seed, win) && LENGTH(trl) < 4 &&
        #|    (∀ z : List[Word[8]], ∀ cap : Num,
        #|    spec_flate_win_into(seed, win, APPEND(raw, z), LENGTH(out) + cap) ==
        #|    Ok(out, LENGTH(raw))) →
        #|    (∀ cap : Num, spec_zlib_dict_into(dopt, APPEND(hdr, APPEND(raw, trl)),
        #|    LENGTH(out) + cap) == Invalid)
      ),
    ),
    seq([
      rw([thm("zlib_header_ok")]),
      @tactics.thenl(
        gz_strip,
        @list.List([
          seq([
            have_q(q("2 <= LENGTH(hdr)"), @int.asm_arith_tac),
            rw([thm("spec_zlib_dict_into")]),
            @simp.asm_simp_tac(
              ths([thm("zheader_prefix"), thm("dict_payload")]),
            ),
            mp_at(thm("dec_shift_inflate_raw_seeded"), [
              q("seed"),
              q("SOME(LENGTH(out) + cap)"),
              q("win"),
              q("hdr"),
              q("APPEND(raw, trl)"),
            ]),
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
            rw([
              thm("finish_dict"),
              thm("check_dict_trailer"),
              l("LENGTH_APPEND"),
            ]),
            have_q(
              q("!(2 + LENGTH(raw) + 4 <= 2 + (LENGTH(raw) + LENGTH(trl)))"),
              @int.asm_arith_tac,
            ),
            arw([]),
          ]),
          seq([
            have_q(
              q(
                (
                  #|2 <= LENGTH(hdr) && 2 + 4 <= LENGTH(hdr) && !(6 + (LENGTH(raw) + LENGTH(trl)) < 6)
                ),
              ),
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
            mp_at(thm("dec_shift_inflate_raw_seeded"), [
              q("seed"),
              q("SOME(LENGTH(out) + cap)"),
              q("win"),
              q("hdr"),
              q("APPEND(raw, trl)"),
            ]),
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
            rw([
              thm("finish_dict"),
              thm("check_dict_trailer"),
              l("LENGTH_APPEND"),
            ]),
            have_q(
              q("!(6 + LENGTH(raw) + 4 <= 6 + (LENGTH(raw) + LENGTH(trl)))"),
              @int.asm_arith_tac,
            ),
            arw([]),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "gzip_stream_reject",
    q(
      (
        #|∀ hdr : List[Word[8]], ∀ raw : List[Word[8]], ∀ out : List[Word[8]],
        #|  (∀ z : List[Word[8]], gzip_parse_header(APPEND(hdr, z), 0) ==
        #|    Ok(NIL, LENGTH(hdr))) &&
        #|    (∀ cap : Num, spec_flate_win_into(NIL, 32768, raw, LENGTH(out) + cap) ==
        #|    Invalid) →
        #|    (∀ cap : Num, spec_gzip_member_into(APPEND(hdr, raw), LENGTH(out) + cap) ==
        #|    Invalid)
      ),
    ),
    seq([
      gz_strip,
      rw([thm("spec_gzip_member_into"), thm("gzip_member_at")]),
      arw([thm("gzip_body")]),
      mp_at(thm("dec_shift_inflate_raw_seeded"), [
        q("(NIL : List[Word[8]])"),
        q("SOME(LENGTH(out) + cap)"),
        q("32768"),
        q("hdr"),
        q("raw"),
      ]),
      rw([@equal.gsym(thm("spec_flate_win_into"))]),
      rw([thm("inflate_raw_seeded_empty")]),
      arw([thm("shift_result")]),
      @tactics.disch_then(u => rw([u])),
      rw([thm("gzip_finish")]),
    ]),
    kind="theorem",
  )
  let _ = lemma_q(
    "gzip_stream_trunc",
    q(
      (
        #|∀ hdr : List[Word[8]], ∀ raw : List[Word[8]], ∀ trl : List[Word[8]],
        #|∀ out : List[Word[8]],
        #|  (∀ z : List[Word[8]], gzip_parse_header(APPEND(hdr, z), 0) ==
        #|    Ok(NIL, LENGTH(hdr))) && LENGTH(trl) < 8 &&
        #|    (∀ z : List[Word[8]], ∀ cap : Num,
        #|    spec_flate_win_into(NIL, 32768, APPEND(raw, z), LENGTH(out) + cap) ==
        #|    Ok(out, LENGTH(raw))) →
        #|    (∀ cap : Num, spec_gzip_member_into(APPEND(hdr, APPEND(raw, trl)),
        #|    LENGTH(out) + cap) == Invalid)
      ),
    ),
    seq([
      gz_strip,
      rw([thm("spec_gzip_member_into"), thm("gzip_member_at")]),
      arw([thm("gzip_body")]),
      mp_at(thm("dec_shift_inflate_raw_seeded"), [
        q("(NIL : List[Word[8]])"),
        q("SOME(LENGTH(out) + cap)"),
        q("32768"),
        q("hdr"),
        q("APPEND(raw, trl)"),
      ]),
      rw([@equal.gsym(thm("spec_flate_win_into"))]),
      rw([thm("inflate_raw_seeded_empty")]),
      arw([thm("shift_result")]),
      @tactics.disch_then(u => rw([u])),
      rw([thm("gzip_finish"), thm("gzip_trailer"), l("LENGTH_APPEND")]),
      have_q(
        q(
          "!(LENGTH(hdr) + LENGTH(raw) + 8 <= LENGTH(hdr) + (LENGTH(raw) + LENGTH(trl)))",
        ),
        @int.asm_arith_tac,
      ),
      arw([]),
    ]),
    kind="theorem",
  )
}

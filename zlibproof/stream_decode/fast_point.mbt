// Bridge between the verified streaming fast path (`sd_fast_trace` / `sd_ft_one`)
// and the outer decoder invariant (`sd_point`, `sd_account`, `sd_boundary`, `sd_work`).

///|
fn sd_fast_raw_cells() -> Array[String] {
  let cells = sd_parts32()
  cells[0] = word("u1")
  cells[1] = word("o1")
  cells[10] = "word_add(\{word("c40")},word_sub(\{word("o1")},\{word("c4")}))"
  cells[12] = word("h1")
  cells[13] = word("n1")
  cells[14] = word("hi1")
  cells[15] = word("p1")
  cells[30] = "sd_scratch_replace(\{sd_parts32()[30]},(llroot1 : \{bs}),(droot1 : \{bs}))"
  cells[31] = "(r1 : \{bs})"
  cells
}

///|
fn sd_fast_next_cells() -> Array[String] {
  sd_phase_cells(word("word(8)"), sd_fast_raw_cells())
}

///|
fn sd_fast_point_rules() -> Unit raise {
  let a = @arith.thm
  let l = @lists.thm
  let w = @words.thm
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
  let b1 = "(b1 : \{bs})"
  // 1. Ring cursor invariant: if h0 < 32768 -> p0 == h0, then after sd_fast_trace, h1 < 32768 -> p1 == h1.
  let _ = lemma(
    "sd_fast_trace_ring_pos",
    "∀ k : Num, ∀ ll : \{sd_ns}, ∀ dd : \{sd_ns}, ∀ c : \{bs}, ∀ win : Num, " +
    "∀ q0 : Num, ∀ h0 : Num, ∀ p0 : Num, ∀ o0 : Num, ∀ r0 : \{bs}, ∀ b0 : \{bs}, " +
    "∀ q1 : Num, ∀ h1 : Num, ∀ p1 : Num, ∀ o1 : Num, ∀ r1 : \{bs}, ∀ b1 : \{bs}, " +
    "(h0 < 32768 → p0 == h0) && sd_fast_trace(k,ll,dd,c,win,q0,h0,p0,o0,r0,b0,q1,h1,p1,o1,r1,b1) → " +
    "(h1 < 32768 → p1 == h1)",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([
          rw([thm("sd_fast_trace")]),
          strip,
          arw([]),
          @tactics.first_assum(t => @tactics.match_mp_tac(t)),
          @int.asm_arith_tac,
        ]),
        seq([
          rw([thm("sd_fast_trace"), thm("sd_fast_step")]),
          strip,
          @tactics.first_x_assum(ih => {
            guard @basics.is_forall(@kernel.concl(ih)) && @logic.show(@kernel.concl(ih)).contains("sd_fast_trace") else { return @tactics.no_tac }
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
              seq([@tactics.conj_tac, @tactics.first_assum(t => @tactics.accept_tac(t))]),
              @tactics.disch_then(ih_m => {
                seq([
                  @tactics.first_x_assum(h_eq => {
                    guard @basics.is_eq(@kernel.concl(h_eq)) && @basics.aconv(@equal.lhs(@kernel.concl(h_eq)), tm(h1)) else { return @tactics.no_tac }
                    @tactics.mp_tac(h_eq)
                  }),
                  @tactics.thenl(
                    @class.cond_cases_tac,
                    @list.List([
                      seq([@tactics.disch_tac, @int.asm_arith_tac]),
                      seq([
                        @tactics.disch_tac,
                        @logic.have("(hm : Num) < 32768", @int.asm_arith_tac),
                        @logic.have("(pm : Num) == (hm : Num)", seq([@tactics.match_mp_tac(ih_m), @int.asm_arith_tac])),
                        @tactics.first_assum(p_eq => {
                          guard @basics.is_eq(@kernel.concl(p_eq)) && @basics.aconv(@equal.lhs(@kernel.concl(p_eq)), tm("(p1 : Num)")) else { return @tactics.no_tac }
                          @tactics.first_assum(h_eq => {
                            guard @basics.is_eq(@kernel.concl(h_eq)) && @basics.aconv(@equal.lhs(@kernel.concl(h_eq)), tm(h1)) else { return @tactics.no_tac }
                            @tactics.first_assum(pm_eq => {
                              guard @basics.aconv(@kernel.concl(pm_eq), tm("(pm : Num) == (hm : Num)")) else { return @tactics.no_tac }
                              seq([
                                rw([p_eq, h_eq, pm_eq]),
                                @tactics.match_mp_tac(a("MOD_LT")),
                                @int.asm_arith_tac,
                              ])
                            })
                          })
                        }),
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
  )
  // 2. Destination buffer slicing & reassembly lemmas.
  let dst0 = "(dst0 : \{bs})"
  let y = "(y : \{bs})"
  let dy = "(dy : \{bs})"
  let _ = lemma(
    "sd_dst_focus",
    "∀ dst : Word[32], ∀ offw : Word[32], ∀ capw : Word[32], ∀ dst0 : \{bs}, ∀ y : \{bs}, " +
    "LENGTH(y) <= val(capw) && val(offw)+val(capw) <= LENGTH(dst0) && val(dst)+LENGTH(dst0) <= 4294967296 → " +
    "LENGTH(take(val(capw),drop(val(offw),APPEND(take(val(offw),dst0),APPEND(y,drop(val(offw)+LENGTH(y),dst0)))))) == val(capw) && " +
    "take(val(offw),APPEND(take(val(offw),dst0),APPEND(y,drop(val(offw)+LENGTH(y),dst0)))) == take(val(offw),dst0) && " +
    "drop(val(capw),drop(val(offw),APPEND(take(val(offw),dst0),APPEND(y,drop(val(offw)+LENGTH(y),dst0))))) == drop(val(offw)+val(capw),dst0) && " +
    "pts(val(dst),APPEND(take(val(offw),dst0),APPEND(y,drop(val(offw)+LENGTH(y),dst0)))) == " +
    "star(pts(val(word_add(dst,offw)),take(val(capw),drop(val(offw),APPEND(take(val(offw),dst0),APPEND(y,drop(val(offw)+LENGTH(y),dst0))))))," +
    "star(pts(val(dst),take(val(offw),dst0)),pts(val(dst)+val(offw)+val(capw),drop(val(offw)+val(capw),dst0))))",
    seq([
      strip,
      @logic.have(
        "LENGTH(take(val((offw : Word[32])),\{dst0})) == val(offw)",
        seq([@tactics.match_mp_tac(thm("length_take")), @int.asm_arith_tac]),
      ),
      @logic.have(
        "LENGTH(APPEND(take(val((offw : Word[32])),\{dst0}),APPEND(\{y},drop(val(offw)+LENGTH(\{y}),\{dst0})))) == LENGTH(\{dst0})",
        seq([arw([l("LENGTH_APPEND"), thm("length_drop")]), @int.asm_arith_tac]),
      ),
      sd_fact(
        "bulk_focus",
        [
          "val(\{word("dst")})",
          "APPEND(take(val((offw : Word[32])),\{dst0}),APPEND(\{y},drop(val(offw)+LENGTH(\{y}),\{dst0})))",
          "val((offw : Word[32]))",
          "val((capw : Word[32]))",
        ],
        @int.asm_arith_tac,
      ),
      @logic.have(
        "take(val((offw : Word[32])),APPEND(take(val(offw),\{dst0}),APPEND(\{y},drop(val(offw)+LENGTH(\{y}),\{dst0})))) == take(val(offw),\{dst0})",
        seq([
          rw([l("LIST_EQ")]),
          @logic.have(
            "LENGTH(take(val((offw : Word[32])),APPEND(take(val(offw),\{dst0}),APPEND(\{y},drop(val(offw)+LENGTH(\{y}),\{dst0}))))) == val(offw)",
            seq([@tactics.match_mp_tac(thm("length_take")), @int.asm_arith_tac]),
          ),
          arw([]),
          @tactics.x_gen_tac(tm("(n : Num)")),
          @tactics.disch_tac,
          sd_fact("el_take", ["APPEND(take(val((offw : Word[32])),\{dst0}),APPEND(\{y},drop(val(offw)+LENGTH(\{y}),\{dst0})))", "val((offw : Word[32]))", "(n : Num)"], @int.asm_arith_tac),
          arw([l("EL_APPEND")]),
        ]),
      ),
      @logic.have(
        "drop(val((capw : Word[32])),drop(val((offw : Word[32])),APPEND(take(val(offw),\{dst0}),APPEND(\{y},drop(val(offw)+LENGTH(\{y}),\{dst0}))))) == drop(val(offw)+val(capw),\{dst0})",
        seq([
          rw([thm("sd_drop_twice")]),
          rw([l("LIST_EQ"), thm("length_drop")]),
          arw([]),
          @tactics.x_gen_tac(tm("(n : Num)")),
          @tactics.disch_tac,
          sd_fact("el_drop", ["APPEND(take(val((offw : Word[32])),\{dst0}),APPEND(\{y},drop(val(offw)+LENGTH(\{y}),\{dst0})))", "val((offw : Word[32]))+val((capw : Word[32]))", "(n : Num)"], @int.asm_arith_tac),
          sd_fact("el_drop", [dst0, "val((offw : Word[32]))+val((capw : Word[32]))", "(n : Num)"], @int.asm_arith_tac),
          arw([l("EL_APPEND")]),
          @tactics.repeat_tac(seq([@class.cond_cases_tac, @tactics.try_tac(@logic.solve(@int.asm_arith_tac))])),
          sd_fact("el_drop", [dst0, "val((offw : Word[32]))+LENGTH(\{y})", "val((offw : Word[32]))+val((capw : Word[32]))+(n : Num)-val(offw)-LENGTH(\{y})"], @int.asm_arith_tac),
          @logic.have("val((offw : Word[32]))+LENGTH(\{y})+(val(offw)+val((capw : Word[32]))+(n : Num)-val(offw)-LENGTH(\{y})) == val(offw)+val(capw)+n", @int.asm_arith_tac),
          arw([]),
        ]),
      ),
      @logic.have(
        "LENGTH(take(val((capw : Word[32])),drop(val((offw : Word[32])),APPEND(take(val(offw),\{dst0}),APPEND(\{y},drop(val(offw)+LENGTH(\{y}),\{dst0})))))) == val(capw)",
        seq([@tactics.match_mp_tac(thm("length_take")), rw([thm("length_drop")]), @int.asm_arith_tac]),
      ),
      @tactics.thenl(
        @class.asm_cases_tac(tm("val((dst : Word[32]))+val((offw : Word[32])) < 4294967296")),
        @list.List([
          seq([
            sd_fact("val_add_nowrap", [word("dst"), word("offw")], @int.asm_arith_tac),
            arw([]),
          ]),
          seq([
            @logic.have("val((capw : Word[32])) == 0", @int.asm_arith_tac),
            arw([@wasm.thm("take"), thm("pts_nil")]),
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_dst_splice",
    "∀ dst : Word[32], ∀ offw : Word[32], ∀ capw : Word[32], ∀ dst0 : \{bs}, ∀ y : \{bs}, ∀ dy : \{bs}, ∀ b1 : \{bs}, " +
    "LENGTH(y)+LENGTH(dy) <= val(capw) && val(offw)+val(capw) <= LENGTH(dst0) && val(dst)+LENGTH(dst0) <= 4294967296 && " +
    "b1 == APPEND(take(LENGTH(y),take(val(capw),drop(val(offw),APPEND(take(val(offw),dst0),APPEND(y,drop(val(offw)+LENGTH(y),dst0))))))," +
    "APPEND(dy,drop(LENGTH(y)+LENGTH(dy),take(val(capw),drop(val(offw),APPEND(take(val(offw),dst0),APPEND(y,drop(val(offw)+LENGTH(y),dst0)))))))) → " +
    "star(pts(val(word_add(dst,offw)),b1),star(pts(val(dst),take(val(offw),dst0)),pts(val(dst)+val(offw)+val(capw),drop(val(offw)+val(capw),dst0)))) == " +
    "pts(val(dst),APPEND(take(val(offw),dst0),APPEND(APPEND(y,dy),drop(val(offw)+LENGTH(APPEND(y,dy)),dst0))))",
    seq([
      strip,
      sd_fact(
        "sd_dst_focus",
        [word("dst"), word("offw"), word("capw"), dst0, "APPEND(\{y},\{dy})"],
        seq([rw([l("LENGTH_APPEND")]), @int.asm_arith_tac]),
      ),
      @logic.split_conjs(),
      @logic.have(
        "LENGTH(take(val((offw : Word[32])),\{dst0})) == val(offw)",
        seq([@tactics.match_mp_tac(thm("length_take")), @int.asm_arith_tac]),
      ),
      @logic.have(
        "LENGTH(APPEND(take(val((offw : Word[32])),\{dst0}),APPEND(\{y},drop(val(offw)+LENGTH(\{y}),\{dst0})))) == LENGTH(\{dst0}) && " +
        "LENGTH(APPEND(take(val((offw : Word[32])),\{dst0}),APPEND(APPEND(\{y},\{dy}),drop(val(offw)+LENGTH(APPEND(\{y},\{dy})),\{dst0})))) == LENGTH(\{dst0})",
        seq([arw([l("LENGTH_APPEND"), thm("length_drop")]), @int.asm_arith_tac]),
      ),
      @logic.split_conjs(),
      @logic.have(
        "\{b1} == take(val((capw : Word[32])),drop(val((offw : Word[32])),APPEND(take(val(offw),\{dst0}),APPEND(APPEND(\{y},\{dy}),drop(val(offw)+LENGTH(APPEND(\{y},\{dy})),\{dst0})))))",
        seq([
          @logic.have(
            "LENGTH(take(val((capw : Word[32])),drop(val((offw : Word[32])),APPEND(take(val(offw),\{dst0}),APPEND(\{y},drop(val(offw)+LENGTH(\{y}),\{dst0})))))) == val(capw)",
            seq([@tactics.match_mp_tac(thm("length_take")), rw([thm("length_drop")]), @int.asm_arith_tac]),
          ),
          @logic.have(
            "LENGTH(take(LENGTH(\{y}),take(val((capw : Word[32])),drop(val((offw : Word[32])),APPEND(take(val(offw),\{dst0}),APPEND(\{y},drop(val(offw)+LENGTH(\{y}),\{dst0}))))))) == LENGTH(\{y})",
            seq([@tactics.match_mp_tac(thm("length_take")), @int.asm_arith_tac]),
          ),
          rw([l("LIST_EQ")]),
          @logic.have(
            "LENGTH(\{b1}) == val((capw : Word[32]))",
            seq([arw([l("LENGTH_APPEND"), thm("length_drop")]), @int.asm_arith_tac]),
          ),
          arw([]),
          @tactics.x_gen_tac(tm("(n : Num)")),
          @tactics.disch_tac,
          sd_fact(
            "sd_slice_byte",
            ["APPEND(take(val((offw : Word[32])),\{dst0}),APPEND(APPEND(\{y},\{dy}),drop(val(offw)+LENGTH(APPEND(\{y},\{dy})),\{dst0})))", "val((offw : Word[32]))", "val((capw : Word[32]))", "(n : Num)"],
            @int.asm_arith_tac,
          ),
          arw([l("EL_APPEND"), l("LENGTH_APPEND")]),
          @tactics.thenl(
            @class.cond_cases_tac,
            @list.List([
              // n < LENGTH(y)
              seq([
                sd_fact(
                  "el_take",
                  ["take(val((capw : Word[32])),drop(val((offw : Word[32])),APPEND(take(val(offw),\{dst0}),APPEND(\{y},drop(val(offw)+LENGTH(\{y}),\{dst0})))))", "LENGTH(\{y})", "(n : Num)"],
                  @int.asm_arith_tac,
                ),
                sd_fact(
                  "sd_slice_byte",
                  ["APPEND(take(val((offw : Word[32])),\{dst0}),APPEND(\{y},drop(val(offw)+LENGTH(\{y}),\{dst0})))", "val((offw : Word[32]))", "val((capw : Word[32]))", "(n : Num)"],
                  @int.asm_arith_tac,
                ),
                arw([l("EL_APPEND")]),
                @tactics.repeat_tac(seq([@class.cond_cases_tac, @tactics.try_tac(@logic.solve(@int.asm_arith_tac))])),
                @logic.have("val((offw : Word[32]))+(n : Num)-val(offw) == n", @int.asm_arith_tac),
                arw([]),
              ]),
              @tactics.thenl(
                @class.cond_cases_tac,
                @list.List([
                  // LENGTH(y) <= n < LENGTH(y)+LENGTH(dy)
                  seq([
                    @tactics.repeat_tac(seq([@class.cond_cases_tac, @tactics.try_tac(@logic.solve(@int.asm_arith_tac))])),
                    @logic.have("val((offw : Word[32]))+(n : Num)-val(offw) == n", @int.asm_arith_tac),
                    arw([]),
                  ]),
                  // LENGTH(y)+LENGTH(dy) <= n < val(capw)
                  seq([
                    sd_fact(
                      "el_drop",
                      ["take(val((capw : Word[32])),drop(val((offw : Word[32])),APPEND(take(val(offw),\{dst0}),APPEND(\{y},drop(val(offw)+LENGTH(\{y}),\{dst0})))))", "LENGTH(\{y})+LENGTH(\{dy})", "(n : Num)-LENGTH(\{y})-LENGTH(\{dy})"],
                      @int.asm_arith_tac,
                    ),
                    @logic.have("LENGTH(\{y})+LENGTH(\{dy})+((n : Num)-LENGTH(\{y})-LENGTH(\{dy})) == n", @int.asm_arith_tac),
                    sd_fact(
                      "sd_slice_byte",
                      ["APPEND(take(val((offw : Word[32])),\{dst0}),APPEND(\{y},drop(val(offw)+LENGTH(\{y}),\{dst0})))", "val((offw : Word[32]))", "val((capw : Word[32]))", "(n : Num)"],
                      @int.asm_arith_tac,
                    ),
                    arw([l("EL_APPEND")]),
                    @tactics.repeat_tac(seq([@class.cond_cases_tac, @tactics.try_tac(@logic.solve(@int.asm_arith_tac))])),
                    sd_fact("el_drop", [dst0, "val((offw : Word[32]))+LENGTH(\{y})", "val((offw : Word[32]))+(n : Num)-val(offw)-LENGTH(\{y})"], @int.asm_arith_tac),
                    sd_fact("el_drop", [dst0, "val((offw : Word[32]))+(LENGTH(\{y})+LENGTH(\{dy}))", "val((offw : Word[32]))+(n : Num)-val(offw)-(LENGTH(\{y})+LENGTH(\{dy}))"], @int.asm_arith_tac),
                    @logic.have("val((offw : Word[32]))+LENGTH(\{y})+(val(offw)+(n : Num)-val(offw)-LENGTH(\{y})) == val(offw)+n && val(offw)+(LENGTH(\{y})+LENGTH(\{dy}))+(val(offw)+n-val(offw)-(LENGTH(\{y})+LENGTH(\{dy}))) == val(offw)+n", @int.asm_arith_tac),
                    @logic.split_conjs(),
                    arw([]),
                  ]),
                ]),
              ),
            ]),
          ),
        ]),
      ),
      @tactics.pop_assum(eq_b1 => {
        @tactics.first_assum(pts_eq => {
          guard @basics.is_eq(@kernel.concl(pts_eq)) && @logic.head_name(@equal.lhs(@kernel.concl(pts_eq))) == "pts" else { return @tactics.no_tac }
          rw([eq_b1, pts_eq])
        })
      }),
    ]),
  )
  // 3. Extract sd_ft_tok_guard + witnesses (seed, base, out, ll, dd, q0) from sd_point at phase == 8, sub != 1.
  let args = sd_point_args()
  let view = args[2]
  let chunk = args[3]
  let guard_stmt = "∀ p : Word[32], ∀ src : Word[32], ∀ i : Word[32], ∀ dst : Word[32], ∀ off : Word[32], " +
    "∀ state : \{bs}, ∀ v : StreamDecState, ∀ view : \{bs}, ∀ chunk : \{bs}, ∀ n : Word[32], ∀ cap : Word[32], ∀ eof : Word[32], " +
    "∀ x : \{bs}, ∀ y : \{bs}, ∀ t : StreamDecState, ∀ rank : Num, " +
    "∀ buf : \{bs}, ∀ llroot : \{bs}, ∀ droot : \{bs}, ∀ left : \{bs}, ∀ right : \{bs}, ∀ ring : \{bs}, " +
    "sd_point(\{args.join(",")}) && 40960 <= LENGTH(view) && sd_at(view,12) == 8 && !(sd_at(view,108) == 1) && " +
    "LENGTH(chunk) == val(n) && LENGTH(buf) == val(cap) && LENGTH(llroot) == 1024 && LENGTH(droot) == 128 && " +
    "LENGTH(left) == 768 && LENGTH(right) == 256 && LENGTH(ring) == 32768 && " +
    "take(768,drop(4096,view)) == left && take(256,drop(5120,view)) == right && take(32768,drop(8192,view)) == ring && " +
    "val(p)+40960 <= 4294967296 && val(src)+val(i)+val(n) <= 4294967296 && val(dst)+val(off)+val(cap) <= 4294967296 → " +
    "(∃ seed : \{bs}, ∃ base : \{bs}, ∃ out : \{bs}, ∃ ll : \{sd_ns}, ∃ dd : \{sd_ns}, ∃ q0 : Num, " +
    "sd_running(view) && sd_account(view,v,x,y,t,seed,APPEND(base,x),out) && sd_alphabets(view,ll,dd) && " +
    "q0 == dec_bits(t) && " +
    "sd_ft_tok_guard(p,src,i,n,dst,off,cap,word(sd_at(view,0)),word(sd_at(view,4)),word(sd_at(view,44)),word(sd_at(view,48))," +
    "word(sd_at(view,52)),word(sd_at(view,56)),word(sd_at(view,60)),word(sd_at(view,68)),word(sd_at(view,76)),word(sd_at(view,108))," +
    "base,chunk,buf,llroot,droot,left,right,ring,ll,dd,q0) && " +
    "(sd_at(view,108) == 0 && sd_at(view,68) == 0 && sd_at(view,76) == 0 → " +
    "sd_boundary(t,seed,sd_at(view,44),APPEND(base,x),out,out,q0,Tokens(sd_at(view,16) == 1,ll,dd)) && " +
    "sd_at(view,72) == 0 && sd_at(view,104) == 0))"
  let _ = lemma(
    "sd_point_fast_guard",
    guard_stmt,
    seq([
      strip,
      sd_fact("sd_point_open", args, @int.asm_arith_tac),
      @logic.split_conjs(),
      @tactics.first_assum(acc => {
        guard @logic.head_name(@kernel.concl(acc)) == "sd_account" else { return @tactics.no_tac }
        let afs = sd_unfold("sd_account", acc)
        let res = afs[1]
        seq([
          @tactics.assume_tac(res),
          @tactics.mp_tac(
            sd_instance("sd_parse_token_open", [
              ("(state : \{bs})", view),
              ("(c : \{bs})", "APPEND((base : \{bs}),(x : \{bs}))"),
            ]),
          ),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              arw([]),
              @tactics.disch_then(ex => @tactics.strip_assume_tac(ex)),
            ]),
          ),
        ])
      }),
      @tactics.first_assum(tp => {
        guard @logic.head_name(@kernel.concl(tp)) == "sd_token_prefix" else { return @tactics.no_tac }
        let tfs = sd_unfold("sd_token_prefix", tp)
        seq([
          @tactics.assume_tac(tfs[0]),
          @tactics.assume_tac(tfs[1]),
        ])
      }),
      sd_fact("sd_token_search_tables", [view, ll, dd], arw([])),
      @logic.split_conjs(),
      @logic.have(
        "LENGTH(\{ll}) <= 288 && LENGTH(\{dd}) <= 32 && sd_canonical((left : \{bs}),0,\{ll},15) && sd_canonical((right : \{bs}),0,\{dd},15)",
        seq([
          @tactics.first_assum(al => {
            guard @logic.head_name(@kernel.concl(al)) == "sd_alphabets" else { return @tactics.no_tac }
            let afs = sd_unfold("sd_alphabets", al)
            seq([
              @tactics.assume_tac(afs[0]),
              @tactics.assume_tac(afs[1]),
              sd_fact("sd_alphabet_slices", [view, ll, dd], arw([])),
              @tactics.pop_assum(eq_al => seq([@tactics.mp_tac(@kernel.eq_mp(eq_al, al)), arw([]), strip, arw([])])),
            ])
          }),
        ]),
      ),
      @logic.split_conjs(),
      sd_witness(["(seed : \{bs})", "(base : \{bs})", "(out : \{bs})", ll, dd, "dec_bits((t : StreamDecState))"]),
      @tactics.first_assum(pt => {
        guard @logic.head_name(@kernel.concl(pt)) == "sd_point" else { return @tactics.no_tac }
        let pfs = sd_unfold("sd_point", pt)
        seq((pfs[:10].to_owned() + [pfs[11]]).map(u => @tactics.assume_tac(u)))
      }),
      @tactics.first_assum(rn => {
        guard @logic.head_name(@kernel.concl(rn)) == "sd_running" else { return @tactics.no_tac }
        let rfs = sd_unfold("sd_running", rn)
        let cfs = sd_unfold("sd_common", rfs[2])
        let prfs = sd_unfold("sd_private", rfs[3])
        seq((cfs + prfs).map(u => @tactics.assume_tac(u)))
      }),
      @tactics.first_assum(res => {
        guard @logic.head_name(@kernel.concl(res)) == "sd_residual" else { return @tactics.no_tac }
        let rfs = sd_unfold("sd_residual", res)
        seq(rfs[:7].to_owned().map(u => @tactics.assume_tac(u)))
      }),
      @logic.have(
        "val((word(sd_at(\{view},0)) : Word[32])) == sd_at(view,0) && " +
        "val((word(sd_at(view,4)) : Word[32])) == sd_at(view,4) && " +
        "val((word(sd_at(view,44)) : Word[32])) == sd_at(view,44) && " +
        "val((word(sd_at(view,48)) : Word[32])) == sd_at(view,48) && " +
        "val((word(sd_at(view,52)) : Word[32])) == sd_at(view,52) && " +
        "val((word(sd_at(view,56)) : Word[32])) == sd_at(view,56) && " +
        "val((word(sd_at(view,60)) : Word[32])) == sd_at(view,60) && " +
        "val((word(sd_at(view,68)) : Word[32])) == sd_at(view,68) && " +
        "val((word(sd_at(view,76)) : Word[32])) == sd_at(view,76) && " +
        "val((word(sd_at(view,108)) : Word[32])) == sd_at(view,108)",
        seq([
          rw([w("VAL_WORD"), w("DIMINDEX_32")]),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.match_mp_tac(a("MOD_LT")),
          rw([thm("sd_at_bound")]),
        ]),
      ),
      @logic.split_conjs(),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          // 1. sd_running(view)
          @tactics.first_assum(t => @tactics.accept_tac(t)),
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([
              // 2. sd_account
              @tactics.first_assum(t => @tactics.accept_tac(t)),
              @tactics.thenl(
                @tactics.conj_tac,
                @list.List([
                  // 3. sd_alphabets
                  @tactics.first_assum(t => @tactics.accept_tac(t)),
                  @tactics.thenl(
                    @tactics.conj_tac,
                    @list.List([
                      // 4. dec_bits(t) == dec_bits(t)
                      rw([]),
                      @tactics.thenl(
                        @tactics.conj_tac,
                        @list.List([
                          // 5. sd_ft_tok_guard
                          seq([
                            rw([thm("sd_ft_tok_guard")]),
                            @tactics.repeat_tac(@tactics.conj_tac),
                            @tactics.first(
                              @list.List([
                                @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                                @logic.solve(arw([])),
                                @logic.solve(@int.asm_arith_tac),
                                seq([
                                  @tactics.disch_tac,
                                  @logic.have(
                                    "dec_bits((t : StreamDecState))+sd_at(\{view},52) == 8*(LENGTH((base : \{bs}))+sd_at(view,0))",
                                    seq([
                                      @tactics.undisch_tac(tm("dec_exact((t : StreamDecState),LENGTH(APPEND((base : \{bs}),(x : \{bs}))))")),
                                      rw([thm("dec_exact"), l("LENGTH_APPEND")]),
                                      @int.asm_arith_tac,
                                    ]),
                                  ),
                                  @logic.have(
                                    "APPEND((base : \{bs}),\{chunk}) == APPEND(APPEND(base,(x : \{bs})),drop(LENGTH((x : \{bs})),\{chunk}))",
                                    seq([
                                      @tactics.first_assum(eq_x => {
                                        guard @basics.is_eq(@kernel.concl(eq_x)) && @basics.aconv(@equal.lhs(@kernel.concl(eq_x)), tm("(x : \{bs})")) else { return @tactics.no_tac }
                                        @tactics.conv_tac(@equal.rand_conv(@equal.land_conv(@equal.rand_conv(@simp.pure_once_rewrite_conv(ths([eq_x]))))))
                                      }),
                                      rw([@equal.gsym(l("APPEND_ASSOC")), thm("bulk_join")]),
                                    ]),
                                  ),
                                  sd_fact(
                                    "dec_prefix_bits",
                                    ["dec_width((t : StreamDecState))", "APPEND((base : \{bs}),(x : \{bs}))", "drop(LENGTH((x : \{bs})),\{chunk})", "dec_bits((t : StreamDecState))"],
                                    seq([rw([l("LENGTH_APPEND")]), @int.asm_arith_tac]),
                                  ),
                                  @logic.split_conjs(),
                                  @tactics.thenl(
                                    @tactics.conj_tac,
                                    @list.List([
                                      seq([arw([]), @int.asm_arith_tac]),
                                      arw([]),
                                    ]),
                                  ),
                                ]),
                              ]),
                            ),
                          ]),
                          // 6. Clean boundary implication
                          seq([
                            @tactics.disch_then(h => @tactics.strip_assume_tac(h)),
                            @tactics.first_x_assum(tp => {
                              guard @logic.head_name(@kernel.concl(tp)) == "sd_token_prefix" else { return @tactics.no_tac }
                              @tactics.mp_tac(tp)
                            }),
                            rw([thm("sd_token_prefix")]),
                            @tactics.thenl(
                              @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
                              @list.List([
                                seq([
                                  @tactics.first_x_assum(cp => {
                                    guard @logic.head_name(@kernel.concl(cp)) == "sd_code_prefix" else { return @tactics.no_tac }
                                    @tactics.mp_tac(cp)
                                  }),
                                  arw([thm("sd_code_prefix"), thm("fixed_prefix"), a("ADD_CLAUSES")]),
                                  @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
                                  @tactics.thenl(
                                    @tactics.conj_tac,
                                    @list.List([
                                      seq([
                                        @tactics.first_x_assum(bd => {
                                          guard @logic.head_name(@kernel.concl(bd)) == "sd_boundary" else { return @tactics.no_tac }
                                          @tactics.mp_tac(bd)
                                        }),
                                        arw([]),
                                        @tactics.disch_then(t => @tactics.accept_tac(t)),
                                      ]),
                                      arw([]),
                                    ]),
                                  ),
                                ]),
                                // sub == 1, 2, or sd_distance_prefix -> impossible when sub == 0 && ph == 8
                                @int.asm_arith_tac,
                                @int.asm_arith_tac,
                                seq([
                                  @tactics.first_x_assum(dp => {
                                    guard @logic.head_name(@kernel.concl(dp)) == "sd_distance_prefix" else { return @tactics.no_tac }
                                    @tactics.mp_tac(dp)
                                  }),
                                  rw([thm("sd_distance_prefix")]),
                                  @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
                                  @int.asm_arith_tac,
                                ]),
                              ]),
                            ),
                          ]),
                        ]),
                      ),
                    ]),
                  ),
                ]),
              ),
            ]),
          ),
        ]),
      ),
    ]),
  )
  // 4. Abstract image predicate & concrete payload bridge for a fast_tokens == 1 transition.
  let view_v = "(view : \{bs})"
  let next_v = "(next : \{bs})"
  let c40_next = "word_add((c40 : Word[32]),word_sub((o1 : Word[32]),(c4 : Word[32])))"
  let unchanged = [16, 20, 64, 80, 84, 88, 92, 96, 100, 116]
  let fast_img_body = "LENGTH(\{next_v}) == LENGTH(\{view_v}) && drop(40960,next) == drop(40960,view) && " +
    "sd_frame_same(view,next) && sd_token_scratch_eq(view,next) && take(32768,drop(8192,next)) == (r1 : \{bs}) && " +
    "sd_at(next,0) == val((u1 : Word[32])) && sd_at(next,4) == val((o1 : Word[32])) && sd_at(next,12) == 8 && " +
    "sd_at(next,40) == val((c40n : Word[32])) && sd_at(next,48) == val((h1 : Word[32])) && sd_at(next,52) == val((n1 : Word[32])) && " +
    "sd_at(next,56) == val((hi1 : Word[32])) && sd_at(next,60) == val((p1 : Word[32])) && " +
    "sd_at(next,68) == 0 && sd_at(next,72) == 0 && sd_at(next,76) == 0 && sd_at(next,104) == 0 && sd_at(next,108) == 0 && " +
    unchanged.map(k => "sd_at(next,\{k}) == sd_at(view,\{k})").join(" && ")
  def(
    "sd_fast_image",
    "sd_fast_image(\{view_v},\{next_v},(u1 : Word[32]),(o1 : Word[32]),(c40n : Word[32]),(h1 : Word[32]),(n1 : Word[32]),(hi1 : Word[32]),(p1 : Word[32]),(r1 : \{bs})) == (\{fast_img_body})",
  )
  let old_cells = sd_phase_cells(word("r10"), sd_parts32())
  let old_view = sd_bytes32(old_cells)
  let next_cells = sd_fast_next_cells()
  let next_view = sd_bytes32(next_cells)
  let payload_vars = sd_parts32() + [
    "(r10 : Word[32])", "(u1 : Word[32])", "(o1 : Word[32])", "(h1 : Word[32])",
    "(n1 : Word[32])", "(hi1 : Word[32])", "(p1 : Word[32])",
    "(llroot1 : \{bs})", "(droot1 : \{bs})", "(r1 : \{bs})",
  ]
  let payload_goal = @bool.list_mk_forall(
    @list.List(payload_vars.map(tm)),
    tm(
      "LENGTH((scratch : \{bs})) == 8072 && LENGTH((ring : \{bs})) == 32768 && " +
      "LENGTH((llroot1 : \{bs})) == 1024 && LENGTH((droot1 : \{bs})) == 128 && LENGTH((r1 : \{bs})) == 32768 && " +
      "(c68 : Word[32]) == word(0) && (c76 : Word[32]) == word(0) && (c108 : Word[32]) == word(0) && " +
      "sd_at(\{old_view},72) == 0 && sd_at(\{old_view},104) == 0 → " +
      "sd_fast_image(\{old_view},\{next_view},u1,o1,\{c40_next},h1,n1,hi1,p1,r1)",
    ),
  )
  let _ = @logic.lemma_term(
    "sd_fast_payload_image",
    payload_goal,
    seq([
      strip,
      sd_fact("sd_scratch_replace_props", ["(scratch : \{bs})", "(llroot1 : \{bs})", "(droot1 : \{bs})"], @int.asm_arith_tac),
      @logic.split_conjs(),
      sd_fact("sd_payload_ranges", old_cells[:31].to_owned() + [old_cells[32], old_cells[31]], arw([])),
      sd_fact("sd_payload_ranges", next_cells[:31].to_owned() + [next_cells[32], next_cells[31]], arw([])),
      @logic.split_conjs(),
      @logic.have(
        "sd_token_scratch_eq(\{old_view},\{next_view})",
        seq([
          rw([thm("sd_token_scratch_eq")]),
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([
              seq([
                @tactics.mp_tac(@equal.conv_rule(@calc_num.num_reduce_conv, at("sd_subslice", [old_view, "120", "8072", "0", "1928"]))),
                @tactics.thenl(@tactics.ants_tac, @list.List([@int.asm_arith_tac, @tactics.disch_then(t => @tactics.assume_tac(@equal.sym(t)))])),
                @tactics.mp_tac(@equal.conv_rule(@calc_num.num_reduce_conv, at("sd_subslice", [next_view, "120", "8072", "0", "1928"]))),
                @tactics.thenl(@tactics.ants_tac, @list.List([@int.asm_arith_tac, @tactics.disch_then(t => @tactics.assume_tac(@equal.sym(t)))])),
                arw([@wasm.thm("drop")]),
              ]),
              seq([
                @tactics.mp_tac(@equal.conv_rule(@calc_num.num_reduce_conv, at("sd_subslice", [old_view, "120", "8072", "3080", "4992"]))),
                @tactics.thenl(@tactics.ants_tac, @list.List([@int.asm_arith_tac, @tactics.disch_then(t => @tactics.assume_tac(@equal.sym(t)))])),
                @tactics.mp_tac(@equal.conv_rule(@calc_num.num_reduce_conv, at("sd_subslice", [next_view, "120", "8072", "3080", "4992"]))),
                @tactics.thenl(@tactics.ants_tac, @list.List([@int.asm_arith_tac, @tactics.disch_then(t => @tactics.assume_tac(@equal.sym(t)))])),
                arw([]),
              ]),
            ]),
          ),
        ]),
      ),
      @logic.have(
        "val((word(8) : Word[32])) == 8",
        seq([rw([w("VAL_WORD"), w("DIMINDEX_32")]), @tactics.conv_tac(@calc_num.num_reduce_conv)]),
      ),
      @logic.have(
        "val((c72 : Word[32])) == 0 && val((c104 : Word[32])) == 0",
        seq([
          @tactics.undisch_tac(tm("sd_at(\{old_view},72) == 0")),
          @tactics.undisch_tac(tm("sd_at(\{old_view},104) == 0")),
          rw([thm("sd_payload_cells")]),
          strip,
          arw([]),
        ]),
      ),
      @logic.split_conjs(),
      arw([thm("sd_fast_image"), thm("sd_frame_same"), thm("sd_payload_cells"), w("VAL_WORD_0")]),
    ]),
  )
  // 5. Abstract lift of a fast_tokens == 1 step (`sd_ft_one`) directly to `sd_point` + strict rank decrease!
  let step_vars = [
    "(state : \{bs})", "(v : StreamDecState)", view_v, next_v,
    "(chunk : \{bs})", "(n : Word[32])", "(cap : Word[32])", "(eof : Word[32])",
    "(x : \{bs})", "(y : \{bs})", "(t : StreamDecState)", "(rank : Num)",
    "(seed : \{bs})", "(base : \{bs})", "(out : \{bs})", "(ll : \{sd_ns})", "(dd : \{sd_ns})",
    "(ring : \{bs})", "(buf : \{bs})", "(r1 : \{bs})", "(b1 : \{bs})",
    "(c0 : Word[32])", "(c4 : Word[32])", "(c40 : Word[32])", "(c44 : Word[32])",
    "(c52 : Word[32])", "(c56 : Word[32])", "(c60 : Word[32])",
    "(u1 : Word[32])", "(o1 : Word[32])", "(h1 : Word[32])", "(n1 : Word[32])",
    "(hi1 : Word[32])", "(p1 : Word[32])", "(k : Num)", "(q0 : Num)", "(q1 : Num)",
  ]
  let step_pre = "40960 <= LENGTH(\{view_v}) && LENGTH((ring : \{bs})) == 32768 && " +
    "LENGTH((buf : \{bs})) == val((cap : Word[32])) && LENGTH((chunk : \{bs})) == val((n : Word[32])) && " +
    "take(32768,drop(8192,view)) == ring && " +
    "sd_at(view,0) == val((c0 : Word[32])) && sd_at(view,4) == val((c4 : Word[32])) && sd_at(view,12) == 8 && " +
    "sd_at(view,40) == val((c40 : Word[32])) && sd_at(view,44) == val((c44 : Word[32])) && sd_at(view,52) == val((c52 : Word[32])) && " +
    "sd_at(view,56) == val((c56 : Word[32])) && sd_at(view,60) == val((c60 : Word[32])) && " +
    "sd_at(view,68) == 0 && sd_at(view,72) == 0 && sd_at(view,76) == 0 && sd_at(view,104) == 0 && sd_at(view,108) == 0 && " +
    "sd_point(state,v,view,chunk,n,cap,eof,x,y,t,rank) && " +
    "sd_running(view) && sd_account(view,v,x,y,t,seed,APPEND(base,x),out) && sd_alphabets(view,ll,dd) && " +
    "q0 == dec_bits(t) && sd_boundary(t,seed,sd_at(view,44),APPEND(base,x),out,out,q0,Tokens(sd_at(view,16) == 1,ll,dd)) && " +
    "0 < k && val(c0) <= val((u1 : Word[32])) && val(u1) <= val(n) && val(c4) < val((o1 : Word[32])) && val(o1) <= val(cap) && " +
    "val((n1 : Word[32])) < 8 && val((hi1 : Word[32])) <= 32768 && val((p1 : Word[32])) < 32768 && q0 < q1 && " +
    "q1+val(n1) == 8*(LENGTH(base)+val(u1)) && val((h1 : Word[32])) == le_bits(APPEND(base,chunk),q1,val(n1)) && " +
    "sd_fast_trace(k,ll,dd,APPEND(base,chunk),val(c44),q0,val(c56),val(c60),val(c4),ring,buf,q1,val(hi1),val(p1),val(o1),r1,b1) && " +
    "(LENGTH(r1) == 32768 → sd_fast_image(view,next,u1,o1,\{c40_next},h1,n1,hi1,p1,r1))"
  let step_post = "∃ a : \{bs}, ∃ dy : \{bs}, ∃ u : StreamDecState, " +
    "LENGTH(a) == val(u1)-val(c0) && LENGTH(dy) == val(o1)-val(c4) && LENGTH(r1) == 32768 && " +
    "b1 == APPEND(take(val(c4),buf),APPEND(dy,drop(val(o1),buf))) && " +
    "sd_point(state,v,next,chunk,n,cap,eof,APPEND(x,a),APPEND(y,dy),u,\{sd_point_work(next_v)}) && " +
    "\{sd_point_work(next_v)} < rank"
  let step_goal = @bool.list_mk_forall(
    @list.List(step_vars.map(tm)),
    tm("\{step_pre} → (\{step_post})"),
  )
  let _ = @logic.lemma_term(
    "sd_fast_point_step",
    step_goal,
    seq([
      strip,
      // Unpack sd_point (scalar facts only), and sd_account/sd_residual/sd_history
      @tactics.first_assum(pt => {
        guard @logic.head_name(@kernel.concl(pt)) == "sd_point" else { return @tactics.no_tac }
        let pfs = sd_unfold("sd_point", pt)
        seq((pfs[:10].to_owned() + [pfs[11]]).map(u => @tactics.assume_tac(u)))
      }),
      @tactics.first_assum(acc => {
        guard @logic.head_name(@kernel.concl(acc)) == "sd_account" else { return @tactics.no_tac }
        let afs = sd_unfold("sd_account", acc)
        let rfs = sd_unfold("sd_residual", afs[1])
        let hfs = sd_unfold("sd_history", rfs[6])
        seq((afs + rfs[:7].to_owned() + hfs).map(u => @tactics.assume_tac(u)))
      }),
      // Convert ring_tracks(sd_ring(view), ...) to ring_tracks(sd_slots(ring), ...) and extract sd_at(view, 60) < 32768
      @tactics.first_assum(rn => {
        guard @logic.head_name(@kernel.concl(rn)) == "sd_running" else { return @tactics.no_tac }
        let cfs = sd_unfold("sd_common", sd_unfold("sd_running", rn)[2])
        @tactics.assume_tac(cfs[13])
      }),
      sd_fact("sd_window_tracks", [view_v, "(ring : \{bs})", "val((c60 : Word[32]))", "APPEND(REVERSE((out : \{bs})),REVERSE((seed : \{bs})))"], seq([arw([]), @int.asm_arith_tac])),
      @logic.have(
        "ring_tracks(sd_slots((ring : \{bs})),val((c60 : Word[32])),APPEND(REVERSE((out : \{bs})),REVERSE((seed : \{bs}))))",
        seq([
          @tactics.first_x_assum(rt => {
            guard @logic.head_name(@kernel.concl(rt)) == "ring_tracks" else { return @tactics.no_tac }
            @tactics.mp_tac(rt)
          }),
          arw([]),
          @tactics.disch_then(t => @tactics.accept_tac(t)),
        ]),
      ),
      @logic.have(
        "val((cap : Word[32])) < 4294967296",
        seq([@tactics.mp_tac(at("sd_word_cost", [word("cap")])), @int.asm_arith_tac]),
      ),
      // Restrict sd_fast_trace and le_bits to cs = APPEND(APPEND(base, x), take(val(u1)-val(c0), drop(val(c0), chunk)))
      @logic.have(
        "LENGTH(take(val((u1 : Word[32]))-val((c0 : Word[32])),drop(val(c0),(chunk : \{bs})))) == val(u1)-val(c0)",
        seq([@tactics.match_mp_tac(thm("length_take")), rw([thm("length_drop")]), @int.asm_arith_tac]),
      ),
      @logic.have(
        "APPEND((x : \{bs}),take(val((u1 : Word[32]))-val((c0 : Word[32])),drop(val(c0),(chunk : \{bs})))) == take(val(u1),chunk)",
        seq([
          rw([l("LIST_EQ"), l("LENGTH_APPEND")]),
          @logic.have("LENGTH(take(val((u1 : Word[32])),(chunk : \{bs}))) == val(u1)", seq([@tactics.match_mp_tac(thm("length_take")), @int.asm_arith_tac])),
          arw([]),
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([
              @int.asm_arith_tac,
              seq([
                @tactics.x_gen_tac(tm("(j : Num)")),
                @tactics.disch_tac,
                sd_fact("el_take", ["(chunk : \{bs})", "val((u1 : Word[32]))", "(j : Num)"], @int.asm_arith_tac),
                arw([l("EL_APPEND")]),
                @tactics.thenl(
                  @class.cond_cases_tac,
                  @list.List([
                    seq([
                      @tactics.first_assum(eq_x => {
                        guard @basics.is_eq(@kernel.concl(eq_x)) && @basics.aconv(@equal.lhs(@kernel.concl(eq_x)), tm("(x : \{bs})")) else { return @tactics.no_tac }
                        @simp.pure_once_rewrite_tac(ths([eq_x]))
                      }),
                      sd_fact("el_take", ["(chunk : \{bs})", "LENGTH((x : \{bs}))", "(j : Num)"], @int.asm_arith_tac),
                      arw([]),
                    ]),
                    seq([
                      sd_fact("sd_slice_byte", ["(chunk : \{bs})", "val((c0 : Word[32]))", "val((u1 : Word[32]))-val((c0 : Word[32]))", "(j : Num)-LENGTH((x : \{bs}))"], @int.asm_arith_tac),
                      @logic.have("val((c0 : Word[32]))+((j : Num)-LENGTH((x : \{bs}))) == j", @int.asm_arith_tac),
                      arw([]),
                    ]),
                  ]),
                ),
              ]),
            ]),
          ),
        ]),
      ),
      @tactics.then_tac(
        @tactics.subgoal_then(
          tm("APPEND((base : \{bs}),(chunk : \{bs})) == APPEND(APPEND(APPEND(base,(x : \{bs})),take(val((u1 : Word[32]))-val((c0 : Word[32])),drop(val(c0),chunk))),drop(val(u1),chunk))"),
          eq_ap => seq([
            @tactics.assume_tac(eq_ap),
            // Apply sd_fast_trace_prefix to get sd_fast_trace on cs
            @logic.have(
              "sd_fast_trace((k : Num),\{ll},\{dd},APPEND(APPEND((base : \{bs}),(x : \{bs})),take(val((u1 : Word[32]))-val((c0 : Word[32])),drop(val(c0),(chunk : \{bs})))),val((c44 : Word[32])),\{q0},val((c56 : Word[32])),val((c60 : Word[32])),val((c4 : Word[32])),(ring : \{bs}),(buf : \{bs}),\{q1},val((hi1 : Word[32])),val((p1 : Word[32])),val((o1 : Word[32])),(r1 : \{bs}),(b1 : \{bs}))",
              seq([
                @tactics.mp_tac(
                  at("sd_fast_trace_prefix", [
                    "(k : Num)", ll, dd,
                    "APPEND(APPEND((base : \{bs}),(x : \{bs})),take(val((u1 : Word[32]))-val((c0 : Word[32])),drop(val(c0),(chunk : \{bs}))))",
                    "drop(val((u1 : Word[32])),(chunk : \{bs}))",
                    "val((c44 : Word[32]))", q0, "val((c56 : Word[32]))", "val((c60 : Word[32]))", "val((c4 : Word[32]))",
                    "(ring : \{bs})", "(buf : \{bs})", q1, "val((hi1 : Word[32]))", "val((p1 : Word[32]))", "val((o1 : Word[32]))",
                    "(r1 : \{bs})", "(b1 : \{bs})",
                  ]),
                ),
                @tactics.thenl(
                  @tactics.ants_tac,
                  @list.List([
                    @tactics.thenl(
                      @tactics.conj_tac,
                      @list.List([
                        seq([rw([l("LENGTH_APPEND")]), @int.asm_arith_tac]),
                        seq([
                          rw([@equal.sym(eq_ap)]),
                          @tactics.first_assum(t => @tactics.accept_tac(t)),
                        ]),
                      ]),
                    ),
                    @tactics.disch_then(t => @tactics.accept_tac(t)),
                  ]),
                ),
              ]),
            ),
            // Apply sd_fast_trace_walk on cs
            @logic.have(
              "∃ dy : \{bs}, LENGTH(dy) == val((o1 : Word[32]))-val((c4 : Word[32])) && LENGTH(dy) <= 258*(\{q1}-\{q0}) && " +
              "LENGTH((r1 : \{bs})) == 32768 && val((p1 : Word[32])) < 32768 && LENGTH((b1 : \{bs})) == LENGTH((buf : \{bs})) && " +
              "val((hi1 : Word[32])) == ring_len(LENGTH(APPEND(REVERSE(APPEND((out : \{bs}),dy)),REVERSE((seed : \{bs}))))) && " +
              "ring_tracks(sd_slots(r1),val(p1),APPEND(REVERSE(APPEND(out,dy)),REVERSE(seed))) && " +
              "b1 == APPEND(take(val(c4),buf),APPEND(dy,drop(val(o1),buf))) && " +
              "(∀ z : \{bs}, ∀ limit : Option[Num], within_limit(limit,LENGTH(out)+(val(o1)-val(c4))) → " +
              "seed_walk(1+(8*LENGTH(APPEND(APPEND(APPEND(base,(x : \{bs})),take(val((u1 : Word[32]))-val((c0 : Word[32])),drop(val(c0),(chunk : \{bs})))),z))-q0),seed,limit,val((c44 : Word[32])),APPEND(APPEND(APPEND(base,x),take(val(u1)-val(c0),drop(val(c0),chunk))),z),ZState(q0,REVERSE(out),Tokens(sd_at(\{view_v},16) == 1,ll,dd))) == " +
              "seed_walk(1+(8*LENGTH(APPEND(APPEND(APPEND(base,x),take(val(u1)-val(c0),drop(val(c0),chunk))),z))-q1),seed,limit,val(c44),APPEND(APPEND(APPEND(base,x),take(val(u1)-val(c0),drop(val(c0),chunk))),z),ZState(q1,REVERSE(APPEND(out,dy)),Tokens(sd_at(view,16) == 1,ll,dd))))",
              seq([
                @tactics.mp_tac(
                  at("sd_fast_trace_walk", [
                    "(k : Num)", ll, dd,
                    "APPEND(APPEND((base : \{bs}),(x : \{bs})),take(val((u1 : Word[32]))-val((c0 : Word[32])),drop(val(c0),(chunk : \{bs}))))",
                    "(seed : \{bs})", "(out : \{bs})", "val((c44 : Word[32]))", "sd_at(\{view_v},16) == 1",
                    q0, "val((c56 : Word[32]))", "val((c60 : Word[32]))", "val((c4 : Word[32]))", "(ring : \{bs})", "(buf : \{bs})",
                    q1, "val((hi1 : Word[32]))", "val((p1 : Word[32]))", "val((o1 : Word[32]))", "(r1 : \{bs})", "(b1 : \{bs})",
                  ]),
                ),
                @tactics.thenl(
                  @tactics.ants_tac,
                  @list.List([
                    seq([
                      @tactics.repeat_tac(@tactics.conj_tac),
                      @tactics.first(
                        @list.List([
                          @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
                          @logic.solve(arw([])),
                          @logic.solve(@int.asm_arith_tac),
                        ]),
                      ),
                    ]),
                    @tactics.disch_then(t => @tactics.accept_tac(t)),
                  ]),
                ),
              ]),
            ),
            @tactics.first_x_assum(ex_dy => {
              guard @basics.is_exists(@kernel.concl(ex_dy)) else { return @tactics.no_tac }
              @tactics.strip_assume_tac(ex_dy)
            }),
            // Now LENGTH(r1) == 32768 is known! Unpack sd_fast_image and sd_frame_same!
            @tactics.first_x_assum(fi => {
              guard @basics.is_imp(@kernel.concl(fi)) && @logic.head_name(@basics.dest_imp(@kernel.concl(fi)).1) == "sd_fast_image" else { return @tactics.no_tac }
              @tactics.first_assum(lr1 => {
                guard @basics.aconv(@kernel.concl(lr1), tm("LENGTH((r1 : \{bs})) == 32768")) else { return @tactics.no_tac }
                seq(sd_unfold("sd_fast_image", @bool.mp(fi, lr1)).map(u => @tactics.assume_tac(u)))
              })
            }),
            @tactics.first_assum(fs => {
              guard @logic.head_name(@kernel.concl(fs)) == "sd_frame_same" && @basics.aconv(parts(@kernel.concl(fs))[0], tm(view_v)) else { return @tactics.no_tac }
              seq(sd_unfold("sd_frame_same", fs).map(u => @tactics.assume_tac(u)))
            }),
            // Restrict le_bits(APPEND(base, chunk), q1, val(n1)) to cs!
            @logic.have(
              "val((h1 : Word[32])) == le_bits(APPEND(APPEND((base : \{bs}),(x : \{bs})),take(val((u1 : Word[32]))-val((c0 : Word[32])),drop(val(c0),(chunk : \{bs})))),\{q1},val((n1 : Word[32])))",
              seq([
                sd_fact(
                  "dec_prefix_bits",
                  ["val((n1 : Word[32]))", "APPEND(APPEND((base : \{bs}),(x : \{bs})),take(val((u1 : Word[32]))-val((c0 : Word[32])),drop(val(c0),(chunk : \{bs}))))", "drop(val((u1 : Word[32])),(chunk : \{bs}))", q1],
                  seq([rw([thm("in_bits"), l("LENGTH_APPEND")]), @int.asm_arith_tac]),
                ),
                @logic.split_conjs(),
                @tactics.first_assum(eq_h1 => {
                  guard @basics.is_eq(@kernel.concl(eq_h1)) && @basics.aconv(@equal.lhs(@kernel.concl(eq_h1)), tm("val((h1 : Word[32]))")) else { return @tactics.no_tac }
                  let h1_cs = @simp.pure_once_rewrite_rule(ths([eq_ap]))(eq_h1)
                  @tactics.first_assum(dpb => {
                    guard @basics.is_eq(@kernel.concl(dpb)) && @logic.head_name(@equal.lhs(@kernel.concl(dpb))) == "le_bits" else { return @tactics.no_tac }
                    rw([h1_cs, dpb])
                  })
                }),
              ]),
            ),
            @logic.have(
              "sd_at(\{next_v},48) == le_bits(APPEND(APPEND((base : \{bs}),(x : \{bs})),take(val((u1 : Word[32]))-val((c0 : Word[32])),drop(val(c0),(chunk : \{bs})))),\{q1},val((n1 : Word[32])))",
              seq([
                @tactics.first_assum(eq_n48 => {
                  guard @basics.is_eq(@kernel.concl(eq_n48)) && @basics.aconv(@equal.lhs(@kernel.concl(eq_n48)), tm("sd_at(\{next_v},48)")) else { return @tactics.no_tac }
                  @tactics.first_assum(eq_h1cs => {
                    guard @basics.is_eq(@kernel.concl(eq_h1cs)) && @basics.aconv(@equal.rhs(@kernel.concl(eq_h1cs)), tm("le_bits(APPEND(APPEND((base : \{bs}),(x : \{bs})),take(val((u1 : Word[32]))-val((c0 : Word[32])),drop(val(c0),(chunk : \{bs})))),\{q1},val((n1 : Word[32])))")) else { return @tactics.no_tac }
                    rw([eq_n48, eq_h1cs])
                  })
                }),
              ]),
            ),
            // Prove sd_boundary_extend -> dec_demand(t, a, dy) && sd_boundary(u, ...)
            @logic.have(
              "dec_demand((t : StreamDecState),take(val((u1 : Word[32]))-val((c0 : Word[32])),drop(val(c0),(chunk : \{bs}))),(dy : \{bs})) && " +
              "sd_boundary(sd_checkpoint(t,APPEND((base : \{bs}),(x : \{bs})),(out : \{bs}),take(val(u1)-val(c0),drop(val(c0),chunk)),dy,\{q1},val((n1 : Word[32]))),(seed : \{bs}),val((c44 : Word[32])),APPEND(APPEND(base,x),take(val(u1)-val(c0),drop(val(c0),chunk))),APPEND(out,dy),APPEND(out,dy),q1,Tokens(sd_at(\{view_v},16) == 1,\{ll},\{dd}))",
              seq([
                rw([thm("sd_checkpoint")]),
                @tactics.mp_tac(
                  at("sd_boundary_extend", [
                    "(seed : \{bs})", "val((c44 : Word[32]))", "APPEND((base : \{bs}),(x : \{bs}))", "(out : \{bs})", "(out : \{bs})", q0,
                    "Tokens(sd_at(\{view_v},16) == 1,\{ll},\{dd})", "(t : StreamDecState)",
                    "take(val((u1 : Word[32]))-val((c0 : Word[32])),drop(val(c0),(chunk : \{bs})))", "(dy : \{bs})",
                    q1,
                    "le_bits(APPEND(APPEND((base : \{bs}),(x : \{bs})),take(val((u1 : Word[32]))-val((c0 : Word[32])),drop(val(c0),(chunk : \{bs})))),\{q1},val((n1 : Word[32])))",
                    "val((n1 : Word[32]))",
                    "2064*LENGTH(APPEND(APPEND((base : \{bs}),(x : \{bs})),take(val((u1 : Word[32]))-val((c0 : Word[32])),drop(val(c0),(chunk : \{bs})))))-LENGTH(APPEND((out : \{bs}),(dy : \{bs})))",
                    "APPEND((out : \{bs}),(dy : \{bs}))", q1, "Tokens(sd_at(\{view_v},16) == 1,\{ll},\{dd})",
                  ]),
                ),
                @tactics.thenl(
                  @tactics.ants_tac,
                  @list.List([
                    seq([
                      @tactics.repeat_tac(@tactics.conj_tac),
                      @tactics.first(
                        @list.List([
                          @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
                          @logic.solve(
                            seq([
                              @tactics.first_x_assum(bd => {
                                guard @logic.head_name(@kernel.concl(bd)) == "sd_boundary" else { return @tactics.no_tac }
                                @tactics.mp_tac(bd)
                              }),
                              arw([]),
                              @tactics.disch_then(u => @tactics.accept_tac(u)),
                            ]),
                          ),
                          @logic.solve(arw([])),
                          @logic.solve(@int.asm_arith_tac),
                          // LENGTH(APPEND(out, dy)) <= 258 * q1
                          @logic.solve(
                            seq([
                              @tactics.first_assum(bd => {
                                guard @logic.head_name(@kernel.concl(bd)) == "sd_boundary" else { return @tactics.no_tac }
                                let bfs = sd_unfold("sd_boundary", bd)
                                seq([@tactics.assume_tac(bfs[1]), rw([l("LENGTH_APPEND")]), @int.asm_arith_tac])
                              }),
                            ]),
                          ),
                          // ∀ z cap', sd_walk(... q0 ...) == sd_walk(... q1 ...) && dec_can_split(...)
                          seq([
                            gen,
                            @tactics.thenl(
                              @tactics.conj_tac,
                              @list.List([
                                seq([
                                  rw([thm("sd_walk")]),
                                  @tactics.ap_term_tac,
                                  @tactics.first_assum(wk => {
                                    guard @basics.is_forall(@kernel.concl(wk)) && @logic.show(@kernel.concl(wk)).contains("seed_walk") else { return @tactics.no_tac }
                                    @tactics.match_mp_tac(wk)
                                  }),
                                  rw([thm("within_limit"), l("LENGTH_APPEND")]),
                                  @int.asm_arith_tac,
                                ]),
                                seq([
                                  @tactics.mp_tac(
                                    at("sd_walk_split", [
                                      "(seed : \{bs})",
                                      "val((c44 : Word[32]))",
                                      "APPEND(APPEND((base : \{bs}),(x : \{bs})),take(val((u1 : Word[32]))-val((c0 : Word[32])),drop(val(c0),(chunk : \{bs}))))",
                                      "APPEND((out : \{bs}),(dy : \{bs}))",
                                      q1,
                                      "Tokens(sd_at(\{view_v},16) == 1,\{ll},\{dd})",
                                    ]),
                                  ),
                                  @tactics.thenl(
                                    @tactics.ants_tac,
                                    @list.List([
                                      seq([rw([l("LENGTH_APPEND")]), @int.asm_arith_tac]),
                                      @tactics.disch_then(sp => arw([sp])),
                                    ]),
                                  ),
                                ]),
                              ]),
                            ),
                          ]),
                        ]),
                      ),
                    ]),
                    @tactics.disch_then(t => @tactics.accept_tac(t)),
                  ]),
                ),
              ]),
            ),
            @logic.split_conjs(),
            // Prove sd_alphabets(next, ll, dd) directly via sd_token_scratch_alphabets
            @logic.have(
              "sd_alphabets(\{next_v},\{ll},\{dd})",
              seq([
                @tactics.mp_tac(at("sd_token_scratch_alphabets", [view_v, next_v, ll, dd])),
                @tactics.thenl(
                  @tactics.ants_tac,
                  @list.List([
                    seq([
                      @tactics.repeat_tac(@tactics.conj_tac),
                      @tactics.first(
                        @list.List([
                          @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
                          @logic.solve(@int.asm_arith_tac),
                        ]),
                      ),
                    ]),
                    @tactics.disch_then(t => @tactics.accept_tac(t)),
                  ]),
                ),
              ]),
            ),
            // Prove sd_running(next) — unfold sd_running(view) ONLY inside this subgoal!
            @logic.have(
              "val((h1 : Word[32])) < EXP(2,val((n1 : Word[32])))",
              seq([
                @tactics.first_assum(eq_h1 => {
                  guard @basics.is_eq(@kernel.concl(eq_h1)) && @basics.aconv(@equal.lhs(@kernel.concl(eq_h1)), tm("val((h1 : Word[32]))")) else { return @tactics.no_tac }
                  rw([eq_h1, thm("le_bits_bound")])
                }),
              ]),
            ),
            @logic.have(
              "sd_running(\{next_v})",
              seq([
                @tactics.first_assum(rn => {
                  guard @logic.head_name(@kernel.concl(rn)) == "sd_running" else { return @tactics.no_tac }
                  let rfs = sd_unfold("sd_running", rn)
                  let cfs = sd_unfold("sd_common", rfs[2])
                  let prfs = sd_unfold("sd_private", rfs[3])
                  seq((cfs + prfs).map(u => @tactics.assume_tac(u)))
                }),
                @logic.have(
                  "sd_at(\{view_v},64) < 1",
                  seq([
                    @tactics.first_x_assum(u => {
                      guard @logic.head_name(@kernel.concl(u)) == "<" && @basics.aconv(parts(@kernel.concl(u))[0], tm("sd_at(\{view_v},64)")) else { return @tactics.no_tac }
                      @tactics.mp_tac(u)
                    }),
                    arw([]),
                    @tactics.conv_tac(@calc_num.num_reduce_conv),
                    @int.asm_arith_tac,
                  ]),
                ),
                @logic.have(
                  "val((hi1 : Word[32])) < 32768 → val((p1 : Word[32])) == val(hi1)",
                  seq([
                    @tactics.mp_tac(
                      at("sd_fast_trace_ring_pos", [
                        "(k : Num)", ll, dd, "APPEND((base : \{bs}),(chunk : \{bs}))", "val((c44 : Word[32]))",
                        q0, "val((c56 : Word[32]))", "val((c60 : Word[32]))", "val((c4 : Word[32]))", "(ring : \{bs})", "(buf : \{bs})",
                        q1, "val((hi1 : Word[32]))", "val((p1 : Word[32]))", "val((o1 : Word[32]))", "(r1 : \{bs})", "(b1 : \{bs})",
                      ]),
                    ),
                    @tactics.thenl(
                      @tactics.ants_tac,
                      @list.List([
                        @tactics.thenl(
                          @tactics.conj_tac,
                          @list.List([
                            seq([
                              @tactics.first_x_assum(u => {
                                guard @basics.is_imp(@kernel.concl(u)) && @logic.show(@kernel.concl(u)).contains("sd_at") && @logic.show(@kernel.concl(u)).contains("56") else { return @tactics.no_tac }
                                @tactics.mp_tac(u)
                              }),
                              arw([]),
                              @tactics.disch_then(t => @tactics.accept_tac(t)),
                            ]),
                            @tactics.first_assum(u => @tactics.accept_tac(u)),
                          ]),
                        ),
                        @tactics.disch_then(t => @tactics.accept_tac(t)),
                      ]),
                    ),
                  ]),
                ),
                rw([thm("sd_running"), thm("sd_common"), thm("sd_private")]),
                arw([thm("le_bits_bound")]),
                @tactics.conv_tac(@calc_num.num_reduce_conv),
                rw([]),
                @tactics.repeat_tac(@tactics.conj_tac),
                @tactics.first(
                  @list.List([
                    @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
                    @logic.solve(arw([])),
                    @logic.solve(@int.asm_arith_tac),
                  ]),
                ),
              ]),
            ),
            // Prove val(c40_next) == MOD(val(c40) + LENGTH(dy), 4294967296)
            @logic.have(
              "val(\{c40_next}) == MOD(val((c40 : Word[32]))+LENGTH((dy : \{bs})),4294967296)",
              seq([
                sd_fact("val_sub_nowrap", [word("o1"), word("c4")], @int.asm_arith_tac),
                rw([w("VAL_WORD_ADD"), w("DIMINDEX_32")]),
                @tactics.conv_tac(@calc_num.num_reduce_conv),
                arw([]),
              ]),
            ),
            // Prove sd_history(next, seed, APPEND(out, dy))
            @logic.have(
              "sd_history(\{next_v},(seed : \{bs}),APPEND((out : \{bs}),(dy : \{bs})))",
              seq([
                rw([thm("sd_history")]),
                sd_fact("sd_window_tracks", [next_v, "(r1 : \{bs})", "val((p1 : Word[32]))", "APPEND(REVERSE(APPEND((out : \{bs}),(dy : \{bs}))),REVERSE((seed : \{bs})))"], seq([arw([]), @int.asm_arith_tac])),
                arw([]),
              ]),
            ),
            // Prove sd_command(next, seed, cs, APPEND(out, dy), NIL, q1, q1, Tokens(last, ll, dd))
            @logic.have(
              "sd_command(\{next_v},(seed : \{bs}),APPEND(APPEND((base : \{bs}),(x : \{bs})),take(val((u1 : Word[32]))-val((c0 : Word[32])),drop(val(c0),(chunk : \{bs})))),APPEND((out : \{bs}),(dy : \{bs})),NIL,\{q1},q1,Tokens(sd_at(\{view_v},16) == 1,\{ll},\{dd}))",
              seq([
                rw([thm("sd_command")]),
                @tactics.disj2_tac,
                sd_witness([ll, dd]),
                @tactics.thenl(
                  @tactics.conj_tac,
                  @list.List([
                    arw([]),
                    seq([
                      rw([thm("sd_token_prefix")]),
                      arw([]),
                      @tactics.disj1_tac,
                      arw([thm("sd_code_prefix"), thm("fixed_prefix"), thm("dec_misses"), a("ADD_CLAUSES"), l("LENGTH_APPEND")]),
                      @int.asm_arith_tac,
                    ]),
                  ]),
                ),
              ]),
            ),
            // Apply sd_account_extend
            @logic.have(
              "sd_account(\{next_v},(v : StreamDecState),APPEND((x : \{bs}),take(val((u1 : Word[32]))-val((c0 : Word[32])),drop(val(c0),(chunk : \{bs})))),APPEND((y : \{bs}),(dy : \{bs})),sd_checkpoint((t : StreamDecState),APPEND((base : \{bs}),x),(out : \{bs}),take(val(u1)-val(c0),drop(val(c0),chunk)),dy,\{q1},val((n1 : Word[32]))),(seed : \{bs}),APPEND(APPEND(base,x),take(val(u1)-val(c0),drop(val(c0),chunk))),APPEND(out,dy))",
              seq([
                @tactics.mp_tac(
                  at("sd_account_extend", [
                    view_v, "(v : StreamDecState)", "(seed : \{bs})", "APPEND((base : \{bs}),(x : \{bs}))", "(out : \{bs})",
                    "(x : \{bs})", "(y : \{bs})", "(t : StreamDecState)",
                    "take(val((u1 : Word[32]))-val((c0 : Word[32])),drop(val(c0),(chunk : \{bs})))", "(dy : \{bs})",
                    q1, "val((n1 : Word[32]))", next_v, "APPEND((out : \{bs}),(dy : \{bs}))", "(NIL : \{bs})", q1,
                    "Tokens(sd_at(\{view_v},16) == 1,\{ll},\{dd})",
                  ]),
                ),
                @tactics.thenl(
                  @tactics.ants_tac,
                  @list.List([
                    seq([
                      @tactics.repeat_tac(@tactics.conj_tac),
                      @tactics.first(
                        @list.List([
                          @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
                          @logic.solve(seq([rw([l("APPEND_NIL"), l("LENGTH_APPEND")]), arw([]), @int.asm_arith_tac])),
                          // sd_at(next, 40) == MOD(LENGTH(APPEND(out, dy)), 4294967296)
                          @logic.solve(
                            seq([
                              @logic.have(
                                "val((c40 : Word[32])) == MOD(LENGTH((out : \{bs})),4294967296)",
                                @int.asm_arith_tac,
                              ),
                              @logic.have(
                                "MOD(LENGTH((dy : \{bs})),4294967296) == LENGTH(dy)",
                                seq([@tactics.match_mp_tac(a("MOD_LT")), @int.asm_arith_tac]),
                              ),
                              @logic.have(
                                "MOD(MOD(LENGTH((out : \{bs})),4294967296)+MOD(LENGTH((dy : \{bs})),4294967296),4294967296) == MOD(LENGTH(out)+LENGTH(dy),4294967296)",
                                rw([a("MOD_ADD_MOD")]),
                              ),
                              @tactics.pop_assum(eq_m => {
                                @tactics.pop_assum(eq_lt => {
                                  @tactics.pop_assum(eq_c40 => {
                                    let eq_f = @simp.pure_rewrite_rule(ths([eq_lt, @equal.sym(eq_c40)]))(eq_m)
                                    @tactics.first_assum(eq_n40 => {
                                      guard @basics.is_eq(@kernel.concl(eq_n40)) && @basics.aconv(@equal.lhs(@kernel.concl(eq_n40)), tm("sd_at(\{next_v},40)")) else { return @tactics.no_tac }
                                      @tactics.first_assum(eq_c40n => {
                                        guard @basics.is_eq(@kernel.concl(eq_c40n)) && @basics.aconv(@equal.lhs(@kernel.concl(eq_c40n)), tm("val(\{c40_next})")) else { return @tactics.no_tac }
                                        rw([l("LENGTH_APPEND"), eq_n40, eq_c40n, eq_f])
                                      })
                                    })
                                  })
                                })
                              }),
                            ]),
                          ),
                        ]),
                      ),
                    ]),
                    @tactics.disch_then(t => @tactics.accept_tac(t)),
                  ]),
                ),
              ]),
            ),
            // Witness (a, dy, u) and finish with sd_point_continue + sd_step_rank_decreases!
            sd_witness([
              "take(val((u1 : Word[32]))-val((c0 : Word[32])),drop(val(c0),(chunk : \{bs})))",
              "(dy : \{bs})",
              "sd_checkpoint((t : StreamDecState),APPEND((base : \{bs}),(x : \{bs})),(out : \{bs}),take(val((u1 : Word[32]))-val((c0 : Word[32])),drop(val(c0),(chunk : \{bs}))),(dy : \{bs}),\{q1},val((n1 : Word[32])))",
            ]),
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.first(
              @list.List([
                @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
                @logic.solve(arw([])),
                // sd_point_continue
                @logic.solve(
                  seq([
                    @tactics.mp_tac(
                      at("sd_point_continue", [
                        "(state : \{bs})", "(v : StreamDecState)", view_v, "(chunk : \{bs})",
                        word("n"), word("cap"), word("eof"), "(x : \{bs})", "(y : \{bs})", "(t : StreamDecState)", "(rank : Num)",
                        next_v,
                        "take(val((u1 : Word[32]))-val((c0 : Word[32])),drop(val(c0),(chunk : \{bs})))",
                        "(dy : \{bs})",
                        "sd_checkpoint((t : StreamDecState),APPEND((base : \{bs}),(x : \{bs})),(out : \{bs}),take(val((u1 : Word[32]))-val((c0 : Word[32])),drop(val(c0),(chunk : \{bs}))),(dy : \{bs}),\{q1},val((n1 : Word[32])))",
                        "(seed : \{bs})", "(base : \{bs})", "APPEND((out : \{bs}),(dy : \{bs}))",
                      ]),
                    ),
                    @tactics.thenl(
                      @tactics.ants_tac,
                      @list.List([
                        seq([
                          @tactics.repeat_tac(@tactics.conj_tac),
                          @tactics.first(
                            @list.List([
                              @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
                              @logic.solve(seq([rw([l("LENGTH_APPEND")]), arw([]), @int.asm_arith_tac])),
                              @logic.solve(seq([@logic.have("LENGTH(APPEND((x : \{bs}),take(val((u1 : Word[32]))-val((c0 : Word[32])),drop(val(c0),(chunk : \{bs}))))) == val(u1)", seq([rw([l("LENGTH_APPEND")]), @int.asm_arith_tac])), arw([])])),
                            ]),
                          ),
                        ]),
                        @tactics.disch_then(t => @tactics.accept_tac(t)),
                      ]),
                    ),
                  ]),
                ),
                // sd_point_work(next) < rank
                @logic.solve(
                  seq([
                    @logic.have(
                      "sd_work(val((n : Word[32])),val((cap : Word[32])),val((u1 : Word[32])),val((o1 : Word[32])),val((n1 : Word[32])),8,0) < sd_work(val(n),val(cap),val((c0 : Word[32])),val((c4 : Word[32])),val((c52 : Word[32])),8,0)",
                      seq([
                        @tactics.match_mp_tac(thm("sd_step_rank_decreases")),
                        @logic.have("8*val((c0 : Word[32]))+val((n1 : Word[32])) < 8*val((u1 : Word[32]))+val((c52 : Word[32]))", seq([@tactics.undisch_tac(tm("dec_exact((t : StreamDecState),LENGTH(APPEND((base : \{bs}),(x : \{bs}))))")), rw([thm("dec_exact"), l("LENGTH_APPEND")]), @int.asm_arith_tac])),
                        @int.asm_arith_tac,
                      ]),
                    ),
                    arw([]),
                    @int.asm_arith_tac,
                  ]),
                ),
              ]),
            ),
          ]),
        ),
        seq([
          @tactics.conv_tac(@equal.land_conv(@equal.rand_conv(_ => @equal.sym(at("bulk_join", ["(chunk : \{bs})", "val((u1 : Word[32]))"]))))),
          @tactics.first_assum(eq_t => {
            guard @basics.is_eq(@kernel.concl(eq_t)) && @basics.aconv(@equal.rhs(@kernel.concl(eq_t)), tm("take(val((u1 : Word[32])),(chunk : \{bs}))")) else { return @tactics.no_tac }
            rw([@equal.sym(eq_t), l("APPEND_ASSOC")])
          }),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

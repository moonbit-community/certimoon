// Transfer the price, trace and memory witnesses from the raw packet
// theorem into a live page with an empty input block.

///|
fn Turn::emitted(t : Turn, last : Bool, seen_ : String) -> Turn {
  let u = { ..t, ph: if last { "2" } else { "1" }, fields: t.fields.copy(), }
  let f = u.fields
  for i in 0..<4 {
    f[i + 3] = tp_new[i + 1]
  }
  if !last {
    f[7] = ti_nil
    f[8] = t.fields[9]
  }
  f[9] = ti_nil
  f[10] = "APPEND(" + t.fields[9] + "," + t.fields[10] + ")"
  f[11] = ti_nil
  f[12] = if last {
    "APPEND(" + tp_new[0] + ",se_trailer(" + se_cfg[0] + "," + seen_ + "))"
  } else {
    tp_new[0]
  }
  f[13] = tp_new[5]
  f[14] = tp_new[6]
  u
}

///|
fn te_input() -> Turn {
  let t = { ..ti_first(), ph: "1", }
  t.fields[11] = ti_nil
  t.fields[12] = ti_nil
  t
}

///|
fn te_pure(last : Bool) -> Unit raise {
  let t = te_input()
  let u = t.emitted(last, buf_seen)
  let vars = tv_args[:5].to_owned() +
    tv_args[6:10].to_owned() +
    tv_parts[:11].to_owned() +
    tv_parts[13:].to_owned() +
    tp_new
  let page = (t : Turn) => {
    "se_page(" +
    (tv_args[:5].to_owned() + [t.ph] + tv_args[6:10].to_owned() + t.fields).join(
      ",",
    ) +
    ")"
  }
  let extra = if last {
    "debt == 0"
  } else {
    "0 < debt && LENGTH(raw) == 32768"
  }
  let ev = "se_event(mode,hist,raw,c,r,piece,yy,ss," + last.to_string() + ")"
  let fact = "ss < 8 && yy < EXP(2,ss) && (mode == 0 → yy == 0 && ss == 0) && LENGTH(" +
    u.fields[12] +
    ")+LENGTH(unused) == 32800 && LENGTH(other) == LENGTH(scratch)"
  let goal = tick_bind(vars) +
    page(t) +
    " && " +
    extra +
    " && " +
    ev +
    " && " +
    fact +
    " → " +
    page(u)
  let args = se_cfg +
    [
      buf_seen,
      buf_sent,
      ti_nil,
      "(flushes : Num)",
      t.fields[8],
      t.fields[9],
      t.fields[3],
      t.fields[4],
      "(debt : Num)",
    ] +
    tp_new[:3].to_owned()
  let rule = at(
    if last {
      "se_buffered_finish"
    } else {
      "se_buffered_slide"
    },
    args,
  )
  let l = @lists.thm
  let misc = [
    thm("se_page"),
    l("LENGTH_APPEND"),
    l("LENGTH"),
    @arith.thm("ADD_CLAUSES"),
    arith(
      "!(1 == 2) && !(1 == 3) && !(1 == 4) && !(2 == 1) && !(2 == 3) && !(2 == 4) && 1 <= 1 && 1 <= 2 && 1 <= 4 && 2 <= 4",
    ),
  ]
  let _ = lemma(
    if last {
      "se_page_final"
    } else {
      "se_page_slide"
    },
    goal,
    seq([
      gen,
      rw(misc),
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          @logic.solve(arw([])),
          @logic.solve(@int.asm_arith_tac),
          @logic.solve(seq([strip, arw([])])),
          seq([
            @tactics.disch_then(valid => {
              @tactics.first_assum(h => @tactics.assume_tac(@bool.mp(h, valid)))
            }),
            @tactics.match_mp_tac(rule),
            arw([]),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
      @logic.show_goal("page transition"),
    ]),
    kind="theorem",
  )
}

///|
let te_mem : String = "mem_length(EL((memidx : Num),s_mems((s : Wstore))))"

///|
fn te_sizes() -> Unit raise {
  let _ = lemma(
    "se_contents_size",
    tick_bind(tv_desk_args + tv_heap) +
    tv_desk() +
    "(gs,ms,h) → ms == " +
    te_mem,
    seq([
      gen,
      rw([thm("se_contents")]),
      @logic.beta_goal(),
      rw([
        @equal.gsym(thm("star_assoc")),
        thm("star_pure_r"),
        @class.thm("ETA_AX"),
      ]),
      strip,
      arw([]),
    ]),
  )
}

///|
fn te_mem_equal(t : Turn) -> @kernel.Thm raise {
  @bool.ispecl(
    @list.List(parts(tm(t.contents())) + tv_heap.map(tm)),
    thm("se_contents_size"),
  )
}

///|
fn te_context() -> Array[String] {
  let binds = tf_env[1:].to_owned() +
    [tf_labs] +
    se_cursor_args() +
    [ti_rank, ti_take, ti_out] +
    ti_spills +
    tv_parts[:11].to_owned() +
    tv_parts[13:].to_owned()
  binds
}

///|
fn te_limits(t : Turn, last : Bool) -> String {
  let condition = if last {
    "action == 1 && taken == n"
  } else {
    "taken < n && LENGTH(raw) == 32768"
  }
  "se_natives(inst,fs) && mode <= 2 && fmt <= 2 && val(p)+LENGTH(state) <= 4294967296 && val(p)+98656 <= " +
  te_mem +
  " && " +
  t.limits() +
  " && " +
  condition
}

///|
fn te_post(t : Turn, last : Bool) -> String {
  let regs = t.registers()
  if last {
    regs[10] = "word(2)"
  }
  "(gs : List[Value]) => (ms : Num) => (h : " +
  heap +
  ") => se_step_back(" +
  se_cursor() +
  "," +
  ti_rank +
  ",NIL," +
  values(regs) +
  ",gs,ms,h)"
}

///|
fn te_lift(last : Bool) -> Unit raise {
  let t = te_input()
  let u = t.emitted(last, t.accepted())
  let lc = tm(values(t.registers()))
  let f = t.fields
  let params = [
    word("p"),
    t.accepted(),
    f[7],
    f[8],
    f[9],
    f[13],
    f[3],
    f[4],
    f[5],
    f[6],
    f[14],
  ]
  let frame = t.frame([
    3, 5, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29,
    30,
  ])
  let call = @bool.ispecl(
    @list.List(
      (tf_env[1:].to_owned() + [tf_labs, se_cfg[1], se_cfg[0]] + params).map(tm) +
      [lc, frame],
    ),
    thm(if last { "se_packet_final" } else { "se_packet_slide" }),
  )
  let args = [
    "p",
    "word(fmt)",
    "word(mode)",
    if last {
      "word(1)"
    } else {
      "word(0)"
    },
  ]
  let goal = tick_bind(te_context()) +
    te_limits(t, last) +
    " → sl_total_g(se_spec(inst),fs,tabs,inst,rp," +
    t.stack(args) +
    ",[Call(28)],st(NIL," +
    values(t.registers()) +
    "," +
    te_post(t, last) +
    "),labs,2000000000000)"
  let needed = @basics.dest_imp(@kernel.concl(call)).0
  let after = tm(
    "st((NIL : List[Value])," +
    values(t.registers()) +
    "," +
    te_post(t, last) +
    ")",
  )
  let before = tm(t.stack(args))
  let effect = at(
    if last {
      "se_page_final"
    } else {
      "se_page_slide"
    },
    t.page_args()[:5].to_owned() +
    t.page_args()[6:10].to_owned() +
    t.fields[:11].to_owned() +
    t.fields[13:].to_owned() +
    tp_new,
  )
  let _ = lemma(
    if last {
      "se_turn_final"
    } else {
      "se_turn_slide"
    },
    goal,
    seq([
      gen,
      @tactics.disch_then(start => {
        let h = se_fields(start)
        let facts = [
          h[0],
          h[1],
          h[2],
          h[3],
          h[4],
          h[5],
          h[6],
          h[8],
          h[9],
          h[10],
          h[11],
          h[12],
        ].map(@tactics.assume_tac)
        let req = tf_tac(
          needed,
          seq(
            facts +
            [
              @tactics.rule_assum_tac(
                @simp.rewrite_rule(
                  ths([
                    thm("se_page"),
                    @lists.thm("LENGTH"),
                    @arith.thm("ADD_CLAUSES"),
                  ]),
                ),
              ),
              @logic.split_conjs(),
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.first(
                @list.List([
                  @logic.solve(arw([])),
                  @logic.solve(seq([strip, arw([])])),
                  @int.asm_arith_tac,
                ]),
              ),
            ],
          ),
        )
        let p = se_split_total(normal(@bool.mp(call, req)))
        let addresses = seq(
          [256, 33024, 65792, 98592].map(k => {
            tp_use(at("enc_dest", [word("p"), k.to_string()]))
          }),
        )
        let known = se_fields(
          @simp.pure_rewrite_rule(ths([thm("se_page")]))(h[10]),
        )
        let least = @bool.conjunct1(
          se_accept(at("se_abi_sizes", [ti_init, se_cfg[1]]), [
            h[1],
            known[0],
            known[1],
          ]),
        )
        let big = tf_tac(
          tm(ti_bound),
          seq([@tactics.mp_tac(least), @tactics.mp_tac(h[3]), @int.arith_tac]),
        )
        let point = seq([
          @tactics.assume_tac(big),
          @tactics.assume_tac(h[4]),
          addresses,
        ])
        let heap_eq = seq([
          rw([thm("se_contents")]),
          @logic.beta_goal(),
          @tactics.disch_tac,
          tp_cells([
            @lists.thm("APPEND"),
            @arith.thm("ADD_CLAUSES"),
            arith("!(2 == 1) && !(2 == 4)"),
          ]),
        ])
        let enter = seq([
          gen,
          rw([thm("st")]),
          @logic.beta_goal(),
          point,
          @tactics.disch_then(data => {
            let f = se_fields(data)
            let size = @bool.mp(te_mem_equal(t), f[2])
            seq([
              rw([f[0], f[1], size, h[4]]),
              @tactics.mp_tac(f[2]),
              rw([size]),
              heap_eq,
            ])
          }),
        ])
        let n = se_sample[0]
        let left = "(" + n + "-" + ti_take + ")"
        let span = "LENGTH(" + tv_parts[9] + ")"
        let leave = seq([
          gen,
          @logic.beta_goal(),
          rw([thm("st")]),
          @tactics.disch_then(data => {
            let f = se_fields(data)
            se_open(tp_new, claim => {
              let a = se_fields(claim)
              let lift = tf_tac(
                @basics.dest_imp(@kernel.concl(effect)).0,
                seq(
                  facts +
                  [
                    @tactics.strip_assume_tac(claim),
                    @tactics.repeat_tac(@tactics.conj_tac),
                    @tactics.first(
                      @list.List([
                        @logic.solve(arw([])),
                        @logic.solve(seq([strip, arw([])])),
                        @int.asm_arith_tac,
                      ]),
                    ),
                  ],
                ),
              )
              let page = @simp.rewrite_rule(ths([arith("!(1 == 4)")]))(
                @bool.mp(effect, lift),
              )
              let post = seq([
                point,
                @tactics.mp_tac(a[a.length() - 1]),
                heap_eq,
              ])
              let transfer = seq([
                rw([f[0], f[1], thm("se_step_back")]),
                se_witness([left, span]),
                @tactics.assume_tac(h[9]),
                @tactics.assume_tac(h[10]),
                @tactics.assume_tac(h[11]),
                @tactics.assume_tac(h[12]),
                @tactics.thenl(
                  @tactics.repeat_tac(@tactics.conj_tac),
                  @list.List([
                    seq([
                      @tactics.mp_tac(h[10]),
                      rw([thm("se_page")]),
                      @int.arith_tac,
                    ]),
                    seq([@tactics.mp_tac(h[9]), rw([])]),
                    if last {
                      @tactics.disj1_tac
                    } else {
                      seq([
                        @tactics.disj2_tac,
                        rw([
                          h[12],
                          arith("32768-32768 == 0"),
                          thm("se_min"),
                          @arith.thm("SUB_0"),
                        ]),
                        @class.cond_cases_tac,
                        @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
                        @tactics.thenl(
                          @tactics.conj_tac,
                          @list.List([@int.asm_arith_tac, @tactics.all_tac]),
                        ),
                      ])
                    },
                  ]),
                ),
                @tactics.match_mp_tac(thm("se_stage_leave")),
                @tactics.thenl(
                  @tactics.conj_tac,
                  @list.List([
                    @tactics.accept_tac(big),
                    seq([
                      @simp.pure_rewrite_tac(ths([thm("se_stage_0")])),
                      se_witness(u.tuple()),
                      rw([
                        thm("st"),
                        page,
                        h[5],
                        h[6],
                        @lists.thm("LENGTH"),
                        thm("se_rank"),
                        arith("!(2 == 1) && !(2 == 4) && !(1 == 4)"),
                      ]),
                      @tactics.repeat_tac(@tactics.conj_tac),
                      @tactics.first(
                        @list.List([
                          @logic.solve(seq(facts + [@int.asm_arith_tac])),
                          post,
                        ]),
                      ),
                    ]),
                  ]),
                ),
              ])
              transfer
            })(f[2])
          }),
        ])
        let piece = p.switch_view(before, after, enter, leave)
        @tactics.accept_tac(@logic.total_g(piece.safe, piece.term))
      }),
    ]),
    kind="theorem",
  )
}

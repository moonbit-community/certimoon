// Unpack exactly the words consulted by the entry checks. The equality
// of assertions lets the caller collect them back after the last gate.

///|
fn se_check_layout() -> Unit raise {
  let raw = "LENGTH(raw)"
  let width = "LENGTH(hist)"
  let off = "LENGTH(drained)"
  let end = "LENGTH(drained)+LENGTH(waiting)"
  let words = [
    "word(used)",
    "word(made)",
    "word(if fmt == 1 && !(preset == NONE) { adler32(fast_seed(preset)) } else { 0 })",
    "word(phase)",
    "word(if preset == NONE { 0 } else { 1 })",
    "word(if phase == 1 || phase == 4 { 0 } else { 1 })",
    "word(fmt)",
    "word(mode)",
    "word(rc)",
    "se_sum(fmt,seen)",
    "word(LENGTH(seen))",
    "word(32768)",
    "word(c)",
    "word(r)",
    "word(" + width + ")",
    "word(" + raw + ")",
    "word(" + off + ")",
    "word(" + end + ")",
  ]
  let bind = stream_detail +
    stream_parts.map(v => "∀ " + v + ", ").join("") +
    abi_context +
    abi_step_vars
  let work = ["ix", "written", "word(c)", "word(r)"].map(v => {
    "serialise_i32(" + v + ")"
  })
  let full = se_join_bytes(
    [stream_ctl, "pad", "hist", "raw", "free", "drained", "waiting", "spare"] +
    work +
    ["scratch"],
  )
  let sizes = "LENGTH(pad)+LENGTH(hist) == 32768 && LENGTH(raw)+LENGTH(free) == 32768 && " +
    "LENGTH(drained)+LENGTH(waiting)+LENGTH(spare) == 32800"
  let controls = header_cells(words)
  let payload = (i : String, x : String) => "pts(val(p)+" + i + "," + x + ")"
  let rest = [0, 1, 2, 4, 5, 8, 9, 10, 12, 13, 18].map(i => controls[i]) +
    [
      payload("256", "pad"),
      payload("256+LENGTH(pad)", "hist"),
      payload("33024", "raw"),
      payload("33024+" + raw, "free"),
      payload("65792", "drained"),
      payload("65792+" + off, "waiting"),
      payload("65792+" + end, "spare"),
      payload("98592", work[0]),
      payload("98596", work[1]),
      payload("98600", work[2]),
      payload("98608", "scratch"),
      "pts(val(src),input)",
      "pts(val(dst),buf)",
      "pts(val(table),tab)",
    ]
  let check = [7, 6, 3, 11, 14, 15, 17, 16].map(i => controls[i]) +
    [put_cell(98604, "word(r)")] +
    [("p", "state"), ("table", "tab"), ("src", "input"), ("dst", "buf")].map(v => {
      length_cell(v.0, "word(LENGTH(" + v.1 + "))")
    })
  let keep = "(gs : List[Value]) => (ms : Num) => (h : " +
    heap +
    ") => " +
    "(gs == gvals(s,frame) && ms == mem_length(EL(memidx,s_mems(s)))) && (h == outside)"
  let frame = region(rest).replace_all(
    old="(fp : " + rty + ")",
    new="(" + keep + ")",
  )
  let witness = @equal.lhs(
    @basics.strip_forall(tm(bind + "(" + frame + ") == (" + frame + ")")).1,
  )
  let goal = bind +
    "val(p)+98656 <= 4294967296 && state == " +
    full +
    " && " +
    sizes +
    " → (∃ fp : " +
    rty +
    ", ∀ gs : List[Value], ∀ ms : Num, ∀ h : " +
    heap +
    ", " +
    "se_step_memory(" +
    se_rc_env +
    abi_regions("state", "buf") +
    ",gs,ms,h) == (" +
    region(check) +
    ")(gs,ms,h))"
  let offset = (i : Int32) => {
    seq([
      @tactics.mp_tac(at("enc_dest", [word("p"), i.to_string()])),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
      ),
    ])
  }
  let a = @arith.thm
  let l = @lists.thm
  let extent = (x : String) => "LENGTH((" + x + " : " + bs + "))"
  let base = "val(" + word("p") + ")"
  let known = [
    "256+" + extent("pad") + "+" + extent("hist") + " == 33024",
    "33024+" + extent("raw") + "+" + extent("free") + " == 65792",
    "65792+" +
    extent("drained") +
    "+" +
    extent("waiting") +
    "+" +
    extent("spare") +
    " == 98592",
  ]
  let _ = lemma(
    "se_check_layout",
    goal,
    seq(
      [
        gen,
        @tactics.disch_tac,
        @logic.split_conjs(),
        @tactics.exists_tac(witness),
        gen,
      ] +
      (Array::makei(18, i => i * 4) + [98604]).map(offset) +
      known.map(t => {
        have(
          base + "+" + t.replace_all(old=" == ", new=" == " + base + "+"),
          @int.asm_arith_tac,
        )
      }) +
      [
        rw([
          thm("se_step_memory"),
          thm("se_image_cells"),
          thm("region_cons"),
          @pair.thm("FST"),
          @pair.thm("SND"),
        ]),
        @logic.beta_goal(),
        rw([
          @equal.gsym(thm("star_assoc")),
          thm("star_pure_r"),
          @class.thm("ETA_AX"),
        ]),
        arw([
          thm("se_control"),
          thm("pts_split"),
          thm("serialise_i32_length"),
          l("LENGTH_REPLICATE"),
          l("LENGTH_APPEND"),
          a("ADD_CLAUSES"),
        ]),
        rw([@equal.gsym(a("ADD_ASSOC"))]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        arw([
          a("ADD_ASSOC"),
          a("ADD_CLAUSES"),
          arith(
            "∀ x : Num, x" + Array::make(18, "+4").join("") + "+184 == x+256",
          ),
        ]),
        rw([@equal.gsym(a("ADD_ASSOC"))]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        arw([a("ADD_ASSOC")]),
        rw([@equal.gsym(a("ADD_ASSOC"))]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        rw(
          se_stars() +
          [a("ADD_ASSOC"), @class.taut(tm("((x && y) && z) == (x && y && z)"))],
        ),
      ],
    ),
    kind="theorem",
  )
}

///|
let gate_fields : Array[String] = ["hlen", "rlen", "pend", "rd", "carry_count"]

///|
let gate_sizes : Array[String] = [
  "LENGTH(state)", "LENGTH(tab)", "LENGTH(input)", "LENGTH(buf)",
]

///|
fn se_gate_words() -> Array[String] {
  abi_step_actuals +
  (["mode", "fmt", "phase", "32768"] + gate_fields + gate_sizes).map(v => {
    "word(" + v + ")"
  })
}

///|
fn se_gate_view() -> String {
  let in_ = se_gate_words()
  let mut cells = region(validation_cells())
  for i, name in validation_vars() {
    cells = cells.replace_all(old=word(name), new=word(in_[i]))
  }
  let frame = "∀ gs : List[Value], ∀ ms : Num, ∀ h : " +
    heap +
    ", se_step_memory(" +
    se_rc_env +
    abi_regions("state", "buf") +
    ",gs,ms,h)"
  gate_fields.map(v => "∃ " + v + " : Num, ").join("") +
  "∃ fp : " +
  rty +
  ", se_check_0(" +
  in_.join(",") +
  ") == word(0) && " +
  "(" +
  frame +
  " == (" +
  cells +
  ")(gs,ms,h))"
}

///|
let gate_vars : String = stream_detail +
  abi_config +
  " → " +
  stream_live +
  " → "

///|
fn se_admitted() -> Unit raise {
  let samples = stream_parts.map(v => "(" + v + ")")
  let names = se_cfg + stream_params.map(v => "(" + v + ")")
  let lens = (k : Int32) => "LENGTH(" + samples[k] + ")"
  let ld = lens(11)
  let summary = [lens(8), lens(9), ld + "+" + lens(12), ld, samples[4]]
  let actual = [
      se_env[7],
      se_step_args[0],
      se_step_args[6],
      se_step_args[8],
      se_step_args[1],
      se_step_args[7],
      se_step_args[9],
      se_step_args[2],
      se_step_args[10],
      se_cfg[1],
      se_cfg[0],
      "(phase : Num)",
    ] +
    summary +
    [
      "LENGTH((state : " + bs + "))",
      "LENGTH(" + se_step_args[5] + ")",
      "LENGTH(" + se_step_args[3] + ")",
      "LENGTH(" + se_step_args[4] + ")",
    ]
  let _ = lemma(
    "se_step_admitted",
    gate_vars + "(" + se_accepted + "(" + se_gate_view() + "))",
    seq([
      gen,
      @tactics.disch_then(cfg => {
        @tactics.disch_then(live => {
          seq([
            gen,
            @tactics.disch_then(req => {
              let ready = se_fields(req)
              let hs = se_fields(
                @simp.pure_rewrite_rule(ths([thm("se_live")]))(live),
              )
              let c = se_fields(cfg)
              let size = se_accept(
                at("se_abi_sizes", [actual[17], se_cfg[1]]),
                [c[1], hs[0], hs[1]],
              )
              let extent = @drule.match_mp(
                arith(
                  "∀ a : Num, ∀ b : Num, 98656 <= b && a+b <= 4294967296 → a+98656 <= 4294967296",
                ),
              )(@bool.conj(@bool.conjunct1(size), ready[10]))
              se_open(samples, layout => {
                let ls = se_fields(layout)
                let view = se_accept(
                  at(
                    "se_check_layout",
                    names + samples + se_env + se_step_args[:8].to_owned(),
                  ),
                  [extent] + ls[:4].to_owned(),
                )
                let get = at("se_validated", actual)
                let valid = @tactics.subgoal_then(
                  @basics.dest_imp(@kernel.concl(get)).0,
                  legal => {
                    let checked = @bool.mp(get, legal)
                    let fp = "(fp : " + rty + ")"
                    @tactics.x_choose_then(tm(fp))(split => {
                      seq([
                        se_witness(summary + [fp]),
                        @tactics.accept_tac(@bool.conj(checked, split)),
                      ])
                    })(view)
                  },
                )
                let crc = @tactics.disch_then(f => {
                  @tactics.accept_tac(@bool.conjunct1(@bool.mp(ready[22], f)))
                })
                let small = seq(
                  ls[1:5].to_owned().map(@tactics.assume_tac) +
                  [@int.asm_arith_tac],
                )
                let keep = [c[1], c[0], hs[2], hs[3], hs[0], hs[1], ready[18]].map(
                    @tactics.accept_tac,
                  ) +
                  [crc] +
                  [
                    ready[12],
                    ready[15],
                    ready[20],
                    ready[21],
                    ready[0],
                    ready[1],
                  ].map(@tactics.accept_tac)
                @tactics.thenl(
                  valid,
                  @list.List([
                    @tactics.thenl(
                      @tactics.repeat_tac(@tactics.conj_tac),
                      @list.List(keep + Array::make(5, small)),
                    ),
                  ]),
                )
              })(hs[4])
            }),
          ])
        })
      }),
    ]),
    kind="theorem",
    doc="Every accepted ABI call exposes the exact guard cells with a frame that reconstructs the full initial array image.",
  )
}

///|
fn gate_registers() -> Array[String] {
  let lc = abi_step_actuals + Array::make(17, z)
  lc[10] = "word(phase)"
  lc[12] = "word(fmt)"
  lc[13] = "word(mode)"
  lc[20] = "word(LENGTH(state))"
  lc
}

///|
fn gate_exit() -> String {
  "st(NIL," +
  values(gate_registers()) +
  ",se_step_memory(" +
  se_rc_env +
  abi_regions("state", "buf") +
  "))"
}

///|
fn gate_pre() -> String {
  let before = "(" +
    se_fpre +
    "args == " +
    values(abi_step_actuals) +
    " && se_step_memory(" +
    se_rc_env +
    abi_regions("state", "buf") +
    ",gs,ms,h))"
  @logic.body_pre(before, "args", validation_contract().zeros())
}

///|
fn se_prologue() -> Unit raise {
  let ty = @logic.sassn
  let vars = "∀ args : List[Value], ∀ rp : " +
    ty +
    ", ∀ labs : List[" +
    ty +
    "], "
  let allowed = gate_vars + "(" + se_accepted + "(" + vars
  let claim = allowed +
    "sl_total_g(se_spec(inst),fs,s_tabs(s),inst,rp," +
    gate_pre() +
    ",(guard_code : List[B_e])," +
    gate_exit() +
    ",labs,252)))"
  let code = @lists.mk_list(
    @list.List(ops(validation_contract())[:53].to_owned()),
    @kernel.type_of(tm("Drop")),
  )
  let goal = @kernel.vsubst(
    @list.List([(code, tm("(guard_code : List[B_e])"))]),
    tm(claim),
  )
  let all = se_cfg + stream_params.map(v => "(" + v + ")")
  let hidden = gate_fields.map(v => "(" + v + " : Num)") +
    ["(fp : " + rty + ")"]
  let lens = [
    "(state : " + bs + ")",
    se_step_args[5],
    se_step_args[3],
    se_step_args[4],
  ].map(v => "LENGTH(" + v + ")")
  let reg = [
      se_env[7],
      se_step_args[0],
      "word(" + se_step_args[6] + ")",
      "word(" + se_sample[0] + ")",
      se_step_args[1],
      "word(" + se_step_args[7] + ")",
      "word(" + se_sample[2] + ")",
      se_step_args[2],
      "word(" + se_sample[1] + ")",
    ] +
    ([se_cfg[1], se_cfg[0], "(phase : Num)", "32768"] +
    hidden[:5].to_owned() +
    lens).map(v => "word(" + v + ")")
  let vars = validation_vars()
  let subs = @list.List(
    vars.mapi((i, name) => (tm(word(reg[i])), tm(word(name)))) +
    [(tm("s_tabs(" + se_env[2] + ")"), tm(mod_args[1]))],
  )
  let apply = (name : String) => {
    @kernel.inst_rule(subs, @bool.spec_all(thm(name)))
  }
  let safe = apply("se_step_validated")
  let cost = apply("se_step_validated_bound")
  let _ = @logic.lemma_term(
    "se_step_prologue",
    goal,
    seq([
      gen,
      @tactics.disch_then(cfg => {
        @tactics.disch_then(live => {
          seq([
            gen,
            @tactics.disch_then(req => {
              let prepared = @bool.mp(
                @bool.mp(at("se_step_admitted", all), cfg),
                live,
              )
              let view = @bool.mp(
                se_spec_at(prepared, se_env + se_step_args),
                req,
              )
              let table = se_fields(req)[2]
              let ok = @bool.mp(
                at("se_module_specs", [
                  se_env[0],
                  "s_tabs(" + se_env[2] + ")",
                  inst,
                ]),
                table,
              )
              let bounded = @bool.mp(@bool.mp(cost, table), ok)
              let a = parts(@kernel.concl(safe))
              se_open(hidden, point => {
                let (passed, repack) = @bool.conj_pair(point)
                let rules = [thm("st"), passed, repack, @lists.thm("APPEND")]
                let before = seq([
                  gen,
                  @logic.beta_goal(),
                  rw(rules),
                  strip,
                  @logic.subst_vars(),
                  arw(rules),
                ])
                let after = seq([
                  gen,
                  @logic.beta_goal(),
                  rw(rules),
                  strip,
                  arw(rules),
                ])
                let safety = seq([
                  @tactics.match_mp_tac(thm("sl_conseq_g")),
                  @tactics.exists_tac(a[5]),
                  @tactics.exists_tac(a[7]),
                  @tactics.exists_tac(a[8]),
                  @tactics.thenl(
                    @tactics.repeat_tac(@tactics.conj_tac),
                    @list.List([
                      before,
                      @tactics.accept_tac(safe),
                      after,
                      @tactics.refl_tac,
                      seq([strip, arw([])]),
                    ]),
                  ),
                ])
                let term = seq([
                  @tactics.match_mp_tac(thm("sl_term_pre")),
                  @tactics.exists_tac(a[5]),
                  @tactics.thenl(
                    @tactics.conj_tac,
                    @list.List([before, @tactics.accept_tac(bounded)]),
                  ),
                ])
                seq([
                  gen,
                  rw([thm("sl_total_g")]),
                  @tactics.thenl(@tactics.conj_tac, @list.List([safety, term])),
                ])
              })(view)
            }),
          ])
        })
      }),
    ]),
    kind="theorem",
    doc="All 59 instructions before the loop preserve the contiguous memory image and install the checked fields in locals within 245 reductions.",
  )
}

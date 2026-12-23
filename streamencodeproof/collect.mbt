///|
let se_dirty = "(dirty : \{bs})"

///|
let se_data = "(data : \{bs})"

///|
fn Framing::preset(s : Framing) -> String {
  if s.dict {
    "SOME(" + se_data + ")"
  } else {
    "(NONE : Option[\{bs}])"
  }
}

///|
fn Framing::head_size(s : Framing) -> String {
  if s.fmt == 0 {
    "0"
  } else if s.fmt == 2 {
    "10"
  } else if s.dict {
    "6"
  } else {
    "2"
  }
}

///|
fn Framing::head_words(s : Framing) -> Array[String] {
  match s.head_size() {
    "0" => []
    "2" => ["(old16 : " + bs + ")"]
    "6" => ["(old16 : " + bs + ")", word("oldid")]
    _ => [word("prior0"), word("prior1"), "(old16 : " + bs + ")"]
  }
}

///|
fn Framing::seed_len(s : Framing) -> String {
  if s.dict {
    "LENGTH(drop(LENGTH(" + se_data + ")-32768," + se_data + "))"
  } else {
    "0"
  }
}

///|
fn se_representation(s : Framing) -> Unit raise {
  let pad = (n : Int32) => "store_le16(val((word(\{n}) : Word[32])))"
  let packet = match s.head_size() {
    "0" => "(NIL : " + bs + ")"
    "2" => pad(376)
    "6" => "APPEND(" + pad(8312) + ",store_be32(adler32(" + se_data + ")))"
    _ =>
      se_join_bytes([
        "serialise_i32(word(559903))",
        "serialise_i32(word(0))",
        pad(65280),
      ])
  }
  let (f, d) = (s.fmt.to_string(), s.preset())
  let header = "se_header(\{f},\{d})"
  let bind = if s.dict { "∀ data : " + bs + ", " } else { "" }
  let _ = lemma(
    "se_staged_" + s.tag(),
    bind +
    "\{header} == \{packet} && LENGTH(\{header}) == " +
    s.head_size() +
    " && LENGTH(se_history(\{d})) == " +
    s.seed_len() +
    " && ((\{d} == NONE) == " +
    (if s.dict { "false" } else { "true" }) +
    ")",
    seq([
      rw(
        [
          "se_header", "se_history", "fast_seed", "crc_empty_slice", "store_zhead",
          "store_ghead", "store_be32", "store_le16", "enc_serial",
        ].map(thm) +
        [@lists.thm("LENGTH"), @lists.thm("APPEND")],
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([@lists.thm("APPEND"), @lists.thm("LENGTH")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([@ind_types.distinctness("option")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
    ]),
  )
}

///|
fn se_prepare() -> Unit raise {
  let cfg = abi_types +
    "∀ has : Word[32], ∀ p : Word[32], ∀ dict : Word[32], ∀ dirty : " +
    bs +
    ", ∀ outside : " +
    heap +
    ", ∀ m : " +
    se_mem_ty +
    ", "
  let input = "[" +
    abi_bytes("p", "dirty") +
    "," +
    abi_bytes("dict", "fast_seed(preset)") +
    "]"
  let size = "word(LENGTH(dirty))"
  let shape = abi_config +
    " && se_required(mode) <= LENGTH(dirty) && " +
    abi_allocation("p", "dirty") +
    " && " +
    abi_allocation("dict", "fast_seed(preset)") +
    " && ((has == word(0)) == (preset == NONE)) && region_image(" +
    input +
    ",outside,m)"
  let ok = "98656 <= LENGTH(dirty) && !word_ilt((\{size} : Word[32]),word(98656)) && " +
    "!se_bad_config(word(fmt),word(mode),has) && !se_small_mode(word(mode),\{size}) && " +
    "val(p)+98656 <= 4294967296 && val(p)+98656 <= mem_length(m) && " +
    "val(dict)+LENGTH(fast_seed(preset)) <= mem_length(m)"
  let _ = lemma(
    "se_init_admissible",
    cfg + shape + " → " + ok,
    seq([
      gen,
      @tactics.disch_then(h => {
        let a = se_fields(h)
        let sizes = se_accept(
          at("se_abi_sizes", ["LENGTH(" + se_dirty + ")", se_cfg[1]]),
          [a[1], a[4], a[6]],
        )
        let enough = @bool.mp(
          @bool.ispec(
            tm("LENGTH(" + se_dirty + ")"),
            arith("∀ n : Num, 98656 <= n → 0 < n"),
          ),
          @bool.conjunct1(sizes),
        )
        let ext = se_accept(
          at("se_array_extents", [
            word("p"),
            word("dict"),
            se_dirty,
            "fast_seed(" + se_cfg[2] + ")",
            "(outside : " + heap + ")",
            "(m : " + se_mem_ty + ")",
          ]),
          [a[8], enough, a[12]],
        )
        let eq = tm(se_cfg[0] + " == 2")
        let valid = @bool.disch(
          eq,
          @kernel.eq_mp(
            @equal.sym(a[11]),
            @bool.mp(a[2], @kernel.assume_rule(eq)),
          ),
        )
        let accept = se_accept(
          at("se_abi_config", [se_cfg[0], se_cfg[1], word("has")]),
          [a[0], a[1], valid],
        )
        seq([
          rw([sizes, accept, ext]),
          @tactics.mp_tac(@bool.conjunct1(ext)),
          @tactics.mp_tac(a[7]),
          @tactics.mp_tac(@bool.conjunct1(sizes)),
          @int.arith_tac,
        ])
      }),
    ]),
  )
  for s in se_frames() {
    se_representation(s)
  }
}

///|
fn se_frames() -> Array[Framing] {
  [
    { fmt: 0, dict: false, },
    { fmt: 0, dict: true, },
    { fmt: 1, dict: false, },
    { fmt: 1, dict: true, },
    { fmt: 2, dict: false, },
  ]
}

///|
let slot_vars : Array[String] = image_slots.map(v => "(\{v} : \{bs})")

///|
fn Framing::rest(s : Framing) -> String {
  let cells = [
    (256, "leading"),
    (33024, "rawslot"),
    (
      if s.fmt == 0 {
        65792
      } else if s.fmt == 2 {
        65802
      } else if s.dict {
        65798
      } else {
        65794
      },
      "available",
    ),
    (98616, "remaining"),
  ]
  let regions = cells.map(p => {
    "(val(" +
    word("p") +
    ")+" +
    p.0.to_string() +
    ",(" +
    p.1 +
    " : " +
    bs +
    "))"
  })
  if !s.dict {
    regions.push(abi_bytes(word("dict"), "(NIL : " + bs + ")"))
  }
  "[" + regions.join(",") + "]"
}

///|
fn se_region_repack(
  run : @kernel.Thm,
  s : Framing,
  image : @tactics.Tactic,
) -> @tactics.Tactic {
  g => {
    let output = (state : String) => {
      tm(
        "[" +
        abi_bytes(word("p"), state) +
        "," +
        abi_bytes(
          word("dict"),
          if s.dict {
            se_data
          } else {
            "(NIL : " + bs + ")"
          },
        ) +
        "]",
      )
    }
    let a = parts(@kernel.concl(run))
    let out = @kernel.dest_abs(@kernel.dest_abs(a[9]).1).1
    let original = @equal.rhs(@basics.dest_conj(out).1)
    let updated = "se_initial(" +
      se_dirty +
      "," +
      s.fmt.to_string() +
      "," +
      se_cfg[1] +
      "," +
      s.preset() +
      ")"

    let lemma_ = @bool.ispecl(
      @list.List(
        a[:9].to_owned() +
        [original, output(updated), tm(word("word(0)")), a[10]],
      ),
      thm("se_execution_repack"),
    )
    let same = @basics.dest_imp(@kernel.concl(lemma_)).0
    let act = @tactics.subgoal_then(same, h => {
      @tactics.accept_tac(@kernel.eq_mp(@bool.mp(lemma_, h), run))
    })
    @tactics.thenl(act, @list.List([seq([gen, image])]))(g)
  }
}

///|
fn Framing::whole(s : Framing, claim : @kernel.Thm) -> @kernel.Thm raise {
  let args = se_env[:7].to_owned() +
    [
      s.rest(),
      word("p"),
      word("word(" + se_cfg[1] + ")"),
      word("dict"),
      word("word(LENGTH(" + se_dirty + "))"),
      slot_vars[0],
      slot_vars[6],
    ] +
    s.head_words() +
    (if s.dict { [word("has"), se_data, slot_vars[2]] } else { [] })
  se_spec_at(claim, args)
}

///|
fn se_init_address(s : Framing) -> @tactics.Tactic raise {
  let base = "val(" + word("p") + ")"
  let width = s.seed_len()
  let index = "33024-" + width
  let offsets = Array::makei(18, k => (4 * k).to_string()) +
    ["65792", "65794", "65796", "65800", "98592"]
  let adds = offsets.map(off => {
    seq([
      @tactics.mp_tac(at("enc_dest", [word("p"), off])),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
      ),
    ])
  })
  let pos = if s.dict {
    [
      have(
        "\{dst_hist} == \{base}+(\{index})",
        seq([
          @tactics.mp_tac(at("enc_sub", ["33024", width])),
          @tactics.mp_tac(at("enc_dest", [word("p"), index])),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([@int.asm_arith_tac, @tactics.disch_tac]),
          ),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([@int.asm_arith_tac, @tactics.disch_then(t => arw([t]))]),
          ),
        ]),
      ),
    ]
  } else {
    []
  }
  seq(
    adds +
    pos +
    [
      have(
        "\{base}+256+(32768-\{width}) == \{base}+(\{index})",
        @int.asm_arith_tac,
      ),
      have("\{base}+(\{index})+\{width} == \{base}+33024", @int.asm_arith_tac),
    ],
  )
}

///|
fn se_layout_tac(
  s : Framing,
  assembled : @kernel.Thm,
  layout : @kernel.Thm,
  packet : @kernel.Thm,
  staged : @kernel.Thm,
) -> @tactics.Tactic raise {
  let l = @lists.thm
  let addr = @arith.thm("ADD_CLAUSES")
  let header = thm("se_initial_header")
  let post = se_fields(staged)
  let prior = se_fields(layout)
  let six = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let applied = [
    post[0],
    post[2],
    post[3],
    header,
    thm("serialise_i32_length"),
    l("LENGTH_APPEND"),
    l("LENGTH_REPLICATE"),
    l("LENGTH"),
    thm("se_history"),
    thm("fast_seed"),
    thm("crc_empty_slice"),
    thm("pts_split"),
    thm("pts_nil"),
    thm("star_emp_l"),
    thm("star_emp_r"),
  ]
  let half_len = lemma_le16()
  let sizes = prior[1:].to_owned() + [half_len, thm("store_be32_length")]
  let empty = if s.dict {
    []
  } else {
    [@kernel.eq_mp(@bool.ispec(tm(slot_vars[2]), l("LENGTH_EQ_NIL")), prior[3])]
  }
  let before = [prior[0], assembled] + se_expand_image()
  let offsets = [
    arith("∀ a : Num, a+33024+32768 == a+65792"),
    arith("∀ a : Num, a+98592+24 == a+98616"),
  ]
  let step = [
    @tactics.first_assum(h => {
      rw([
        @bool.mp(
          at("se_initial_extent", [
            se_dirty,
            s.fmt.to_string(),
            se_cfg[1],
            s.preset(),
          ]),
          h,
        ),
      ])
    }),
    rw(before),
    rw([post[0], post[2], post[3], header] + empty + se_fields(packet)),
    six,
    rw([]),
    rw(applied + sizes + offsets),
    arw([addr]),
    six,
    rw([addr]),
    rw([@equal.gsym(@arith.thm("ADD_ASSOC"))]),
    six,
    rw([@arith.thm("ADD_ASSOC")]),
    arw([addr]),
    rw([@equal.gsym(@arith.thm("ADD_ASSOC"))]),
    six,
    rw(se_stars() + [addr]),
  ]
  seq(step)
}

///|
fn lemma_le16() -> @kernel.Thm raise {
  @tactics.prove(
    tm("∀ n : Num, LENGTH(store_le16(n)) == 2"),
    seq([rw([thm("store_le16"), @lists.thm("LENGTH")]), @int.arith_tac]),
  )
}

///|
fn se_collect_case(
  s : Framing,
  claim : @kernel.Thm,
  cfg : @kernel.Thm,
  ready : @kernel.Thm,
  branch : Array[@kernel.Thm],
) -> @tactics.Tactic raise {
  let f = s.fmt.to_string()
  let staged = if s.dict {
    at("se_staged_" + s.tag(), [se_data])
  } else {
    thm("se_staged_" + s.tag())
  }
  let constants = branch + [thm("fast_seed"), se_fields(staged)[3]]
  let caller = se_fields(ready)

  let admissible = se_accept(
    at(
      "se_init_admissible",
      se_cfg +
      [
        word("has"),
        word("p"),
        word("dict"),
        se_dirty,
        "(outside : " + heap + ")",
        caller_mem,
      ],
    ),
    se_fields(cfg) + caller[6:].to_owned(),
  )
  let has = @simp.rewrite_rule(ths(constants))(caller[13])
  let fixed = constants + (if s.dict { [] } else { [has] })
  let info = @simp.rewrite_rule(ths(fixed))(ready)
  let origin = @simp.rewrite_rule(ths(fixed))(caller[14])
  let length = s.seed_len()
  let packet_len = s.head_size()

  let slices = at("se_cut_state", [se_dirty, length, packet_len])

  let middle = at(
    "se_assembled_initial",
    [f, se_cfg[1], s.preset()] + slot_vars,
  )
  let take = at("se_cut_pending_" + packet_len, [slot_vars[4]])

  let initial = s.whole(claim)

  let lower = "(" + length + ") <= 32768"
  let cleanup = if s.dict { @tactics.assume_tac(has) } else { @tactics.all_tac }

  let pre = [
    rw(fixed),
    @tactics.strip_assume_tac(info),
    @tactics.strip_assume_tac(@simp.rewrite_rule(ths(fixed))(admissible)),
    cleanup,
    have(lower, seq([rw([thm("length_drop")]), @int.arith_tac])),
    se_init_address(s),
    @tactics.mp_tac(slices),
  ]
  let tail = @tactics.disch_then(
    se_open(slot_vars, layout => {
      let prev = se_fields(layout)
      let split = @bool.mp(take, prev[5])
      se_open(s.head_words(), packet => {
        let lengths = se_fields(staged)

        let reset = @tactics.subgoal_then(
          @basics.dest_imp(@kernel.concl(middle)).0,
          h => {
            let assembled = @bool.mp(middle, h)
            let view = se_layout_tac(s, assembled, layout, packet, staged)
            let call = @tactics.disch_then(result => {
              se_region_repack(result, s, view)
            })
            let pres = seq([
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.try_tac(
                @tactics.first_assum(h => @tactics.accept_tac(h)),
              ),
              @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
              @tactics.mp_tac(origin),
              view,
            ])
            seq([
              @tactics.mp_tac(initial),
              @tactics.thenl(@tactics.ants_tac, @list.List([pres, call])),
            ])
          },
        )
        seq([
          @tactics.strip_assume_tac(layout),
          @tactics.strip_assume_tac(packet),
          @tactics.thenl(
            reset,
            @list.List([seq([rw([lengths[1], lengths[2]]), @int.asm_arith_tac])]),
          ),
        ])
      })(split)
    }),
  )
  seq(
    pre +
    [@tactics.thenl(@tactics.ants_tac, @list.List([@int.asm_arith_tac, tail]))],
  )
}

///|
fn collect_initial() -> Unit raise {
  let frames = se_frames()
  let expected = @bool.mk_imp(expected_init_cases(), init_image_claim())
  let _ = @logic.lemma_term(
    "se_collect_initial",
    expected,
    @tactics.disch_then(exported => {
      let cases = se_fields(exported)
      seq([
        gen,
        @tactics.disch_then(cfg => {
          seq([
            gen,
            @tactics.disch_then(ready => {
              let config = se_fields(cfg)
              let formats = @bool.mp(
                @bool.ispec(
                  tm(se_cfg[0]),
                  arith("∀ i : Num, i <= 2 → i == 0 || i == 1 || i == 2"),
                ),
                config[0],
              )
              let options = @bool.ispec(
                tm(se_cfg[2]),
                @ind_types.cases("option"),
              )
              let by_mode = (
                i : Int32,
                format : @kernel.Thm,
                preset : @kernel.Thm,
              ) => {
                se_collect_case(frames[i], cases[2 + i], cfg, ready, [
                  format, preset,
                ])
              }
              let choose = (i : Int32, fmt : @kernel.Thm) => {
                @tactics.disj_cases_then2(
                  none => by_mode(i, fmt, none),
                  @tactics.x_choose_then(tm(se_data))(some => {
                    by_mode(i + 1, fmt, some)
                  }),
                )(options)
              }
              @tactics.disj_cases_then2(
                f => choose(0, f),
                @tactics.disj_cases_then2(f => choose(2, f), f => {
                  by_mode(4, f, @bool.mp(config[2], f))
                }),
              )(formats)
            }),
          ])
        }),
      ])
    }),
    kind="theorem",
    doc="The header words, history copy, staged bytes and cleared workspace reassemble into the byte-array reference state with all gaps unchanged.",
  )
}

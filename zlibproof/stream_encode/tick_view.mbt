// A contiguous state and the effects that can be framed out of a call.
// All header words still refer to the original invocation's metadata.

///|
let tv_parts : Array[String] = stream_parts.map(v => "(" + v + ")")

///|
let tv_cfg : Array[String] = se_cfg + stream_params.map(v => "(" + v + ")")

///|
let tv_len = "(total : Num)"

///|
let tv_sizes = "LENGTH(pad)+LENGTH(hist) == 32768 && LENGTH(raw)+LENGTH(free) == 32768 && LENGTH(drained)+LENGTH(waiting)+LENGTH(spare) == 32800"

///|
let tv_ctl = "se_page(fmt,mode,preset,seen,sent,phase,proper,debt,flushes,total,used,made,rc,c,r,ix,written,pad,hist,raw,free,drained,waiting,spare,scratch)"

///|
let tv_args : Array[String] = se_cfg +
  stream_params[1:].to_owned().map(v => "(" + v + ")") +
  [tv_len] +
  tv_parts

///|
fn tv_bytes() -> String {
  let work = ["ix", "written", "word(c)", "word(r)"].map(v => {
    "serialise_i32(" + v + ")"
  })
  se_join_bytes(
    [stream_ctl, "pad", "hist", "raw", "free", "drained", "waiting", "spare"] +
    work +
    ["scratch"],
  )
}

///|
fn tv_cells() -> Array[String] {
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
  let work = ["ix", "written", "word(c)", "word(r)"].map(v => {
    "serialise_i32(" + v + ")"
  })
  let controls = header_cells(words)
  let payload = (i : String, x : String) => "pts(val(p)+" + i + "," + x + ")"
  let rest = controls +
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
      payload("98604", work[3]),
      payload("98608", "scratch"),
      "pts(val(src),input)",
      "pts(val(dst),buf)",
      "pts(val(table),tab)",
    ]
  rest +
  [
    length_cell("p", "word(total)"),
    length_cell("src", "word(LENGTH(input))"),
    length_cell("dst", "word(LENGTH(buf))"),
    length_cell("table", "word(LENGTH(tab))"),
  ]
}

///|
fn tv_frame(cells : Array[String]) -> String {
  let keep = "(gs : List[Value]) => (ms : Num) => (h : " +
    heap +
    ") => " +
    "(gs == gvals(s,frame) && ms == mem_length(EL(memidx,s_mems(s)))) && (h == outside)"
  region(cells).replace_all(old=tp_fp, new="(" + keep + ")")
}

///|
let tv_env : Array[String] = se_env[2:6].to_owned() +
  [se_env[7]] +
  se_step_args[:6].to_owned()

///|
let tv_heap : Array[String] = [
  "(gs : List[Value])",
  "(ms : Num)",
  "(h : " + heap + ")",
]

///|
fn tv_scatter() -> Unit raise {
  let l = @lists.thm
  let model = "(if phase == 1 { " +
    buf_current +
    " } else if phase == 4 { " +
    buf_flushing +
    " } else { " +
    buf_sealed +
    " })"
  def(
    "se_page",
    "se_page(" +
    tv_args.join(",") +
    ") == (" +
    "se_required(mode) <= total && total < 2147483648 && 1 <= phase && phase <= 4 && total == 98608+LENGTH(scratch) && " +
    tv_sizes +
    " && r < 8 && c < EXP(2,r) && (mode == 0 → r == 0 && c == 0) && ((phase == 2 || phase == 3) → raw == NIL && debt == 0) && (phase == 4 → r == 0 && c == 0 && debt == 0) && (phase == 3 → waiting == NIL) && (waiting == NIL → drained == NIL) && (proper → " +
    model +
    "))",
  )
  let bind = tick_bind(tv_cfg + tv_parts)
  let len = lemma(
    "se_page_extent",
    bind +
    "state == " +
    tv_bytes() +
    " && " +
    tv_sizes +
    " → LENGTH(state) == 98608+LENGTH(scratch)",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      arw([
        l("LENGTH_APPEND"),
        thm("se_control_length"),
        thm("serialise_i32_length"),
      ]),
      @int.asm_arith_tac,
    ]),
  )
  let args = se_cfg +
    ["(phase : Num)", buf_seen] +
    tv_parts[:5].to_owned() +
    [tv_parts[8], tv_parts[9], tv_parts[11], tv_parts[12]]
  let facts = [
      (0, "used"),
      (4, "made"),
      (32, "rc"),
      (60, "LENGTH(raw)"),
      (64, "LENGTH(drained)"),
      (68, "LENGTH(drained)+LENGTH(waiting)"),
    ]
    .map(x => abi_word("state", x.0, x.1))
    .join(" && ")
  let _ = lemma(
    "se_page_unpack",
    tick_bind(tv_cfg) +
    stream_live +
    " → (∃ " +
    stream_parts.join(", ∃ ") +
    ", state == " +
    tv_bytes() +
    " && " +
    tv_ctl.replace_all(old=",total,", new=",LENGTH(state),") +
    ")",
    seq([
      gen,
      rw([thm("se_live")]),
      @tactics.disch_then(h => {
        let f = se_fields(h)
        se_open(tv_parts, details => {
          let data = se_fields(details)
          let size = se_accept(
            se_spec_at(len, tv_cfg + tv_parts),
            data[:4].to_owned(),
          )
          let out = [data[0]] + f[:4].to_owned() + [size] + data[1:].to_owned()
          seq([
            se_witness(tv_parts),
            @simp.pure_rewrite_tac(ths([thm("se_page")])),
            @tactics.accept_tac(se_pack(out)),
          ])
        })(f[4])
      }),
    ]),
  )
  let _ = lemma(
    "se_page_pack",
    tick_bind(tv_cfg + [tv_len] + tv_parts) +
    "state == " +
    tv_bytes() +
    " && " +
    tv_ctl +
    " → LENGTH(state) == total && " +
    stream_live +
    " && " +
    facts,
    seq([
      gen,
      @simp.pure_rewrite_tac(ths([thm("se_page")])),
      @tactics.disch_then(h => {
        let f = se_fields(h)
        let n = se_accept(se_spec_at(len, tv_cfg + tv_parts), [
          f[0],
          f[6],
          f[7],
          f[8],
        ])
        let eq = @kernel.trans(n, @equal.sym(f[5]))
        let suffix = @kernel.rand(@equal.rhs(@kernel.concl(f[0])))
        let words = se_fields(
          @simp.pure_rewrite_rule(ths([@equal.sym(f[0])]))(
            @bool.ispecl(
              @list.List(args.map(tm) + [suffix]),
              thm("se_control_read"),
            ),
          ),
        )
        let live = seq([
          @simp.pure_rewrite_tac(ths([thm("se_live"), eq])),
          @tactics.thenl(
            @tactics.repeat_tac(@tactics.conj_tac),
            @list.List(
              f[1:5].to_owned().map(@tactics.accept_tac) +
              [
                seq([
                  se_witness(tv_parts),
                  @tactics.accept_tac(se_pack([f[0]] + f[6:].to_owned())),
                ]),
              ],
            ),
          ),
        ])
        @tactics.thenl(
          @tactics.repeat_tac(@tactics.conj_tac),
          @list.List(
            [@tactics.accept_tac(eq), live] +
            [0, 1, 5, 10, 11, 12].map(i => @tactics.accept_tac(words[i])),
          ),
        )
      }),
    ]),
    kind="theorem",
  )
  let goal = bind +
    tick_bind([tv_len] + tv_env) +
    "val(p)+98656 <= 4294967296 && state == " +
    tv_bytes() +
    " && " +
    tv_sizes +
    " && LENGTH(state) == total → (" +
    tick_bind(tv_heap) +
    "se_step_memory(" +
    se_rc_env +
    abi_regions("state", "buf") +
    ",gs,ms,h) == (" +
    tv_frame(tv_cells()) +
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
    "se_page_memory",
    goal,
    seq(
      [gen, @tactics.disch_tac, @logic.split_conjs(), gen] +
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
let tv_desk_args : Array[String] = tv_env +
  se_cfg +
  [buf_seen, "(phase : Num)", tv_len] +
  tv_parts

///|
fn tv_desk() -> String {
  "se_contents(" + tv_desk_args.join(",") + ")"
}

///|
fn tv_bundle() -> Unit raise {
  let front = tv_cfg + tv_env
  let open_ = tv_parts
  let bytes = tv_bytes()
  let size = "LENGTH((state : " + bs + "))"
  let p = word("p")
  let enough = "val(" + p + ")+98656 <= 4294967296"
  let short = "(state : " + bs + ")"
  let ram = "se_step_memory(" +
    se_rc_env +
    abi_regions("state", "buf") +
    ",gs,ms,h)"
  let typed = (s : String) => {
    s
    .replace_all(old=",total,", new="," + size + ",")
    .replace_all(old=tv_len, new=size)
  }
  let fields = tv_cfg + [tv_len] + tv_parts
  let theory = "se_contents(" +
    tv_desk_args.join(",") +
    "," +
    tv_heap.join(",") +
    ")"
  def("se_contents", theory + " == (" + tv_frame(tv_cells()) + ")(gs,ms,h)")
  let _ = lemma(
    "se_word_injective",
    "∀ a : Num, ∀ b : Num, a <= 32768 && b <= 32768 && serialise_i32(word(a)) == serialise_i32(word(b)) → a == b",
    seq([
      gen,
      @tactics.disch_then(h => {
        let f = se_fields(h)
        let eq = @equal.ap_term(
          tm("(deserialise_i32 : (" + bs + ") -> Word[32])"),
          f[2],
        )
        let ver = @equal.ap_term(tm("(val : (Word[32]) -> Num)"), eq)
        seq([
          @tactics.assume_tac(f[0]),
          @tactics.assume_tac(f[1]),
          tp_use(at("zval", ["(a : Num)"])),
          tp_use(at("zval", ["(b : Num)"])),
          @tactics.mp_tac(ver),
          arw([thm("deserialise_serialise_i32")]),
        ])
      }),
    ]),
  )
  let _ = lemma(
    "se_state_open",
    tick_bind(front + tv_heap + ["(k : Num)"]) +
    enough +
    " && k <= 32768 && " +
    abi_word("state", 60, "k") +
    " && " +
    stream_live +
    " && " +
    ram +
    " → (" +
    tick_bind(open_, q="∃ ") +
    typed(tv_ctl) +
    " && k == LENGTH(raw) && " +
    typed(theory) +
    ")",
    seq([
      gen,
      @tactics.disch_then(h => {
        let g = se_fields(h)
        let open_rule = @bool.mp(at("se_page_unpack", tv_cfg), g[3])
        se_open(open_, body => {
          let (shape, page) = @bool.conj_pair(body)
          let attrs = se_fields(
            @simp.pure_rewrite_rule(ths([thm("se_page")]))(page),
          )
          let pack = se_accept(at("se_page_pack", tv_cfg + [size] + tv_parts), [
            shape, page,
          ])
          let words = se_fields(pack)
          let same = @kernel.trans(@equal.sym(g[2]), words[5])
          let matches = at("se_word_injective", [
            "(k : Num)",
            "LENGTH(" + open_[9] + ")",
          ])
          let view = se_accept(
            at("se_page_memory", tv_cfg + open_ + [size] + tv_env),
            [g[0], shape, attrs[5], attrs[6], attrs[7], @kernel.refl(tm(size))],
          )
          let own = @kernel.eq_mp(normal(se_spec_at(view, tv_heap)), g[4])
          seq([
            se_witness(open_),
            @tactics.thenl(
              @tactics.repeat_tac(@tactics.conj_tac),
              @list.List([
                @tactics.accept_tac(page),
                seq([
                  @tactics.match_mp_tac(matches),
                  rw([g[1], same]),
                  @tactics.mp_tac(attrs[6]),
                  @int.arith_tac,
                ]),
                seq([
                  @simp.pure_rewrite_tac(ths([thm("se_contents")])),
                  @logic.beta_goal(),
                  @tactics.accept_tac(own),
                ]),
              ]),
            ),
          ])
        })(open_rule)
      }),
    ]),
    kind="theorem",
  )
  let restore = "(" +
    tick_bind([short], q="∃ ") +
    "LENGTH(state) == total && " +
    stream_live +
    " && " +
    [
      (0, "used"),
      (4, "made"),
      (32, "rc"),
      (60, "LENGTH(raw)"),
      (64, "LENGTH(drained)"),
      (68, "LENGTH(drained)+LENGTH(waiting)"),
    ]
    .map(x => abi_word("state", x.0, x.1))
    .join(" && ") +
    " && " +
    ram +
    ")"
  let _ = lemma(
    "se_state_close",
    tick_bind(tv_args + tv_env + tv_heap) +
    enough +
    " && " +
    tv_ctl +
    " && " +
    theory +
    " → " +
    restore,
    seq([
      gen,
      @tactics.disch_then(h => {
        let g = se_fields(h)
        let attrs = se_fields(
          @simp.pure_rewrite_rule(ths([thm("se_page")]))(g[1]),
        )
        let whole = @equal.rhs(
          @basics.dest_conj(
            @basics.dest_imp(@kernel.concl(at("se_page_pack", fields))).0,
          ).0,
        )
        let at_bytes = (t : @kernel.Thm) => {
          @kernel.inst_rule(@list.List([(whole, tm(short))]), t)
        }
        let pack = se_accept(at_bytes(at("se_page_pack", fields)), [
          @kernel.refl(whole),
          g[1],
        ])
        let view = se_accept(
          at_bytes(at("se_page_memory", tv_cfg + tv_parts + [tv_len] + tv_env)),
          [
            g[0],
            @kernel.refl(whole),
            attrs[5],
            attrs[6],
            attrs[7],
            @bool.conjunct1(pack),
          ],
        )
        let mem = normal(
          @simp.pure_rewrite_rule(ths([thm("se_contents")]))(g[2]),
        )
        let own = @kernel.eq_mp(
          @equal.sym(normal(se_spec_at(view, tv_heap))),
          mem,
        )
        seq([
          @tactics.exists_tac(whole),
          @tactics.accept_tac(se_pack(se_fields(pack) + [own])),
        ])
      }),
    ]),
    kind="theorem",
  )
  let _ = bytes
}

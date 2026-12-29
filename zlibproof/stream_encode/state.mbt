// The state layout records the *remaining* pending bytes, with a
// separate prefix for the bytes already delivered from this packet.
// Only the first sixteen workspace bytes have persistent meaning.

///|
let stream_params : Array[String] = [
  "state : " + bs,
  "seen : " + bs,
  "sent : " + bs,
  "phase : Num",
  "proper : Bool",
  "debt : Num",
  "flushes : Num",
]

///|
let stream_parts : Array[String] = [
    "used : Num", "made : Num", "rc : Num", "c : Num", "r : Num", "ix : Word[32]",
    "written : Word[32]",
  ] +
  ["pad", "hist", "raw", "free", "drained", "waiting", "spare", "scratch"].map(n => {
    n + " : " + bs
  })

///|
let stream_detail : String = abi_types +
  stream_params.map(v => "∀ " + v + ", ").join("")

///|
let stream_live = "se_live(fmt,mode,preset,state,seen,sent,phase,proper,debt,flushes)"

///|
let stream_ctl = "se_control(fmt,mode,preset,phase,seen,used,made,rc,c,r,hist,raw,drained,waiting)"

///|
fn fields_state() -> Unit raise {
  let l = @lists.thm
  let args = [
      "fmt : Num",
      "mode : Num",
      "preset : Option[" + bs + "]",
      "phase : Num",
      "seen : " + bs,
    ] +
    stream_parts[:5].to_owned() +
    [stream_parts[8], stream_parts[9], stream_parts[11], stream_parts[12]]
  let vars = args.map(v => "∀ " + v + ", ").join("")
  let attached = (xs : Array[String]) => xs.map(v => "(" + v + ")").join(",")
  def(
    "se_sum",
    "se_sum((fmt : Num),(seen : " +
    bs +
    ")) == (if fmt == 1 { (word(adler32(seen)) : Word[32]) } " +
    "else if fmt == 2 { crc32(seen) } else { word(0) })",
  )
  let num = [
    "used", "made", "if fmt == 1 && !(preset == NONE) { adler32(fast_seed(preset)) } else { 0 }",
    "phase", "if preset == NONE { 0 } else { 1 }", "if phase == 1 || phase == 4 { 0 } else { 1 }",
    "fmt", "mode", "rc", "0", "LENGTH(seen)", "32768", "c", "r", "LENGTH(hist)",
    "LENGTH(raw)", "LENGTH(drained)", "LENGTH(drained)+LENGTH(waiting)",
  ]
  let bytes = num.mapi((i, n) => {
    "serialise_i32(" +
    (if i == 9 { "se_sum(fmt,seen)" } else { "word(" + n + ")" }) +
    ")"
  })
  def(
    "se_control",
    "se_control(" +
    attached(args) +
    ") == " +
    se_join_bytes(bytes + [zero_bytes(184)]),
  )
  let _ = lemma(
    "se_empty_sum",
    "∀ fmt : Num, se_sum(fmt,NIL) == word(if fmt == 1 { 1 } else { 0 })",
    seq([
      gen,
      rw(
        ["se_sum", "adler32", "adler_chunk", "crc32", "crc_upd"].map(thm) +
        [@pair.thm("FST"), @pair.thm("SND")],
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.conv_tac(@words.word_reduce_conv),
      @class.asm_cases_tac(tm(se_cfg[0] + " == 1")),
      arw([]),
      @class.cond_cases_tac,
      rw([]),
    ]),
  )
  let _ = lemma(
    "se_control_init",
    abi_types +
    "se_control(fmt,mode,preset,1,NIL,0,0,0,0,0,se_history(preset),NIL,NIL,se_header(fmt,preset)) == se_initial_header(fmt,mode,preset)",
    rw([
      thm("se_control"),
      thm("se_initial_header"),
      thm("se_empty_sum"),
      l("LENGTH"),
      @arith.thm("ADD_CLAUSES"),
    ]),
  )
  let _ = lemma(
    "se_control_length",
    vars + "LENGTH(\{stream_ctl}) == 256",
    seq([
      rw([
        thm("se_control"),
        l("LENGTH_APPEND"),
        l("LENGTH_REPLICATE"),
        thm("serialise_i32_length"),
      ]),
      @int.arith_tac,
    ]),
  )
  let word4 = "(x : Word[32])"
  let data = "(tail : " + bs + ")"
  let each = []
  let four = @bool.ispec(tm(word4), thm("serialise_i32_length"))
  let read = @simp.pure_rewrite_rule(ths([four]))(
    at("store_slice", ["serialise_i32(" + word4 + ")", data]),
  )
  for i in 1..<18 {
    let d = at("crc_drop_more", [
      "APPEND(serialise_i32(" + word4 + ")," + data + ")",
      "4",
      (4 * (i - 1)).to_string(),
    ])
    each.push(
      @equal.sym(
        @equal.conv_rule(
          @calc_num.num_reduce_conv,
          @simp.pure_rewrite_rule(ths([read]))(d),
        ),
      ),
    )
  }
  let shape = "APPEND(\{stream_ctl},tail)"
  let _ = lemma(
    "se_control_read",
    vars +
    "∀ tail : " +
    bs +
    ", " +
    [0, 1, 3, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17]
    .map(i => abi_word(shape, 4 * i, num[i]))
    .join(" && "),
    seq([
      gen,
      rw([thm("se_control"), @equal.gsym(l("APPEND_ASSOC"))]),
      rw([@bool.gen_all(read), @wasm.thm("drop")] + each.map(@bool.gen_all)),
    ]),
  )
  let work = ["ix", "written", "word(c)", "word(r)"].map(v => {
    "serialise_i32(" + v + ")"
  })
  let sections = [
      stream_ctl, "pad", "hist", "raw", "free", "drained", "waiting", "spare",
    ] +
    work +
    ["scratch"]
  let bindings = stream_parts.map(v => "∃ " + v + ", ").join("")
  let lengths = "LENGTH(pad)+LENGTH(hist) == 32768 && LENGTH(raw)+LENGTH(free) == 32768 && " +
    "LENGTH(drained)+LENGTH(waiting)+LENGTH(spare) == 32800"
  let model = "(if phase == 1 { " +
    buf_current +
    " } else if phase == 4 { " +
    buf_flushing +
    " } else { " +
    buf_sealed +
    " })"
  let state = "se_live(" +
    se_cfg.join(",") +
    "," +
    attached(stream_params) +
    ")"
  def(
    "se_live",
    state +
    " == (se_required(mode) <= LENGTH(state) && LENGTH(state) < 2147483648 && " +
    "1 <= phase && phase <= 4 && (" +
    bindings +
    " state == " +
    se_join_bytes(sections) +
    " && " +
    lengths +
    " && r < 8 && c < EXP(2,r) && (mode == 0 → r == 0 && c == 0) && " +
    "((phase == 2 || phase == 3) → raw == NIL && debt == 0) && (phase == 4 → r == 0 && c == 0 && debt == 0) && " +
    "(phase == 3 → waiting == NIL) && (waiting == NIL → drained == NIL) && (proper → " +
    model +
    ")))",
  )
}

///|
let live_base : String = abi_types +
  abi_config +
  " → (∀ dirty : " +
  bs +
  ", se_required(mode) <= LENGTH(dirty) && LENGTH(dirty) < 2147483648 → " +
  "se_live(fmt,mode,preset,se_initial(dirty,fmt,mode,preset),NIL,NIL,1,true,0,0))"

///|
fn initial_state() -> Unit raise {
  let l = @lists.thm
  let x = se_cfg[0]
  let d = se_cfg[2]
  let hdr = "se_header(\{x},\{d})"
  let seed = "se_history(\{d})"
  let size = "LENGTH(\{se_dirty})"
  let k = "LENGTH(\{seed})"
  let n = "LENGTH(\{hdr})"
  let nil = "(NIL : \{bs})"
  let zero = word("word(0)")
  let init = [
    "0",
    "0",
    "0",
    "0",
    "0",
    zero,
    zero,
    slot_vars[1],
    seed,
    nil,
    slot_vars[3],
    nil,
    hdr,
    slot_vars[5],
    "APPEND(" + zero_bytes(8) + "," + slot_vars[7] + ")",
  ]
  let cleared = [20, 16, 12, 8].map(i => {
    @equal.conv_rule(
      @calc_num.num_reduce_conv,
      at("se_zero_append", ["4", i.to_string()]),
    )
  })
  let _ = lemma(
    "se_live_initial",
    live_base,
    seq([
      gen,
      @tactics.disch_then(cfg => {
        seq([
          gen,
          @tactics.disch_then(bounds => {
            let sizes = se_fields(
              se_accept(
                at("se_abi_sizes", [size, se_cfg[1]]),
                [se_fields(cfg)[1]] + se_fields(bounds),
              ),
            )
            let extent = @bool.mp(
              at("se_initial_extent", [se_dirty] + se_cfg),
              sizes[0],
            )
            let active = @bool.mp(
              at("se_buffered_init", se_cfg),
              se_fields(cfg)[2],
            )
            let enough = @bool.mp(
              @bool.ispec(tm(n), arith("∀ n : Num, n <= 10 → n <= 32800")),
              at("se_head_limit", [x, d]),
            )
            let cuts = se_accept(at("se_cut_state", [se_dirty, k, n]), [
              sizes[0],
              at("se_hist_limit", [d]),
              enough,
            ])
            se_open(slot_vars, pieces => {
              let layout = se_fields(pieces)
              let assemble = at("se_assembled_initial", se_cfg + slot_vars)
              let regroup = @tactics.subgoal_then(
                @basics.dest_imp(@kernel.concl(assemble)).0,
                valid => {
                  let made = @simp.pure_rewrite_rule(
                    ths([@equal.sym(layout[0])]),
                  )(@bool.mp(assemble, valid))
                  seq([
                    rw([
                      thm("se_live"),
                      extent,
                      bounds,
                      arith("1 <= 1 && 1 <= 4"),
                    ]),
                    se_witness(init),
                    rw(
                      [
                        made,
                        active,
                        thm("se_control_init"),
                        l("APPEND"),
                        l("LENGTH"),
                        @arith.thm("ADD_CLAUSES"),
                        @equal.gsym(l("APPEND_ASSOC")),
                        thm("se_zero_i32"),
                        arith("0 < 8 && 0 < EXP(2,0) && !(1 == 2) && !(1 == 3) && !(1 == 4)"),
                      ] +
                      cleared,
                    ),
                    @int.asm_arith_tac,
                  ])
                },
              )
              seq([
                @tactics.strip_assume_tac(pieces),
                @tactics.assume_tac(at("se_hist_limit", [d])),
                @tactics.assume_tac(enough),
                @tactics.thenl(regroup, @list.List([@int.asm_arith_tac])),
              ])
            })(cuts)
          }),
        ])
      }),
    ]),
    kind="theorem",
    doc="The complete initialized array has a running encoder state with a right-aligned history, an empty block, a staged framing header and zero workspace carry.",
  )
}

///|
fn observed_state() -> Unit raise {
  let n = stream_parts.map(v => "(" + v + ")")
  let args = se_cfg +
    ["(phase : Num)", buf_seen] +
    n[:5].to_owned() +
    [n[8], n[9], n[11], n[12]]
  let size = "sync_deflate_bound(LENGTH(seen),flushes,stream_overhead(fmt,preset))"
  let end = "(∃ body : " +
    bs +
    ", stream_sync_payload(mode,stream_seed(fmt,preset),seen,flushes,body) && sent == stream_frame(fmt,preset,seen,body))"
  let goal = stream_detail +
    stream_live +
    " → se_required(mode) <= LENGTH(state) && LENGTH(state) < 2147483648 && " +
    "1 <= phase && phase <= 4 && " +
    abi_word("state", 12, "phase") +
    " && " +
    abi_word("state", 24, "fmt") +
    " && " +
    abi_word("state", 28, "mode") +
    " && (proper → LENGTH(sent) <= " +
    size +
    ") && (proper → phase == 3 → " +
    end +
    ")"
  let _ = lemma(
    "se_live_observe",
    goal,
    seq([
      gen,
      rw([thm("se_live")]),
      @tactics.disch_then(h => {
        let all = se_fields(h)
        se_open(n, details => {
          let parts = se_fields(details)
          let suffix = @kernel.rand(@equal.rhs(@kernel.concl(parts[0])))
          let header = @simp.pure_rewrite_rule(ths([@equal.sym(parts[0])]))(
            @bool.ispecl(
              @list.List(args.map(tm) + [suffix]),
              thm("se_control_read"),
            ),
          )
          let words = se_fields(header)
          let bound = @tactics.disch_then(p => {
            let model = @bool.mp(parts[11], p)
            let branch = (name : String) => {
              @tactics.disch_then(t => {
                seq([
                  @tactics.mp_tac(@drule.match_mp(thm(name + "_bound"))(t)),
                  @int.arith_tac,
                ])
              })
            }
            @tactics.thenl(
              seq([
                @tactics.mp_tac(model),
                @class.cond_cases_tac,
                rw([]),
              ]),
              @list.List([
                branch("se_buffered"),
                @tactics.thenl(
                  seq([@class.cond_cases_tac, rw([])]),
                  @list.List([branch("se_flushing"), branch("se_sealed")]),
                ),
              ]),
            )
          })
          let done = @tactics.disch_then(p => {
            @tactics.disch_then(ph => {
              let empty = @bool.mp(parts[9], ph)
              let complete = @simp.rewrite_rule(
                ths([
                  ph,
                  arith("!(3 == 1) && !(3 == 4)"),
                  thm("se_sealed"),
                  empty,
                  @lists.thm("APPEND_NIL"),
                ]),
              )(@bool.mp(parts[11], p))
              @tactics.accept_tac(complete)
            })
          })
          let out = all[:4].to_owned() + [words[2], words[3], words[4]]
          @tactics.thenl(
            @tactics.repeat_tac(@tactics.conj_tac),
            @list.List(out.map(@tactics.accept_tac) + [bound, done]),
          )
        })(all[4])
      }),
    ]),
    kind="theorem",
  )
}

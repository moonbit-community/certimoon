// The five valid framing choices share a mode-parametric prefix and
// leave every byte outside the named regions in the caller's frame.

///|
priv struct Framing {
  fmt : Int32
  dict : Bool
}

///|
let z = "word(0)"

///|
let state_len : String = length_cell("p", "len")

///|
let hp_bytes = "pts(val((p : Word[32])),(header : List[Word[8]]))"

///|
fn workspace_bytes(bytes : String) -> String {
  "pts(val(word_add((p : Word[32]),word(98592))),\{bytes})"
}

///|
fn Framing::params(self : Framing) -> Array[String] {
  [
    "p",
    "word(\{self.fmt})",
    "mode",
    "dict",
    if self.dict {
      "present"
    } else {
      z
    },
  ]
}

///|
fn Framing::tag(self : Framing) -> String {
  ["raw", "zlib", "gzip"][self.fmt] + (if self.dict { "_dict" } else { "" })
}

///|
fn Framing::valid(self : Framing) -> String {
  let params = self.params()
  let cfg = "se_bad_config(\{word(params[1])},\{word("mode")},\{word(params[4])})"
  "!(\{minimum}) && !\{cfg} && !\{insufficient}"
}

///|
fn Framing::requires(self : Framing, ms~ : String = "ms") -> String {
  self.valid() +
  " && val(\{word("p")}) + 98656 <= 4294967296 && LENGTH((header : \{bs})) == 256 && LENGTH((work : \{bs})) == 24" +
  (if self.fmt == 0 { "" } else { " && LENGTH((old16 : " + bs + ")) == 2" }) +
  (if self.dict {
    " && !(\{word("present")} == word(0)) && \{dict_n} < 2147483648 && val(\{word("dict")})+\{dict_n} <= 4294967296" +
    " && val(\{word("p")})+98656 <= \{ms} && val(\{word("dict")})+\{dict_n} <= \{ms} && LENGTH((priorhist : \{bs})) == \{retained_len}"
  } else {
    ""
  })
}

///|
fn Framing::dirty(self : Framing) -> Array[String] {
  [state_len, hp_bytes, workspace_bytes("(work : " + bs + ")")] + self.extra()
}

///|
fn Framing::opened(self : Framing) -> Array[String] {
  header_cells(Array::make(18, z)) +
  [state_len, workspace_bytes(zero_bytes(24))] +
  self.extra()
}

///|
fn first_words(s : Framing) -> Array[(Int32, String)] {
  [
    (12, "word(1)"),
    (16, if s.dict { "word(1)" } else { z }),
    (24, s.params()[1]),
    (28, "mode"),
    (44, "word(32768)"),
  ]
}

///|
fn Framing::ready(self : Framing) -> Array[String] {
  let cells = self.opened()
  for (off, x) in first_words(self) {
    cells[off / 4] = put_cell(off, x)
  }
  cells
}

///|
fn Framing::active(self : Framing) -> Contract {
  exact_contract(
    29,
    ["p", "mode", "dict", "len"],
    ["header : " + bs, "work : " + bs] + self.more_vars(),
    self.params(),
    [z],
    region(self.dirty()),
    region(self.completed()),
    req=self.requires(),
    name="init_entry_" + self.tag(),
  )
}

///|
fn init_live(s : Framing, cells : Array[String]) -> String {
  "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{s.requires()}) && (\{region(cells)})(gs,ms,h)"
}

///|
fn live_state(
  s : Framing,
  cells : Array[String],
  lc : Array[String],
) -> @kernel.Term raise {
  tm("st((NIL : List[Value]),\{values(lc)},\{init_live(s,cells)})")
}

///|
fn init_gates(
  ctx : Calls,
  s : Framing,
  body : @kernel.Term,
  lc : Array[String],
  code : Array[@kernel.Term],
) -> Piece raise {
  let a = parts(@basics.strip_forall(body).1)
  let cells = s.dirty()
  let call = ctx
    .call(
      body,
      "length",
      [word("p"), word("len"), "true", init_live(s, cells[1:].to_owned())],
      lc,
    )
    .frame_norm()
  let load = scalar_piece(
    s.tag() + "_length",
    body,
    a[5],
    [code[0]],
    call.entry(),
  )
  lc[6] = "len"
  let bad = "se_bad_config(\{word(lc[1])},\{word("mode")},\{word(lc[4])})"
  let after = (stack : Array[String]) => {
    se_point(lc, stack, s.requires(), region(cells))
  }
  let afters = [
    after([]),
    after(["wasm_bool(\{bad})"]),
    after([]),
    after(["wasm_bool(\{insufficient})"]),
  ]
  let contradiction = (d : String) => {
    @tactics.first_x_assum(t => {
      @logic.solve(seq([@tactics.mp_tac(t), arw([thm(d)])]))
    })
  }
  let small = seq([
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("zand_bool")]))),
    @tactics.first_x_assum(t => {
      @logic.solve(
        seq([
          @tactics.mp_tac(t),
          arw([thm("se_small_mode")]),
          @tactics.disch_tac,
          arw([]),
        ]),
      )
    }),
  ])
  let bad_gate = contradiction("se_bad_config")
  let gate = scalar_piece(
    s.tag() + "_verify",
    body,
    call.exit_(),
    code[2:20].to_owned(),
    live_state(s, cells, lc),
    afters~,
    vcs=[bad_gate, bad_gate] +
      (if s.dict {
        [seq([@tactics.conv_tac(@words.word_reduce_conv), rw([])])]
      } else {
        []
      }) +
      [
        seq([
          @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("zand_bool")]))),
          @logic.split_conjs(),
          contradiction("se_small_mode"),
        ]),
        small,
      ],
    rws=[thm("wasm_bool_zero"), thm("se_bool_and"), thm("st")],
  )
  load.then_(call).then_(gate)
}

///|
fn Piece::frame_norm(f : Piece) -> Piece raise {
  let cv = @simp.rewrite_conv(
    ths([
      @equal.gsym(thm("star_assoc")),
      thm("star_pure_r"),
      @class.thm("ETA_AX"),
    ]),
  )
  let pre = @equal.rator_conv(@equal.rator_conv(@equal.rand_conv(cv)))
  let safe = @equal.conv_rule(
    @equal.rator_conv(@equal.thenc(pre, @equal.rand_conv(cv))),
    f.safe,
  )
  { safe, term: @equal.conv_rule(pre, f.term), }
}

///|
fn init_clear(
  ctx : Calls,
  s : Framing,
  body : @kernel.Term,
  lc : Array[String],
  code : Array[@kernel.Term],
) -> Piece raise {
  let call = ctx
    .call(
      body,
      "clear",
      [
        word("p"),
        "(header : " + bs + ")",
        "(work : " + bs + ")",
        init_live(s, [state_len] + s.extra()),
      ],
      lc,
    )
    .frame_norm()
  let address = seq([
    @tactics.mp_tac(at("enc_dest", [word("p"), "98592"])),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([@int.asm_arith_tac, @tactics.disch_then(t => rw([t]))]),
    ),
    @int.asm_arith_tac,
  ])
  let load = scalar_piece(
    s.tag() + "_clear_args",
    body,
    live_state(s, s.dirty(), lc),
    [code[20]],
    call.entry(),
    vcs=[address],
    rws=[thm("st")],
  )
  let expose = seq([
    @tactics.mp_tac(at("se_zero_header", [word("p")])),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([
        @int.asm_arith_tac,
        @tactics.disch_then(t => {
          @tactics.first_x_assum(h => {
            if @logic.head_name(@kernel.concl(h)) != "star" {
              return @tactics.no_tac
            }
            seq([
              @tactics.mp_tac(@equal.conv_rule(@words.word_reduce_conv, h)),
              rw([t] + se_stars()),
            ])
          })
        }),
      ]),
    ),
  ])
  let finish = scalar_piece(
    s.tag() + "_clear_done",
    body,
    call.exit_(),
    [],
    live_state(s, s.opened(), lc),
    vcs=[expose],
    rws=[thm("st")],
  )
  load.then_(call).then_(finish)
}

///|
fn init_writes(
  ctx : Calls,
  s : Framing,
  body : @kernel.Term,
  lc : Array[String],
  code : Array[@kernel.Term],
) -> Piece raise {
  let cells = s.opened()
  let stack = []
  let mut start = 22
  let mut from = live_state(s, cells, lc)
  for k, (off, x) in first_words(s) {
    let index = off / 4
    let other = cells[:index].to_owned() + cells[index + 1:].to_owned()
    let call = ctx
      .call(
        body,
        "write",
        [word("p"), word("word(\{off})"), word(x), word(z), init_live(s, other)],
        lc,
      )
      .frame_norm()
    let stop = start + (if k == 1 { 5 } else { 3 })
    let load = scalar_piece(
      s.tag() + "_field_\{off}",
      body,
      from,
      code[start:stop].to_owned(),
      call.entry(),
      rws=[thm("st"), @wasm.thm("wasm_bool")],
    )
    stack.push(load.then_(call))
    from = call.exit_()
    cells[index] = put_cell(off, x)
    start = stop + 1
  }
  let last = scalar_piece(
    s.tag() + "_fields_ready",
    body,
    from,
    [],
    live_state(s, cells, lc),
    rws=[thm("st")],
  )
  stack.rev_fold(init=last, (tail, p) => p.then_(tail))
}

///|
fn restrict_labels(f : Contract, p : Piece) -> Piece raise {
  let labels = parts(@basics.strip_forall(tm(f.goal())).1)[8]
  let old = parts(@kernel.concl(p.safe))[8]
  { ..p, safe: @kernel.inst_rule(@list.List([(labels, old)]), p.safe), }
}

///|
fn init_body(ctx : Calls, s : Framing) -> @kernel.Thm raise {
  let f = s.active()
  let body = arbitrary_labels(tm(f.goal()))
  let a = parts(@basics.strip_forall(body).1)
  let code = ops(f)
  let lc = s.params() + Array::make(4, z)
  let verified = init_gates(ctx, s, body, lc, code)
  let clear = init_clear(ctx, s, body, lc, code)
  let fields = init_writes(ctx, s, body, lc, code)
  let state = live_state(s, s.ready(), lc)
  let skipped = seed_history(ctx, s, body, lc, code[45])
  let has = scalar_piece(
    s.tag() + "_dict_flag",
    body,
    state,
    [code[44]],
    skipped.entry(),
    rws=[thm("st")],
  )
  let outer = stage_frame(ctx, s, body, lc, code[49])
  let fmt = scalar_piece(
    s.tag() + "_zlib_flag",
    body,
    skipped.exit_(),
    code[46:49].to_owned(),
    outer.entry(),
    rws=[thm("st"), tested(s, 1), @wasm.thm("wasm_bool")],
  )
  let done = scalar_piece(
    s.tag() + "_return",
    body,
    outer.exit_(),
    [code[50]],
    a[7],
  )
  let run = verified
    .then_(clear)
    .then_(fields)
    .then_(has)
    .then_(skipped)
    .then_(fmt)
    .then_(outer)
    .then_(done)
  ctx.finish(f, restrict_labels(f, run))
}

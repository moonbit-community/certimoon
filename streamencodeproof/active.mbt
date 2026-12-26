// The active block contracts return existential witnesses. Keep the plan
// and scratch extents available while the caller publishes the new carry.

///|
let active_hist = "(hist : \{bs})"

///|
let active_words = "List[Word[32]]"

///|
let active_packet = "(next : \{bs})"

///|
let active_ts = "(ts : List[FixedToken])"

///|
let active_hp = "word_sub(\{raw_span},word(LENGTH(\{active_hist})))"

///|
fn Emission::prior_hist(e : Emission) -> String {
  if e.mode == 0 {
    old_hist
  } else {
    "APPEND((pad : \{bs}),\{active_hist})"
  }
}

///|
fn Emission::carry(e : Emission, k : Int32) -> String {
  if e.mode == 0 {
    return ["m2", "m3"][k]
  }
  let key = if e.committed { ["y", "s"][k] } else { ["carry", "rembits"][k] }
  "word((\{key} : Num))"
}

///|
fn Emission::rate(e : Emission) -> String {
  if e.mode == 1 {
    "enc_price(\{active_ts})"
  } else {
    "(rate : Num)"
  }
}

///|
fn Emission::charge(e : Emission) -> String {
  "FST(fast_cost(\{e.last},(rembits : Num),\{raw_size},\{e.rate()}))"
}

///|
fn Emission::qty(e : Emission) -> String {
  if e.mode == 0 {
    emit_size
  } else {
    "word(\{e.charge()})"
  }
}

///|
fn Emission::outputs(e : Emission) -> Array[(String, String)] {
  let w = (v : String) => (v + " : " + active_words, "words")
  let fields = if e.mode == 1 {
    [("ts : List[FixedToken]", "tokens")]
  } else {
    [("rate : Num", "num")]
  }
  fields.push(w("tape"))
  fields.push(w("slots"))
  if e.mode == 2 {
    fields.push(w("links"))
    fields.push(w("scratch"))
  }
  fields.push(("next : " + bs, "bytes"))
  fields.push(("y : Num", "num"))
  fields.push(("s : Num", "num"))
  if e.mode == 2 {
    fields.push(("tcount : Word[32]", "word"))
    fields.push(("btag : Word[32]", "word"))
  }
  fields
}

///|
fn Emission::plan(e : Emission) -> String {
  let (name, price) = if e.mode == 1 {
    ("enc_plan", active_ts)
  } else {
    ("enc_std_plan", e.rate())
  }
  "\{name}(\{active_hist},\{raw_data},NIL,(carry : Num),(rembits : Num),\{e.last},\{price},\{active_packet},(y : Num),(s : Num))"
}

///|
fn Emission::scratch(
  e : Emission,
  done : Bool,
) -> Array[(Int32, String, Int32)] {
  let names = if done {
    ["tape", "slots", "links", "scratch"]
  } else {
    ["tape0", "heads0", "links0", "scratch0"]
  }
  [64, 131136, 196672, 327744][:if e.mode == 1 { 2 } else { 4 }]
  .to_owned()
  .mapi((k, n) => {
    (n, "(\{names[k]} : \{active_words})", [32768, 16384, 32768, 8192][k])
  })
}

///|
fn Emission::claim(e : Emission) -> String {
  ([e.plan()] + e.scratch(true).map(x => "LENGTH(\{x.1}) == \{x.2}")).join(
    " && ",
  )
}

///|
fn Emission::active_bounds(e : Emission, ok : Array[String]) -> String {
  for x in e.scratch(false) {
    ok.push("LENGTH(\{x.1}) == \{x.2}")
  }
  ok.push("(rembits : Num) < 8")
  ok.push("(carry : Num) < EXP(2,(rembits : Num))")
  ok.push("val(\{active_hp})+LENGTH(\{active_hist}) <= 4294967296")
  let space = if e.mode == 1 { 196672 } else { 360512 }
  ok.push("val(\{work_span})+\{space} <= 4294967296")
  for k in [8, 12] {
    ok.push(
      "val(word_add(\{word("p")},word(\{98592+k}))) == val(\{work_span})+\{k}",
    )
  }
  if !e.last {
    ok.push("val(\{history_span})+LENGTH((pad : \{bs})) == val(\{active_hp})")
  }
  if e.committed {
    ok.push(e.claim())
  }
  ok.join(" && ")
}

///|
fn Emission::active_payload(e : Emission, written : Bool) -> Array[String] {
  let pkt = if written { active_packet } else { "(NIL : " + bs + ")" }
  let v = (m : String, n : String) => {
    if written {
      "word_add(\{word(m)},word(\{n}))"
    } else {
      m
    }
  }
  let n = if e.mode == 1 { "word(LENGTH(\{active_ts}))" } else { "tcount" }
  let tag = if e.mode == 1 {
    "wasm_bool(fast_use_fixed((rembits : Num),\{raw_size},\{e.rate()}))"
  } else {
    "btag"
  }
  let control = [
    v("m0", raw_size),
    v("m1", e.charge()),
    if written {
      n
    } else {
      "m4"
    },
    if written {
      tag
    } else {
      "m5"
    },
  ]
  let cells = [
    "enc_out(\{output_span},\{emit_buf},\{pkt})",
    "pts(val(\{raw_span}),\{raw_data})",
  ]
  for k, off in [0, 4, 16, 20] {
    let address = "val(\{work_span})" + (if off == 0 { "" } else { "+\{off}" })
    cells.push("pts(\{address},serialise_i32(\{word(control[k])}))")
  }
  if e.last {
    cells.push("pts(val(\{active_hp}),\{active_hist})")
  }
  for (loc, name, _) in e.scratch(written) {
    cells.push("arr(val(word_add(\{work_span},word(\{loc}))),\{name})")
  }
  cells
}

///|
fn Emission::active_contract(e : Emission) -> Contract {
  let ws = ["p", "c0", "r0", "pending0", "m0", "m1", "m4", "m5"]
  let aux = [
    "xs : " + bs,
    "hist : " + bs,
    "buf : " + bs,
    "carry : Num",
    "rembits : Num",
    "tape0 : " + active_words,
    "heads0 : " + active_words,
  ]
  if e.mode == 2 {
    aux.push("links0 : " + active_words)
    aux.push("scratch0 : " + active_words)
  }
  if !e.last {
    ws.push("format")
    aux.push("pad : " + bs)
  }
  if e.format != 0 {
    ws.push("sum0")
  }
  if e.format == 2 {
    ws.push("size0")
  }
  let done = { ..e, committed: true, }
  let f = exact_contract(
    28,
    ws,
    aux,
    e.params(),
    [],
    region(e.header(false) + e.payload(false)),
    region(done.header(true) + done.emitted(true)),
    req=e.bounds(),
    name=e.tag(),
  )
  let bind = done.outputs().map(x => "∃ \{x.0}, ").join("")
  let post = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "\{bind}(\{done.claim()}) && (\{f.post})(args,gs,ms,h)"
  { ..f, post, }
}

///|
fn active_dispatch(
  ctx : Calls,
  e : Emission,
  body : @kernel.Term,
  lc : Array[String],
  code : Array[@kernel.Term],
  prefix_ : Piece,
) -> Piece raise {
  let fr = e.header(false)[:8].to_owned()
  if e.format != 0 {
    fr.push(put_cell(36, "sum0"))
  }
  if e.format == 2 {
    fr.push(put_cell(40, "size0"))
  }
  if !e.last {
    fr.push("pts(val(\{history_span}),(pad : \{bs}))")
  }
  let args = [
    active_hp,
    active_hist,
    raw_span,
    raw_data,
    output_span,
    emit_buf,
    work_span,
    e.last.to_string(),
    "(NIL : " + bs + ")",
    "(carry : Num)",
    "(rembits : Num)",
    "(tape0 : " + active_words + ")",
    "(heads0 : " + active_words + ")",
    word("m0"),
    word("m1"),
    word("m4"),
    word("m5"),
    "true",
  ]
  if e.mode == 2 {
    args.push("(links0 : " + active_words + ")")
    args.push("(scratch0 : " + active_words + ")")
  }
  args.push(e.keep(fr))
  let block = ctx
    .call(
      body,
      if e.mode == 1 {
        "fast_block_raw"
      } else {
        "std_block_raw"
      },
      args,
      lc,
    )
    .frame_norm()
  let rws = [
    @lists.thm("LENGTH"),
    @words.thm("WORD_ADD_0"),
    @arith.thm("SUB_0"),
    @wasm.thm("wasm_bool"),
    @tactics.prove(
      tm("(word_add(word(32768),word(24)) : Word[32]) == word(32792)"),
      @tactics.conv_tac(@words.word_reduce_conv),
    ),
  ]
  let focus = seq([
    @tactics.conv_tac(@words.word_reduce_conv),
    rw([]),
    @tactics.first_x_assum(t => {
      if @logic.head_name(@kernel.concl(t)) == "star" {
        @tactics.mp_tac(t)
      } else {
        @tactics.no_tac
      }
    }),
    arw([thm("pts_split")] + se_stars()),
    rw(se_stars()),
    strip,
    arw([]),
    @int.asm_arith_tac,
  ])
  let setup = scalar_piece(
    e.tag() + "_dispatch",
    body,
    prefix_.exit_(),
    code[16:28].to_owned(),
    block.entry(),
    rws~,
    vcs=[focus],
  )
  prefix_.then_(setup).then_(block)
}

///|
fn active_set_written(
  e : Emission,
  body : @kernel.Term,
  lc : Array[String],
  op : @kernel.Term,
  begin : Piece,
) -> Piece raise {
  let done = { ..e, committed: true, }
  let lc_after = lc.copy()
  lc_after[4] = done.qty()
  let cells = done.header(false) + done.payload(true)
  let bind = done.outputs().map(x => "∃ \{x.0}, ").join("")
  let post = tm(
    "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "\{bind}(" +
    se_point(lc_after, [], "true", done.keep(cells)) +
    ")(vs,lc,gs,ms,h)",
  )
  let step = scalar_piece(
    e.tag() + "_set4",
    body,
    tm(se_point(lc, [done.qty()], "true", done.keep(cells))),
    [op],
    post,
    vcs=[
      seq(
        done.outputs().map(x => @tactics.exists_tac(tm("(" + x.0 + ")"))) +
        [
          arw([]),
          @tactics.first_x_assum(t => {
            if @logic.head_name(@kernel.concl(t)) == "star" {
              @tactics.mp_tac(t)
            } else {
              @tactics.no_tac
            }
          }),
          arw(se_stars()),
          rw(se_stars()),
        ],
      ),
    ],
  )
  done.join_block(begin, step)
}

///|
fn Emission::join_after_if(
  e : Emission,
  begin : Piece,
  tail : Piece,
) -> Piece raise {
  let mut hidden = tail
  for (v, tag) in e.outputs().rev() {
    hidden = hidden.hide("(" + v + ")", tag)
  }
  let tac = seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
    seq(
      e.outputs().map(x => @tactics.exists_tac(tm("(" + x.0 + ")"))) +
      [
        arw([]),
        @tactics.first_x_assum(t => {
          if @logic.head_name(@kernel.concl(t)) == "star" {
            @tactics.mp_tac(t)
          } else {
            @tactics.no_tac
          }
        }),
        arw(se_stars()),
        rw(se_stars()),
      ],
    ),
  ])
  begin.then_(hidden.pre(begin.exit_(), tac))
}

///|
fn Emission::pack(e : Emission) -> @tactics.Tactic raise {
  seq(
    e.outputs().map(x => @tactics.exists_tac(tm("(" + x.0 + ")"))) +
    [
      @tactics.first_x_assum(t => {
        if @logic.head_name(@kernel.concl(t)) == "star" {
          @tactics.mp_tac(t)
        } else {
          @tactics.no_tac
        }
      }),
      arw([thm("pts_split")] + se_stars()),
      rw(se_stars()),
      strip,
      arw([]),
    ],
  )
}

///|
fn Emission::join_block(
  e : Emission,
  begin : Piece,
  tail : Piece,
) -> Piece raise {
  let mut hidden = tail
  for (v, tag) in e.outputs().rev() {
    hidden = hidden.hide("(" + v + ")", tag)
  }
  let bound = at("se_pending_bound", [
    e.last.to_string(),
    "(rembits : Num)",
    raw_size,
    e.rate(),
    "0",
  ])
  let cap = seq([
    @tactics.mp_tac(bound),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([
        @int.asm_arith_tac,
        @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      ]),
    ),
  ])
  let tac = seq([
    rw([@lists.thm("APPEND"), @lists.thm("LENGTH"), @arith.thm("ADD_CLAUSES")]),
    @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
    @tactics.first_x_assum(t => {
      if @logic.head_name(@kernel.concl(t)) == "COND" {
        @tactics.mp_tac(t)
      } else {
        @tactics.no_tac
      }
    }),
    @class.cond_cases_tac,
    @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
    cap,
    @tactics.try_tac(@int.asm_arith_tac),
    e.pack(),
  ])
  begin.then_(hidden.pre(begin.exit_(), tac))
}

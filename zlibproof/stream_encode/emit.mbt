// The block writer sees a fresh 32,792-byte destination on every call.
// The workspace counters survive a slide. In particular the number of
// bytes already produced by Store need not equal the pending offset.

///|
priv struct Emission {
  mode : Int32
  committed : Bool
  last : Bool
  format : Int32
}

///|
let raw_span = "word_add(\{word("p")},word(33024))"

///|
let history_span = "word_add(\{word("p")},word(256))"

///|
let output_span = "word_add(\{word("p")},word(65792))"

///|
let work_span = "word_add(\{word("p")},word(98592))"

///|
let raw_data = "(xs : \{bs})"

///|
let raw_size = "LENGTH(\{raw_data})"

///|
let old_hist = "(oldhist : \{bs})"

///|
fn Emission::hsize(e : Emission) -> String {
  if e.mode == 0 {
    "(hlen : Num)"
  } else {
    "LENGTH(" + active_hist + ")"
  }
}

///|
let emit_buf = "(buf : \{bs})"

///|
let emit_size = "word(\{raw_size}+5)"

///|
fn Emission::tag(e : Emission) -> String {
  ["emit_store_", "emit_fast_", "emit_std_"][e.mode] +
  (if e.last { ["raw", "zlib", "gzip"][e.format] } else { "slide" })
}

///|
fn Emission::flag(e : Emission) -> String {
  if e.last {
    "1"
  } else {
    "0"
  }
}

///|
fn Emission::params(e : Emission) -> Array[String] {
  [
    "p",
    if e.last {
      "word(\{e.format})"
    } else {
      "format"
    },
    "word(\{e.mode})",
    "word(\{e.flag()})",
  ]
}

///|
fn Emission::bounds(e : Emission) -> String {
  let ok = [
    "LENGTH(\{emit_buf}) == 32792",
    "val(\{output_span})+32792 <= 4294967296",
    "\{e.hsize()} <= 32768",
    "\{raw_size} <= 32768",
    "val(\{raw_span})+\{raw_size} <= 4294967296",
  ]
  if !e.last {
    ok.push("\{raw_size} == 32768")
    ok.push("LENGTH(\{e.prior_hist()}) == 32768")
    ok.push("val(\{history_span})+32768 <= 4294967296")
    ok.push("val(\{history_span})+32768 <= ms")
    ok.push("val(\{raw_span})+32768 <= ms")
  }
  if e.format != 0 {
    ok.push("val(\{word("p")})+98592 <= 4294967296")
  }
  if e.mode != 0 {
    return e.active_bounds(ok)
  }
  ok.join(" && ")
}

///|
fn Emission::keep(e : Emission, cells : Array[String]) -> String {
  "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{e.bounds()}) && (\{region(cells)})(gs,ms,h)"
}

///|
fn Emission::payload(e : Emission, written : Bool) -> Array[String] {
  if e.mode != 0 {
    return e.active_payload(written)
  }
  let packet = if written {
    "store_block(\{e.flag()},\{raw_data})"
  } else {
    "(NIL : " + bs + ")"
  }
  let it = if written { "(idx : Num)+\{raw_size}" } else { "(idx : Num)" }
  let nw = if written { "(nw : Num)+(\{raw_size}+5)" } else { "(nw : Num)" }
  [
    "enc_out(\{output_span},\{emit_buf},\{packet})",
    "pts(val(\{raw_span}),\{raw_data})",
    "pts(val(\{work_span}),serialise_i32((word(\{it}) : Word[32])))",
    "pts(val(\{work_span})+4,serialise_i32((word(\{nw}) : Word[32])))",
  ]
}

///|
fn Emission::header(e : Emission, done : Bool) -> Array[String] {
  let ws = [
    "word(32768)",
    if done && !e.last {
      "word(32768)"
    } else {
      "word(\{e.hsize()})"
    },
    if done {
      z
    } else {
      "word(\{raw_size})"
    },
    if done {
      e.carry(0)
    } else {
      "c0"
    },
    if done {
      e.carry(1)
    } else {
      "r0"
    },
    if done {
      e.endpos()
    } else {
      "pending0"
    },
    if done && e.last {
      "word(2)"
    } else {
      "word(1)"
    },
    if done && e.last {
      "word(1)"
    } else {
      z
    },
    e.carry(0),
    e.carry(1),
  ]
  let cells = [44, 56, 60, 48, 52, 68, 12, 20, 98600, 98604].mapi((k, off) => {
    put_cell(off, ws[k])
  })
  if e.format != 0 {
    cells.push(put_cell(36, "sum0"))
  }
  if e.format == 2 {
    cells.push(put_cell(40, "size0"))
  }
  if !e.last {
    cells.push(
      "pts(val(\{history_span})," +
      (if done { raw_data } else { e.prior_hist() }) +
      ")",
    )
  }
  cells
}

///|
fn Emission::contract(e : Emission) -> Contract {
  if e.mode != 0 {
    return e.active_contract()
  }
  let words = ["p", "m2", "m3", "c0", "r0", "pending0"]
  let extra = [
    "xs : " + bs,
    "hlen : Num",
    "buf : " + bs,
    "idx : Num",
    "nw : Num",
  ]
  if !e.last {
    words.push("format")
    extra.push("oldhist : " + bs)
  }
  if e.format != 0 {
    words.push("sum0")
  }
  if e.format == 2 {
    words.push("size0")
  }
  exact_contract(
    28,
    words,
    extra,
    e.params(),
    [],
    region(e.header(false) + e.payload(false)),
    region(e.header(true) + e.emitted(true)),
    req=e.bounds(),
    name=e.tag(),
  )
}

///|
fn emit_read(
  ctx : Calls,
  e : Emission,
  body : @kernel.Term,
  lc : Array[String],
  cells : Array[String],
  slot : Int32,
  off : Int32,
  v : String,
  prefix_ : Array[String],
) -> Piece raise {
  let rest = cells.copy()
  ignore(rest.remove(slot))
  ctx
  .call(
    body,
    "read",
    [word("p"), word("word(\{off})"), word(v), e.keep(rest)],
    lc,
    prefix=prefix_,
  )
  .frame_norm()
}

///|
fn emit_write(
  ctx : Calls,
  e : Emission,
  body : @kernel.Term,
  lc : Array[String],
  cells : Array[String],
  slot : Int32,
  off : Int32,
  v : String,
  old : String,
) -> Piece raise {
  let rest = cells.copy()
  ignore(rest.remove(slot))
  cells[slot] = put_cell(off, v)
  ctx
  .call(
    body,
    "write",
    [word("p"), word("word(\{off})"), word(v), word(old), e.keep(rest)],
    lc,
  )
  .frame_norm()
}

///|
fn emit_begin(
  ctx : Calls,
  e : Emission,
  body : @kernel.Term,
  lc : Array[String],
  code : Array[@kernel.Term],
) -> Piece raise {
  let cells = e.header(false) + e.payload(false)
  let start = parts(@basics.strip_forall(body).1)[5]
  let ptr = ctx
    .call(body, "pointer", [word("p"), "true", e.keep(cells)], lc)
    .frame_norm()
  let load = scalar_piece(e.tag() + "_ptr", body, start, [code[0]], ptr.entry())
  lc[5] = "p"
  let history = emit_read(
    ctx,
    e,
    body,
    lc,
    cells,
    1,
    56,
    "word(\{e.hsize()})",
    [],
  )
  let hp = scalar_piece(
    e.tag() + "_history",
    body,
    ptr.exit_(),
    code[2:5].to_owned(),
    history.entry(),
  )
  lc[7] = "word(\{e.hsize()})"
  let raw = emit_read(
    ctx,
    e,
    body,
    lc,
    cells,
    2,
    60,
    "word(\{raw_size})",
    [],
  )
  let input = scalar_piece(
    e.tag() + "_raw",
    body,
    history.exit_(),
    code[6:9].to_owned(),
    raw.entry(),
  )
  lc[9] = "word(\{raw_size})"
  let cond_val = "word_or(word(\{raw_size}),word(1))"
  let then_ops = @basics.dest_list(parts(code[15])[1]).to_array()
  let prefix_ = ["word_sub(\{raw_span},word(\{e.hsize()}))", lc[7], raw_span]
  let width = emit_read(
    ctx,
    e,
    body,
    lc,
    cells,
    0,
    44,
    "word(32768)",
    prefix_ + ["word(\{raw_size})", output_span],
  )
  let out = scalar_piece(
    e.tag() + "_width",
    body,
    emit_state(e, lc, cells),
    then_ops[:15].to_owned(),
    width.entry(),
    rws=[thm("st")],
  )
  let inside = out.then_(width)
  let branch_ = if e.mode != 0 {
    let call = active_dispatch(ctx, e, body, lc, then_ops, inside)
    let set4 = active_set_written(e, body, lc, then_ops[29], call)
    set4.only(code[15], cond_val, true)
  } else {
    let args = [
      output_span,
      emit_buf,
      "(NIL : " + bs + ")",
      work_span,
      prefix_[0],
      e.hsize(),
      raw_span,
      raw_data,
      "(idx : Num)",
      e.flag(),
      "true",
      "(nw : Num)",
      e.keep(e.header(false)),
    ]
    let block = ctx.call(body, "block_raw", args, lc).frame_norm()
    let setup = scalar_piece(
      e.tag() + "_dispatch",
      body,
      width.exit_(),
      then_ops[16:28].to_owned(),
      block.entry(),
      vcs=[
        seq([
          @tactics.conv_tac(@words.word_reduce_conv),
          rw([]),
          @int.asm_arith_tac,
        ]),
      ],
      rws=[
        @lists.thm("LENGTH"),
        @words.thm("WORD_ADD_0"),
        @arith.thm("SUB_0"),
        @wasm.thm("wasm_bool"),
        @tactics.prove(
          tm("(word_add(word(32768),word(24)) : Word[32]) == word(32792)"),
          @tactics.conv_tac(@words.word_reduce_conv),
        ),
      ],
    )
    let target = tm(
      se_point(lc, [emit_size], "true", e.keep(e.header(false) + e.payload(true))),
    )
    let after = block.post_under(
      target,
      tm("true"),
      seq([
        rw(
          [@lists.thm("APPEND"), @lists.thm("LENGTH"), @arith.thm("ADD_CLAUSES")] +
          se_stars(),
        ),
        strip,
        have("\{raw_size}+5 <= LENGTH(\{emit_buf})", @int.asm_arith_tac),
        @tactics.first_x_assum(t => {
          if @logic.head_name(@kernel.concl(t)) == "star" {
            @tactics.mp_tac(t)
          } else {
            @tactics.no_tac
          }
        }),
        arw(se_stars()),
      ]),
    )
    let block = {
      ..after,
      safe: normal(
        @bool.prove_hyp(@tactics.prove(tm("true"), rw([])), after.safe),
      ),
    }
    let lc_after = lc.copy()
    lc_after[4] = emit_size
    let set4 = scalar_piece(
      e.tag() + "_set4",
      body,
      block.exit_(),
      [then_ops[29]],
      tm(se_point(lc_after, [], "true", e.keep(e.header(false) + e.payload(true)))),
    )
    inside.then_(setup).then_(block).then_(set4).only(code[15], cond_val, true)
  }
  let guard_ = scalar_piece(
    e.tag() + "_guard",
    body,
    raw.exit_(),
    code[10:15].to_owned(),
    branch_.entry(),
    rws=[thm("st"), @wasm.thm("wasm_bool")],
    vcs=[reduce_test()],
  )
  load
  .then_(ptr)
  .then_(hp)
  .then_(history)
  .then_(input)
  .then_(raw)
  .then_(guard_)
  .then_(branch_)
}

///|
fn emit_body(ctx : Calls, e : Emission) -> @kernel.Thm raise {
  let f = e.contract()
  let body = arbitrary_labels(tm(f.goal()))
  let lc = e.params() + Array::make(9, z)
  let code = ops(f)
  let begin = emit_begin(ctx, e, body, lc, code)
  let e = { ..e, committed: true, }
  lc[4] = e.qty()
  let cells = e.header(false) + e.payload(true)
  let before = if e.mode == 0 {
    begin.exit_()
  } else {
    tm(se_point(lc, [], "true", e.keep(cells)))
  }
  let skip_sync = scalar_piece(
    e.tag() + "_skip_sync",
    body,
    emit_state(e, lc, cells),
    [],
    emit_state(e, lc, cells),
    rws=[thm("st")],
  ).only(code[19], z, false)
  let check_sync = scalar_piece(
    e.tag() + "_check_sync",
    body,
    before,
    code[16:19].to_owned(),
    skip_sync.entry(),
    rws=[thm("st"), @wasm.thm("wasm_bool")],
    vcs=[reduce_test()],
  )
  let clear = emit_write(ctx, e, body, lc, cells, 2, 60, z, "word(\{raw_size})")
  let reset = scalar_piece(
    e.tag() + "_reset",
    body,
    skip_sync.exit_(),
    code[20:23].to_owned(),
    clear.entry(),
    rws=[thm("st"), @lists.thm("LENGTH"), @lists.thm("APPEND"), @arith.thm("ADD_CLAUSES")],
  )
  let mut steps = check_sync.then_(skip_sync).then_(reset).then_(clear)
  for k in [0, 1] {
    let ptr = 24 + 6 * k
    let off = 48 + 4 * k
    let x = e.carry(k)
    let read = emit_read(ctx, e, body, lc, cells, 8 + k, 98600 + 4 * k, x, [
      "p",
      "word(\{off})",
    ])
    let pre = scalar_piece(
      e.tag() + "_load_\{k}",
      body,
      steps.exit_(),
      code[ptr:ptr + 4].to_owned(),
      read.entry(),
    )
    let save = emit_write(
      ctx,
      e,
      body,
      lc,
      cells,
      3 + k,
      off,
      x,
      if k == 0 {
        "c0"
      } else {
        "r0"
      },
    )
    let post = scalar_piece(
      e.tag() + "_save_\{k}",
      body,
      read.exit_(),
      [],
      save.entry(),
    )
    steps = steps.then_(pre).then_(read).then_(post).then_(save)
  }
  let end_ = emit_finish(ctx, e, body, lc, cells, code[37])
  let test_ = scalar_piece(
    e.tag() + "_last",
    body,
    steps.exit_(),
    [code[36]],
    end_.entry(),
    rws=[thm("st")],
  )
  let a = parts(@basics.strip_forall(body).1)
  let ret = scalar_piece(
    e.tag() + "_drop",
    body,
    end_.exit_(),
    code[38:].to_owned(),
    a[7],
    vcs=if e.mode == 0 { [] } else { [e.pack()] },
  )
  let suffix = steps.then_(test_).then_(end_).then_(ret)
  let all = if e.mode == 0 {
    begin.then_(suffix)
  } else {
    e.join_after_if(begin, suffix)
  }
  ctx.finish(f, restrict_labels(f, all))
}

///|
fn emit_state(
  e : Emission,
  lc : Array[String],
  cells : Array[String],
) -> @kernel.Term raise {
  tm("st((NIL : List[Value]),\{values(lc)},\{e.keep(cells)})")
}

///|
fn emit_finish(
  ctx : Calls,
  e : Emission,
  body : @kernel.Term,
  lc : Array[String],
  cells : Array[String],
  op : @kernel.Term,
) -> Piece raise {
  let code = @basics.dest_list(parts(op)[if e.last { 1 } else { 2 }]).to_array()
  let start = emit_state(e, lc, cells)
  let run = if e.last {
    let packet_end = "word_add(\{e.qty()},word(65792))"
    lc[6] = packet_end
    let send = emit_trailer(ctx, e, body, lc, cells, code[7])
    let choose = scalar_piece(
      e.tag() + "_format",
      body,
      start,
      code[:7].to_owned(),
      send.entry(),
      rws=[thm("st"), @wasm.thm("wasm_bool")],
      vcs=if e.format == 1 { [] } else { [reduce_test()] },
    )
    let phase = emit_write(ctx, e, body, lc, cells, 6, 12, "word(2)", "word(1)")
    let stage = scalar_piece(
      e.tag() + "_phase",
      body,
      send.exit_(),
      code[8:11].to_owned(),
      phase.entry(),
    )
    let finish = emit_write(ctx, e, body, lc, cells, 7, 20, "word(1)", z)
    let mark = scalar_piece(
      e.tag() + "_final",
      body,
      phase.exit_(),
      code[12:15].to_owned(),
      finish.entry(),
    )
    choose.then_(send).then_(stage).then_(phase).then_(mark).then_(finish)
  } else {
    let fr = cells.copy()
    ignore(fr.remove(12))
    ignore(fr.remove(10))
    let args = ["p", "word(256)", "p", "word(33024)", "word(32768)"].map(word) +
      [e.prior_hist(), raw_data, e.keep(fr)]
    let slide = ctx.call(body, "copy", args, lc).frame_norm()
    let arg = scalar_piece(
      e.tag() + "_copy",
      body,
      start,
      code[:5].to_owned(),
      slide.entry(),
      rws=[thm("st")],
      vcs=[
        seq([
          @tactics.conv_tac(@words.word_reduce_conv),
          arw([]),
          @int.asm_arith_tac,
        ]),
      ],
    )
    cells[10] = "pts(val(\{history_span}),\{raw_data})"
    let length = emit_write(
      ctx,
      e,
      body,
      lc,
      cells,
      1,
      56,
      "word(32768)",
      "word(\{e.hsize()})",
    )
    let set = scalar_piece(
      e.tag() + "_histlen",
      body,
      slide.exit_(),
      code[6:9].to_owned(),
      length.entry(),
    )
    let size = emit_write(ctx, e, body, lc, cells, 5, 68, e.qty(), "pending0")
    let put = scalar_piece(
      e.tag() + "_pending",
      body,
      length.exit_(),
      code[10:13].to_owned(),
      size.entry(),
    )
    arg.then_(slide).then_(set).then_(length).then_(put).then_(size)
  }
  let final_ = tm(
    se_point(
      lc,
      [],
      "true",
      if e.mode == 0 {
        region(cells)
      } else {
        e.keep(cells)
      },
    ),
  )
  let result = scalar_piece(
    e.tag() + "_result",
    body,
    run.exit_(),
    code[code.length() - 2:].to_owned(),
    final_,
  )
  run.then_(result).only(op, "word(\{e.flag()})", e.last)
}

///|
fn emit_trailer(
  ctx : Calls,
  e : Emission,
  body : @kernel.Term,
  lc : Array[String],
  cells : Array[String],
  op : @kernel.Term,
) -> Piece raise {
  let other = @basics.dest_list(parts(op)[2]).to_array()
  if e.format == 1 {
    return trailer_words(
      ctx,
      e,
      body,
      lc,
      cells,
      @basics.dest_list(parts(op)[1]).to_array(),
    ).only(op, "word(1)", true)
  }
  if e.format == 2 {
    let start = emit_state(e, lc, cells)
    let raw = @basics.dest_list(parts(other[3])[1]).to_array()
    let wrapped = trailer_words(ctx, e, body, lc, cells, raw).only(
      other[3],
      "word(1)",
      true,
    )
    let enter = scalar_piece(
      e.tag() + "_tag",
      body,
      start,
      other[:3].to_owned(),
      wrapped.entry(),
      rws=[thm("st"), @wasm.thm("wasm_bool")],
    )
    return enter.then_(wrapped).only(op, z, false)
  }
  let raw = @basics.dest_list(parts(other[3])[2]).to_array()
  let start = emit_state(e, lc, cells)
  let size = emit_write(ctx, e, body, lc, cells, 5, 68, e.qty(), "pending0")
  let put = scalar_piece(
    e.tag() + "_pending",
    body,
    start,
    raw[:3].to_owned(),
    size.entry(),
    rws=[thm("st")],
  )
  let branch_ = put.then_(size).only(other[3], z, false)
  let test_ = scalar_piece(
    e.tag() + "_tag",
    body,
    start,
    other[:3].to_owned(),
    branch_.entry(),
    rws=[thm("st"), @wasm.thm("wasm_bool")],
    vcs=[reduce_test()],
  )
  test_.then_(branch_).only(op, z, false)
}

///|
fn Emission::endpos(e : Emission) -> String {
  if e.format == 0 {
    e.qty()
  } else {
    "word_add(\{e.qty()},word(\{4*e.format}))"
  }
}

///|
fn Emission::tail_offset(e : Emission, k : Int32) -> String {
  let first = "word_add(\{e.qty()},word(65792))"
  if k == 0 {
    first
  } else {
    "word_add(\{first},word(4))"
  }
}

///|
fn Emission::tail_address(e : Emission, k : Int32) -> String {
  "val(word_add(\{word("p")},\{e.tail_offset(k)}))"
}

///|
fn Emission::emitted(e : Emission, done : Bool) -> Array[String] {
  let cells = e.payload(true)
  if e.format == 0 {
    return cells
  }
  cells[0] = "pts(val(\{output_span}),\{e.packet()})"
  let sum = if done {
    if e.format == 1 {
      "store_be32(val(\{word("sum0")}))"
    } else {
      "serialise_i32(\{word("sum0")})"
    }
  } else {
    "serialise_i32(\{e.dirty(0)})"
  }
  cells.push("pts(\{e.tail_address(0)},\{sum})")
  if e.format == 2 {
    let size = if done { "size0" } else { e.dirty(1) }
    cells.push("pts(\{e.tail_address(1)},serialise_i32(\{word(size)}))")
  }
  let length = e.nbytes() + (if e.format == 1 { "+4" } else { "+4+4" })
  cells.push("pts(\{e.tail_address(e.format-1)}+4,drop(\{length},\{emit_buf}))")
  cells
}

///|
fn trailer_words(
  ctx : Calls,
  e : Emission,
  body : @kernel.Term,
  lc : Array[String],
  cells : Array[String],
  ops : Array[@kernel.Term],
) -> Piece raise {
  let start = emit_state(e, lc, cells)
  let width = e.payload(true).length()
  let base = cells.length() - width
  for _ in 0..<width {
    ignore(cells.pop())
  }
  for x in e.emitted(false) {
    cells.push(x)
  }
  let open_ = emit_state(e, lc, cells)
  let view = at("se_tail_view_\{e.format}", [
    word("p"),
    e.nbytes(),
    emit_buf,
    e.packet(),
  ])
  let reveal = seq([
    e.packet_bounds(),
    @tactics.mp_tac(view),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([
        seq([arw([thm("store_block_length")]), @int.asm_arith_tac]),
        @tactics.disch_then(eq => {
          @tactics.first_x_assum(t => {
            if @logic.head_name(@kernel.concl(t)) != "star" {
              return @tactics.no_tac
            }
            seq([@tactics.mp_tac(t), arw([eq] + se_stars()), rw(se_stars())])
          })
        }),
      ]),
    ),
  ])
  let mut run = scalar_piece(
    e.tag() + "_expose",
    body,
    start,
    [],
    open_,
    rws=[thm("st")],
    vcs=[reveal],
  )
  let mut pos = 0
  for k in 0..<e.format {
    let data = if k == 0 { "sum0" } else { "size0" }
    let read = emit_read(ctx, e, body, lc, cells, 10 + k, 36 + 4 * k, data, [
      "p",
      e.tail_offset(k),
    ])
    let load = scalar_piece(
      e.tag() + "_load_sum_\{k}",
      body,
      run.exit_(),
      ops[pos:pos + 4 + 2 * k].to_owned(),
      read.entry(),
      rws=[thm("st")],
    )
    let fr = cells.copy()
    ignore(fr.remove(base + width + k))
    let be = e.format == 1
    let old = if be { "serialise_i32(\{e.dirty(0)})" } else { word(e.dirty(k)) }
    let write = ctx
      .call(
        body,
        if be {
          "be_cell"
        } else {
          "write"
        },
        [word("p"), word(e.tail_offset(k)), word(data), old, e.keep(fr)],
        lc,
      )
      .frame_norm()
    let prep = scalar_piece(
      e.tag() + "_write_sum_\{k}",
      body,
      read.exit_(),
      [],
      write.entry(),
      rws=[thm("serialise_i32_length")],
      vcs=if be {
        [
          seq([
            e.packet_bounds(),
            @tactics.match_mp_tac(thm("se_packet_range")),
            @int.asm_arith_tac,
          ]),
        ]
      } else {
        []
      },
    )
    cells[base + width + k] = e.emitted(true)[width + k]
    let after = emit_state(e, lc, cells)
    let closed = scalar_piece(
      e.tag() + "_trailer_\{k}",
      body,
      write.exit_(),
      [],
      after,
      rws=[thm("st")] + (if be { [thm("se_sum_four")] } else { [] }),
    )
    run = run.then_(load).then_(read).then_(prep).then_(write).then_(closed)
    pos = pos + 6 + 2 * k
  }
  let save = emit_write(ctx, e, body, lc, cells, 5, 68, e.endpos(), "pending0")
  let push = scalar_piece(
    e.tag() + "_endpos",
    body,
    run.exit_(),
    ops[pos:pos + 5].to_owned(),
    save.entry(),
    rws=[thm("st")],
  )
  run.then_(push).then_(save)
}

///|
fn sum_four() -> Unit raise {
  let x = tm(word("x"))
  let valid = @simp.rewrite_rule(ths([@words.thm("DIMINDEX_32")]))(
    @bool.ispec(x, @words.thm("VAL_BOUND")),
  )
  let small = @equal.conv_rule(@calc_num.num_reduce_conv, valid)
  let result = @bool.mp(
    at("se_dict_four", [word("oldsum"), "val(" + word("x") + ")"]),
    small,
  )
  @logic.record(
    "se_sum_four",
    @bool.gen_all(@simp.rewrite_rule(ths([@words.thm("WORD_VAL")]))(result)),
  )
}

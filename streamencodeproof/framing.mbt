///|
fn pending_cell(off : Int32, data : String) -> String {
  "pts(val(word_add((p : Word[32]),word(\{off}))),\{data})"
}

///|
fn Framing::extra(s : Framing) -> Array[String] {
  let base = match s.fmt {
    0 => []
    1 =>
      [pending_cell(65792, "(old16 : " + bs + ")")] +
      (if s.dict { [pending_cell(65794, old_id)] } else { [] })
    _ =>
      [
        put_cell(65792, "prior0"),
        put_cell(65796, "prior1"),
        pending_cell(65800, "(old16 : " + bs + ")"),
      ]
  }
  if s.dict {
    base + [dict_head, dict_region, before_dict]
  } else {
    base
  }
}

///|
fn Framing::more_vars(s : Framing) -> Array[String] {
  let base = match s.fmt {
    0 => []
    1 => ["old16 : " + bs] + (if s.dict { ["oldid : Word[32]"] } else { [] })
    _ => ["prior0 : Word[32]", "prior1 : Word[32]", "old16 : " + bs]
  }
  if s.dict {
    base + ["present : Word[32]", "data : " + bs, "priorhist : " + bs]
  } else {
    base
  }
}

///|
fn Framing::writes(s : Framing) -> Array[(Int32, Int32, String, String)] {
  match s.fmt {
    0 => []
    1 =>
      if s.dict {
        [
          (9, 36, z, "word(1)"),
          (2, 8, z, dic_id),
          (21, 65792, "old16", "word(8312)"),
          (22, 65794, "oldid", dic_id),
          (17, 68, z, "word(6)"),
        ]
      } else {
        [
          (9, 36, z, "word(1)"),
          (21, 65792, "old16", "word(376)"),
          (17, 68, z, "word(2)"),
        ]
      }
    _ =>
      [
        (21, 65792, "prior0", "word(559903)"),
        (22, 65796, "prior1", z),
        (23, 65800, "old16", "word(65280)"),
        (17, 68, z, "word(10)"),
      ]
  }
}

///|
fn set_word(cells : Array[String], op : (Int32, Int32, String, String)) -> Unit {
  let (index, off, old, x) = op
  cells[index] = if old == "old16" {
    pending_cell(off, "store_le16(val(\{word(x)}))")
  } else if old == "oldid" {
    pending_cell(off, "store_be32(adler32(" + dict_bytes + "))")
  } else {
    put_cell(off, x)
  }
}

///|
fn Framing::completed(s : Framing) -> Array[String] {
  let cells = s.seeded()
  for op in s.writes() {
    set_word(cells, op)
  }
  cells
}

///|
fn write_cells(
  ctx : Calls,
  s : Framing,
  body : @kernel.Term,
  lc : Array[String],
  code : Array[@kernel.Term],
  ops : Array[(Int32, Int32, String, String)],
  cells : Array[String],
  label : String,
) -> Piece raise {
  let chain = []
  let mut from = live_state(s, cells, lc)
  for i, op in ops {
    let (index, off, old, x) = op
    let other = cells[:index].to_owned() + cells[index + 1:].to_owned()
    let half = old == "old16"
    let name = if half {
      "write16"
    } else if old == "oldid" {
      "be_cell"
    } else {
      "write"
    }
    let prior = if half {
      "(old16 : " + bs + ")"
    } else if old == "oldid" {
      old_id
    } else {
      word(old)
    }
    let call = ctx
      .call(
        body,
        name,
        [word("p"), word("word(\{off})"), word(x), prior, init_live(s, other)],
        lc,
      )
      .frame_norm()
    let vcs = if old == "oldid" {
      [
        seq([
          @tactics.mp_tac(at("enc_dest", [word("p"), "65794"])),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              @int.asm_arith_tac,
              @tactics.disch_then(t => rw([t, thm("serialise_i32_length")])),
            ]),
          ),
          @int.asm_arith_tac,
        ]),
      ]
    } else {
      []
    }
    let id = @bool.mp(
      at("se_dict_four", [word("oldid"), "adler32(" + dict_bytes + ")"]),
      at("store_adler_bound", [dict_bytes]),
    )
    let load = scalar_piece(
      label + "_write_\{i}",
      body,
      from,
      code[4 * i:4 * i + 3].to_owned(),
      call.entry(),
      vcs~,
      rws=[thm("st"), id],
    )
    chain.push(load.then_(call))
    from = call.exit_()
    set_word(cells, op)
  }
  assert_eq(code.length(), 4 * ops.length())
  let last = scalar_piece(
    label + "_end",
    body,
    from,
    [],
    tm(se_point(lc, [], s.requires(), region(cells))),
    rws=[thm("st")],
  )
  chain.rev_fold(init=last, (tail, p) => p.then_(tail))
}

///|
fn tested(s : Framing, n : Int32) -> @kernel.Thm raise {
  let x = word("word(\{s.fmt})")
  @tactics.prove(
    tm("wasm_bool(\{x} == word(\{n})) == word(\{if n==s.fmt {1} else {0}})"),
    seq([
      rw([@wasm.thm("wasm_bool")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
    ]),
  )
}

///|
fn stage_frame(
  ctx : Calls,
  s : Framing,
  body : @kernel.Term,
  lc : Array[String],
  op : @kernel.Term,
) -> Piece raise {
  let cells = s.seeded()
  let state = live_state(s, cells, lc)
  let label = s.tag() + "_framing"
  let one = "word(1)"
  if s.fmt == 1 {
    let arm = @basics.dest_list(parts(op)[1]).to_array()
    let writes = s.writes()
    let first = write_cells(
      ctx,
      s,
      body,
      lc,
      arm[:4].to_owned(),
      [writes[0]],
      cells,
      label + "_adler",
    )
    let flag = arm[5]
    let no_dict = @basics.dest_list(parts(flag)[2]).to_array()
    let inner = if s.dict {
      stage_dictionary(ctx, s, body, lc, flag, cells)
    } else {
      write_cells(
        ctx,
        s,
        body,
        lc,
        no_dict,
        writes[1:].to_owned(),
        cells,
        label,
      ).only(flag, z, false)
    }
    let get = scalar_piece(
      label + "_has",
      body,
      first.exit_(),
      [arm[4]],
      inner.entry(),
      rws=[thm("st")],
    )
    return first.then_(get).then_(inner).only(op, one, true)
  }
  let other = @basics.dest_list(parts(op)[2]).to_array()
  let arm = @basics.dest_list(parts(other[3])[if s.fmt == 2 { 1 } else { 2 }]).to_array()
  let gzip = write_cells(ctx, s, body, lc, arm, s.writes(), cells, label).only(
    other[3],
    if s.fmt == 2 {
      one
    } else {
      z
    },
    s.fmt == 2,
  )
  let check = scalar_piece(
    s.tag() + "_gzip_flag",
    body,
    state,
    other[:3].to_owned(),
    gzip.entry(),
    rws=[thm("st"), tested(s, 2), @wasm.thm("wasm_bool")],
  )
  check.then_(gzip).only(op, z, false)
}

// Phase-specific contracts for the header dispatcher. Constant folding
// of the phase comparisons is checked in HOL. A non-selected arm still
// occurs in the native instruction list, including all its call sites.

///|
/// Both repeat contracts enter the decoder with phase 7. The internal
/// index 8 selects the saved-symbol path and never enters the Wasm locals.
let sd_hdr_phases : Array[Int32] = [2, 3, 5, 6, 7, 8]

///|
let sd_hdr_offsets : Array[Int32] = [
  0, 48, 52, 64, 68, 72, 76, 16, 80, 88, 92, 96, 100, 104, 108,
]

///|
let sd_hdr_words : Array[String] = [
  "used0", "hold0", "bits0", "acc0", "got0", "code0", "depth0", "last", "count0",
  "nl", "nd", "nc", "i", "repeat0", "sub",
]

///|
fn sd_hdr_name(phase : Int32) -> String {
  if phase == 7 {
    return "header_symbol"
  }
  if phase == 8 {
    return "header_repeat"
  }
  if phase == 6 {
    return "header_widths"
  }
  if phase == 2 {
    "header_tag"
  } else if phase == 3 {
    "header_stored"
  } else {
    "header_counts"
  }
}

///|
fn sd_hdr_args(phase : Int32) -> Array[String] {
  if phase >= 7 {
    return sd_tok_args + ["word(7)"]
  }
  sd_tok_args + ["word(\{phase})"]
}

///|
fn sd_hdr_ghosts(phase : Int32) -> Array[String] {
  if phase >= 7 {
    return sd_rle_extra
  }
  if phase == 6 {
    return [
      "input : " + bs,
      "lo : " + bs,
      "slot0 : " + bs,
      "hi : " + bs,
      "clrows : " + bs,
      "cltree : " + sd_ns,
    ]
  }
  if phase == 2 {
    return ["input : " + bs] +
      Array::makei(5, i => "run\{i} : " + bs) +
      ["left : " + bs, "right : " + bs]
  }
  if phase == 5 {
    ["input : " + bs, "cl0 : " + bs]
  } else {
    ["input : " + bs]
  }
}

///|
fn sd_hdr_initial(phase : Int32) -> TokState {
  let extra = sd_hdr_ghosts(phase)[1:].to_owned().map(x => "(\{x})")
  {
    phase,
    regs: sd_hdr_args(phase).map(word) + Array::make(8, word("word(0)")),
    cells: sd_hdr_words.map(word) + extra,
  }
}

///|
fn sd_hdr_output(phase : Int32) -> String {
  let vars = (sd_tok_args + sd_hdr_words).map(word) +
    sd_hdr_ghosts(phase).map(x => "(\{x})") +
    ["(fp : \{rty})"]
  "sd_\{sd_hdr_name(phase)}_result(\{vars.join(",")})"
}

///|
fn sd_hdr_guard(phase : Int32) -> String {
  let common = "val(\{word("used0")}) <= val(\{word("len")}) && val(len) == LENGTH((input : \{bs})) && val(\{sd_fbase})+LENGTH(input) <= 4294967296"
  if phase >= 7 {
    return common + " && " + sd_rle_guard(phase)
  }
  if phase == 6 {
    return common + " && " + sd_cl_guard()
  }
  if phase == 2 {
    return common + " && " + sd_fx_guard()
  }
  if phase == 5 {
    "\{common} && LENGTH((cl0 : \{bs})) == 19 && val(word_add(\{word("p")},word(576)))+19 <= 4294967296"
  } else {
    common
  }
}

///|
fn sd_hdr_cells(
  phase : Int32,
  ws : Array[String],
  omit~ : Array[Int32] = [],
) -> Array[String] {
  let cells = []
  for i, j in sd_hdr_offsets {
    if !omit.contains(j) {
      cells.push(
        if i < 7 {
          "pts(val(\{word("p")})+\{j},serialise_i32(\{word(ws[i])}))"
        } else {
          put_cell(j, ws[i])
        },
      )
    }
  }
  if !omit.contains(-1) {
    cells.push("pts(val(\{sd_fbase}),(input : \{bs}))")
  }
  if phase >= 7 {
    if !omit.contains(640) {
      cells.push("pts(\{sd_cl_table},\{sd_cl_rows})")
    }
    if !omit.contains(256) {
      for element in sd_run_input[3:] {
        cells.push(element)
      }
    }
  }
  if phase == 6 {
    if !omit.contains(576) {
      cells.push("pts(\{sd_cl_first},\{sd_cl_left})")
      if !omit.contains(577) {
        cells.push("pts(\{sd_cl_address},\{ws[16]})")
      }
      cells.push("pts(\{sd_cl_address}+1,\{sd_cl_right})")
    }
    if !omit.contains(640) {
      cells.push("pts(\{sd_cl_table},\{sd_cl_rows})")
    }
  }
  if phase == 2 {
    for i, (j, _, _) in sd_fx_runs {
      if !omit.contains(j) {
        cells.push("pts(\{sd_fx_start(j)},\{ws[15+i]})")
      }
    }
    if !omit.contains(4096) {
      cells.push("pts(\{sd_fx_start(4096)},\{sd_lrows})")
    }
    if !omit.contains(5120) {
      cells.push("pts(\{sd_fx_start(5120)},\{sd_drows})")
    }
  }
  if phase == 5 && !omit.contains(576) {
    cells.push("pts(val(word_add(\{word("p")},word(576))),\{ws[15]})")
  }
  cells
}

///|
fn sd_hdr_mem(
  phase : Int32,
  ws : Array[String],
  omit~ : Array[Int32] = [],
) -> String {
  if phase >= 7 && ws.length() == 27 {
    return sd_rle_memory(ws)
  }
  if phase == 6 && ws.length() == 21 {
    return sd_cl_after(ws, omit~)
  }
  if phase == 2 && ws.length() == 23 {
    return sd_fx_after(ws)
  }
  sd_keep_frame(sd_hdr_guard(phase), sd_hdr_cells(phase, ws, omit~))
}

///|
fn sd_hdr_final(state : TokState) -> String {
  if state.phase >= 7 && state.cells.length() == 27 {
    return sd_rle_memory(state.cells)
  }
  if state.phase == 6 && state.cells.length() == 21 {
    return sd_cl_after(state.cells)
  }
  if state.phase == 2 && state.cells.length() == 23 {
    return sd_fx_after(state.cells)
  }
  region(sd_hdr_cells(state.phase, state.cells))
}

///|
fn sd_hdr_fill(
  phase : Int32,
  args : Array[String],
  cells : Array[String],
  prefix : Array[String],
) -> (String, Array[String], Array[String]) raise {
  if phase == 6 {
    return sd_cl_fill(args, cells, prefix)
  }
  if phase == 2 {
    return sd_fx_fill_call(args, cells, prefix)
  }
  let j = sd_tok_number(args[1])
  assert_eq(j, 576)
  let old = cells[15]
  let fr = sd_hdr_mem(phase, cells, omit=[j])
  cells[15] = "REPLICATE(val(\{args[3]}),(word_zx(\{args[2]}) : Word[8]))"
  ("fill_entry", args + [old, fr], prefix)
}

///|
fn sd_hdr_rws(phase : Int32) -> Array[@kernel.Thm] raise {
  if phase >= 7 {
    return []
  }
  if phase == 6 {
    return sd_cl_rws()
  }
  if phase == 2 {
    return sd_fx_rws()
  }
  if phase != 5 {
    return []
  }
  [@words.word_reduce_conv(tm("val(\{word("word(19)")})")), arith("0 < 19")]
}

///|
fn sd_hdr_index(phase : Int32) -> Int32 {
  match phase {
    2 => 3
    3 => 7
    5 => 11
    6 => 15
    _ => 16
  }
}

///|
fn sd_header_contract(phase : Int32) -> (Contract, TokPath) raise {
  let code = @basics.dest_list(
    @wasm.code_of_wat(decoder_manifest.functions[21].wat),
  ).to_array()
  let state = sd_hdr_initial(phase)
  let path = if phase >= 7 {
    sd_rle_path(code, state)
  } else {
    sd_token_path(sd_arms(code[sd_hdr_index(phase)], 1), state)
  }
  let result = sd_hdr_output(phase)
  let name = sd_hdr_name(phase)
  def("sd_\{name}_result", "\{result} == \{path.result()}")
  let result = if phase >= 7 { "SND(\{result})" } else { result }
  let guard_ = if phase >= 7 {
    sd_hdr_guard(phase) + " && " + sd_rle_choice(phase)
  } else {
    sd_hdr_guard(phase)
  }
  let f = exact_contract(
    21,
    sd_tok_args + sd_hdr_words,
    sd_hdr_ghosts(phase),
    sd_hdr_args(phase),
    ["FST(\{result})"],
    sd_hdr_final(state),
    "SND(\{result})",
    req=guard_,
    name~,
  )
  (f, path)
}

///|
fn sd_static_arm(
  body : @kernel.Term,
  op : @kernel.Term,
  c : String,
  yes : Bool,
  pre : @kernel.Term,
  post : @kernel.Term,
) -> Piece raise {
  let test_ = "\{word(c)} == word(0)"
  let h = tm(if yes { "!(\{test_})" } else { test_ })
  let bad = @bool.undisch(
    @tactics.prove(
      @bool.mk_imp(h, tm("false")),
      seq([
        rw([thm("wasm_bool_zero")]),
        @tactics.conv_tac(@words.word_reduce_conv),
        rw([]),
      ]),
    ),
  )
  sd_impossible(body, op, yes, pre, post, bad)
}

///|
fn sd_impossible(
  body : @kernel.Term,
  op : @kernel.Term,
  yes : Bool,
  pre : @kernel.Term,
  post : @kernel.Term,
  bad : @kernel.Thm,
) -> Piece raise {
  let a = parts(@basics.strip_forall(body).1)
  let bs = parts(op)[if yes { 1 } else { 2 }]
  let safe = @basics.list_mk_icomb(
    "sl_triple_g",
    @list.List(a[:5].to_owned() + [pre, bs, post, a[8]]),
  )
  let term = @basics.list_mk_icomb(
    "sl_term",
    @list.List(a[1:4].to_owned() + [pre, bs, tm("0")]),
  )
  {
    safe: normal(@bool.contr(safe, bad)),
    term: normal(@bool.contr(term, bad)),
  }
}

///|
fn sd_header_body(
  ctx : Calls,
  f : Contract,
  path : TokPath,
  phase : Int32,
) -> @kernel.Thm raise {
  let orig = tm(f.goal())
  let body = arbitrary_labels(orig)
  let a = parts(@basics.strip_forall(body).1)
  let code = ops(f)
  let state = sd_hdr_initial(phase)
  let serial = Ref::{ val: phase * 1000, }
  let pre = state.view([])
  let mut from = if phase >= 7 { pre } else { a[5] }
  let steps = []
  let cut = sd_hdr_index(phase)
  for j, k in [2, 3, 5, 6] {
    let i = 4 * j + 3
    if i > cut {
      break
    }
    let c = "wasm_bool(\{state.regs[4]} == word(\{k}))"
    let op = code[i]
    let post = if i == cut { tm(@logic.sa_false) } else { pre }
    let yes = if i == cut {
      let run = path.prove(ctx, body, serial, post)
      let result = @bool.spec_all(thm("sd_\{f.name}_result"))
      Piece::{
        safe: @bool.prove_hyp(result, run.safe),
        term: @bool.prove_hyp(result, run.term),
      }
    } else {
      sd_static_arm(body, op, c, true, pre, post)
    }
    let no = if i == cut {
      sd_static_arm(body, op, c, false, pre, post)
    } else {
      scalar_piece(sd_tok_id(serial), body, pre, [], pre, rws=sd_exp_rws())
    }
    let gate = branch(op, c, yes, no, post)
    let start = scalar_piece(
      sd_tok_id(serial),
      body,
      from,
      code[i - 3:i].to_owned(),
      gate.entry(),
      rws=sd_exp_rws(),
    )
    steps.push(start.then_(gate))
    from = gate.exit_()
  }
  let tail = if phase >= 7 {
    sd_rle_dispatch(ctx, body, path, code, state, serial)
  } else {
    sd_dead_code(body, code[cut + 1:].to_owned())
  }
  let run = steps.rev_fold(init=tail, (rest, piece) => piece.then_(rest))
  let run = if phase >= 7 {
    let chosen = run.guarded(tm(sd_rle_choice(phase)))
    scalar_piece(
      sd_tok_id(serial),
      body,
      a[5],
      [],
      chosen.entry(),
      rws=sd_exp_rws(),
    ).then_(chosen)
  } else {
    run
  }
  let labels = parts(@basics.strip_forall(orig).1)[8]
  ctx.finish(f, {
    ..run,
    safe: @kernel.inst_rule(@list.List([(labels, a[8])]), run.safe),
  })
}

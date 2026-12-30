// Roles are in the extraction manifest's original function index order.

///|
let roles : Array[String] = [
  "length", "field", "fast_root", "fast_loop", "symbol", "build", "emit", "copy",
  "fill", "scan_nul", "width", "put", "read", "init_body", "crc32_update_raw",
  "adler32_update", "step", "init", "step_body", "raw_body", "token", "header",
  "expand", "tables", "cl_order", "fast_tokens", "fast_root_entry", "end_block",
  "advance", "trailer", "gzip_header", "gzip_next", "zlib_header", "report",
  "seed_ring", "valid", "emit_entry", "copy_entry", "fill_entry", "put_entry",
  "crc32_update",
]

///|
fn code(role : String) -> String {
  "sd_" + role + "_code"
}

///|
fn check_closure() -> Unit raise {
  let m = decoder_manifest
  assert_false(m.producer.is_empty() || m.tools.is_empty())
  assert_eq(
    m.sha256,
    "400a05ab5dbad0aef3142f38970d8797c29855a93da5d9a0875d41e5c78a827a",
  )
  assert_eq(decoder_export_name, "inflate_init")
  assert_eq(decoder_export_index, 17)
  assert_eq(m.functions.length(), roles.length())
  assert_eq(m.memory, Some((1, None)))
  assert_true(m.globals.is_empty())
  assert_eq(m.data, [(10008, [224, 255, 255, 255])])
  assert_eq(decoder_func_indices, Array::makei(roles.length(), i => i))
  for i, f in m.functions {
    assert_eq(f.index, i)
    assert_eq(f.ordinal, i)
    assert_eq(
      f.exports,
      if i == 16 {
        ["inflate_step"]
      } else if i == 17 {
        ["inflate_init"]
      } else {
        []
      },
    )
    assert_eq(f.params, Array::make(f.params.length(), "i32"))
    assert_eq(
      f.results,
      if [2, 6, 7, 8, 11, 26, 28, 34, 36, 37, 38, 39].contains(i) {
        []
      } else {
        ["i32"]
      },
    )
    assert_true(
      f.locals.iter().all(t => t == "i32" || (i == 15 && t == "v128")),
    )
    assert_true(f.callees.iter().all(n => n >= 0 && n < roles.length()))
    assert_false(f.wat.contains("br_table") || f.wat.contains("call_indirect"))
    let body = @wasm.code_of_wat(f.wat)
    ignore(@logic.program(code(roles[i]), @term_syntax.print_term(body)))
    if f.callees.is_empty() && !f.wat.contains("loop") {
      @logic.record(
        "sd_" + roles[i] + "_bound",
        @logic.step_bound(tm(code(roles[i]))),
      )
    }
  }
  assert_eq(m.functions[16].params.length(), 11)
  assert_eq(m.functions[17].params.length(), 2)
  assert_eq(m.functions[16].callees, [18])
  assert_eq(m.functions[17].callees, [13])
}

///|
fn native_table() -> Unit raise {
  let types = (ts : Array[String]) => {
    if ts.is_empty() {
      "NIL"
    } else {
      "[" +
      ts
      .map(t => if t == "i32" { "T_num(T_i32)" } else { "T_vec(T_v128)" })
      .join(",") +
      "]"
    }
  }
  let rows = decoder_manifest.functions.map(f => {
    let sig = "Tf(\{types(f.params)},\{types(f.results)})"
    "EL(sfunc_ind(inst,\{f.index}),fs) == Func_native(inst,\{sig},\{types(f.locals)},\{code(roles[f.index])})"
  })
  def(
    "sd_natives",
    "sd_natives((inst : Inst),(fs : List[Cl])) == (" + rows.join(" && ") + ")",
  )
}

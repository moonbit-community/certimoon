// Roles are in the extraction manifest's original function index order.

///|
let roles : Array[String] = [
  "length", "field", "symbol", "build", "emit", "copy", "fill", "scan_nul", "width",
  "put", "read", "init_body", "crc32_update_raw", "adler32_update", "step", "init",
  "step_body", "raw_body", "token", "header", "expand", "tables", "cl_order",
  "end_block", "advance", "trailer", "gzip_header", "gzip_next", "zlib_header",
  "report", "seed_ring", "valid", "emit_entry", "copy_entry", "fill_entry",
  "put_entry", "crc32_update",
]

///|
fn code(role : String) -> String {
  "sd_" + role + "_code"
}

///|
fn check_closure() -> Unit raise {
  let m = decoder_manifest
  assert_eq(m.producer, "moonc v1.0.0-rc3+59b6157b9")
  assert_true(!m.tools.is_empty())
  assert_eq(
    m.sha256,
    "21eff21e7c9b88818037bc3600da36e204adb4a93117faea9454216d97e9c1a6",
  )
  assert_eq(decoder_export_name, "inflate_init")
  assert_eq(decoder_export_index, 15)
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
      if i == 14 {
        ["inflate_step"]
      } else if i == 15 {
        ["inflate_init"]
      } else {
        []
      },
    )
    assert_eq(f.params, Array::make(f.params.length(), "i32"))
    assert_eq(
      f.results,
      if [4, 5, 6, 9, 24, 30, 32, 33, 34, 35].contains(i) {
        []
      } else {
        ["i32"]
      },
    )
    assert_true(
      f.locals.iter().all(t => t == "i32" || (i == 13 && t == "v128")),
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
  assert_eq(m.functions[14].params.length(), 11)
  assert_eq(m.functions[15].params.length(), 2)
  assert_eq(m.functions[14].callees, [16])
  assert_eq(m.functions[15].callees, [11])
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

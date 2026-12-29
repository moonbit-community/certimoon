// The module index is the operand of Call and sfunc_ind. The ordinal is
// only a subscript into arrays local to this particular closure.

///|
fn Crc32Closure::function(self : Crc32Closure, index : Int) -> Crc32Function raise {
  guard self.functions.filter(f => f.index == index) is [f] else {
    raise Failure("missing or duplicate Wasm function \{index}")
  }
  f
}

///|
fn Crc32Closure::exported(self : Crc32Closure, name : String) -> Crc32Function raise {
  guard self.functions.filter(f => f.exports.contains(name)) is [f] else {
    raise Failure("missing or duplicate export " + name)
  }
  f
}

///|
/// Each direct callee is ready before its callers. Multiple roots and
/// repeated edges share one proof. Recursive bounds need a separate rule.
fn Crc32Closure::bottom_up(self : Crc32Closure) -> Array[Crc32Function] raise {
  let ordered = []
  let ready : Map[Int, Bool] = Map([])
  fn visit(f : Crc32Function) -> Unit raise {
    match ready.get(f.index) {
      Some(true) => return
      Some(false) => raise Failure("recursive Wasm call at \{f.index}")
      None => ()
    }
    ready[f.index] = false
    for index in f.callees {
      visit(self.function(index))
    }
    ordered.push(f)
    ready[f.index] = true
  }
  for slot, f in self.functions {
    assert_eq(f.ordinal, slot)
    assert_eq(self.function(f.index).ordinal, slot)
    visit(f)
  }
  ordered
}

///|
/// Follow the exported wrappers to their dispatchers, then the two WAT
/// leaves and MoonBit's shared length-header reader.
fn Crc32Closure::roles(self : Crc32Closure) -> Map[String, Crc32Function] raise {
  let init = self.exported("crc32_init_table")
  let update = self.exported("crc32_update")
  guard init.callees is [i] && update.callees is [u] else {
    raise Failure("unexpected CRC wrappers")
  }
  let prepare = self.function(i)
  let stream = self.function(u)
  guard prepare.callees is [length, fill] && stream.callees is [fold] else {
    raise Failure("unexpected CRC dispatch")
  }
  {
    "length": self.function(length),
    "init": init,
    "update": update,
    "prepare": prepare,
    "stream": stream,
    "fill": self.function(fill),
    "fold": self.function(fold),
  }
}

///|
fn role(name : String) -> Crc32Function raise {
  crc32_manifest.roles()[name]
}

///|
fn register_closure(funcs : Array[FunctionSpec]) -> Unit raise {
  assert_eq(crc32_export_name, "crc32_init_table")
  assert_eq(crc32_export_index, role("init").index)
  assert_eq(crc32_manifest.memory, Some((1, None)))
  assert_true(crc32_manifest.globals.is_empty())
  // The sole segment is the compiler's four-byte runtime sentinel.
  assert_eq(crc32_manifest.data, [(10008, [224,255,255,255])])
  assert_eq(crc32_manifest.sha256, "6023f2240f655d4ba85cc24989b807ae783c767941e31752871f4ff847512518")
  assert_false(crc32_manifest.producer.is_empty() || crc32_manifest.tools.is_empty())
  assert_eq(crc32_manifest.bottom_up().length(), funcs.length())
  for i, spec in funcs {
    let f = role(spec.name)
    assert_eq(f.ordinal, i)
    assert_eq(f.params, Array::make(spec.params.length(), "i32"))
    assert_eq(f.results, ["i32"])
    assert_eq(f.locals, Array::make(spec.locals, "i32"))
    if ["fold","fill","length"].contains(spec.name) {
      assert_true(f.callees.is_empty())
    }
    ignore(program(spec.code(), @term_syntax.print_term(@wasm.code_of_wat(f.wat))))
  }
}

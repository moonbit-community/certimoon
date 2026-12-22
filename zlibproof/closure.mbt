// The module index is the operand of Call and sfunc_ind. The ordinal is
// only a subscript into arrays local to this particular closure.

///|
fn ZlibClosure::function(self : ZlibClosure, index : Int) -> ZlibFunction raise {
  guard self.functions.filter(f => f.index == index) is [f] else {
    raise Failure("missing or duplicate Wasm function \{index}")
  }
  f
}

///|
fn ZlibClosure::exported(self : ZlibClosure, name : String) -> ZlibFunction raise {
  guard self.functions.filter(f => f.exports.contains(name)) is [f] else {
    raise Failure("missing or duplicate export " + name)
  }
  f
}

///|
/// Each direct callee is ready before its callers. Multiple roots and
/// repeated edges share one proof. Recursive bounds need a separate rule.
fn ZlibClosure::bottom_up(self : ZlibClosure) -> Array[ZlibFunction] raise {
  let ordered = []
  let ready : Map[Int, Bool] = Map([])
  fn visit(f : ZlibFunction) -> Unit raise {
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
/// Identify the ABI roles from the export and the dispatcher's call sites.
/// The three header reads must target the same function. No assumption
/// about the order of definitions in the module is needed.
fn ZlibClosure::roles(self : ZlibClosure) -> Map[String, ZlibFunction] raise {
  let entry = self.exported("zlib_inflate")
  guard entry.callees is [target] else { raise Failure("expected a dispatch call") }
  let dispatch = self.function(target)
  guard dispatch.callees is [a, b, c, hdr, scan, trailer, finish] && a == b && b == c else {
    raise Failure("unexpected zlib dispatcher calls")
  }
  {
    "inflate": entry,
    "dispatch": dispatch,
    "length": self.function(a),
    "finish": self.function(finish),
    "header": self.function(hdr),
    "trailer": self.function(trailer),
    "raw": self.function(scan),
  }
}

///|
fn role(name : String) -> ZlibFunction raise {
  zlib_manifest.roles()[name]
}

///|
fn check_closure() -> Unit raise {
  let roles = zlib_manifest.roles()
  let order = zlib_manifest.bottom_up()
  assert_eq(zlib_export_name, "zlib_inflate")
  assert_eq(zlib_export_index, roles["inflate"].index)
  assert_eq(zlib_manifest.memory, Some((1, None)))
  assert_true(zlib_manifest.globals.is_empty())
  assert_eq(zlib_manifest.data, [(10008, [224, 255, 255, 255])])
  assert_eq(zlib_manifest.sha256, "2d158223668dcd25ba32bed1f21785937a578fe317459758badd2bcda956e600")
  assert_false(zlib_manifest.producer.is_empty() || zlib_manifest.tools.is_empty())
  let specs = functions()
  assert_eq(order.length(), specs.length())
  for slot, spec in specs {
    let f = roles[spec.name]
    assert_eq(f.ordinal, slot)
    assert_eq(f.params, Array::make(spec.params.length(), "i32"))
    assert_eq(f.results, ["i32"])
    assert_eq(f.locals, Array::make(spec.locals, "i32") + Array::make(spec.vectors, "v128"))
  }
}

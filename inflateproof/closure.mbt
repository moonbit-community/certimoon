// The module index is the operand of Call and sfunc_ind. The ordinal is
// only a subscript into arrays local to this particular closure.

///|
fn FlateClosure::function(self : FlateClosure, index : Int) -> FlateFunction raise {
  guard self.functions.filter(f => f.index == index) is [f] else {
    raise Failure("missing or duplicate Wasm function \{index}")
  }
  f
}

///|
fn FlateClosure::exported(self : FlateClosure, name : String) -> FlateFunction raise {
  guard self.functions.filter(f => f.exports.contains(name)) is [f] else {
    raise Failure("missing or duplicate export " + name)
  }
  f
}

///|
/// Each direct callee is ready before its callers. Multiple roots and
/// repeated edges share one proof. Recursive bounds need a separate rule.
fn FlateClosure::bottom_up(self : FlateClosure) -> Array[FlateFunction] raise {
  let ordered = []
  let ready : Map[Int, Bool] = Map([])
  fn visit(f : FlateFunction) -> Unit raise {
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
fn FlateClosure::roles(self : FlateClosure) -> Map[String, FlateFunction] raise {
  let entry = self.exported("flate_inflate")
  guard entry.callees is [target] else { raise Failure("expected a dispatch call") }
  let dispatch = self.function(target)
  guard dispatch.callees is [a, b, c, scan, publish] && a == b && b == c else {
    raise Failure("unexpected flate dispatcher calls")
  }
  let seeded = self.exported("flate_inflate_dict")
  guard seeded.callees is [idx] else { raise Failure("expected dictionary dispatch") }
  let dictionary = self.function(idx)
  assert_eq(dictionary.callees,[a,a,a,a,scan,publish])
  {
    "inflate_dict": seeded,
    "dispatch_dict": dictionary,
    "inflate": entry,
    "dispatch": dispatch,
    "length": self.function(a),
    "publish": self.function(publish),
    "raw": self.function(scan),
  }
}

///|
fn check_closure() -> Unit raise {
  let roles = flate_manifest.roles()
  let order = flate_manifest.bottom_up()
  assert_eq(flate_export_name, "flate_inflate")
  assert_eq(flate_export_index, roles["inflate"].index)
  assert_eq(flate_manifest.memory, Some((1, None)))
  assert_true(flate_manifest.globals.is_empty())
  assert_eq(flate_manifest.data, [(10008, [224, 255, 255, 255])])
  assert_eq(flate_manifest.sha256, "3bc0b4fc33eab300a012a6afdfe33e5a370db8cbd2c46a791e253f8120855a7b")
  assert_false(flate_manifest.producer.is_empty() || flate_manifest.tools.is_empty())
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

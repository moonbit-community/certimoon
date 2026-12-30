// The module index is the operand of Call and sfunc_ind. The ordinal is
// only a subscript into arrays local to this particular closure.

///|
fn GzipClosure::function(self : GzipClosure, index : Int) -> GzipFunction raise {
  guard self.functions.filter(f => f.index == index) is [f] else {
    raise Failure("missing or duplicate Wasm function \{index}")
  }
  f
}

///|
fn GzipClosure::exported(self : GzipClosure, name : String) -> GzipFunction raise {
  guard self.functions.filter(f => f.exports.contains(name)) is [f] else {
    raise Failure("missing or duplicate export " + name)
  }
  f
}

///|
/// Each direct callee is ready before its callers. Multiple roots and
/// repeated edges share one proof. Recursive bounds need a separate rule.
fn GzipClosure::bottom_up(self : GzipClosure) -> Array[GzipFunction] raise {
  let ordered = []
  let ready : Map[Int, Bool] = Map([])
  fn visit(f : GzipFunction) -> Unit raise {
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
/// Recognize helpers by edges, independent of the linker's definition order.
fn GzipClosure::roles(self : GzipClosure) -> Map[String,GzipFunction] raise {
  let one = self.exported("gzip_inflate_member")
  let many = self.exported("gzip_inflate")
  guard one.callees is [single] && many.callees is [concat] &&
    self.function(single).callees is [decode] &&
    self.function(concat).callees is [len,range_call,read] && range_call == decode &&
    self.function(decode).callees is [a,b,c,d,gate,fixed,name,comment,count,crc,check,raw,second,trailer] &&
    self.function(crc).callees is [fold] else { raise Failure("unexpected gzip closure") }
  assert_eq([a,b,c,d,name,crc],[len,len,len,len,comment,second])
  {
    "inflate":many, "inflate_member":one, "single":self.function(single),
    "concat":self.function(concat), "range":self.function(decode), "length":self.function(len),
    "consumed":self.function(read), "gate":self.function(gate), "fixed":self.function(fixed),
    "string":self.function(name), "count":self.function(count), "check":self.function(check),
    "raw":self.function(raw), "crc":self.function(crc), "fold":self.function(fold),
    "trailer":self.function(trailer),
  }
}

///|
fn role(name : String) -> GzipFunction raise {
  gzip_manifest.roles()[name]
}

///|
fn attach(f : FunctionSpec) -> FunctionSpec raise {
  let g = role(f.name)
  assert_eq(g.params, Array::make(f.params.length(),"i32"))
  assert_eq(g.results, ["i32"])
  assert_eq(g.locals, Array::make(f.locals,"i32"))
  { ..f, scope:"gzip", index:g.index, ordinal:g.ordinal }
}

///|
fn check_closure() -> Unit raise {
  let roles = gzip_manifest.roles()
  assert_eq(gzip_export_name,"gzip_inflate_member")
  assert_eq(gzip_export_index,roles["inflate_member"].index)
  assert_eq(gzip_manifest.bottom_up().length(),roles.length())
  assert_eq(gzip_manifest.memory,Some((1,None)))
  assert_true(gzip_manifest.globals.is_empty())
  assert_eq(gzip_manifest.data,[(10008,[224,255,255,255])])
  assert_eq(gzip_manifest.sha256,"2c93848f0aaa4103bac07525775155575d4e0ef525d665aff6b8a209af1b07f9")
  assert_false(gzip_manifest.producer.is_empty() || gzip_manifest.tools.is_empty())
}

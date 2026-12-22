// The module index is the operand of Call and sfunc_ind. The ordinal is
// only a subscript into arrays local to this particular closure.

///|
fn DeflateClosure::function(self : DeflateClosure, index : Int) -> DeflateFunction raise {
  guard self.functions.filter(f => f.index == index) is [f] else {
    raise Failure("missing or duplicate Wasm function \{index}")
  }
  f
}

///|
fn DeflateClosure::exported(self : DeflateClosure, name : String) -> DeflateFunction raise {
  guard self.functions.filter(f => f.exports.contains(name)) is [f] else {
    raise Failure("missing or duplicate export " + name)
  }
  f
}

///|
/// Each direct callee is ready before its callers. Multiple roots and
/// repeated edges share one proof. Recursive bounds need a separate rule.
fn DeflateClosure::bottom_up(self : DeflateClosure) -> Array[DeflateFunction] raise {
  let ordered = []
  let ready : Map[Int, Bool] = Map([])
  fn visit(f : DeflateFunction) -> Unit raise {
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
/// Map the release call graph to roles without assuming dense indices.
fn DeflateClosure::roles(self : DeflateClosure) -> Map[String,DeflateFunction] raise {
  let raw = self.exported("deflate_raw")
  let zlib = self.exported("zlib_deflate")
  let gzip = self.exported("gzip_deflate")
  guard raw.callees is [r] && zlib.callees is [z] && gzip.callees is [g] &&
    self.function(r).callees is [len,_,_,_,head,loop_id] &&
    self.function(z).callees is [_,_,_,_,adler,_,_,_,zt] &&
    self.function(g).callees is [_,_,_,_,_,_,crc,gt] &&
    self.function(crc).callees is [fold] &&
    self.function(loop_id).callees is [size,hptr,hlen,ptr,_,block] else {
    raise Failure("unexpected deflate closure")
  }
  let lengths = Array::make(4,len)
  assert_eq(self.function(r).callees,lengths+[head,loop_id])
  assert_eq(self.function(z).callees,lengths+[adler,head,loop_id,adler,zt])
  assert_eq(self.function(g).callees,lengths+[head,loop_id,crc,gt])
  assert_eq(self.function(loop_id).callees,[size,hptr,hlen,ptr,ptr,block])
  { "raw":raw,"zlib":zlib,"gzip":gzip,
    "raw_entry":self.function(r),"zlib_entry":self.function(z),"gzip_entry":self.function(g),
    "length":self.function(len),"header":self.function(head),"blocks":self.function(loop_id),
    "encode_block":self.function(block),"size":self.function(size),"pointer":self.function(ptr),
    "history_ptr":self.function(hptr),"history_size":self.function(hlen),
    "update":self.function(adler),"crc":self.function(crc),"fold":self.function(fold),
    "ztail":self.function(zt),"gtail":self.function(gt) }
}

///|
fn role(name : String) -> DeflateFunction raise {
  deflate_manifest.roles()[name]
}

///|
fn attach(f : FunctionSpec) -> FunctionSpec raise {
  let g = role(f.name)
  assert_eq(g.params, Array::make(f.params.length(),"i32"))
  assert_eq(g.results, ["i32"])
  assert_eq(g.locals, Array::make(f.locals,"i32")+Array::make(f.vectors,"v128"))
  { ..f, scope:"enc", index:g.index, ordinal:g.ordinal }
}

///|
fn check_closure() -> Unit raise {
  let roles = deflate_manifest.roles()
  assert_eq(deflate_export_name,"deflate_raw")
  assert_eq(deflate_export_index,roles["raw"].index)
  assert_eq(deflate_manifest.bottom_up().length(),roles.length())
  assert_eq(deflate_manifest.memory,Some((1,None)))
  assert_true(deflate_manifest.globals.is_empty())
  assert_eq(deflate_manifest.data,[(10008,[224,255,255,255])])
  assert_eq(deflate_manifest.sha256,"a1cb0f2c7b3416dd3372497f9a99f0af94f1e99ee058afb013126cc2f4a54f0d")
  assert_false(deflate_manifest.producer.is_empty() || deflate_manifest.tools.is_empty())
}

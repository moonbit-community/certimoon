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
  guard self.function(block).callees is [scan_id,p,dynamic_id,b1,basic] &&
    self.function(dynamic_id).callees is [freq,build,build2,trim,trim2,rle,build3,order,c1,c2,c3,head_fields,runs,price,emit] &&
    self.function(build).callees is [sort,pad,merge] else {
    raise Failure("unexpected Standard call graph")
  }
  assert_eq([p,b1,build2,trim2,build3,c2,c3],[ptr,basic,build,trim,build,c1,c1])
  { "standard_scan":self.function(scan_id),"basic_block":self.function(basic),"try_dynamic":self.function(dynamic_id),
    "count_symbols":self.function(freq),"build_huffman_lengths":self.function(build),
    "trim_lengths":self.function(trim),"rle_encode_lengths":self.function(rle),
    "cl_order_size":self.function(order),"validate_and_assign_codes":self.function(c1),
    "prepare_header":self.function(head_fields),"validate_runs":self.function(runs),
    "price_dynamic":self.function(price),"emit_dynamic_block":self.function(emit),
    "sort_leaves":self.function(sort),"add_cl_leaf":self.function(pad),"merge_queues":self.function(merge),
    "raw":raw,"zlib":zlib,"gzip":gzip,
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
  for f in deflate_manifest.functions {
    assert_eq(f.params,Array::make(f.params.length(),"i32"))
    assert_eq(f.results,["i32"])
    assert_true(f.locals.iter().all(t=>t=="i32" || t=="v128"))
  }
  assert_eq(deflate_export_name,"deflate_raw")
  assert_eq(deflate_export_index,roles["raw"].index)
  assert_eq(deflate_manifest.bottom_up().length(),roles.length())
  assert_eq(deflate_manifest.memory,Some((1,None)))
  assert_true(deflate_manifest.globals.is_empty())
  assert_eq(deflate_manifest.data,[(10008,[224,255,255,255])])
  assert_eq(deflate_manifest.sha256,"d26fcefc4346c889de1e931527e6ec9581eb431130b15155fe103c4817072419")
  assert_false(deflate_manifest.producer.is_empty() || deflate_manifest.tools.is_empty())
}

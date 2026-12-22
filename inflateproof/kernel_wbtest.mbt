// Check both a real reduction of the extracted code and satisfiability
// of the unordered theorem's complete, dirty whole-memory premises.

///|
fn witness_instance() -> String {
  let indices = []
  for f in flate_manifest.functions {
    while indices.length() <= f.index { indices.push("0") }
    indices[f.index] = f.ordinal.to_string()
  }
  "Inst(NIL,\{hol_list(indices)},NIL,[0],NIL,NIL,NIL)"
}

///|
test "kernel executions of raw DEFLATE with arbitrary scratch and short work" {
  @logic.load()
  let inst = witness_instance()
  let roles = flate_manifest.roles()
  let funcs = functions()
  let fs = hol_list(funcs.map(f => {
    f.native(inst,@term_syntax.print_term(@wasm.code_of_wat(roles[f.name].wat)))
  }))
  let frame = "Wframe(NIL,\{inst})"
  let rules = @witness.MemoryRules::new(inst)
  let (scratch,_) = @witness.scratch_image(rules)
  let le = @witness.le
  let leaf = (bytes : Array[Int]) => @witness.Cell::chunk(tm(@witness.byte_terms(bytes)))
  for (src,cap,nw,status,out,used,seed) in [
    ([1,3,0,252,255,65,66,67,0,0],4,4096,3,[65,66,67],8,[]),
    ([115,4,2,0,255,0],4,4096,4,[65,65,65,65],4,[]),
    ([115,4,2,0],3,4096,-2,[65],0,[]),
    ([7],1,4096,-1,[],0,[]),
    ([7],1,1,-4,[],0,[]),
    // Fixed length 8, distance 3. The last five bytes overlap the new output.
    ([131,33,0],8,4096,8,[65,66,67,65,66,67,65,66],3,[65,66,67]),
    ([131,33,0],7,4096,-2,[],0,[65,66,67]),
    ([131,33,0],8,4096,-1,[],0,[66,67]),
    ([131,33,0],8,1,-4,[],0,[65,66,67]),
  ] {
    let dst = 8+src.length()
    let dp = dst+cap+4
    let work = dp+seed.length()+4
    let dirty = Array::make(cap,221)
    let head = [le(src.length())] + src.map(b=>[b]) + [le(cap)] +
      dirty.map(b=>[b]) + [le(seed.length())] + seed.map(b=>[b]) + [le(nw)]
    let full = nw >= 4096
    let cells = (head + (if full { [le(11),le(22)] } else { [] })).map(leaf)
    let prefix = rules.tree(cells[:])
    let memory = Ref::{ val: rules.join(prefix, if full { scratch } else { leaf([170]) }) }
    let dict = !seed.is_empty()
    let es = (if dict { [4,dst,dp,work] } else { [4,dst,work] }).map(n=>"Basic(EConstNum(ConstInt32(word(\{n}))))")
    es.push("Basic(Call(\{roles[if dict {"inflate_dict"} else {"inflate"}].index}))")
    let config = tm("(Wstore(\{fs},NIL,[(Limit_t(0,NONE),(bytes : \{bs}))],NIL,NIL,NIL),\{frame},\{hol_list(es)})")
    let image = () => @kernel.vsubst(@list.List([(memory.val.bytes,tm("(bytes : \{bs})"))]),config)
    let before = image()
    let run = @wasm.run(before,max_steps=12000,memory_step=(s,f,b,vals)=>rules.access(memory,s,f,b,vals))
    assert_true(@kernel.hyp(run).is_empty())
    let (s2,tail) = @pair.dest_pair(@kernel.rand(@kernel.concl(run)))
    let (f2,es2) = @pair.dest_pair(tail)
    assert_true(@basics.aconv(s2,@pair.dest_pair(image()).0))
    assert_true(@basics.aconv(f2,tm(frame)))
    let expected = if status < 0 { 4294967296L + status.to_int64() } else { status.to_int64() }
    assert_true(@basics.aconv(es2,tm("[Basic(EConstNum(ConstInt32(word(\{expected}))))]")))
    if !full { assert_true(@basics.aconv(s2,@pair.dest_pair(before).0)) }
    let meta = if full { le(if used > 0 { used } else { 11 }) + le(22) } else { [] }
    let want = le(src.length()) + src + le(cap) + out + dirty[out.length():].to_owned() + le(seed.length()) + seed + le(nw) + meta
    let front = memory.val.children.unwrap().0
    assert_true(@basics.aconv(@equal.rhs(@kernel.concl((rules.compute)(front.bytes))),tm(@witness.byte_terms(want))))
  }
  @testkit.check_axioms()
}

///|
test "raw total theorem on concrete dirty and short images in all six orders" {
  load()
  let inst = witness_instance()
  let named = hol_list(functions().map(f=>f.native(inst,f.code())))
  @witness.check_layouts("flate_inflate_total",named,inst)
  @testkit.check_axioms()
}

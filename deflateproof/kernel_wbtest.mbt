///|
/// Construct the eight reflected rows independently, one bit at a time.
/// Each read by the Wasm evaluator still needs a proof of the exact slice.
fn witness_table(r : @witness.MemoryRules) -> @witness.Cell raise {
  let words = []
  let row = Array::makei(256,i=>i.reinterpret_as_uint())
  for _ in 0..<8 {
    for j,v in row {
      let mut x = v
      for _ in 0..<8 {
        x = (x >> 1) ^ (if (x & 1) == 1 { 0xedb88320U } else { 0U })
      }
      row[j] = x
      words.push(@witness.Cell::chunk(tm(@witness.byte_terms(@witness.le(x.reinterpret_as_int())))))
    }
  }
  r.tree(words[:])
}

///|
test "kernel executions of Store, Fast literal blocks and capacity gates" {
  @logic.load()
  check_closure()
  let all = deflate_manifest.functions
  let instance = "Inst(NIL,\{hol_list(all.map(f=>f.ordinal.to_string()))},NIL,[0],NIL,NIL,NIL)"
  let fs = hol_list(all.map(f=>{
    assert_eq(f.index,f.ordinal)
    let locals = hol_list(f.locals.map(x=>if x=="v128" {"T_vec(T_v128)"} else {"T_num(T_i32)"}))
    let code = @term_syntax.print_term(@wasm.code_of_wat(f.wat))
    "Func_native(\{instance},Tf(\{types(f.params.length())},\{types(1)}),\{locals},\{code})"
  }))
  let fr = "Wframe(NIL,\{instance})"
  let r = @witness.MemoryRules::new(instance)
  let le = @witness.le
  let chunk = (xs : Array[Int])=>@witness.Cell::chunk(tm(@witness.byte_terms(xs)))
  let table = r.join(chunk(le(8192)),witness_table(r))
  let empty = [1,0,0,255,255]
  let a = [1,1,0,254,255,65]
  let z = [120,1]+a
  let sum = [0,66,0,66]
  let g = [31,139,8,0,0,0,0,0,0,255]+a+[139,158,217,211]+le(1)
  for (name,data,dict,cap,worklen,mode,status,out,committed) in [
    ("raw",[],false,5,64,0,5,empty,0),
    ("raw",[],false,2,196672,1,2,[3,0],0),
    ("raw",[65],false,3,196672,1,3,[115,4,0],1),
    ("raw",[65],false,2,196672,1,-2,[],0),
    ("zlib",[65],false,9,196672,1,9,[120,1,115,4,0]+sum,1),
    ("gzip",[65],false,21,196672,1,21,[31,139,8,0,0,0,0,0,0,255,115,4,0,139,158,217,211]+le(1),1),
    ("raw",[65],false,6,64,0,6,a,1),
    ("zlib",[65],false,12,64,0,12,z+sum,1),
    ("zlib",[65],true,16,64,0,16,[120,32,0,69,0,69]+a+sum,1),
    ("gzip",[65],false,24,64,0,24,g,1),
    ("zlib",[65],false,11,64,0,-2,z,1),
    ("raw",[65],false,5,64,0,-2,[],0),
    ("raw",[65],false,6,63,1,-4,[],0),
    ("raw",[65],false,6,64,1,-4,[],0),
    ("raw",[65],false,6,64,2,-4,[],0),
    ("raw",[65],false,6,64,3,-1,[],0),
  ] {
    let dst = 8+data.length()
    let t = dst+cap+4
    let nw = if name=="gzip" {8192} else if dict {1} else {0}
    let work = t+nw+4
    let start = [le(data.length())]+data.map(b=>[b])+[le(cap)]+Array::make(cap,[221])
    let front = r.tree(start.map(chunk)[:])
    let aux = if name=="gzip" {table} else if dict {r.join(chunk(le(1)),chunk([68]))} else {chunk(le(0))}
    let scratch = r.tree(([le(worklen)]+Array::make(16,[91,92,93,94])).map(chunk)[:])
    let fast = worklen == 196672
    let spare = tm("REPLICATE(196604,(word(91) : Word[8]))")
    let length = @tactics.prove(tm("LENGTH(REPLICATE(196604,(word(91) : Word[8]))) == 196604"),rw([@lists.thm("LENGTH_REPLICATE")]))
    let unused : @witness.Cell = { bytes:spare, size:196604, length, children:None }
    let space = if fast { r.join(scratch,r.join(chunk(le(0)),unused)) } else { scratch }
    let memory = Ref::{ val:r.join(r.join(front,aux),space) }
    let ptrs = [4,dst,mode,t]+(if name=="gzip" {[]} else if dict {[1]} else {[0]})+[work]
    let args = ptrs.map(n=>"Basic(EConstNum(ConstInt32(word(\{n}))))")
    args.push("Basic(Call(\{role(name).index}))")
    let input = tm("(Wstore(\{fs},NIL,[(Limit_t(0,NONE),(bytes : \{bs}))],NIL,NIL,NIL),\{fr},\{hol_list(args)})")
    let image = ()=>@kernel.vsubst(@list.List([(memory.val.bytes,tm("(bytes : \{bs})"))]),input)
    let run = @wasm.run(image(),max_steps=5000,memory_step=(s,f,b,vals)=>r.access(memory,s,f,b,vals,gather_words=true))
    assert_true(@kernel.hyp(run).is_empty())
    let (s2,tail) = @pair.dest_pair(@kernel.rand(@kernel.concl(run)))
    let (f2,es2) = @pair.dest_pair(tail)
    assert_true(@basics.aconv(s2,@pair.dest_pair(image()).0))
    assert_true(@basics.aconv(f2,tm(fr)))
    let code = if status < 0 {4294967296L + status.to_int64()} else {status.to_int64()}
    assert_true(@basics.aconv(es2,tm("[Basic(EConstNum(ConstInt32(word(\{code}))))]")))
    let read = (x : @witness.Cell)=>@equal.rhs(@kernel.concl((r.compute)(x.bytes)))
    let (left,back) = memory.val.children.unwrap()
    assert_true(@basics.aconv(left.children.unwrap().1.bytes,aux.bytes))
    let expected = le(data.length())+data+le(cap)+out+Array::make(cap-out.length(),221)
    assert_true(@basics.aconv(read(left.children.unwrap().0),tm(@witness.byte_terms(expected))))
    if status == -1 || status == -4 {
      assert_true(@basics.aconv(back.bytes,scratch.bytes))
    } else {
      let ctl = le(worklen)+le(committed)+le(out.length())+le(0)+le(0)+le(if fast { committed } else { 0 })+le(if fast && status >= 0 { 1 } else { 0 })
      let back = if fast {
        let (controls,pool) = back.children.unwrap()
        let (token,rest) = pool.children.unwrap()
        assert_true(@basics.aconv(rest.bytes,spare))
        assert_true(@basics.aconv(read(token),tm(@witness.byte_terms(le(if data.is_empty() {0} else {65})))))
        controls
      } else { back }
      let tail = Array::make(10,[91,92,93,94]).flatten()
      assert_true(@basics.aconv(read(back),tm(@witness.byte_terms(ctl+tail))))
    }
  }
  @testkit.check_axioms()
}

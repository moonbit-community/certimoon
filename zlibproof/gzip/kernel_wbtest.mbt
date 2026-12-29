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
test "kernel executions of gzip framing and concatenated members" {
  @logic.load()
  check_closure()
  let all = gzip_manifest.functions
  let instance = "Inst(NIL,\{hol_list(all.map(f=>f.ordinal.to_string()))},NIL,[0],NIL,NIL,NIL)"
  let fs = hol_list(all.map(f=>{
    assert_eq(f.index,f.ordinal)
    let types = (n : Int) => hol_list(Array::make(n,"T_num(T_i32)"))
    let code = @term_syntax.print_term(@wasm.code_of_wat(f.wat))
    "Func_native(\{instance},Tf(\{types(f.params.length())},\{types(1)}),\{types(f.locals.length())},\{code})"
  }))
  let fr = "Wframe(NIL,\{instance})"
  let r = @witness.MemoryRules::new(instance)
  let (scratch,_) = @witness.scratch_image(r)
  let le = @witness.le
  let chunk = (xs : Array[Int])=>@witness.Cell::chunk(tm(@witness.byte_terms(xs)))
  let table = r.join(chunk(le(8192)),witness_table(r))
  let basic = [31,139,8,0,0,0,0,0,0,255]
  let optional = [31,139,8,31,0,0,0,0,0,255,1,0,65,98,0,99,0,6,162]
  let crc = [139,158,217,211]
  let empty = basic+[3,0]+le(0)+le(0)
  let a = [115,4,0]+crc+le(1)
  let tagged = optional+a
  let flip = (xs : Array[Int],i : Int)=>{
    let ys = xs.copy()
    ys[i] = ys[i] ^ 1
    ys
  }
  let reserved = empty.copy()
  reserved[3]=32
  // Read a single scratch word without evaluating the other 1,021.
  fn scratch_word(cell : @witness.Cell, offset : Int) -> @witness.Cell raise {
    guard cell.children is Some((a,b)) else {
      assert_eq(offset,0)
      assert_eq(cell.size,4)
      return cell
    }
    if offset < a.size { scratch_word(a,offset) } else { scratch_word(b,offset-a.size) }
  }
  for (src,multi,status,out,tag,hdr) in [
    (empty,false,0,[],le(0),10),
    (tagged,false,1,[65],crc,optional.length()),
    (flip(tagged,17),false,-7,[],[],0),
    (flip(basic+a,13),false,-7,[65],flip(crc,0),10),
    (flip(basic+a,17),false,-7,[65],crc,10),
    (reserved,false,-1,[],[],0),
    (basic+a+tagged,true,2,[65,65],crc,basic.length()+a.length()+optional.length()),
  ] {
    let dst = 8+src.length()
    let t = dst+2+4
    let work = t+8192+4
    let head = [le(src.length())]+src.map(b=>[b])+[le(2),[221],[221]]
    let init = r.tree(head.map(chunk)[:])
    let meta = r.tree([le(4096),le(11),le(22)].map(chunk)[:])
    let memory = Ref::{ val:r.join(r.join(init,table),r.join(meta,scratch)) }
    let args = [4,dst,t,work].map(n=>"Basic(EConstNum(ConstInt32(word(\{n}))))")
    args.push("Basic(Call(\{role(if multi { "inflate" } else { "inflate_member" }).index}))")
    let input = tm("(Wstore(\{fs},NIL,[(Limit_t(0,NONE),(bytes : \{bs}))],NIL,NIL,NIL),\{fr},\{hol_list(args)})")
    let image = ()=>@kernel.vsubst(@list.List([(memory.val.bytes,tm("(bytes : \{bs})"))]),input)
    let run = @wasm.run(image(),max_steps=30000,
      memory_step=(s,f,b,vals)=>r.access(memory,s,f,b,vals,gather_words=true))
    assert_true(@kernel.hyp(run).is_empty())
    let (s2,tail) = @pair.dest_pair(@kernel.rand(@kernel.concl(run)))
    let (f2,es2) = @pair.dest_pair(tail)
    assert_true(@basics.aconv(s2,@pair.dest_pair(image()).0))
    assert_true(@basics.aconv(f2,tm(fr)))
    let code = if status < 0 { 4294967296L + status.to_int64() } else { status.to_int64() }
    assert_true(@basics.aconv(es2,tm("[Basic(EConstNum(ConstInt32(word(\{code}))))]")))
    let read = (x : @witness.Cell)=>@equal.rhs(@kernel.concl((r.compute)(x.bytes)))
    let (front,back) = memory.val.children.unwrap()
    assert_true(@basics.aconv(front.children.unwrap().1.bytes,table.bytes))
    let words = back.children.unwrap().1
    if tag.is_empty() {
      assert_true(@basics.aconv(words.bytes,scratch.bytes))
    } else {
      let isize = src[src.length()-4:].to_owned()
      for (off,bs) in [(8,isize),(12,le(hdr)),(4092,le(src.length()-8))] {
        assert_true(@basics.aconv(read(scratch_word(words,off-8)),tm(@witness.byte_terms(bs))))
      }
    }
    let want = le(src.length())+src+le(2)+out+Array::make(2-out.length(),221)
    assert_true(@basics.aconv(read(front.children.unwrap().0),tm(@witness.byte_terms(want))))
    let expected = le(4096)+(if tag.is_empty() { le(11)+le(22) } else { le(src.length())+tag })
    assert_true(@basics.aconv(read(back.children.unwrap().0),tm(@witness.byte_terms(expected))))
  }
  @testkit.check_axioms()
}

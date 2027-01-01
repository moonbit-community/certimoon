///|
/// Append the independently computed reduce_trans proof to the
/// right-associated premises shared by the total and closed theorems.
fn with_run(facts : @kernel.Thm, run : @kernel.Thm) -> @kernel.Thm raise {
  if @basics.is_conj(@kernel.concl(facts)) {
    @bool.conj(@bool.conjunct1(facts), with_run(@bool.conjunct2(facts), run))
  } else {
    @bool.conj(facts, run)
  }
}

///|
test "kernel execution and both whole-memory theorems on concrete zlib calls" {
  load()
  let inst = witness_inst
  let fs = hol_list(
    functions().map(f => {
      f.native(inst, @term_syntax.print_term(@wasm.code_of_wat(role(f.name).wat)))
    }),
  )
  let f = "Wframe([\{i32("word(77)")}],\{inst})"
  let rules = MemoryRules::new(inst)
  let (scratch, scratch_eq) = scratch_image(rules)
  let conv = @wasm.compute_conv(
    [
      thm("globs_ok"),
      thm("gvals"),
      thm("zlib_image"),
      thm("zlib_whole"),
      @lists.thm("APPEND_NIL"),
      @bool.conjunct1(@arith.thm("LT")),
    ] +
    @logic.program_defs(),
  )
  let short_bytes = "(REPLICATE(4095,word(170)) : \{bs})"
  let short : Cell = {
    size: 4095,
    bytes: tm(short_bytes),
    length: conv(tm("LENGTH(\{short_bytes})")),
    children: None,
  }
  let word = (n : Int32) => as_word("word(\{n})")
  let leaf = (bytes : Array[Int32]) => Cell::chunk(tm(byte_terms(bytes)))
  let abc = [65, 66, 67]
  let stored = [120, 1, 1, 3, 0, 252, 255] + abc + [1, 141, 0, 199]
  let fixed = [120, 156, 115, 4, 2, 0, 2, 142, 1, 5]
  let eob = (b : Int32) => {
    [120, 1, 5, 192, 129, 8, 0, 0, 0, 0, 32, 127, 235, b, 0, 0, 0, 1]
  }
  let match_ = [
    120, 1, 13, 224, 183, 13, 0, 0, 12, 195, 48, 220, 198, 255, 159, 146, 104, 1,
    2, 142, 1, 5,
  ]
  // Fixed streams with two or three literals, followed by a 16-byte
  // distance-one fill or a 17-byte match with period two (2, 4, 8, 3).
  let fill = [120, 156, 115, 116, 68, 7, 0, 43, 125, 4, 147]
  // Eight SIMD rows with a nonzero prefix contribution and three tail bytes.
  let rle = [120, 156, 115, 116, 28, 241, 0, 0, 103, 248, 65, 196]
  let twice = [120, 156, 115, 116, 114, 196, 128, 0, 53, 202, 5, 31]
  // A full non-overlapping 16-byte copy, with no doubling iterations.
  let disjoint = [
    120, 156, 75, 76, 74, 78, 73, 77, 75, 207, 200, 204, 202, 206, 201, 205, 203,
    47, 72, 68, 231, 3, 0, 226, 114, 13, 114,
  ]
  let four = [65, 65, 65, 65]
  let meta = le(0x01234567) + le(0x76543210)
  for
    (src, cap, nw, expected, copied, tag) in [
      (eob(3), 0, 4096, "0", [], 1),
      (eob(7), 0, 4096, "0", [], 1),
      (eob(11), 0, 4096, "4294967295", [], 0),
      (match_, 4, 4096, "4", four, 0x028e0105),
      (fixed, 4, 4096, "4", four, 0x028e0105),
      ([120, 1, 1, 0, 0, 255, 255, 0, 0, 0, 1], 0, 4096, "0", [], 1),
      (stored, 4, 4096, "3", abc, 0x018d00c7),
      (fill, 19, 4096, "18", Array::make(18, 65), 0x2b7d0493),
      (rle, 260, 4096, "259", Array::make(259, 65), 0x67f841c4),
      (twice, 21, 4096, "20", Array::makei(20, i => 65 + i % 2), 0x35ca051f),
      (disjoint, 33, 4096, "33", Array::makei(33, i => 97 + i % 16), 0xe2720d72),
      (fixed, 3, 4096, "4294967294", [65], 0),
      ([120, 32], 0, 4096, "4294967293", [], 0),
      (stored[:13].to_owned() + [198], 3, 4096, "4294967295", abc, 0x018d00c6),
      (stored, 3, 4095, "4294967292", [], 0),
    ] {
    let ni = src.length()
    let dst = 8 + ni + 8
    let work = dst + cap + 8
    let out = Array::make(cap, 221)
    let full = nw >= 4096
    let prefix = [le(11), le(ni)] +
      src.map(b => [b]) +
      [le(22), le(cap)] +
      out.map(b => [b]) +
      [le(33), le(nw)] +
      (if full { [le(0x01234567), le(0x76543210)] } else { [] })
    let cells = prefix.map(leaf)
    let front = rules.tree(cells[:])
    let memory = Ref::{
      val: rules.join(front, if full { scratch } else { short }),
    }
    let store = (data : String) => {
      "Wstore(\{fs},NIL,[(Limit_t(0,NONE),\{data})],NIL,NIL,NIL)"
    }
    let data = tm("(data : \{bs})")
    let es = "[Basic(EConstNum(ConstInt32(word(8)))),Basic(EConstNum(ConstInt32(word(\{dst})))),Basic(EConstNum(ConstInt32(word(\{work})))),Basic(Call(\{role("inflate").index}))]"
    let cfg = tm("(\{store("(data : \{bs})")},\{f},\{es})")
    let actual = @kernel.vsubst(@list.List([(memory.val.bytes, data)]), cfg)
    // The two bounded root builders run even on a singleton EOB.
    // This guard limits the concrete evaluator, independently of zlib_step_bound.
    let raw = @wasm.run(actual, max_steps=160000, memory_step=(s, f, b, vals) => {
      rules.access(memory, s, f, b, vals)
    })
    assert_true(@kernel.hyp(raw).is_empty())
    let run = @equal.conv_rule(
      image_conv(
        (rules.compute)(front.bytes),
        if full {
          scratch_eq
        } else {
          @kernel.refl(short.bytes)
        },
      ),
      raw,
    )
    let (s2, tail) = @pair.dest_pair(@kernel.rand(@kernel.concl(run)))
    let (f2, es2) = @pair.dest_pair(tail)
    assert_true(
      @basics.aconv(
        es2,
        tm("[Basic(EConstNum(ConstInt32(word(\{expected}))))]"),
      ),
    )
    assert_true(@basics.aconv(f2, tm(f)))
    let final_store = @kernel.vsubst(
      @list.List([(memory.val.bytes, data)]),
      @pair.dest_pair(cfg).0,
    )
    assert_true(@basics.aconv(s2, final_store))
    if !full {
      assert_true(@basics.aconv(s2, @pair.dest_pair(actual).0))
    }
    let written = if full && tag != 0 {
      le(ni) + le(tag)
    } else if full {
      meta
    } else {
      []
    }
    let want = le(11) +
      le(ni) +
      src +
      le(22) +
      le(cap) +
      copied +
      out[copied.length():].to_owned() +
      le(33) +
      le(nw) +
      written
    let front2 = memory.val.children.unwrap().0
    assert_true(
      @basics.aconv(
        @equal.rhs(@kernel.concl((rules.compute)(front2.bytes))),
        tm(byte_terms(want)),
      ),
    )
    let bytes = byte_terms(
      le(11) +
      le(ni) +
      src +
      le(22) +
      le(cap) +
      out +
      le(33) +
      le(nw) +
      (if full { meta } else { [] }),
    )
    let tail = if full {
      "words_bytes(REPLICATE(1022,\{canary_word}))"
    } else {
      short_bytes
    }
    let s = store("APPEND(\{bytes},\{tail})")
    let args = [fs, inst, s, f, "0"] +
      [8, dst, work, nw].map(word) +
      [byte_terms(src), byte_terms(out), word(0x01234567), word(0x76543210)] +
      [le(11), le(22), le(33)].map(byte_terms) +
      [if full { byte_terms([]) } else { short_bytes }, "(NIL : List[Value])"]
    let total = specialize(thm("zlib_inflate_total"), args)
    let facts = discharge(@basics.dest_imp(@kernel.concl(total)).0, conv)
    assert_true(@kernel.hyp(@bool.mp(total, facts)).is_empty())
    let closed = @bool.ispecl(
      @list.List([s2, f2, es2]),
      specialize(thm("zlib_inflate_closed"), args),
    )
    let head = @basics.dest_imp(@kernel.concl(closed)).0
    let reached = @basics.conjuncts(head).to_array().last().unwrap()
    let stack = @simp.pure_rewrite_conv(
      ths([@lists.thm("APPEND"), @lists.thm("MAP"), @wasm.thm("v_to_e")]),
    )
    let eq = arg_rewrite(1, @equal.rand_conv(@equal.rand_conv(stack)))(reached)
    let exact = @kernel.eq_mp(@equal.sym(eq), run)
    assert_true(
      @kernel.hyp(@bool.mp(closed, with_run(facts, exact))).is_empty(),
    )
  }
  @testkit.check_axioms()
}

///|
test "kernel executions of seeded Adler and the FDICT policy" {
  @logic.load()
  let inst = witness_inst
  let fs = hol_list(functions().map(f => {
    f.native(inst,@term_syntax.print_term(@wasm.code_of_wat(role(f.name).wat)))
  }))
  let rules = MemoryRules::new(inst)
  let (scratch,_) = scratch_image(rules)
  let leaf = (bytes : Array[Int]) => Cell::chunk(tm(byte_terms(bytes)))
  let execute = (name : String, args : Array[Int], memory : Ref[Cell], status : Int) => {
    let word = (n : Int) => if n < 0 { 4294967296L + n.to_int64() } else { n.to_int64() }
    let es = args.map(n=>"Basic(EConstNum(ConstInt32(word(\{word(n)}))))")
    es.push("Basic(Call(\{role(name).index}))")
    let f = "Wframe(NIL,\{inst})"
    let cfg = tm("(Wstore(\{fs},NIL,[(Limit_t(0,NONE),(bytes : \{bs}))],NIL,NIL,NIL),\{f},\{hol_list(es)})")
    let image = () => @kernel.vsubst(@list.List([(memory.val.bytes,tm("(bytes : \{bs})"))]),cfg)
    let before = image()
    let run = @wasm.run(before,max_steps=24000,memory_step=(s,f,b,vs)=>rules.access(memory,s,f,b,vs))
    assert_true(@kernel.hyp(run).is_empty())
    let (s,t) = @pair.dest_pair(@kernel.rand(@kernel.concl(run)))
    let (f2,result) = @pair.dest_pair(t)
    assert_true(@basics.aconv(s,@pair.dest_pair(image()).0))
    if name == "adler32_update" { assert_true(@basics.aconv(s,@pair.dest_pair(before).0)) }
    assert_true(@basics.aconv(f2,tm(f)))
    assert_true(@basics.aconv(result,tm("[Basic(EConstNum(ConstInt32(word(\{word(status)}))))]")))
  }
  let abc = [65,66,67]
  let input = [222,223]+abc+[224]
  let mem = Ref::{val:rules.tree(input.map(b=>leaf([b]))[:])}
  execute("adler32_update",[-1,0,2,0],mem,0x000e000e)
  execute("adler32_update",[1,0,2,3],mem,0x018d00c7)
  let stream = [120,32,1,141,0,199,131,33,0,9,74,2,16]
  let strict = [8,60,101,49,66,66,3,6,0,0,1,140,0,198]
  for (src,dict,flag,status) in [
    (stream,abc,0,-5),
    (stream,[65,66,68],1,-6),
    (stream[:12].to_owned()+[17],abc,1,-7),
    (stream,abc,1,8),
    (strict,[65]+Array::make(256,66),1,-1),
  ] {
    let dp = 8+src.length()
    let dst = dp+dict.length()+4
    let work = dst+12
    let dirty = Array::make(8,221)
    let prefix = [le(src.length())]+src.map(b=>[b])+[le(dict.length())]+dict.map(b=>[b])+[le(8)]
    let cells = (prefix+dirty.map(b=>[b])+[le(4096),le(11),le(22)]).map(leaf)
    let memory = Ref::{val:rules.join(rules.tree(cells[:]),scratch)}
    execute("inflate_dict",[4,dst,dp,flag,work],memory,status)
    let (front,room) = memory.val.children.unwrap()
    let done = status == 8 || status == -7
    let meta = if done {le(13)+le(if status == 8 {0x094a0210} else {0x094a0211})} else {le(11)+le(22)}
    let out = if done {abc+abc+[65,66]} else {dirty}
    let want = le(src.length())+src+le(dict.length())+dict+le(8)+out+le(4096)+meta
    assert_true(@basics.aconv(@equal.rhs(@kernel.concl((rules.compute)(front.bytes))),tm(byte_terms(want))))
    if status == -5 || status == -6 {
      let mut first = room
      while first.children is Some((left,_)) { first = left }
      assert_true(@basics.aconv(@equal.rhs(@kernel.concl((rules.compute)(first.bytes))),tm(byte_terms(le(0x018d00c7)))))
    }
  }
  @testkit.check_axioms()
}

///|
test "inline Zlib framing programs and total contracts match the independent roots" {
  load()
  for name, expected in release_roots() {
    let root = thm(name)
    assert_true(@kernel.hyp(root).is_empty())
    assert_true(@kernel.frees(@kernel.concl(root)).is_empty())
    assert_true(@basics.aconv(@kernel.concl(root), expected))
  }
  @testkit.check_axioms()
}

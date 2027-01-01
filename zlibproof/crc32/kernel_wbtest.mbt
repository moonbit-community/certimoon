// The instance maps original module indices to the closure's store slots.

///|
fn witness_instance() -> String {
  let indices = []
  for f in crc32_manifest.functions {
    while indices.length() <= f.index {
      indices.push("0")
    }
    indices[f.index] = f.ordinal.to_string()
  }
  "Inst(NIL,\{hol_list(indices)},NIL,[0],NIL,NIL,NIL)"
}

///|
test "kernel execution of short init, zero length and a nonempty slice" {
  load()
  let inst = witness_instance()
  let fs = hol_list(functions().map(f => {
    f.native(inst, @term_syntax.print_term(@wasm.code_of_wat(role(f.name).wat)))
  }))
  let frame = "Wframe([\{i32("word(77)")}],\{inst})"
  let check = (name : String, args : Array[String], data : String, expected : String) => {
    let store = "Wstore(\{fs},NIL,[(Limit_t(0,NONE),\{data})],NIL,NIL,NIL)"
    let stack = args.map(n => "Basic(EConstNum(ConstInt32(word(\{n}))))")
    stack.push("Basic(Call(\{role(name).index}))")
    let cfg = tm("(\{store},\{frame},\{hol_list(stack)})")
    let run = @wasm.run(cfg, max_steps=512)
    assert_true(@kernel.hyp(run).is_empty())
    let (s2, tail) = @pair.dest_pair(@kernel.rand(@kernel.concl(run)))
    let (f2, es2) = @pair.dest_pair(tail)
    assert_true(@basics.aconv(s2, @pair.dest_pair(cfg).0))
    assert_true(@basics.aconv(f2, tm(frame)))
    assert_true(@basics.aconv(
      es2, tm("[Basic(EConstNum(ConstInt32(word(\{expected}))))]"),
    ))
  }
  check("init", ["4"], "[word(1),word(0),word(0),word(0),word(170)]", "4294967292")
  check("update", ["2147483648","0","0","0","0"], "words_bytes(crc_slices)", "2147483648")
  // Only T0[1] = 0x77073096 is read for the one-byte message FE.
  // Keep this execution tiny. Full table premises are checked separately.
  check("update", ["0","0","1","1","2"],
    "[word(55),word(254),word(0),word(0),word(0),word(0),word(150),word(48),word(7),word(119)]",
    "2282172566")
}

///|
test "release roots agree with the independently parsed ABI" {
  load()
  let roots = release_roots()
  assert_eq(roots.length(), 7)
  for name, expected in roots {
    let th = thm(name)
    assert_true(@kernel.hyp(th).is_empty())
    assert_true(@kernel.frees(@kernel.concl(th)).is_empty(), msg=name)
    assert_true(@basics.aconv(@kernel.concl(th), expected), msg=name)
  }
}

///|
/// Discharge the actual hypotheses of both totals. The complete table stays
/// symbolic, including in the examples that enter the eight-byte loop.
fn witness_layout(goal : @kernel.Term) -> @kernel.Thm raise {
  let mem = @kernel.rand(goal)
  let whole = @bool.ispec(mem, @tactics.prove(
    tm("∀ m : \{mem_type}, pts(0,SND(m),heap_of(m))"),
    rw([thm("pts"), thm("heap_of_pts_heap")]),
  ))
  let normalize = @tactics.conv_tac(@equal.repeatc(@equal.changed_conv(
    @equal.thenc(@words.word_reduce_conv, @equal.thenc(@simp.rewrite_conv(ths([
      @lists.thm("LENGTH"), @lists.thm("LENGTH_REPLICATE"), @pair.thm("SND"),
      thm("serialise_i32_length"), thm("crc_table_size"), thm("pts_nil"),
      thm("star_emp_l"), thm("star_emp_r"),
    ])), @calc_num.num_reduce_conv)),
  )))
  @tactics.prove(goal, seq([
    @tactics.mp_tac(whole),
    rw([@wasm.thm("s_mems"), @lists.thm("EL"), @lists.thm("HD"), @pair.thm("SND"),
      @pair.thm("FST"), @equal.gsym(thm("region_whole")), thm("region_cons"),
      @equal.gsym(thm("pts")), thm("pts_split")]),
    normalize,
    rw(star_rules() + [thm("star_emp_l")]),
  ]))
}

///|
fn witness_facts(h : @kernel.Term, compute : @equal.Conv) -> @kernel.Thm raise {
  if @basics.is_conj(h) {
    let (a,b) = @basics.dest_conj(h)
    @bool.conj(witness_facts(a,compute),witness_facts(b,compute))
  } else if @logic.head_name(h) == "region_image" {
    witness_layout(h)
  } else {
    let eq = compute(h)
    @bool.eqt_elim(eq) catch {
      _ => raise Failure("undischarged CRC premise " + @logic.show(@equal.rhs(@kernel.concl(eq))))
    }
  }
}

///|
test "both total theorems apply to full caller-owned layouts" {
  load()
  let inst = witness_instance()
  let fs = hol_list(functions().map(f => f.native(inst, f.code())))
  let frame = "Wframe([\{i32("word(77)")}],\{inst})"
  let table = "words_bytes(crc_slices)"
  let prefix = @simp.rewrite_rule(ths([thm("crc_table_size"), @lists.thm("APPEND_NIL")]))(
    at("crc_take_left", [table,"(NIL : \{bs})"]),
  )
  let compute = @wasm.compute_conv([
    thm("globs_ok"), thm("gvals"), @bool.conjunct1(@arith.thm("LT")),
    thm("crc_table_size"), thm("crc_table_ok"), prefix, @lists.thm("LENGTH_REPLICATE"),
  ])
  let check = (name : String, args : Array[String], memory : String) => {
    let store = "Wstore(\{fs},NIL,[(Limit_t(0,NONE),\{memory})],NIL,NIL,NIL)"
    let total = specialize(thm("crc32_"+name+"_total"),
      [fs,inst,store,frame,"0"] + args + ["pts_heap(0,NIL)","(NIL : List[Value])"])
    let facts = witness_facts(@basics.dest_imp(@kernel.concl(total)).0, compute)
    assert_true(@kernel.hyp(@bool.mp(total,facts)).is_empty())
  }
  let word = (n : Int) => as_word("word(\{n})")
  for size in [1,8193] {
    let dirty = "(REPLICATE(\{size},word(170)) : \{bs})"
    check("init", [word(4), dirty], "APPEND(serialise_i32(\{word(size)}),\{dirty})")
  }
  for size in [0, 1, 9] {
    let src = "(REPLICATE(\{size},word(254)) : \{bs})"
    check("update", [word(0),word(0),word(0),word(size),word(size),src,table],
      "APPEND(\{src},\{table})")
    check("update", [word(0),word(8192),word(0),word(size),word(0),src,table],
      "APPEND(\{table},\{src})")
  }
}

///|
fn wbtest_byte_list(bytes : Array[Int32]) -> @kernel.Term raise {
  let byte_ty = @quote.elab_type(@quote.qty("Word[8]"))
  let word_fn = @quote.elab_term(@quote.q("(word : (Num) -> Word[8])"))
  @lists.mk_list(
    @list.List(bytes.map(b => @kernel.mk_comb(word_fn, @proofutil.nat(b)))),
    byte_ty,
  )
}

///|
fn wbtest_u32(n : Int32) -> @kernel.Term raise {
  match n {
    -1 => @quote.elab_term(@quote.q("(word(4294967295) : Word[32])"))
    -3 => @quote.elab_term(@quote.q("(word(4294967293) : Word[32])"))
    -4 => @quote.elab_term(@quote.q("(word(4294967292) : Word[32])"))
    -5 => @quote.elab_term(@quote.q("(word(4294967291) : Word[32])"))
    -6 => @quote.elab_term(@quote.q("(word(4294967290) : Word[32])"))
    _ => @proofutil.word32(@proofutil.nat(n))
  }
}

///|
test "inline Zlib framing programs and total contracts match the independent roots" {
  load()
  let roots = release_roots()
  assert_eq(roots.length(), 6)
  for name, expected in roots {
    let root = thm(name)
    assert_true(@kernel.hyp(root).is_empty(), msg=name)
    assert_true(@kernel.frees(@kernel.concl(root)).is_empty(), msg=name)
    assert_true(@basics.aconv(@kernel.concl(root), expected), msg=name)
  }
  for
    (name, func) in [
      ("header", header_func),
      ("check_dict", check_dict_func),
      ("trailer", trailer_func),
    ] {
    let code_th = thm("zlib_" + name + "_source_code")
    assert_true(@kernel.hyp(code_th).is_empty(), msg=name + "_code")
    assert_true(
      @basics.aconv(@equal.rhs(@kernel.concl(code_th)), func.code_term()),
      msg=name + "_code_rhs",
    )
    let total_th = thm("zlib_" + name + "_source_total")
    let body = @basics.strip_forall(@kernel.concl(total_th)).1
    let conjs = @basics.conjuncts(body).to_array()
    assert_eq(conjs.length(), 3, msg=name + "_conjs")
    assert_eq(
      @logic.head_name(conjs[2]),
      "sl_total_g",
      msg=name + "_sl_total_g",
    )
  }
  @testkit.check_axioms()
}

///|
test "kernel executions of source header_func and check_dict_func on RFC 1950 inputs" {
  @logic.load()
  let inst = @quote.elab_term(
    @quote.q("Inst(NIL,[0,1],NIL,[0],NIL,NIL,NIL)"),
  )
  let mk_cl = (func : @wasm.WasmFunc) => {
    @proofutil.app("Func_native", [
      inst,
      func.signature_term(),
      func.locals_term(),
      func.code_term(),
    ])
  }
  let hdr_cl = mk_cl(header_func)
  let chk_cl = mk_cl(check_dict_func)
  let fs = @lists.mk_list(@list.List([hdr_cl, chk_cl]), @kernel.type_of(hdr_cl))
  let frame = @proofutil.app("Wframe", [@proofutil.value_list([]), inst])
  let einstr_ty = @quote.elab_type(@quote.qty("Einstr"))
  let mk_call = (idx : Int32, args : Array[Int32]) => {
    let items = args.map(a => {
      @proofutil.app("Basic", [
        @proofutil.app("EConstNum", [@proofutil.app("ConstInt32", [wbtest_u32(a)])]),
      ])
    })
    items.push(
      @proofutil.app("Basic", [@proofutil.app("Call", [@proofutil.nat(idx)])]),
    )
    @lists.mk_list(@list.List(items), einstr_ty)
  }
  let mk_store = (mem : @kernel.Term) => {
    let fs_v = @kernel.mk_var("fs_v", @kernel.type_of(fs))
    let mem_v = @kernel.mk_var("mem_v", @kernel.type_of(mem))
    let tmpl = @quote.elab_term(
      @quote.q("Wstore(fs_v,NIL,[(Limit_t(0,NONE),mem_v)],NIL,NIL,NIL)"),
      ctx=[fs_v, mem_v],
    )
    @kernel.vsubst(@list.List([(fs, fs_v), (mem, mem_v)]), tmpl)
  }
  let run_call = (idx : Int32, args : Array[Int32], mem_bytes : Array[Int32]) => {
    let before_store = mk_store(wbtest_byte_list(mem_bytes))
    let cfg = @pair.mk_pair((
      before_store,
      @pair.mk_pair((frame, mk_call(idx, args))),
    ))
    let run = @wasm.run(cfg)
    assert_true(@kernel.hyp(run).is_empty())
    let (s2, tail) = @pair.dest_pair(@kernel.rand(@kernel.concl(run)))
    let (f2, es2) = @pair.dest_pair(tail)
    assert_true(@basics.aconv(f2, frame))
    (s2, es2)
  }
  let expect_ret = (n : Int32) => {
    @lists.mk_list(
      @list.List([
        @proofutil.app("Basic", [
          @proofutil.app("EConstNum", [
            @proofutil.app("ConstInt32", [wbtest_u32(n)]),
          ]),
        ]),
      ]),
      einstr_ty,
    )
  }
  for
    (bytes, size, expected) in [
      ([120, 1], 4095, -4),
      ([120], 4096, -1),
      ([121, 0], 4096, -1),
      ([136, 19], 4096, -1),
      ([120, 2], 4096, -1),
      ([120, 32], 4096, -3),
      ([120, 1], 4096, 32768),
      ([8, 29], 4096, 256),
    ] {
    let (s2, es2) = run_call(0, [0, bytes.length(), size], bytes)
    assert_true(@basics.aconv(es2, expect_ret(expected)))
    assert_true(@basics.aconv(s2, mk_store(wbtest_byte_list(bytes))))
  }
  let hdr_dict = [120, 32, 1, 141, 0, 199]
  let work_init = [10, 20, 30, 40, 50, 60, 70, 80, 91, 92, 93, 94]
  let work_req = [10, 20, 30, 40, 50, 60, 70, 80, 199, 0, 141, 1]
  for
    (has_dict, got, expected, want_work) in [
      (0, 0, -5, work_req),
      (1, 0x018d00c8, -6, work_req),
      (1, 0x018d00c7, 32768, work_init),
    ] {
    let (s2, es2) = run_call(
      1,
      [0, 6, has_dict, got],
      hdr_dict + work_init,
    )
    assert_true(@basics.aconv(es2, expect_ret(expected)))
    assert_true(
      @basics.aconv(s2, mk_store(wbtest_byte_list(hdr_dict + want_work))),
    )
  }
  @testkit.check_axioms()
}

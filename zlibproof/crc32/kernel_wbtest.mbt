///|
fn wbtest_byte_list(bytes : Array[Int]) -> @kernel.Term raise {
  let byte_ty = @quote.elab_type(@quote.qty("Word[8]"))
  let word_fn = @quote.elab_term(@quote.q("(word : (Num) -> Word[8])"))
  @lists.mk_list(
    @list.List(bytes.map(b => @kernel.mk_comb(word_fn, @proofutil.nat(b)))),
    byte_ty,
  )
}

///|
fn wbtest_u32(n : UInt) -> @kernel.Term raise {
  @proofutil.word32(@nums.mk_small_numeral(n.to_int64()))
}

///|
test "inline CRC-32 programs and total contracts match the independent roots" {
  load()
  let roots = release_roots()
  assert_eq(roots.length(), 4)
  for name, expected in roots {
    let root = thm(name)
    assert_true(@kernel.hyp(root).is_empty(), msg=name)
    assert_true(@kernel.frees(@kernel.concl(root)).is_empty(), msg=name)
    assert_true(@basics.aconv(@kernel.concl(root), expected), msg=name)
  }
  for
    (name, func) in [
      ("init_table", crc32_init_table_raw_func),
      ("update", crc32_update_raw_func),
    ] {
    let code_th = thm("crc32_" + name + "_source_code")
    assert_true(@kernel.hyp(code_th).is_empty(), msg=name + "_code")
    assert_true(
      @basics.aconv(@equal.rhs(@kernel.concl(code_th)), func.code_term()),
      msg=name + "_code_rhs",
    )
    let total_th = thm("crc32_" + name + "_source_total")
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
test "kernel execution of source short init, zero length and a nonempty slice" {
  load()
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
  let init_cl = mk_cl(crc32_init_table_raw_func)
  let upd_cl = mk_cl(crc32_update_raw_func)
  let fs = @lists.mk_list(
    @list.List([init_cl, upd_cl]),
    @kernel.type_of(init_cl),
  )
  let frame = @proofutil.app(
    "Wframe",
    [@proofutil.values_term([wbtest_u32(77U)]), inst],
  )
  let einstr_ty = @quote.elab_type(@quote.qty("Einstr"))
  let mk_call = (idx : Int, args : Array[UInt]) => {
    let items = args.map(a => {
      @proofutil.app("Basic", [
        @proofutil.app(
          "EConstNum",
          [@proofutil.app("ConstInt32", [wbtest_u32(a)])],
        ),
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
  let check = (idx : Int, args : Array[UInt], mem : @kernel.Term, expected : UInt) => {
    let store = mk_store(mem)
    let cfg = @pair.mk_pair((store, @pair.mk_pair((frame, mk_call(idx, args)))))
    let run = @wasm.run(cfg, max_steps=512)
    assert_true(@kernel.hyp(run).is_empty())
    let (s2, tail) = @pair.dest_pair(@kernel.rand(@kernel.concl(run)))
    let (f2, es2) = @pair.dest_pair(tail)
    assert_true(@basics.aconv(s2, store))
    assert_true(@basics.aconv(f2, frame))
    let expect_es = @lists.mk_list(
      @list.List([
        @proofutil.app("Basic", [
          @proofutil.app(
            "EConstNum",
            [@proofutil.app("ConstInt32", [wbtest_u32(expected)])],
          ),
        ]),
      ]),
      einstr_ty,
    )
    assert_true(@basics.aconv(es2, expect_es))
  }
  // Short buffer (< 8192 bytes) returns -4 (4294967292) untouched.
  check(0, [0U, 1U], wbtest_byte_list([170]), 4294967292U)
  // Zero-length slice returns the incoming public CRC unchanged.
  check(
    1,
    [2147483648U, 0U, 0U, 0U, 0U],
    @quote.elab_term(@quote.q("words_bytes(crc_slices)")),
    2147483648U,
  )
  // Only T0[1] = 0x77073096 is read for the one-byte message 0xFE.
  check(
    1,
    [0U, 0U, 1U, 1U, 2U],
    wbtest_byte_list([55, 254, 0, 0, 0, 0, 150, 48, 7, 119]),
    2282172566U,
  )
  @testkit.check_axioms()
}

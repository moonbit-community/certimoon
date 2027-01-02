// Concrete kernel executions of the `#hol.wat` source inline-WAT raw DEFLATE
// `inflate_raw_func` and `publish_func` kernels against WasmCert's semantics.

///|
test "kernel executions of source inflate_raw_func and publish_func with subranges, preset dictionaries and window limits" {
  @logic.load()
  let inst_tm = @quote.elab_term(
    @quote.q("Inst(NIL,[0,1],NIL,[0],NIL,NIL,NIL)"),
  )
  let raw_cl = @proofutil.app("Func_native", [
    inst_tm,
    inflate_raw_func.signature_term(),
    inflate_raw_func.locals_term(),
    inflate_raw_func.code_term(),
  ])
  let pub_cl = @proofutil.app("Func_native", [
    inst_tm,
    publish_func.signature_term(),
    publish_func.locals_term(),
    publish_func.code_term(),
  ])
  let fs = @lists.mk_list(@list.List([raw_cl, pub_cl]), @kernel.type_of(raw_cl))
  let frame = @proofutil.app("Wframe", [@proofutil.value_list([]), inst_tm])
  let rules = @witness.MemoryRules::new("Inst(NIL,[0,1],NIL,[0],NIL,NIL,NIL)")
  let (scratch, _) = @witness.scratch_image(rules)
  let le = @witness.le
  let leaf = (bytes : Array[Int32]) => {
    @witness.Cell::chunk(tm(@witness.byte_terms(bytes)))
  }
  for
    (src, start_off, end_off, cap, window, nw, status, out, used, seed) in [
      (
        [120, 121, 122, 115, 4, 2, 0, 99, 99],
        3,
        7,
        4,
        32768,
        4096,
        4,
        [65, 65, 65, 65],
        7,
        [],
      ),
      (
        [120, 121, 122, 115, 4, 2, 0, 99, 99],
        3,
        6,
        4,
        32768,
        4096,
        -1,
        [65, 65, 65, 65],
        0,
        [],
      ),
      (
        [120, 121, 122, 115, 4, 2, 0, 99, 99],
        3,
        7,
        3,
        32768,
        4096,
        -2,
        [65],
        0,
        [],
      ),
      ([120, 121, 122, 115, 4, 2, 0, 99, 99], 3, 7, 4, 0, 4096, -1, [65], 0, []),
      (
        [120, 121, 122, 115, 4, 2, 0, 99, 99],
        3,
        7,
        4,
        32768,
        4095,
        -4,
        [],
        0,
        [],
      ),
      // Stored block of 3 bytes.
      (
        [1, 3, 0, 252, 255, 65, 66, 67, 0, 0],
        0,
        10,
        4,
        32768,
        4096,
        3,
        [65, 66, 67],
        8,
        [],
      ),
      // Fixed length 8, distance 3 across preset dictionary boundary.
      (
        [131, 33, 0],
        0,
        3,
        8,
        32768,
        4096,
        8,
        [65, 66, 67, 65, 66, 67, 65, 66],
        3,
        [65, 66, 67],
      ),
      ([131, 33, 0], 0, 3, 8, 32768, 4096, -1, [], 0, [66, 67]),
    ] {
    let dst_base = src.length()
    let dst_off = 2
    let dst_total = dst_off + cap + 2
    let dp = dst_base + dst_total
    let work = dp + seed.length()
    let dirty = Array::make(dst_total, 46)
    let full = nw >= 4096
    let head = src.map(b => [b]) +
      dirty.map(b => [b]) +
      seed.map(b => [b]) +
      (if full { [le(11), le(22)] } else { [] })
    let prefix = rules.tree(head.map(leaf)[:])
    let memory = Ref::{
      val: rules.join(prefix, if full { scratch } else { leaf([170]) }),
    }
    let call_raw = [
      0,
      start_off,
      end_off,
      dst_base,
      dst_off,
      cap,
      dp,
      seed.length(),
      window,
      work,
      nw,
    ].map(n => "Basic(EConstNum(ConstInt32(word(\{n}))))")
    call_raw.push("Basic(Call(0))")
    let mk_cfg = (es_str : String) => {
      let base = tm(
        "(Wstore((fs_slot : List[Cl]),NIL,[(Limit_t(0,NONE),(bytes : \{bs}))],NIL,NIL,NIL),(fr_slot : Wframe),\{es_str})",
      )
      @kernel.vsubst(
        @list.List([
          (fs, tm("(fs_slot : List[Cl])")),
          (frame, tm("(fr_slot : Wframe)")),
          (memory.val.bytes, tm("(bytes : \{bs})")),
        ]),
        base,
      )
    }
    let run = @wasm.run(mk_cfg(hol_list(call_raw)), max_steps=12000, memory_step=(
      s,
      f,
      b,
      vals,
    ) => rules.access(memory, s, f, b, vals))
    assert_true(@kernel.hyp(run).is_empty())
    let (_, tail) = @pair.dest_pair(@kernel.rand(@kernel.concl(run)))
    let (_, es2) = @pair.dest_pair(tail)
    let expected = if status < 0 {
      4294967296L + status.to_int64()
    } else {
      status.to_int64()
    }
    assert_true(
      @basics.aconv(
        es2,
        tm("[Basic(EConstNum(ConstInt32(word(\{expected}))))]"),
      ),
    )
    if status >= 0 {
      let call_pub = [work, status].map(n => {
        "Basic(EConstNum(ConstInt32(word(\{n}))))"
      })
      call_pub.push("Basic(Call(1))")
      let pub_run = @wasm.run(mk_cfg(hol_list(call_pub)), max_steps=100, memory_step=(
        s,
        f,
        b,
        vals,
      ) => rules.access(memory, s, f, b, vals))
      assert_true(@kernel.hyp(pub_run).is_empty())
      let (_, pub_tail) = @pair.dest_pair(@kernel.rand(@kernel.concl(pub_run)))
      let (_, pub_es) = @pair.dest_pair(pub_tail)
      assert_true(
        @basics.aconv(
          pub_es,
          tm("[Basic(EConstNum(ConstInt32(word(\{expected}))))]"),
        ),
      )
    }
    let meta = if full {
      le(if status >= 0 { used } else { 11 }) + le(22)
    } else {
      []
    }
    let expected_dst = [46, 46] +
      out +
      Array::make(cap - out.length(), 46) +
      [46, 46]
    let want = src + expected_dst + seed + meta
    let front = memory.val.children.unwrap().0
    assert_true(
      @basics.aconv(
        @equal.rhs(@kernel.concl((rules.compute)(front.bytes))),
        tm(@witness.byte_terms(want)),
      ),
    )
  }
  @testkit.check_axioms()
}

///|
fn le(n : Int32) -> Array[Int32] {
  [n & 255, (n >> 8) & 255, (n >> 16) & 255, (n >> 24) & 255]
}

///|
fn byte_terms(bytes : Array[Int32]) -> String {
  "(" + hol_list(bytes.map(n => "word(\{n})")) + " : " + bs + ")"
}

///|
/// Prove the antecedent as a conjunction with precisely its original
/// association. Its reduce_trans conjunct comes from kernel execution.
fn discharge(
  h : @kernel.Term,
  run : @kernel.Thm,
  conv : @equal.Conv,
) -> @kernel.Thm raise {
  if @basics.is_conj(h) {
    let (a, b) = @basics.dest_conj(h)
    return @bool.conj(discharge(a, run, conv), discharge(b, run, conv))
  }
  if @logic.head_name(h) == "reduce_trans" {
    let cfg = @simp.rewrite_conv(
      ths([@lists.thm("APPEND"), @lists.thm("MAP"), @wasm.thm("v_to_e")]),
    )(h)
    return @kernel.eq_mp(@equal.sym(cfg), run)
  }
  let eq = conv(h)
  @bool.eqt_elim(eq) catch {
    _ =>
      raise Failure(
        "undischarged zlib premise: " + @logic.show(@kernel.concl(eq)),
      )
  }
}

///|
test "closed and total theorems apply on concrete success and errors" {
  load()
  let inst = "Inst(NIL,[0,1,2,3,4],NIL,[0],NIL,NIL,NIL)"
  let bodies = [
    zlib_func_0_wat, zlib_func_1_wat, zlib_func_2_wat, zlib_func_3_wat, zlib_func_4_wat,
  ]
  let fs = hol_list(
    functions().mapi((i, f) => {
      f.native(inst, @term_syntax.print_term(@wasm.code_of_wat(bodies[i])))
    }),
  )
  let f = "Wframe([\{i32("word(77)")}],\{inst})"
  let store = (bytes : Array[Int32]) => {
    "Wstore(\{fs},NIL,[(Limit_t(0,NONE),\{byte_terms(bytes)})],NIL,NIL,NIL)"
  }
  let conv = @wasm.compute_conv(
    [
      thm("globs_ok"),
      thm("gvals"),
      thm("zlib_image"),
      @bool.conjunct1(@arith.thm("LT")),
    ] +
    @logic.program_defs(),
  )
  let word = (n : Int32) => as_word("word(\{n})")
  let abc = [65, 66, 67]
  let prefix = [120, 1, 1, 3, 0, 252, 255]
  let stream = prefix + abc + [1, 141, 0, 199]
  let empty = [120, 1, 1, 0, 0, 255, 255, 0, 0, 0, 1]
  let multi = [
    120, 1, 0, 1, 0, 254, 255, 65, 1, 2, 0, 253, 255, 66, 67, 1, 141, 0, 199,
  ]
  let fixed = [120, 156, 115, 4, 2, 0, 2, 142, 1, 5]
  let mixed = [120, 156, 0, 1, 0, 254, 255, 65, 3, 2, 0, 2, 142, 1, 5]
  let meta = le(0x01234567) + le(0x76543210)
  let tail = le(0x33333333) + le(0x77777777)
  // Expected bytes include untouched destination tails, reference counts,
  // the initial scratch words, and all reserved workspace bytes.
  for
    (src, cap, nw, expected, copied, tag) in [
      (empty, 0, 16, "0", [], 1),
      ([120, 156, 3, 0, 0, 0, 0, 1], 0, 16, "0", [], 1),
      ([120, 156, 115, 4, 0, 0, 66, 0, 66], 1, 16, "1", [65], 0x00420042),
      (fixed, 4, 16, "4", [65, 65, 65, 65], 0x028e0105),
      (fixed, 3, 16, "4294967294", [65], 0),
      ([120, 156, 3, 2, 0, 0, 0, 0, 1], 0, 16, "4294967295", [], 0),
      (mixed, 4, 16, "4", [65, 65, 65, 65], 0x028e0105),
      (stream, 3, 16, "3", abc, 0x018d00c7),
      (multi, 4, 16, "3", abc, 0x018d00c7),
      (stream, 2, 16, "4294967294", [], 0),
      (multi, 2, 16, "4294967294", [65], 0),
      ([120, 32], 0, 16, "4294967293", [], 0),
      (stream, 3, 15, "4294967292", [], 0),
      ([120, 1, 1, 3, 0, 253, 255] + abc, 2, 16, "4294967295", [], 0),
      (prefix + [65, 66], 2, 16, "4294967295", [], 0),
      (prefix + abc + [1, 141, 0, 198], 3, 16, "4294967295", abc, 0x018d00c6),
      ([120, 1, 3], 0, 16, "4294967295", [], 0),
      ([120, 1, 5], 0, 16, "4294967295", [], 0),
      ([120, 1, 7], 0, 16, "4294967295", [], 0),
    ] {
    let ni = src.length()
    let dst = 8 + ni + 8
    let work = dst + cap + 8
    let out = Array::make(cap, 221)
    let start = le(11) + le(ni) + src + le(22) + le(cap)
    let middle = le(33) + le(nw)
    let s = store(start + out + middle + meta + tail)
    let expected_meta = if tag == 0 { meta } else { le(ni) + le(tag) }
    let s2 = store(
      start +
      copied +
      out[copied.length():].to_owned() +
      middle +
      expected_meta +
      tail,
    )
    let es = "[Basic(EConstNum(ConstInt32(word(8)))),Basic(EConstNum(ConstInt32(word(\{dst})))),Basic(EConstNum(ConstInt32(word(\{work})))),Basic(Call(\{zlib_export_index}))]"
    let run = @wasm.run(tm("(\{s},\{f},\{es})"))
    assert_true(@kernel.hyp(run).is_empty())
    let es2 = "[Basic(EConstNum(ConstInt32(word(\{expected}))))]"
    assert_true(
      @basics.aconv(@kernel.rand(@kernel.concl(run)), tm("(\{s2},\{f},\{es2})")),
      msg="src=\{src.length()} bytes, cap=\{cap} work=\{nw}",
    )
    let framed = [
      le(11),
      le(22),
      le(33),
      if nw < 16 {
        meta + tail
      } else {
        tail
      },
    ]
    let inputs = [fs, inst, s, f, "0"] +
      [8, dst, work, nw].map(word) +
      [byte_terms(src), byte_terms(out), word(0x01234567), word(0x76543210)] +
      framed.map(byte_terms) +
      ["(NIL : List[Value])"]
    let total = specialize(thm("zlib_inflate_total"), inputs)
    let total_run = @bool.mp(
      total,
      discharge(@basics.dest_imp(@kernel.concl(total)).0, run, conv),
    )
    assert_true(@kernel.hyp(total_run).is_empty())
    let closed = specialize(thm("zlib_inflate_closed"), inputs + [s2, f, es2])
    let derived = @bool.mp(
      closed,
      discharge(@basics.dest_imp(@kernel.concl(closed)).0, run, conv),
    )
    assert_true(@kernel.hyp(derived).is_empty())
  }
  @testkit.check_axioms()
}

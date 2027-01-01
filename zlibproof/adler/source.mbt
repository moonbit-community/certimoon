///|
fn prove_source() -> Unit raise {
  let code = adler32_update_func.code_term()
  let named = @logic.program_term(
    "adler_source_code",
    code,
    doc="Inline adler32_update from zlib.wasm/raw/adler32/adler.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
  )
  let env = module_env()
  let inst = env[3]
  let sig = adler32_update_func.signature_term()
  let locals = adler32_update_func.locals_term()
  define_body(
    "adler_source_native",
    [inst],
    app("Func_native", [inst, sig, locals, named]),
  )
  let zeros = lemma_term(
    "adler_source_zeros",
    mk_eq(app("n_zeros", [locals]), app("SOME", [update_zeros()])),
    @proofutil.zeros_tac(),
  )
  let proof = prove_update_loops(Source, code)
  let total = @logic.total_g(proof.safe, proof.term)
  let (pred, _) = update_predicates()
  let no_calls = @basics.list_mk_abs(
    @list.List([
      num_var("addr"),
      @kernel.mk_var("P", @kernel.type_of(pred)),
      @kernel.mk_var("Q", @kernel.type_of(pred)),
    ]),
    elab_term(q("false")),
  )
  let args = value_var("args")
  let (pre, post) = update_body(args)
  let n = num_var("n")
  let rest = env[1:].to_owned()
  let empty = @tactics.prove(
    all([n], app("specs_ok", [n, no_calls] + rest)),
    rw([thm("specs_ok")]),
  )
  let specialized = @kernel.inst_rule(
    @list.List([(no_calls, env[0]), (post, assertion("rp"))]),
    total,
  )
  let closed = @bool.prove_hyp(empty, specialized)
  // Unfold the *complete* imported program in the desired triple. EQ_MP
  // checks every instruction reconstructed by the loop and sequence rules,
  // including the loop types and any code around the split points.
  let labels = @lists.mk_list(@list.List([post]), @kernel.type_of(post))
  let goal = app(
    "sl_total_g",
    [no_calls] +
    rest +
    [post, pre, named, post, labels, @kernel.rand(@kernel.concl(closed))],
  )
  let unfold = @simp.pure_once_rewrite_conv(ths([thm("adler_source_code")]))
  let named_total = @kernel.eq_mp(@equal.sym(unfold(goal)), closed)
  let body = @equal.conv_rule(beta(), named_total)
  let root = @bool.genl(
    @list.List(rest + adler_vars() + [args]),
    @bool.conj(thm("adler_source_native"), @bool.conj(zeros, body)),
  )
  guard @kernel.hyp(root).is_empty() &&
    @kernel.frees(@kernel.concl(root)).is_empty() else {
    raise Failure("open Adler source theorem")
  }
  @logic.record(
    "adler_source_total",
    root,
    kind="theorem",
    doc="The four i32 arguments are the seed, base pointer, offset and byte count. With the indicated slice in memory, the body preserves the slice and frame and returns the lifted seeded checksum. Each outer iteration costs at most 166190 reductions.",
  )
  prove_expected_source()
}

///|
fn prove_expected_source() -> Unit raise {
  let code = expected_func.code_term()
  let named = @logic.program_term(
    "adler_expected_source_code",
    code,
    doc="Inline expected from zlib.wasm/raw/adler32/adler.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
  )
  let env = module_env()
  let inst = env[3]
  let sig = expected_func.signature_term()
  let locals = expected_func.locals_term()
  define_body(
    "adler_expected_source_native",
    [inst],
    app("Func_native", [inst, sig, locals, named]),
  )
  let zeros_val = value_list([])
  let zeros = lemma_term(
    "adler_expected_source_zeros",
    mk_eq(app("n_zeros", [locals]), app("SOME", [zeros_val])),
    @proofutil.zeros_tac(),
  )
  let work = word_var("work")
  let tag = word_var("tag")
  let fp = frame_var()
  let args = value_var("args")
  let ctx = [work, tag, fp, args]
  let pre = elab_term(
    q(
      (
        #|(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) =>
        #|(ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|  vs == NIL && lc == APPEND(args,(NIL : List[Value])) &&
        #|  args == [V_num(ConstInt32(work))] &&
        #|  star(pts(val(work)+4,serialise_i32(tag)),fp(gs,ms),h)
      ),
    ),
    ctx~,
  )
  let post = elab_term(
    q(
      (
        #|(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) =>
        #|(ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|  vs == [V_num(ConstInt32(tag))] &&
        #|  star(pts(val(work)+4,serialise_i32(tag)),fp(gs,ms),h)
      ),
    ),
    ctx~,
  )
  let rp = assertion("rp")
  let labels = @lists.mk_list(@list.List([post]), @kernel.type_of(post))
  let safe_goal = all(
    env + [rp, work, tag, fp, args],
    app("sl_triple_g", env + [rp, pre, code, post, labels]),
  )
  let safe = @bool.spec_all(
    @logic.sym_prove_term(
      "adler_expected_source_body",
      safe_goal,
      [],
      [],
      rws=[@lists.thm("APPEND")] + star_rules(),
      kind="lemma",
    ),
  )
  let n = num_var("n")
  let ok_hyp = @kernel.assume_rule(all([n], app("specs_ok", [n] + env)))
  let term = @logic.term_of_bound(ok_hyp, safe)
  let total = @logic.total_g(safe, term)
  let (pred, _) = update_predicates()
  let no_calls = @basics.list_mk_abs(
    @list.List([
      num_var("addr"),
      @kernel.mk_var("P", @kernel.type_of(pred)),
      @kernel.mk_var("Q", @kernel.type_of(pred)),
    ]),
    elab_term(q("false")),
  )
  let rest = env[1:].to_owned()
  let empty = @tactics.prove(
    all([n], app("specs_ok", [n, no_calls] + rest)),
    rw([thm("specs_ok")]),
  )
  let specialized = @kernel.inst_rule(
    @list.List([(no_calls, env[0]), (post, rp)]),
    total,
  )
  let closed = @bool.prove_hyp(empty, specialized)
  let goal = app(
    "sl_total_g",
    [no_calls] +
    rest +
    [post, pre, named, post, labels, @kernel.rand(@kernel.concl(closed))],
  )
  let unfold = @simp.pure_once_rewrite_conv(
    ths([thm("adler_expected_source_code")]),
  )
  let named_total = @kernel.eq_mp(@equal.sym(unfold(goal)), closed)
  let body = @equal.conv_rule(beta(), named_total)
  let root = @bool.genl(
    @list.List(rest + [work, tag, fp, args]),
    @bool.conj(thm("adler_expected_source_native"), @bool.conj(zeros, body)),
  )
  guard @kernel.hyp(root).is_empty() &&
    @kernel.frees(@kernel.concl(root)).is_empty() else {
    raise Failure("open Adler expected source theorem")
  }
  @logic.record(
    "adler_expected_source_total",
    root,
    kind="theorem",
    doc="The single i32 argument is the workspace pointer. Reading the expected Adler-32 metadata slot at work+4 terminates in 2 steps, preserves the cell and frame, and returns the stored checksum word.",
  )
}

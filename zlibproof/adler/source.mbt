///|
fn source_types(types : Array[String]) -> Term raise {
  let items = types.map(t => {
    match t {
      "i32" => elab_term(q("T_num(T_i32)"))
      "v128" => elab_term(q("T_vec(T_v128)"))
      _ => raise Failure("unsupported Adler value type " + t)
    }
  })
  @lists.mk_list(@list.List(items), elab_type(qty("Valtype")))
}

///|
fn prove_source() -> Unit raise {
  let code = @wasm.code_of_wat(source_wat)
  let named = @logic.program_term(
    "adler_source_code",
    code,
    doc="Inline adler32_update from zlib.wasm/raw/adler32/adler.wasm.mbt, normalized by tools/inline_wat.py.",
  )
  let env = module_env()
  let inst = env[3]
  let sig = app("Tf", [
    source_types(source_params),
    source_types(source_results),
  ])
  let locals = source_types(source_locals)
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
}

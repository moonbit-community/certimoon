// Total-correctness proofs for the 7 `#hol.wat` source inline-WAT kernels in
// `zlib.wasm/raw/stream_encode/memory.wasm.mbt`:
// `address`, `read`, `write`, `write_be`, `clear`, `copy`, and `write16`.
//
// Built directly from the lifted `@wasm.WasmFunc` values using typed
// `@kernel.Term`s and compile-time `@quote` elaboration (zero `code_of_wat`
// and zero `parse_term`), reusing the existing separation-logic memory lemmas
// of `streamencodeproof`.

///|
fn src_num_var(name : String) -> @kernel.Term raise {
  @kernel.mk_var(name, @quote.elab_type(@quote.qty("Num")))
}

///|
fn src_word_var(name : String) -> @kernel.Term raise {
  @kernel.mk_var(name, @quote.elab_type(@quote.qty("Word[32]")))
}

///|
fn src_bytes_var(name : String) -> @kernel.Term raise {
  @kernel.mk_var(name, @quote.elab_type(@quote.qty("List[Word[8]]")))
}

///|
fn src_value_var(name : String) -> @kernel.Term raise {
  @kernel.mk_var(name, @quote.elab_type(@quote.qty("List[Value]")))
}

///|
fn src_frame_var() -> @kernel.Term raise {
  @kernel.mk_var(
    "fp",
    @quote.elab_type(
      @quote.qty("(List[Value], Num, (Num) -> Option[Word[8]]) -> Bool"),
    ),
  )
}

///|
priv struct SrcStateVars {
  vs : @kernel.Term
  lc : @kernel.Term
  gs : @kernel.Term
  ms : @kernel.Term
  h : @kernel.Term
}

///|
fn src_state_vars() -> SrcStateVars raise {
  {
    vs: src_value_var("vs"),
    lc: src_value_var("lc"),
    gs: src_value_var("gs"),
    ms: src_num_var("ms"),
    h: @kernel.mk_var(
      "h",
      @quote.elab_type(@quote.qty("(Num) -> Option[Word[8]]")),
    ),
  }
}

///|
fn SrcStateVars::args(self : SrcStateVars) -> Array[@kernel.Term] {
  [self.vs, self.lc, self.gs, self.ms, self.h]
}

///|
fn SrcStateVars::bind(
  self : SrcStateVars,
  body : @kernel.Term,
) -> @kernel.Term raise {
  @basics.list_mk_abs(@list.List(self.args()), body)
}

///|
fn src_module_env() -> Array[@kernel.Term] raise {
  let mut ty = @kernel.get_const_type("sl_triple_g")
  let vars = []
  for name in ["G", "fs", "tabs", "inst"] {
    let (arg, rest) = @basics.dest_fun_ty(ty)
    vars.push(@kernel.mk_var(name, arg))
    ty = rest
  }
  vars
}

///|
fn src_assertion(name : String) -> @kernel.Term raise {
  let (ty, _) = @basics.dest_fun_ty(
    @kernel.type_of(@proofutil.app("sl_triple_g", src_module_env())),
  )
  @kernel.mk_var(name, ty)
}

///|
fn src_all(
  vars : Array[@kernel.Term],
  body : @kernel.Term,
) -> @kernel.Term raise {
  @bool.list_mk_forall(@list.List(vars), body)
}

///|
#callsite(autofill(loc))
fn src_define_body(
  name : String,
  args : Array[@kernel.Term],
  rhs : @kernel.Term,
  loc~ : SourceLoc,
) -> Unit raise {
  let ty = args.rev_fold(init=@kernel.type_of(rhs), (t, v) => {
    @basics.mk_fun_ty(@kernel.type_of(v), t)
  })
  let lhs = @basics.list_mk_comb(@kernel.mk_var(name, ty), @list.List(args))
  @logic.def_term(name, @basics.mk_eq(lhs, rhs), loc~)
}

///|
fn src_ok_specs() -> @kernel.Thm raise {
  let n = src_num_var("n")
  @kernel.assume_rule(
    src_all([n], @proofutil.app("specs_ok", [n] + src_module_env())),
  )
}

///|
fn prove_source_kernel(
  prefix : String,
  func : @wasm.WasmFunc,
  domain_vars : Array[@kernel.Term],
  args : @kernel.Term,
  pre : @kernel.Term,
  post : @kernel.Term,
  vcs~ : Array[@tactics.Tactic] = [],
  rules~ : Array[String] = @logic.step_rules,
  rws~ : Array[@kernel.Thm] = [],
  code_doc~ : String,
  total_doc~ : String,
) -> Unit raise {
  let code = func.code_term()
  let named = @logic.program_term(prefix + "_code", code, doc=code_doc)
  let env = src_module_env()
  let inst = env[3]
  let sig = func.signature_term()
  let locals = func.locals_term()
  src_define_body(
    prefix + "_native",
    [inst],
    @proofutil.app("Func_native", [inst, sig, locals, named]),
  )
  let zeros_tm = @proofutil.value_list([])
  let zeros = @logic.lemma_term(
    prefix + "_zeros",
    @basics.mk_eq(
      @proofutil.app("n_zeros", [locals]),
      @proofutil.app("SOME", [zeros_tm]),
    ),
    zeros_tac(),
  )
  let rp = src_assertion("rp")
  let ls = @lists.mk_list(@list.List([rp]), @kernel.type_of(rp))
  let safe_goal = src_all(
    env + [rp] + domain_vars + [args],
    @proofutil.app("sl_triple_g", env + [rp, pre, code, post, ls]),
  )
  let safe_all = @logic.sym_prove_local(
    prefix + "_body",
    safe_goal,
    [],
    vcs,
    rules~,
    rws=[@lists.thm("APPEND_NIL"), @class.thm("ETA_AX")] +
      @proofutil.star_rules() +
      rws,
  )
  let safe = @bool.specl(
    @list.List(env + [rp] + domain_vars + [args]),
    safe_all,
  )
  let ok_hyp = src_ok_specs()
  let term = @logic.term_of_bound(ok_hyp, safe)
  let total = @logic.total_g(safe, term)
  let fprop_ty = @quote.elab_type(
    @quote.qty(
      "(List[Value], List[Value], Num, (Num) -> Option[Word[8]]) -> Bool",
    ),
  )
  let no_calls = @basics.list_mk_abs(
    @list.List([
      src_num_var("addr"),
      @kernel.mk_var("P", fprop_ty),
      @kernel.mk_var("Q", fprop_ty),
    ]),
    @quote.elab_term(@quote.q("false")),
  )
  let n = src_num_var("n")
  let rest = env[1:].to_owned()
  let empty = @tactics.prove(
    src_all([n], @proofutil.app("specs_ok", [n, no_calls] + rest)),
    rw([thm("specs_ok")]),
  )
  let specialized = @kernel.inst_rule(
    @list.List([(no_calls, env[0]), (post, rp)]),
    total,
  )
  let closed = @bool.prove_hyp(empty, specialized)
  let labels_post = @lists.mk_list(@list.List([post]), @kernel.type_of(post))
  let goal = @proofutil.app(
    "sl_total_g",
    [no_calls] +
    rest +
    [post, pre, named, post, labels_post, @kernel.rand(@kernel.concl(closed))],
  )
  let unfold = @simp.pure_once_rewrite_conv(ths([thm(prefix + "_code")]))
  let named_total = @kernel.eq_mp(@equal.sym(unfold(goal)), closed)
  let body = @equal.conv_rule(se_beta(), named_total)
  let root = @bool.genl(
    @list.List(rest + domain_vars + [args]),
    @bool.conj(thm(prefix + "_native"), @bool.conj(zeros, body)),
  )
  guard @kernel.hyp(root).is_empty() &&
    @kernel.frees(@kernel.concl(root)).is_empty() else {
    raise Failure("open stream_encode source theorem: " + prefix)
  }
  @logic.record(prefix + "_total", root, kind="theorem", doc=total_doc)
}

///|
fn prove_sources() -> Unit raise {
  // Alignment-polymorphic 16-bit little-endian store rule for natural WAT alignment.
  let k_var = src_word_var("k")
  let nil_bs = @lists.mk_list(
    @list.List([]),
    @quote.elab_type(@quote.qty("Word[8]")),
  )
  let st16 = @proofutil.at_term(
    "enc_store16_split",
    [
      src_value_var("v"),
      src_value_var("l"),
      @proofutil.app("val", [k_var]),
      nil_bs,
      src_bytes_var("old"),
      nil_bs,
      src_frame_var(),
      k_var,
      src_num_var("al"),
      @proofutil.nat(0),
      src_word_var("x"),
    ],
  )
  let reduce16 = @simp.rewrite_rule(
    ths([
      @lists.thm("APPEND"),
      @lists.thm("APPEND_NIL"),
      @lists.thm("LENGTH"),
      @arith.thm("ADD_CLAUSES"),
    ]),
  )
  @logic.record("se_source_store16", @bool.gen_all(reduce16(st16)))

  // Four consecutive byte updates overwrite any 4-byte slice with store_be32(val(x)).
  let old_be = src_bytes_var("old")
  let x_be = src_word_var("x")
  let pack_eq = @bool.ispec(old_be, thm("crc_pack_four"))
  let len_hyp = @basics.dest_imp(@kernel.concl(pack_eq)).0
  let pack = @bool.undisch(pack_eq)
  let sum_inst = @kernel.inst_rule(
    @list.List([
      (@proofutil.app("deserialise_i32", [old_be]), src_word_var("oldsum")),
      (x_be, src_word_var("x")),
    ]),
    @bool.spec_all(thm("se_sum_four")),
  )
  let be32_four = @bool.genl(
    @list.List([old_be, x_be]),
    @bool.disch(len_hyp, @equal.subs(ths([pack]), sum_inst)),
  )
  @logic.record("se_be32_four", be32_four)

  let s = src_state_vars()
  let args = src_value_var("args")
  let fp = src_frame_var()

  // 1. `address`
  {
    let p = src_word_var("p")
    let ctx = s.args() + [p, fp, args]
    let pre = s.bind(
      @quote.elab_term(
        @quote.q(
          (
            #|vs == NIL && lc == APPEND(args,(NIL : List[Value])) &&
            #|args == [V_num(ConstInt32(p))] &&
            #|fp(gs,ms,h)
          ),
        ),
        ctx~,
      ),
    )
    let post = s.bind(
      @quote.elab_term(
        @quote.q(
          (
            #|vs == [V_num(ConstInt32(p))] &&
            #|fp(gs,ms,h)
          ),
        ),
        ctx~,
      ),
    )
    prove_source_kernel(
      "se_address_source",
      address_func,
      [p, fp],
      args,
      pre,
      post,
      code_doc="Inline address from zlib.wasm/raw/stream_encode/memory.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
      total_doc="Inline WAT address returns the borrowed FixedArray[Byte] payload base pointer in 1 reduction while preserving the frame.",
    )
  }

  // 2. `read`
  {
    let p = src_word_var("p")
    let j = src_word_var("j")
    let old = src_word_var("old")
    let ctx = s.args() + [p, j, old, fp, args]
    let pre = s.bind(
      @quote.elab_term(
        @quote.q(
          (
            #|vs == NIL && lc == APPEND(args,(NIL : List[Value])) &&
            #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(j))] &&
            #|star(pts(val(word_add(p,j)),serialise_i32(old)),fp(gs,ms),h)
          ),
        ),
        ctx~,
      ),
    )
    let post = s.bind(
      @quote.elab_term(
        @quote.q(
          (
            #|vs == [V_num(ConstInt32(old))] &&
            #|star(pts(val(word_add(p,j)),serialise_i32(old)),fp(gs,ms),h)
          ),
        ),
        ctx~,
      ),
    )
    prove_source_kernel(
      "se_read_source",
      read_func,
      [p, j, old, fp],
      args,
      pre,
      post,
      code_doc="Inline read from zlib.wasm/raw/stream_encode/memory.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
      total_doc="Inline WAT read loads the 32-bit little-endian word at state + off in 4 reductions while preserving the cell and frame.",
    )
  }

  // 3. `write`
  {
    let p = src_word_var("p")
    let j = src_word_var("j")
    let x = src_word_var("x")
    let old = src_word_var("old")
    let ctx = s.args() + [p, j, x, old, fp, args]
    let pre = s.bind(
      @quote.elab_term(
        @quote.q(
          (
            #|vs == NIL && lc == APPEND(args,(NIL : List[Value])) &&
            #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(j)),V_num(ConstInt32(x))] &&
            #|star(pts(val(word_add(p,j)),serialise_i32(old)),fp(gs,ms),h)
          ),
        ),
        ctx~,
      ),
    )
    let post = s.bind(
      @quote.elab_term(
        @quote.q(
          (
            #|vs == [V_num(ConstInt32(word(0)))] &&
            #|star(pts(val(word_add(p,j)),serialise_i32(x)),fp(gs,ms),h)
          ),
        ),
        ctx~,
      ),
    )
    prove_source_kernel(
      "se_write_source",
      write_func,
      [p, j, x, old, fp],
      args,
      pre,
      post,
      code_doc="Inline write from zlib.wasm/raw/stream_encode/memory.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
      total_doc="Inline WAT write stores a 32-bit little-endian word at state + off and returns 0 in 5 reductions while preserving the frame.",
    )
  }

  // 4. `write_be`
  {
    let p = src_word_var("p")
    let j = src_word_var("j")
    let x = src_word_var("x")
    let old = src_bytes_var("old")
    let ctx = s.args() + [p, j, x, old, fp, args]
    let pre = s.bind(
      @quote.elab_term(
        @quote.q(
          (
            #|vs == NIL && lc == APPEND(args,(NIL : List[Value])) &&
            #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(j)),V_num(ConstInt32(x))] &&
            #|(val(word_add(p,j))+4 <= 4294967296 && LENGTH(old) == 4) &&
            #|star(pts(val(word_add(p,j)),old),fp(gs,ms),h)
          ),
        ),
        ctx~,
      ),
    )
    let post = s.bind(
      @quote.elab_term(
        @quote.q(
          (
            #|vs == [V_num(ConstInt32(word(0)))] &&
            #|star(pts(val(word_add(p,j)),store_be32(val(x))),fp(gs,ms),h)
          ),
        ),
        ctx~,
      ),
    )
    let check_be = seq([arw([thm("length_list_update")]), @int.asm_arith_tac])
    let finish_be = seq([
      @tactics.mp_tac(@bool.ispecl(@list.List([old, x]), be32_four)),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          arw([]),
          @tactics.disch_then(eq => {
            seq([
              @tactics.rule_assum_tac(@simp.rewrite_rule(ths([eq]))),
              arw([]),
            ])
          }),
        ]),
      ),
    ])
    prove_source_kernel(
      "se_write_be_source",
      write_be_func,
      [p, j, x, old, fp],
      args,
      pre,
      post,
      vcs=Array::make(4, check_be) + [finish_be],
      rules=["se_store_at_base"] + @logic.step_rules,
      code_doc="Inline write_be from zlib.wasm/raw/stream_encode/memory.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
      total_doc="Inline WAT write_be writes the 32-bit big-endian byte sequence store_be32(val(x)) at state + off and returns 0 in 19 reductions while preserving the frame.",
    )
  }

  // 5. `clear`
  {
    let p = src_word_var("p")
    let header = src_bytes_var("header")
    let work = src_bytes_var("work")
    let ctx = s.args() + [p, header, work, fp, args]
    let pre = s.bind(
      @quote.elab_term(
        @quote.q(
          (
            #|vs == NIL && lc == APPEND(args,(NIL : List[Value])) &&
            #|args == [V_num(ConstInt32(p))] &&
            #|(LENGTH(header) == 256 && LENGTH(work) == 24 &&
            #| val(p)+256 <= 4294967296 && val(word_add(p,word(98592)))+24 <= 4294967296) &&
            #|star(pts(val(p),header),star(pts(val(word_add(p,word(98592))),work),fp(gs,ms)),h)
          ),
        ),
        ctx~,
      ),
    )
    let post = s.bind(
      @quote.elab_term(
        @quote.q(
          (
            #|vs == [V_num(ConstInt32(word(0)))] &&
            #|star(pts(val(p),REPLICATE(256,(word(0) : Word[8]))),
            #|  star(pts(val(word_add(p,word(98592))),REPLICATE(24,(word(0) : Word[8]))),fp(gs,ms)),h)
          ),
        ),
        ctx~,
      ),
    )
    let w_red = seq([@tactics.conv_tac(@words.word_reduce_conv), rw([])])
    let clear_rws = [
      @tactics.prove(
        @quote.elab_term(@quote.q("val((word(256) : Word[32])) == 256")),
        w_red,
      ),
      @tactics.prove(
        @quote.elab_term(@quote.q("val((word(24) : Word[32])) == 24")),
        w_red,
      ),
      @tactics.prove(
        @quote.elab_term(
          @quote.q("(word_zx((word(0) : Word[32])) : Word[8]) == word(0)"),
        ),
        w_red,
      ),
    ]
    let clear_vc = seq([
      @tactics.conv_tac(@words.word_reduce_conv),
      arw([]),
      @int.asm_arith_tac,
    ])
    prove_source_kernel(
      "se_clear_source",
      clear_func,
      [p, header, work, fp],
      args,
      pre,
      post,
      vcs=[clear_vc, clear_vc],
      rules=@logic.step_rules + ["se_clear_work"],
      rws=clear_rws,
      code_doc="Inline clear from zlib.wasm/raw/stream_encode/memory.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
      total_doc="Inline WAT clear zeroes the 256-byte state header at p and the 24-byte block control workspace at p + 98592 and returns 0 while preserving all other bytes.",
    )
  }

  // 6. `copy`
  {
    let p = src_word_var("p")
    let j = src_word_var("j")
    let src = src_word_var("src")
    let i = src_word_var("i")
    let k = src_word_var("k")
    let old = src_bytes_var("old")
    let data = src_bytes_var("data")
    let ctx = s.args() + [p, j, src, i, k, old, data, fp, args]
    let pre = s.bind(
      @quote.elab_term(
        @quote.q(
          (
            #|vs == NIL && lc == APPEND(args,(NIL : List[Value])) &&
            #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(j)),V_num(ConstInt32(src)),V_num(ConstInt32(i)),V_num(ConstInt32(k))] &&
            #|(LENGTH(old) == val(k) && LENGTH(data) == val(k) &&
            #| val(word_add(p,j))+val(k) <= 4294967296 && val(word_add(src,i))+val(k) <= 4294967296) &&
            #|((val(word_add(p,j))+val(k) <= ms && val(word_add(src,i))+val(k) <= ms) &&
            #| star(pts(val(word_add(p,j)),old),star(pts(val(word_add(src,i)),data),fp(gs,ms)),h))
          ),
        ),
        ctx~,
      ),
    )
    let post = s.bind(
      @quote.elab_term(
        @quote.q(
          (
            #|vs == [V_num(ConstInt32(word(0)))] &&
            #|star(pts(val(word_add(p,j)),data),star(pts(val(word_add(src,i)),data),fp(gs,ms)),h)
          ),
        ),
        ctx~,
      ),
    )
    prove_source_kernel(
      "se_copy_source",
      copy_func,
      [p, j, src, i, k, old, data, fp],
      args,
      pre,
      post,
      rules=["se_copy_range"] + @logic.step_rules,
      code_doc="Inline copy from zlib.wasm/raw/stream_encode/memory.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
      total_doc="Inline WAT copy copies src[start..start+n) into dst[off..off+n) for every byte count n (including n == 0) and returns 0 while preserving src and the frame.",
    )
  }

  // 7. `write16`
  {
    let p = src_word_var("p")
    let j = src_word_var("j")
    let x = src_word_var("x")
    let old = src_bytes_var("old")
    let ctx = s.args() + [p, j, x, old, fp, args]
    let pre = s.bind(
      @quote.elab_term(
        @quote.q(
          (
            #|vs == NIL && lc == APPEND(args,(NIL : List[Value])) &&
            #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(j)),V_num(ConstInt32(x))] &&
            #|LENGTH(old) == 2 &&
            #|star(pts(val(word_add(p,j)),old),fp(gs,ms),h)
          ),
        ),
        ctx~,
      ),
    )
    let post = s.bind(
      @quote.elab_term(
        @quote.q(
          (
            #|vs == [V_num(ConstInt32(word(0)))] &&
            #|star(pts(val(word_add(p,j)),store_le16(val(x))),fp(gs,ms),h)
          ),
        ),
        ctx~,
      ),
    )
    prove_source_kernel(
      "se_write16_source",
      write16_func,
      [p, j, x, old, fp],
      args,
      pre,
      post,
      rules=@logic.step_rules + ["se_source_store16"],
      code_doc="Inline write16 from zlib.wasm/raw/stream_encode/memory.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
      total_doc="Inline WAT write16 stores the low 16 bits of value in little-endian order at state + off and returns 0 in 5 reductions while preserving the frame.",
    )
  }
}

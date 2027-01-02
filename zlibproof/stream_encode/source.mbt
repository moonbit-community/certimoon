// Total-correctness proofs for the 7 `#hol.wat` source inline-WAT kernels in
// `zlib.wasm/raw/stream_encode/memory.wasm.mbt`:
// `address`, `read`, `write`, `write_be`, `clear`, `copy`, and `write16`.
//
// Built directly from the lifted `@wasm.WasmFunc` values using typed
// `@kernel.Term`s and compile-time `@quote` elaboration.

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
  let body = @equal.conv_rule(@proofutil.beta(), named_total)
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
  let p_w = src_word_var("p")
  let x_w = src_word_var("x")
  let k_w = src_word_var("k")
  let v_l = src_value_var("v")
  let l_l = src_value_var("l")
  let old_b = src_bytes_var("old")
  let xs_b = src_bytes_var("xs")
  let al_n = src_num_var("al")
  let fp_v = src_frame_var()

  // Focused second-region fill rule for zeroing the 24-byte block workspace.
  let rotated = @equal.beta_rule(
    @proofutil.at_term(
      "st_memory_fill_nonempty",
      [
        @quote.elab_term(@quote.q("word_add(p,word(98592))"), ctx=[p_w]),
        x_w,
        k_w,
        v_l,
        l_l,
        old_b,
        @quote.elab_term(
          @quote.q(
            "(gs : List[Value]) => (ms : Num) => star(pts(val(p),xs),fp(gs,ms))",
          ),
          ctx=[p_w, xs_b, fp_v],
        ),
      ],
    ),
  )
  let focus = @equal.once_depth_conv(@logic.focus_region(1))
  let paired = @equal.conv_rule(
    @equal.rand_conv(
      @equal.thenc(@equal.rator_conv(focus), @equal.rand_conv(focus)),
    ),
    rotated,
  )
  @logic.record(
    "se_clear_work",
    @bool.gen_all(@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(paired)),
  )

  // Normalized `memory.copy` step rule covering all byte counts `k >= 0`.
  let assoc = @class.taut(
    @quote.elab_term(
      @quote.q("((a && b) && c) == (a && b && c)"),
      ctx=[
        @kernel.mk_var("a", @kernel.bool_ty),
        @kernel.mk_var("b", @kernel.bool_ty),
        @kernel.mk_var("c", @kernel.bool_ty),
      ],
    ),
  )
  @logic.record(
    "se_copy_range",
    @simp.pure_rewrite_rule(ths([assoc]))(thm("st_memory_copy")),
  )

  // Byte-offset store rule specialized at zero index displacement.
  let raw_store_base = @proofutil.at_term(
    "st_store_byte_offset",
    [
      v_l,
      l_l,
      src_word_var("base"),
      src_bytes_var("bytes"),
      fp_v,
      @quote.elab_term(@quote.q("(word(0) : Word[32])")),
    ],
  )
  @logic.record(
    "se_store_at_base",
    @bool.gen_all(
      @simp.rewrite_rule(
        ths([
          @words.thm("WORD_ADD_0"),
          @words.thm("VAL_WORD_0"),
          @arith.thm("ADD_CLAUSES"),
        ]),
      )(raw_store_base),
    ),
  )

  // Alignment-polymorphic 16-bit little-endian store rule for natural WAT alignment.
  let store16_low = @logic.lemma_q(
    "se_store16_low",
    @quote.q(
      "∀ x : Word[32], bytes_takefill(zero_byte,tp_num_length(Tp_i16),serialise_i32(x)) == store_le16(val(x))",
    ),
    seq([
      rw([
        @wasm.thm("serialise_i32"),
        @logic.arith_q(@quote.q("4 == SUC(SUC(SUC(SUC(0))))")),
        @wasm.thm("le_bytes"),
        @arith.thm("DIV_DIV"),
        thm("store_le16"),
        @wasm.thm("tp_num_length"),
        @logic.arith_q(@quote.q("2 == SUC(SUC(0))")),
        @wasm.thm("bytes_takefill"),
        @wasm.thm("takefill"),
      ]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
  let packed16 = @proofutil.at_term(
    "sl_store_packed_i32",
    [
      @quote.elab_term(
        @quote.q(
          "(vs0 : List[Value]) => (ls : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) => vs0 == v && ls == l && fp(gs,ms,h)",
        ),
        ctx=[v_l, l_l, fp_v],
      ),
      k_w,
      al_n,
      @proofutil.nat(0),
      @quote.elab_term(@quote.q("Tp_i16")),
      x_w,
      old_b,
    ],
  )
  let packed16_parts = @basics.strip_comb(
      @basics.dest_imp(@kernel.concl(packed16)).1,
    ).1.to_array()
  let entail16 = seq([
    @proofutil.gen(),
    rw([
      thm("st"),
      thm("star_pure_r"),
      @arith.thm("ADD_CLAUSES"),
      store16_low,
      @class.thm("ETA_AX"),
    ]),
    @proofutil.strip(),
    @logic.subst_vars(),
    @tactics.try_tac(@tactics.exists_tac(v_l)),
    arw([]),
  ])
  let _ = @logic.lemma_q(
    "se_source_store16",
    @quote.q(
      (
        #|∀ old : List[Word[8]], ∀ al : Num, ∀ v : List[Value], ∀ l : List[Value],
        #|∀ k : Word[32], ∀ x : Word[32],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|LENGTH(old) == 2 →
        #|sl_triple(
        #|  st(APPEND(v,[V_num(ConstInt32(k)),V_num(ConstInt32(x))]),l,
        #|    (gs : List[Value]) => (ms : Num) => star(pts(val(k),old),fp(gs,ms))),
        #|  [Store(T_i32,SOME(Tp_i16),al,0)],
        #|  st(v,l,
        #|    (gs : List[Value]) => (ms : Num) => star(pts(val(k),store_le16(val(x))),fp(gs,ms))))
      ),
    ),
    seq([
      @proofutil.strip(),
      @tactics.match_mp_tac(thm("sl_conseq")),
      @tactics.exists_tac(packed16_parts[0]),
      @tactics.exists_tac(packed16_parts[2]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([
              @tactics.match_mp_tac(packed16),
              arw([@wasm.thm("tp_num_length")]),
            ]),
          ),
          entail16,
        ]),
      ),
    ]),
  )

  // Four consecutive byte updates overwrite any 4-byte slice with store_be32(val(x)).
  let shifts = [
    @quote.q("(word(8) : Word[32])"),
    @quote.q("(word(16) : Word[32])"),
    @quote.q("(word(24) : Word[32])"),
  ].map(wq => {
    let raw = @equal.conv_rule(
      @calc_num.num_reduce_conv,
      @simp.rewrite_rule(
        ths([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
      )(@proofutil.at_term("val_jushr", [x_w, @quote.elab_term(wq)])),
    )
    @bool.gen_all(@simp.rewrite_rule(ths([]))(raw))
  })
  let be32_four = @logic.lemma_q(
    "se_be32_four",
    @quote.q(
      (
        #|∀ old : List[Word[8]], ∀ x : Word[32],
        #|LENGTH(old) == 4 →
        #|list_update(
        #|  list_update(
        #|    list_update(
        #|      list_update(old,0,word_zx(word_jushr(x,word(24)))),
        #|      1,word_zx(word_jushr(x,word(16)))),
        #|    2,word_zx(word_jushr(x,word(8)))),
        #|  3,word_zx(x)) == store_be32(val(x))
      ),
    ),
    seq([
      @proofutil.strip(),
      @tactics.mp_tac(
        @equal.gsym(@bool.ispec(old_b, thm("le_bytes_num_of_bytes"))),
      ),
      arw([
        @logic.arith_q(@quote.q("4 == SUC(SUC(SUC(SUC(0))))")),
        @wasm.thm("le_bytes"),
      ]),
      @tactics.disch_then(eq => {
        seq([
          @simp.pure_once_rewrite_tac(ths([eq])),
          rw([thm("list_update_cons")]),
        ])
      }),
      @tactics.repeat_tac(
        seq([
          @tactics.conv_tac(@equal.changed_conv(@calc_num.num_reduce_conv)),
          rw([thm("list_update_cons")]),
        ]),
      ),
      rw([thm("store_be32"), @words.thm("word_zx")] + shifts),
    ]),
  )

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

// Total-correctness proofs for the `#hol.wat` source inline-WAT kernels
// `crc32_init_table_raw` and `crc32_update_raw` in `zlib.wasm/raw/crc32/crc32.wasm.mbt`.
// Built directly from the lifted `@wasm.WasmFunc` values using typed `@kernel.Term`s
// and compile-time `@quote` elaboration (zero `code_of_wat` or `parse_term`).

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
fn src_words_var(name : String) -> @kernel.Term raise {
  @kernel.mk_var(name, @quote.elab_type(@quote.qty("List[Word[32]]")))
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
fn src_conjs(parts : Array[@kernel.Term]) -> @kernel.Term raise {
  @bool.list_mk_conj(@list.List(parts))
}

///|
fn src_apply(
  f : @kernel.Term,
  args : Array[@kernel.Term],
) -> @kernel.Term raise {
  @basics.list_mk_comb(f, @list.List(args))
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
fn src_fragment(
  name : String,
  vars : Array[@kernel.Term],
  rp : @kernel.Term,
  p : @kernel.Term,
  ops : Array[@kernel.Term],
  q_post : @kernel.Term,
  ls : Array[@kernel.Term],
  vcs : Array[@tactics.Tactic],
  rules~ : Array[String] = @logic.step_rules,
  chunks~ : Array[@kernel.Thm] = [],
  rws~ : Array[@kernel.Thm] = [],
) -> Fragment raise {
  let start = @logic.fragment_start()
  defer @logic.fragment_end(name, start)
  let code = @lists.mk_list(@list.List(ops), @kernel.type_of(ops[0]))
  let env = src_module_env()
  let labels = @lists.mk_list(@list.List(ls), @kernel.type_of(rp))
  let goal = src_all(
    env + vars,
    @proofutil.app("sl_triple_g", env + [rp, p, code, q_post, labels]),
  )
  let safe = @bool.spec_all(
    @logic.sym_prove_term(
      name,
      goal,
      [],
      vcs,
      rules~,
      chunks~,
      rws~,
      kind="lemma",
    ),
  )
  { safe, term: @logic.term_of_bound(src_ok_specs(), safe) }
}

///|
fn Fragment::src_then(a : Fragment, b : Fragment) -> Fragment raise {
  let rule = @drule.match_mp(thm("sl_seq_g"))(@bool.conj(a.safe, b.safe))
  let app_conv = @simp.pure_rewrite_conv(ths([@lists.thm("APPEND")]))
  let safe = @equal.conv_rule(
    @equal.rator_conv(@equal.rator_conv(@equal.rand_conv(app_conv))),
    rule,
  )
  { safe, term: @logic.term_seq(src_ok_specs(), a.safe, a.term, b.term) }
}

///|
fn Fragment::src_ranked(
  body : Fragment,
  name : String,
  rank : @kernel.Term,
  bound : @kernel.Term,
  p : @kernel.Term,
  dec : @tactics.Tactic,
  init : @tactics.Tactic,
) -> Fragment raise {
  let start = @logic.fragment_start()
  defer @logic.fragment_end(name, start)
  let a = @basics.strip_comb(@kernel.concl(body.safe)).1.to_array()
  let labels = @basics.strip_comb(a[8]).1.to_array()
  let args = a[:5].to_owned() +
    [
      @kernel.mk_abs(rank, a[5]),
      @kernel.mk_abs(rank, labels[0]),
      a[6],
      a[7],
      labels[1],
      bound,
      p,
    ]
  let rule = @equal.conv_rule(
    beta(),
    @bool.ispecl(@list.List(args), thm("crc_loop_safe")),
  )
  let (all_body, points) = @basics.dest_conj(
    @basics.dest_imp(@kernel.concl(rule)).0,
  )
  let (decrease, entry) = @basics.dest_conj(points)
  let prove = (goal : @kernel.Term, tac : @tactics.Tactic) => {
    @tactics.prove(goal, seq([tac, @logic.show_goal(name)])) catch {
      e =>
        raise Failure(
          name + " rank: " + e.to_string() + " " + @logic.show(goal),
        )
    }
  }
  let dec_th = prove(decrease, dec)
  let enter_th = prove(entry, init)
  let frozen = @equal.conv_rule(beta(), @bool.gen(rank, body.safe))
  guard @basics.aconv(all_body, @kernel.concl(frozen)) else {
    raise Failure(name + " rank mismatch")
  }
  let safe = @bool.mp(rule, @bool.conj(frozen, @bool.conj(dec_th, enter_th)))
  let project = (t : @kernel.Thm) => {
    let (xs, _) = @basics.strip_forall(@kernel.concl(t))
    @tactics.accept_tac(
      @bool.genl(
        xs,
        @bool.disch_all(@bool.conjunct2(@bool.undisch(@bool.spec_all(t)))),
      ),
    )
  }
  let term = @logic.loop_term(
    src_ok_specs(),
    @logic.total_g(body.safe, body.term),
    rank,
    bound,
    p,
    project(dec_th),
    project(enter_th),
  )
  @logic.record(name, @bool.gen_all(safe))
  { safe, term }
}

///|
fn Fragment::src_block(self : Fragment) -> Fragment raise {
  let a = @basics.strip_comb(@kernel.concl(self.safe)).1.to_array()
  let args = a[:8].to_owned() + [@kernel.rand(a[8])]
  let safe_rule = @bool.ispecl(@list.List(args), thm("crc_block_safe"))
  let term_rule = @bool.ispecl(
    @list.List(args + [@kernel.rand(@kernel.concl(self.term))]),
    thm("crc_block_term"),
  )
  let (p, rest) = @basics.dest_conj(
    @basics.dest_imp(@kernel.concl(safe_rule)).0,
  )
  let q_cond = @basics.dest_conj(rest).0
  let empty = (x : @kernel.Term) => {
    @tactics.prove(x, seq([@logic.beta_goal(), strip(), arw([])]))
  }
  let ep = empty(p)
  let safe = @bool.mp(
    safe_rule,
    @bool.conj(ep, @bool.conj(empty(q_cond), self.safe)),
  )
  let term = @bool.mp(
    term_rule,
    @bool.conj(
      ep,
      @bool.conj(src_ok_specs(), @logic.total_g(self.safe, self.term)),
    ),
  )
  { safe, term }
}

///|
fn Fragment::src_guarded(self : Fragment) -> Fragment raise {
  let a = @basics.strip_comb(@kernel.concl(self.safe)).1.to_array()
  let args = a[:8].to_owned() + [@kernel.rand(a[8])]
  let nil = @bool.ispecl(
    @list.List(a[:5].to_owned() + [a[7], a[8]]),
    thm("sl_nil_g"),
  )
  let no = Fragment::{
    safe: nil,
    term: @logic.term_of_bound(src_ok_specs(), nil),
  }.src_block()
  let yes = self.src_block()
  let safe_rule = @bool.ispecl(@list.List(args), thm("crc_branch_safe"))
  let term_rule = @bool.ispecl(
    @list.List(args + [@kernel.rand(@kernel.concl(self.term))]),
    thm("crc_branch_term"),
  )
  let norm = (t : @kernel.Thm) => @equal.conv_rule(beta(), t)
  {
    safe: norm(@bool.mp(safe_rule, @bool.conj(yes.safe, no.safe))),
    term: norm(@bool.mp(term_rule, @bool.conj(yes.term, no.term))),
  }
}

///|
fn src_guarded_pre(p : @kernel.Term, q_else : @kernel.Term) -> @kernel.Term raise {
  let s = src_state_vars()
  let flag = src_word_var("flag")
  let nil = @proofutil.value_list([])
  let rest = [s.lc, s.gs, s.ms, s.h]
  let then_b = @equal.rhs(
    @kernel.concl(beta()(src_apply(p, [nil] + rest))),
  )
  let else_b = @equal.rhs(
    @kernel.concl(beta()(src_apply(q_else, [nil] + rest))),
  )
  let cond = @quote.elab_term(
    @quote.q("if flag == word(0) { else_b } else { then_b }"),
    ctx=[flag, @kernel.mk_var("then_b", @kernel.bool_ty), @kernel.mk_var("else_b", @kernel.bool_ty)],
  )
  let cond = @kernel.vsubst(
    @list.List([
      (then_b, @kernel.mk_var("then_b", @kernel.bool_ty)),
      (else_b, @kernel.mk_var("else_b", @kernel.bool_ty)),
    ]),
    cond,
  )
  s.bind(
    @bool.mk_exists(
      flag,
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.values_term([flag])),
        cond,
      ]),
    ),
  )
}

///|
fn src_zeros_term(count : Int) -> @kernel.Term raise {
  @proofutil.value_list(
    Array::make(
      count,
      @proofutil.i32_term(@proofutil.word32(@proofutil.nat(0))),
    ),
  )
}

///|
fn close_source_total(
  prefix : String,
  func : @wasm.WasmFunc,
  zeros_tm : @kernel.Term,
  fprop_ty : @kernel.HolType,
  pre : @kernel.Term,
  post : @kernel.Term,
  domain_vars : Array[@kernel.Term],
  args : @kernel.Term,
  proof : Fragment,
  normalize_closed : (@kernel.Thm) -> @kernel.Thm raise,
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
  let zeros = @logic.lemma_term(
    prefix + "_zeros",
    @basics.mk_eq(
      @proofutil.app("n_zeros", [locals]),
      @proofutil.app("SOME", [zeros_tm]),
    ),
    zeros_tac(),
  )
  let total = @logic.total_g(proof.safe, proof.term)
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
    @list.List([(no_calls, env[0]), (post, src_assertion("rp"))]),
    total,
  )
  let closed = normalize_closed(@bool.prove_hyp(empty, specialized))
  let labels = @lists.mk_list(@list.List([post]), @kernel.type_of(post))
  let goal = @proofutil.app(
    "sl_total_g",
    [no_calls] +
    rest +
    [post, pre, named, post, labels, @kernel.rand(@kernel.concl(closed))],
  )
  let unfold = @simp.pure_once_rewrite_conv(ths([thm(prefix + "_code")]))
  let named_total = @kernel.eq_mp(@equal.sym(unfold(goal)), closed)
  let body = @equal.conv_rule(beta(), named_total)
  let root = @bool.genl(
    @list.List(rest + domain_vars + [args]),
    @bool.conj(thm(prefix + "_native"), @bool.conj(zeros, body)),
  )
  guard @kernel.hyp(root).is_empty() &&
    @kernel.frees(@kernel.concl(root)).is_empty() else {
    raise Failure("open CRC-32 source theorem: " + prefix)
  }
  @logic.record(prefix + "_total", root, kind="theorem", doc=total_doc)
}

///|
fn prove_source_rules() -> @kernel.Thm raise {
  // Reflected bit step with `x >>> 1` on the left of `xor`, matching `crc32.wasm.mbt`.
  let bit_eq = @logic.lemma_q(
    "crc_source_machine_bit",
    @quote.q(
      "∀ x : Word[32], word_xor(word_jushr(x,word(1)),word_mul(word_and(x,word(1)),word(3988292384))) == crc_bit(x)",
    ),
    seq([
      gen(),
      @tactics.conv_tac(
        @equal.land_conv(@simp.rewr_conv(@words.thm("WORD_XOR_SYM"))),
      ),
      rw([thm("crc_machine_bit")]),
    ]),
  )

  // Header-free array load/store rules for `crc32_init_table_raw` (arbitrary `align_log2`).
  let s = src_state_vars()
  let t = src_word_var("t")
  let buf = src_bytes_var("buf")
  let xs = src_words_var("xs")
  let fp = src_frame_var()
  let v = src_value_var("v")
  let l = src_value_var("l")
  let j = src_word_var("j")
  let al = src_num_var("al")
  let offset = src_num_var("offset")
  let x = src_word_var("x")
  let suffix_reg = @basics.list_mk_abs(
    @list.List([s.gs, s.ms]),
    @quote.elab_term(
      @quote.q("star(pts(val(t)+8192,drop(8192,buf)),fp(gs,ms))"),
      ctx=[t, buf, fp, s.gs, s.ms],
    ),
  )
  let load_rule = @equal.beta_rule(
    @proofutil.at_term(
      "st_arr_load_offset",
      [v, l, t, xs, suffix_reg, j, al, offset],
    ),
  )
  @logic.record("crc_source_fill_load", @bool.gen_all(load_rule))
  let store_rule = @equal.beta_rule(
    @proofutil.at_term(
      "st_arr_store_offset",
      [v, l, t, xs, suffix_reg, j, al, offset, x],
    ),
  )
  @logic.record("crc_source_fill_store", @bool.gen_all(store_rule))

  let fr = @kernel.mk_var(
    "fr",
    @quote.elab_type(@quote.qty("((Num) -> Option[Word[8]]) -> Bool")),
  )
  let _ = @logic.lemma_term(
    "crc_source_open_dirty",
    @quote.elab_term(
      @quote.q(
        (
          #|∀ t : Word[32], ∀ buf : List[Word[8]], ∀ xs : List[Word[32]], ∀ fr : ((Num) -> Option[Word[8]]) -> Bool,
          #|  8192 <= LENGTH(buf) && words_bytes(xs) == take(8192,buf) →
          #|  star(pts(val(t),buf),fr) ==
          #|  star(arr(val(t),xs),star(pts(val(t)+8192,drop(8192,buf)),fr))
        ),
      ),
      ctx=[t, buf, xs, fr],
    ),
    seq([
      strip(),
      @tactics.mp_tac(
        @proofutil.at_q("bulk_join", [@quote.q("buf"), @quote.q("8192")], ctx=[buf]),
      ),
      @tactics.disch_then(th => {
        @tactics.mp_tac(
          @equal.ap_term(
            @quote.elab_term(@quote.q("pts(val(t))"), ctx=[t]),
            th,
          ),
        )
      }),
      asimp([
        thm("arr"),
        thm("pts_split"),
        thm("length_take"),
        thm("star_assoc"),
      ]),
      @tactics.disch_then(th => rw([@equal.sym(th), thm("star_assoc")])),
    ]),
  )

  // Alignment-polymorphic 4-byte slice load rule for `crc32_update_raw` (`align_log2 = 2`).
  let ptr = src_word_var("P")
  let bs_var = src_bytes_var("xs")
  let j_up = src_word_var("J")
  let off = src_num_var("off")
  let ctx_in = [v, l, ptr, bs_var, fp, j_up, al, off, t, s.vs, s.lc, s.gs, s.ms, s.h]
  let base_frame = s.bind(
    @quote.elab_term(
      @quote.q("vs == v && lc == l && fp(gs,ms,h)"),
      ctx=ctx_in,
    ),
  )
  let base = @proofutil.at_term(
    "sl_load_i32",
    [base_frame, ptr, al, off, bs_var],
  )
  let base_args = @basics.strip_comb(@kernel.concl(@bool.undisch(base))).1.to_array()
  let direct = @logic.lemma_term(
    "crc_source_input_direct",
    @quote.elab_term(
      @quote.q(
        (
          #|∀ v : List[Value], ∀ l : List[Value], ∀ P : Word[32], ∀ xs : List[Word[8]],
          #|∀ fp : (List[Value],Num,(Num) -> Option[Word[8]]) -> Bool, ∀ al : Num, ∀ off : Num,
          #|  LENGTH(xs) == 4 →
          #|  sl_triple(
          #|    st(APPEND(v,[V_num(ConstInt32(P))]),l,
          #|      (gs : List[Value]) => (ms : Num) => star(pts(val(P)+off,xs),fp(gs,ms))),
          #|    [Load(T_i32,NONE,al,off)],
          #|    st(APPEND(v,[V_num(ConstInt32(deserialise_i32(xs)))]),l,
          #|      (gs : List[Value]) => (ms : Num) => star(pts(val(P)+off,xs),fp(gs,ms))))
        ),
      ),
    ),
    seq([
      strip(),
      @tactics.match_mp_tac(thm("sl_conseq")),
      @tactics.exists_tac(base_args[0]),
      @tactics.exists_tac(base_args[2]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          solve(seq([@tactics.match_mp_tac(base), arw([])])),
          seq([
            rw([thm("st"), thm("star_pure_r"), @class.thm("ETA_AX")]),
            strip(),
            subst_vars(),
            @tactics.try_tac(@proofutil.exs_term([v])),
            arw([]),
          ]),
        ]),
      ),
    ]),
  )
  let mid = @quote.elab_term(
    @quote.q("take(4,drop(val(J)+off,xs))"),
    ctx=ctx_in,
  )
  let parts_reg = @quote.elab_term(
    @quote.q(
      (
        #|(gs : List[Value]) => (ms : Num) =>
        #|  star(
        #|    star(pts(val(P),take(val(J)+off,xs)),
        #|         pts(val(P)+(val(J)+off)+4,drop(4,drop(val(J)+off,xs)))),
        #|    fp(gs,ms))
      ),
    ),
    ctx=ctx_in,
  )
  let direct_inst = @equal.beta_rule(
    @bool.ispecl(
      @list.List([
        v,
        l,
        @quote.elab_term(@quote.q("word_add(P,J)"), ctx=ctx_in),
        mid,
        parts_reg,
        al,
        off,
      ]),
      direct,
    ),
  )
  let side = seq([asimp([thm("bulk_slice_length")]), @int.asm_arith_tac])
  let slice_th = @logic.lemma_term(
    "crc_source_input_slice",
    @quote.elab_term(
      @quote.q(
        (
          #|∀ v : List[Value], ∀ l : List[Value], ∀ P : Word[32], ∀ xs : List[Word[8]],
          #|∀ fp : (List[Value],Num,(Num) -> Option[Word[8]]) -> Bool, ∀ J : Word[32], ∀ al : Num, ∀ off : Num,
          #|  val(P)+LENGTH(xs) <= 4294967296 && val(J)+off+4 <= LENGTH(xs) →
          #|  sl_triple(
          #|    st(APPEND(v,[V_num(ConstInt32(word_add(P,J)))]),l,
          #|      (gs : List[Value]) => (ms : Num) => star(pts(val(P),xs),fp(gs,ms))),
          #|    [Load(T_i32,NONE,al,off)],
          #|    st(APPEND(v,[V_num(ConstInt32(deserialise_i32(take(4,drop(val(J)+off,xs)))))]),l,
          #|      (gs : List[Value]) => (ms : Num) => star(pts(val(P),xs),fp(gs,ms))))
        ),
      ),
    ),
    seq([
      strip(),
      @proofutil.have_tm(
        @quote.elab_term(@quote.q("val(P)+val(J) < 4294967296"), ctx=ctx_in),
        @int.asm_arith_tac,
      ),
      @tactics.mp_tac(
        @proofutil.at_q(
          "bulk_focus",
          [@quote.q("val(P)"), @quote.q("xs"), @quote.q("val(J)+off"), @quote.q("4")],
          ctx=ctx_in,
        ),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([side, @tactics.disch_then(th => rw([th]))]),
      ),
      @tactics.mp_tac(direct_inst),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          side,
          asimp([thm("val_add_nowrap"), @arith.thm("ADD_ASSOC")] + star_rules()),
        ]),
      ),
    ]),
  )
  let view = @quote.elab_term(
    @quote.q(
      "(gs : List[Value]) => (ms : Num) => star(arr(val(t),crc_slices),fp(gs,ms))",
    ),
    ctx=ctx_in,
  )
  let read = @equal.beta_rule(
    @bool.ispecl(@list.List([v, l, ptr, bs_var, view, j_up, al, off]), slice_th),
  )
  let focus = @equal.once_depth_conv(@logic.focus_region(1))
  let read = @equal.conv_rule(
    @equal.rand_conv(
      @equal.thenc(@equal.rator_conv(focus), @equal.rand_conv(focus)),
    ),
    read,
  )
  @logic.record(
    "crc_source_input_load",
    @bool.gen_all(@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(read)),
  )
  bit_eq
}

///|
fn src_fill_inv(base : Bool, rank : @kernel.Term) -> @kernel.Term raise {
  let s = src_state_vars()
  let t = src_word_var("t")
  let buf = src_bytes_var("buf")
  let fp = src_frame_var()
  let i = src_num_var("i")
  let xs = src_words_var("xs")
  let tmp = src_word_var("tmp")
  let end_tm = @proofutil.nat(if base { 256 } else { 1792 })
  let n_tm = if base {
    i
  } else {
    @proofutil.app("+", [i, @proofutil.nat(256)])
  }
  let ctx = s.args() + [t, buf, fp, i, xs, tmp, end_tm, n_tm]
  // Note: in `crc32.wasm.mbt`, local 2 is word index `word(i)` and local 3 is `tmp`!
  let body = @quote.elab_term(
    @quote.q(
      (
        #|lc == [V_num(ConstInt32(t)),V_num(ConstInt32(word(LENGTH(buf)))),
        #|       V_num(ConstInt32(word(i))),V_num(ConstInt32(tmp))] &&
        #|i <= end_tm && rank_placeholder &&
        #|8192 <= LENGTH(buf) && val(t)+8192 <= 4294967296 &&
        #|crc_prefix(xs,n_tm) &&
        #|star(arr(val(t),xs),star(pts(val(t)+8192,drop(8192,buf)),fp(gs,ms)),h)
      ),
    ),
    ctx=ctx + [
      @kernel.mk_var("end_tm", @kernel.type_of(i)),
      @kernel.mk_var("n_tm", @kernel.type_of(i)),
      @kernel.mk_var("rank_placeholder", @kernel.bool_ty),
    ],
  )
  let body = @kernel.vsubst(
    @list.List([
      (end_tm, @kernel.mk_var("end_tm", @kernel.type_of(i))),
      (n_tm, @kernel.mk_var("n_tm", @kernel.type_of(i))),
      (rank, @kernel.mk_var("rank_placeholder", @kernel.bool_ty)),
    ]),
    body,
  )
  s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @bool.list_mk_exists(@list.List([i, xs, tmp]), body),
    ]),
  )
}

///|
fn src_fill_rank(end_n : Int) -> @tactics.Tactic raise {
  let i = src_num_var("i")
  let xs = src_words_var("xs")
  let tmp = src_word_var("tmp")
  let diff = @proofutil.app("-", [@proofutil.nat(end_n), i])
  seq([
    strip(),
    arw([]),
    @tactics.exists_tac(diff),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([@proofutil.exs_term([i, xs, tmp]), arw([])]),
      ]),
    ),
  ])
}

///|
fn src_fill_facts() -> @tactics.Tactic raise {
  let xs = src_words_var("xs")
  seq([
    both([thm("val_ult")]),
    val_words_tac(),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("LENGTH(xs) == 2048"), ctx=[xs]),
      seq([
        @tactics.first_assum(th => {
          guard @logic.head_name(@kernel.concl(th)) == "crc_prefix" else {
            return @tactics.no_tac
          }
          @tactics.accept_tac(
            @bool.conjunct1(
              @simp.rewrite_rule(ths([thm("crc_prefix")]))(th),
            ),
          )
        }),
      ]),
    ),
    arw([@arith.thm("ADD_CLAUSES")]),
    calc(),
    arw([]),
  ])
}

///|
fn src_fill_vcs(base : Bool) -> Array[@tactics.Tactic] raise {
  let i = src_num_var("i")
  let xs = src_words_var("xs")
  let facts = src_fill_facts()
  let side = seq([facts, @int.asm_arith_tac])
  let index_tm = if base {
    i
  } else {
    @proofutil.app("+", [i, @proofutil.nat(256)])
  }
  let end_n = if base { 256 } else { 1792 }
  let entry_fact = if base {
    @proofutil.have_tm(
      @quote.elab_term(
        @quote.q("crc_bits(8,(word(i) : Word[32])) == crc_entry(i)"),
        ctx=[i],
      ),
      seq([
        @tactics.conv_tac(@equal.sym_conv),
        @tactics.match_mp_tac(thm("crc_row0")),
        @int.asm_arith_tac,
      ]),
    )
  } else {
    @proofutil.have_tm(
      @quote.elab_term(
        @quote.q(
          "word_xor(word_jushr(EL(i,xs),word(8)),EL(val(word_and(EL(i,xs),word(255))),xs)) == crc_entry(i+256)",
        ),
        ctx=[i, xs],
      ),
      seq([@tactics.match_mp_tac(thm("crc_prefix_row")), arw([])]),
    )
  }
  let next_xs = @quote.elab_term(
    @quote.q("list_update(xs,idx,crc_entry(idx))"),
    ctx=[xs, @kernel.mk_var("idx", @kernel.type_of(i))],
  )
  let next_xs = @kernel.vsubst(
    @list.List([(index_tm, @kernel.mk_var("idx", @kernel.type_of(i)))]),
    next_xs,
  )
  let next = seq([
    facts,
    both([@arith.thm("ADD_CLAUSES")]),
    entry_fact,
    @proofutil.exs_term([
      @proofutil.app("+", [i, @proofutil.nat(1)]),
      next_xs,
    ]),
    take_star(),
    arw([
      @equal.gsym(@words.thm("WORD_ADD")),
      @logic.arith_q(@quote.q("∀ i : Num, i+1+256 == i+256+1")),
    ]),
    @tactics.disch_tac,
    arw([]),
    @tactics.repeat_tac(@tactics.conj_tac),
    @tactics.first(
      @list.List([
        solve(
          seq([
            @tactics.match_mp_tac(thm("crc_prefix_step")),
            arw([]),
            @int.asm_arith_tac,
          ]),
        ),
        @int.asm_arith_tac,
      ]),
    ),
  ])
  let done = seq([
    facts,
    @proofutil.exs_term([i]),
    @proofutil.have_tm(
      @basics.mk_eq(i, @proofutil.nat(end_n)),
      @int.asm_arith_tac,
    ),
    @logic.subst_only("i"),
    @proofutil.exs_term([xs]),
    arw([]),
    calc(),
    arw([]),
  ])
  if base {
    [side, next, done]
  } else {
    let and_bound = seq([
      facts,
      @tactics.mp_tac(
        @proofutil.at_q("val_and255", [@quote.q("EL(i,xs)")], ctx=[i, xs]),
      ),
      @int.asm_arith_tac,
    ])
    [side, and_bound, side, next, done]
  }
}

///|
fn prove_init_table_source(bit_eq : @kernel.Thm) -> Unit raise {
  let code = crc32_init_table_raw_func.code_term()
  let s = src_state_vars()
  let t = src_word_var("t")
  let buf = src_bytes_var("buf")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let rp = src_assertion("rp")
  let i = src_num_var("i")
  let r = src_num_var("r")
  let xs = src_words_var("xs")
  let zeros = src_zeros_term(2)
  let ctx = s.args() + [t, buf, fp, args, zeros]

  let fprop_pred = @basics.list_mk_abs(
    @list.List([args, s.gs, s.ms, s.h]),
    @quote.elab_term(
      @quote.q(
        (
          #|args == [V_num(ConstInt32(t)),V_num(ConstInt32(word(LENGTH(buf))))] &&
          #|LENGTH(buf) < 2147483648 && val(t)+LENGTH(buf) <= 4294967296 &&
          #|star(pts(val(t),buf),fp(gs,ms),h)
        ),
      ),
      ctx~,
    ),
  )
  let pre = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,zs) &&
          #|args == [V_num(ConstInt32(t)),V_num(ConstInt32(word(LENGTH(buf))))] &&
          #|(LENGTH(buf) < 2147483648 && val(t)+LENGTH(buf) <= 4294967296) &&
          #|star(pts(val(t),buf),fp(gs,ms),h)
        ),
      ),
      ctx=ctx + [@kernel.mk_var("zs", @kernel.type_of(zeros))],
    )
    |> (tm0 =>
      @kernel.vsubst(
        @list.List([(zeros, @kernel.mk_var("zs", @kernel.type_of(zeros)))]),
        tm0,
      )),
  )
  let post = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == [V_num(ConstInt32(if LENGTH(buf) < 8192 { word(4294967292) } else { word(0) }))] &&
          #|star(
          #|  pts(val(t),if LENGTH(buf) < 8192 { buf } else { APPEND(words_bytes(crc_slices),drop(8192,buf)) }),
          #|  fp(gs,ms),h)
        ),
      ),
      ctx~,
    ),
  )

  let (guard_ops, first_loop, rest) = split_loop(code)
  let (reset_ops, second_loop, last_ops) = split_loop(
    @lists.mk_list(@list.List(rest), @kernel.type_of(rest[0])),
  )

  // Slice one 10-op reflected bit step directly from the first loop's `If` body (zero `code_of_wat`!).
  let first_ops = @basics.dest_list(first_loop).to_array()
  let first_if_then = @basics.dest_list(
    @basics.strip_comb(first_ops[3]).1.to_array()[1],
  ).to_array()
  let bit_ops = first_if_then[2:12].to_owned()
  let bit_code = @lists.mk_list(@list.List(bit_ops), @kernel.type_of(bit_ops[0]))
  let a_v = src_word_var("a")
  let b_v = src_word_var("b")
  let d_v = src_word_var("d")
  let x_v = src_word_var("x")
  let reg_v = src_frame_var()
  let bit_goal = @quote.elab_term(
    @quote.q(
      (
        #|∀ a : Word[32], ∀ b : Word[32], ∀ d : Word[32], ∀ x : Word[32],
        #|∀ fp : (List[Value],Num,(Num) -> Option[Word[8]]) -> Bool,
        #|  sl_triple(
        #|    st(NIL,[V_num(ConstInt32(a)),V_num(ConstInt32(b)),V_num(ConstInt32(d)),V_num(ConstInt32(x))],fp),
        #|    bit_code_var,
        #|    st(NIL,[V_num(ConstInt32(a)),V_num(ConstInt32(b)),V_num(ConstInt32(d)),V_num(ConstInt32(crc_bit(x)))],fp))
      ),
    ),
    ctx=[a_v, b_v, d_v, x_v, reg_v, @kernel.mk_var("bit_code_var", @kernel.type_of(bit_code))],
  )
  let bit_goal = @kernel.vsubst(
    @list.List([(bit_code, @kernel.mk_var("bit_code_var", @kernel.type_of(bit_code)))]),
    bit_goal,
  )
  let bit_chunk = @logic.sym_prove_term(
    "crc_source_fill_bit",
    bit_goal,
    [],
    [],
    rws=[bit_eq],
    kind="lemma",
  )

  let init_inv = src_fill_inv(
    true,
    @quote.elab_term(@quote.q("256 - i < 257"), ctx=[i]),
  )
  let fixed_inv = src_fill_inv(
    true,
    @quote.elab_term(@quote.q("256 <= i"), ctx=[i]),
  )
  let next_row_inv = src_fill_inv(
    false,
    @quote.elab_term(@quote.q("1792 - i < 1793"), ctx=[i]),
  )
  let completed_inv = src_fill_inv(
    false,
    @quote.elab_term(@quote.q("1792 <= i"), ctx=[i]),
  )

  let domain_vars = [t, buf, fp]
  let guard_vc = seq([both([thm("val_ult")]), val_words_tac(), arw([])])
  let start_frag = src_fragment(
    "crc_source_fill_guard",
    domain_vars + [args],
    post,
    pre,
    guard_ops,
    init_inv,
    [post],
    [
      seq([
        guard_vc,
        @proofutil.exs_term([@proofutil.value_list([])]),
        rw([@lists.thm("APPEND")]),
      ]),
      seq([
        guard_vc,
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("8192 <= LENGTH(buf)"), ctx=[buf]),
          @int.asm_arith_tac,
        ),
        @tactics.mp_tac(
          @proofutil.at_q("crc_dirty_words", [@quote.q("buf")], ctx=[buf]),
        ),
        arw([]),
        @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
        @proofutil.exs_term([@proofutil.nat(0), xs]),
        asimp([
          thm("crc_prefix_start"),
          @equal.gsym(thm("crc_source_open_dirty")),
        ]),
        calc(),
        arw([]),
        @int.asm_arith_tac,
      ]),
    ],
  )
  ignore(rp)

  let build_loop = (
    base : Bool,
    ops : @kernel.Term,
    entry : @kernel.Term,
    after : @kernel.Term,
  ) => {
    let end_n = if base { 256 } else { 1792 }
    let name = if base { "crc_source_fill_base" } else { "crc_source_fill_rows" }
    let before = src_fill_inv(
      base,
      @basics.mk_eq(@proofutil.app("-", [@proofutil.nat(end_n), i]), r),
    )
    let branch = src_fill_inv(
      base,
      @proofutil.app("<", [@proofutil.app("-", [@proofutil.nat(end_n), i]), r]),
    )
    let body = src_fragment(
      name,
      domain_vars + [r],
      post,
      before,
      @basics.dest_list(ops).to_array(),
      after,
      [branch, post],
      src_fill_vcs(base),
      chunks=if base { [bit_chunk] } else { [] },
      rules=["crc_source_fill_store", "crc_source_fill_load"] + @logic.step_rules,
      rws=[bit_eq, thm("crc_eight_bits")],
    )
    body.src_ranked(
      name + "_loop",
      r,
      @proofutil.nat(end_n),
      entry,
      src_fill_rank(end_n),
      src_fill_rank(end_n),
    )
  }

  let base_frag = build_loop(true, first_loop, init_inv, fixed_inv)
  let mid_frag = src_fragment(
    "crc_source_fill_reset",
    domain_vars,
    post,
    fixed_inv,
    reset_ops,
    next_row_inv,
    [post],
    [
      seq([
        @proofutil.have_tm(
          @basics.mk_eq(i, @proofutil.nat(256)),
          @int.asm_arith_tac,
        ),
        @logic.subst_only("i"),
        @proofutil.exs_term([@proofutil.nat(0), xs]),
        calc(),
        arw([]),
      ]),
    ],
  )
  let rows_frag = build_loop(false, second_loop, next_row_inv, completed_inv)
  let finish_frag = src_fragment(
    "crc_source_fill_return",
    domain_vars,
    post,
    completed_inv,
    last_ops,
    post,
    [post],
    [
      seq([
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("i + 256 == 2048"), ctx=[i]),
          @int.asm_arith_tac,
        ),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("!(LENGTH(buf) < 8192)"), ctx=[buf]),
          @int.asm_arith_tac,
        ),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("xs == crc_slices"), ctx=[xs]),
          seq([
            @tactics.match_mp_tac(thm("crc_prefix_done")),
            @tactics.first_x_assum(th => {
              if @logic.head_name(@kernel.concl(th)) == "crc_prefix" {
                @tactics.mp_tac(th)
              } else {
                @tactics.no_tac
              }
            }),
            arw([]),
          ]),
        ),
        take_star(),
        arw([
          thm("pts_split"),
          thm("crc_table_size"),
          thm("arr"),
          thm("star_assoc"),
        ]),
      ]),
    ],
  )

  // Generalize post back to `rp` so `close_source_total` instantiates uniformly.
  let full_frag = start_frag
    .src_then(base_frag)
    .src_then(mid_frag)
    .src_then(rows_frag)
    .src_then(finish_frag)
  // Note: `full_frag.safe` already has `rp = post`; wrap directly via `close_source_total`
  // by abstracting `rp` or closing directly. Wait: `full_frag` already has `post` in place of `rp`!
  let code_named = @logic.program_term(
    "crc32_init_table_source_code",
    code,
    doc="Inline crc32_init_table_raw from zlib.wasm/raw/crc32/crc32.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
  )
  let env = src_module_env()
  let inst = env[3]
  let sig = crc32_init_table_raw_func.signature_term()
  let locals = crc32_init_table_raw_func.locals_term()
  src_define_body(
    "crc32_init_table_source_native",
    [inst],
    @proofutil.app("Func_native", [inst, sig, locals, code_named]),
  )
  let zeros_th = @logic.lemma_term(
    "crc32_init_table_source_zeros",
    @basics.mk_eq(
      @proofutil.app("n_zeros", [locals]),
      @proofutil.app("SOME", [zeros]),
    ),
    zeros_tac(),
  )
  let total = @logic.total_g(full_frag.safe, full_frag.term)
  let fprop_ty = @kernel.type_of(fprop_pred)
  let no_calls = @basics.list_mk_abs(
    @list.List([
      src_num_var("addr"),
      @kernel.mk_var("P", fprop_ty),
      @kernel.mk_var("Q", fprop_ty),
    ]),
    @quote.elab_term(@quote.q("false")),
  )
  let n_var = src_num_var("n")
  let rest_env = env[1:].to_owned()
  let empty = @tactics.prove(
    src_all([n_var], @proofutil.app("specs_ok", [n_var, no_calls] + rest_env)),
    rw([thm("specs_ok")]),
  )
  let specialized = @kernel.inst_rule(@list.List([(no_calls, env[0])]), total)
  let closed = @equal.conv_rule(
    @equal.rand_conv(@calc_num.num_reduce_conv),
    @bool.prove_hyp(empty, specialized),
  )
  let labels = @lists.mk_list(@list.List([post]), @kernel.type_of(post))
  let goal = @proofutil.app(
    "sl_total_g",
    [no_calls] +
    rest_env +
    [post, pre, code_named, post, labels, @kernel.rand(@kernel.concl(closed))],
  )
  let unfold = @simp.pure_once_rewrite_conv(
    ths([thm("crc32_init_table_source_code")]),
  )
  let named_total = @kernel.eq_mp(@equal.sym(unfold(goal)), closed)
  let body = @equal.conv_rule(beta(), named_total)
  let root = @bool.genl(
    @list.List(rest_env + domain_vars + [args]),
    @bool.conj(
      thm("crc32_init_table_source_native"),
      @bool.conj(zeros_th, body),
    ),
  )
  guard @kernel.hyp(root).is_empty() &&
    @kernel.frees(@kernel.concl(root)).is_empty() else {
    raise Failure("open crc32_init_table_source_total theorem")
  }
  @logic.record(
    "crc32_init_table_source_total",
    root,
    kind="theorem",
    doc="Inline WAT crc32_init_table_raw terminates on every borrowed buffer: buffers shorter than 8192 bytes return -4 untouched, while buffers of at least 8192 bytes receive all eight 256-word reflected CRC-32 slices and return 0 with any trailing bytes and frame preserved.",
  )
}

///|
fn src_update_domain_vars() -> Array[@kernel.Term] raise {
  ["c", "src", "off", "n", "t"].map(src_word_var) +
  [src_bytes_var("input"), src_frame_var()]
}

///|
fn src_update_limits_and_mem(
  s : SrcStateVars,
) -> (@kernel.Term, @kernel.Term) raise {
  let ctx = s.args() + src_update_domain_vars()
  let lim = @quote.elab_term(
    @quote.q(
      (
        #|LENGTH(input) < 2147483648 && val(off)+val(n) <= LENGTH(input) &&
        #|val(src)+LENGTH(input) <= 4294967296 && val(t)+8192 <= 4294967296
      ),
    ),
    ctx~,
  )
  let mem = @quote.elab_term(
    @quote.q(
      "star(arr(val(t),crc_slices),star(pts(val(src),input),fp(gs,ms)),h)",
    ),
    ctx~,
  )
  (lim, mem)
}

///|
fn src_fold_inv(rank : @kernel.Term) -> @kernel.Term raise {
  let s = src_state_vars()
  let i = src_num_var("i")
  let temps = ["tmp", "l5", "l6", "l7", "l8", "l9"].map(src_word_var)
  let ctx = s.args() + src_update_domain_vars() + [i] + temps
  let (lim, mem) = src_update_limits_and_mem(s)
  let regs = @quote.elab_term(
    @quote.q(
      (
        #|[V_num(ConstInt32(crc_cursor(c,input,val(off),i))),
        #| V_num(ConstInt32(word_add(src,word(val(off)+i)))),
        #| V_num(ConstInt32(tmp)),
        #| V_num(ConstInt32(word(val(n)-i))),
        #| V_num(ConstInt32(t)),
        #| V_num(ConstInt32(l5)),
        #| V_num(ConstInt32(l6)),
        #| V_num(ConstInt32(l7)),
        #| V_num(ConstInt32(l8)),
        #| V_num(ConstInt32(l9))]
      ),
    ),
    ctx~,
  )
  let body = src_conjs([
    @basics.mk_eq(s.lc, regs),
    @quote.elab_term(@quote.q("i <= val(n)"), ctx~),
    rank,
    lim,
    mem,
  ])
  s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @bool.list_mk_exists(@list.List([i] + temps), body),
    ]),
  )
}

///|
fn src_fold_rank() -> @tactics.Tactic raise {
  let i = src_num_var("i")
  let n = src_word_var("n")
  let temps = ["tmp", "l5", "l6", "l7", "l8", "l9"].map(src_word_var)
  seq([
    strip(),
    arw([]),
    @tactics.exists_tac(
      @quote.elab_term(@quote.q("val(n) - i"), ctx=[n, i]),
    ),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([@proofutil.exs_term([i] + temps), arw([])]),
      ]),
    ),
  ])
}

///|
fn src_fold_facts() -> @tactics.Tactic raise {
  seq([
    @tactics.rule_assum_tac(
      @simp.rewrite_rule(
        ths([
          thm("val_ugt"),
          thm("val_ult"),
          @equal.gsym(@words.thm("VAL_EQ")),
          @logic.arith_q(@quote.q("∀ x : Num, ∀ y : Num, (x > y) == (y < x)")),
        ]),
      ),
    ),
    val_words_tac(),
    arw([@arith.thm("ADD_CLAUSES")]),
  ])
}

///|
fn src_fold_vcs(k : Int) -> Array[@tactics.Tactic] raise {
  let i = src_num_var("i")
  let n = src_word_var("n")
  let off = src_word_var("off")
  let input = src_bytes_var("input")
  let k_tm = @proofutil.nat(k)
  let ctx = [i, n, off, input]
  let facts = src_fold_facts()
  let read = seq([facts, @int.asm_arith_tac])
  let index = @tactics.first(
    @list.List(
      ["low", "high"].map(nm => {
        solve(seq([@tactics.match_mp_tac(thm("crc_index_" + nm)), calc()]))
      }),
    ),
  )
  let i_plus_k = @proofutil.app("+", [i, k_tm])
  let step = seq([
    @logic.subst_only("r"),
    facts,
    @proofutil.exs_term([i_plus_k]),
    @proofutil.have_tm(
      @proofutil.app("<=", [i_plus_k, @proofutil.app("val", [n])]),
      @int.asm_arith_tac,
    ),
    @proofutil.have_tm(
      @proofutil.app(
        "<=",
        [
          @proofutil.app(
            "+",
            [@proofutil.app("+", [@proofutil.app("val", [off]), i]), k_tm],
          ),
          @proofutil.app("LENGTH", [input]),
        ],
      ),
      @int.asm_arith_tac,
    ),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("val(off) + i < LENGTH(input)"), ctx~),
      @int.asm_arith_tac,
    ),
    val_words_tac(),
    asimp([
      thm("crc_cursor_eight"),
      thm("crc_cursor_one"),
      thm("crc_byte_table"),
      thm("crc_word_decrement"),
      @arith.thm("ADD_CLAUSES"),
      @words.thm("WORD_ADD"),
      @words.thm("WORD_ADD_ASSOC"),
    ]),
    @int.asm_arith_tac,
  ])
  let done = seq([
    facts,
    @proofutil.exs_term([i]),
    arw([]),
    @int.asm_arith_tac,
  ])
  if k == 8 {
    [read, read, index, index, index, index, index, index, index, index, step, done]
  } else {
    [read, index, step, done]
  }
}

///|
/// In source `crc32.wasm.mbt`: locals 5..7 hold stripes `s1..s3`, local 8 holds
/// counter `1024 - 8*j`, and local 9 is scratch `l9`.
fn src_stripe_state_aux(
  d0 : Int,
  d1 : Int,
  d2 : Int,
  d3 : Int,
  j_upper : String,
  extra_rank : @kernel.Term,
) -> @kernel.Term raise {
  let s = src_state_vars()
  let i = src_num_var("i")
  let j = src_num_var("j")
  let tmp = src_word_var("tmp")
  let l9 = src_word_var("l9")
  let r = src_num_var("r")
  let ctx = s.args() + src_update_domain_vars() + [i, j, tmp, l9, r]
  let (lim, mem) = src_update_limits_and_mem(s)
  let d0_tm = @proofutil.nat(d0)
  let d1_tm = @proofutil.nat(d1)
  let d2_tm = @proofutil.nat(d2)
  let d3_tm = @proofutil.nat(d3)
  let s0 = if d0 == 0 {
    @quote.elab_term(@quote.q("crc_cursor(c,input,val(off),i+8*j)"), ctx~)
  } else {
    @kernel.vsubst(
      @list.List([(d0_tm, src_num_var("d0"))]),
      @quote.elab_term(
        @quote.q("crc_cursor(c,input,val(off),i+8*j+d0)"),
        ctx=ctx + [src_num_var("d0")],
      ),
    )
  }
  let mk_sk = (off_base : Int, dk : Int, dk_tm : @kernel.Term) => {
    let base_tm = @proofutil.nat(off_base)
    if dk == 0 {
      @kernel.vsubst(
        @list.List([(base_tm, src_num_var("ob"))]),
        @quote.elab_term(
          @quote.q("crc_cursor(word(4294967295),input,val(off)+i+ob,8*j)"),
          ctx=ctx + [src_num_var("ob")],
        ),
      )
    } else {
      @kernel.vsubst(
        @list.List([(base_tm, src_num_var("ob")), (dk_tm, src_num_var("dk"))]),
        @quote.elab_term(
          @quote.q("crc_cursor(word(4294967295),input,val(off)+i+ob,8*j+dk)"),
          ctx=ctx + [src_num_var("ob"), src_num_var("dk")],
        ),
      )
    }
  }
  let s1 = mk_sk(1024, d1, d1_tm)
  let s2 = mk_sk(2048, d2, d2_tm)
  let s3 = mk_sk(3072, d3, d3_tm)
  let ptr_tm = @quote.elab_term(
    @quote.q("word_add(src,word(val(off)+i+8*j))"),
    ctx~,
  )
  let rem_tm = @quote.elab_term(@quote.q("(word(val(n)-i) : Word[32])"), ctx~)
  let cnt_tm = @quote.elab_term(@quote.q("(word(1024-8*j) : Word[32])"), ctx~)
  let regs = @proofutil.values_term([
    s0,
    ptr_tm,
    tmp,
    rem_tm,
    src_word_var("t"),
    s1,
    s2,
    s3,
    cnt_tm,
    l9,
  ])
  let j_cond = @proofutil.app(j_upper, [j, @proofutil.nat(128)])
  let body = src_conjs([
    @basics.mk_eq(s.lc, regs),
    j_cond,
    extra_rank,
    @quote.elab_term(
      @quote.q("i + 4096 <= val(n) && DIV(val(n) - i, 4096) == r"),
      ctx~,
    ),
    lim,
    mem,
  ])
  s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @bool.list_mk_exists(@list.List([i, j, tmp, l9]), body),
    ]),
  )
}

///|
fn src_stripe_inv(rank : @kernel.Term) -> @kernel.Term raise {
  src_stripe_state_aux(0, 0, 0, 0, "<=", rank)
}

///|
fn src_stripe_stage(d0 : Int, d1 : Int, d2 : Int, d3 : Int) -> @kernel.Term raise {
  let j = src_num_var("j")
  let rs = src_num_var("rs")
  let rk = @quote.elab_term(@quote.q("128 - j == rs"), ctx=[j, rs])
  src_stripe_state_aux(d0, d1, d2, d3, "<", rk)
}

///|
fn src_stripe_rank() -> @tactics.Tactic raise {
  let i = src_num_var("i")
  let j = src_num_var("j")
  let tmp = src_word_var("tmp")
  let l9 = src_word_var("l9")
  seq([
    strip(),
    arw([]),
    @tactics.exists_tac(
      @quote.elab_term(@quote.q("128 - j"), ctx=[j]),
    ),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([@proofutil.exs_term([i, j, tmp, l9]), arw([])]),
      ]),
    ),
  ])
}

///|
fn src_one_stripe_vcs(off_k : Int) -> Array[@tactics.Tactic] raise {
  let i = src_num_var("i")
  let j = src_num_var("j")
  let off = src_word_var("off")
  let input = src_bytes_var("input")
  let ctx = [i, j, off, input]
  let facts = src_fold_facts()
  let read = seq([facts, @int.asm_arith_tac])
  let index = @tactics.first(
    @list.List(
      ["low", "high"].map(nm => {
        solve(seq([@tactics.match_mp_tac(thm("crc_index_" + nm)), calc()]))
      }),
    ),
  )
  let bound_tm = if off_k == 0 {
    @quote.elab_term(@quote.q("val(off) + (i + 8 * j) + 8 <= LENGTH(input)"), ctx~)
  } else {
    @kernel.vsubst(
      @list.List([(@proofutil.nat(off_k), src_num_var("ok"))]),
      @quote.elab_term(
        @quote.q("(val(off) + i + ok) + 8 * j + 8 <= LENGTH(input)"),
        ctx=ctx + [src_num_var("ok")],
      ),
    )
  }
  let extra = if off_k == 0 {
    []
  } else {
    let eq_tm = @kernel.vsubst(
      @list.List([
        (@proofutil.nat(off_k), src_num_var("ok")),
        (@proofutil.nat(off_k + 4), src_num_var("ok4")),
      ]),
      @quote.elab_term(
        @quote.q(
          "val(off)+i+8*j+ok == (val(off)+i+ok)+8*j && val(off)+i+8*j+ok4 == (val(off)+i+ok)+8*j+4",
        ),
        ctx=ctx + [src_num_var("ok"), src_num_var("ok4")],
      ),
    )
    [@proofutil.have_tm(eq_tm, @int.asm_arith_tac)]
  }
  let finish = seq(
    [
      facts,
      @proofutil.exs_term([i, j]),
      @proofutil.have_tm(bound_tm, @int.asm_arith_tac),
      val_words_tac(),
    ] +
    extra +
    [
      asimp([
        thm("crc_cursor_eight"),
        @arith.thm("ADD_CLAUSES"),
        @arith.thm("ADD_ASSOC"),
        @words.thm("WORD_ADD"),
        @words.thm("WORD_ADD_ASSOC"),
      ]),
      @int.asm_arith_tac,
    ],
  )
  [read, read, index, index, index, index, index, index, index, index, finish]
}

///|
/// In source `crc32.wasm.mbt`: local 0 = `m`, local 1 = `ptr`, local 2 = `acc`,
/// local 3 = `rm`, local 4 = `t`, locals 5..7 = `l5..l7`, local 8 = `word(k)`,
/// local 9 = `crc_bits(8192 + (32 - k), word(2147483648))`.
fn src_shift_inv(rank : @kernel.Term) -> @kernel.Term raise {
  let s = src_state_vars()
  let k = src_num_var("k")
  let m = src_word_var("m")
  let acc = src_word_var("acc")
  let x = src_word_var("x")
  let ptr = src_word_var("ptr")
  let rm = src_word_var("rm")
  let t = src_word_var("t")
  let l5 = src_word_var("l5")
  let l6 = src_word_var("l6")
  let l7 = src_word_var("l7")
  let fp = src_frame_var()
  let ctx = s.args() + [k, m, acc, x, ptr, rm, t, l5, l6, l7, fp]
  let p_reg = @quote.elab_term(
    @quote.q("crc_bits(8192+(32-k),word(2147483648))"),
    ctx~,
  )
  let regs = @proofutil.values_term([
    m,
    ptr,
    acc,
    rm,
    t,
    l5,
    l6,
    l7,
    @proofutil.word32(k),
    p_reg,
  ])
  let body = src_conjs([
    @basics.mk_eq(s.lc, regs),
    @quote.elab_term(
      @quote.q(
        "k <= 32 && MOD(val(m),EXP(2,32-k)) == 0 && word_xor(acc,crc_bits(8192+(32-k),m)) == crc_bits(8192,x)",
      ),
      ctx~,
    ),
    rank,
    @quote.elab_term(@quote.q("fp(gs,ms,h)"), ctx~),
  ])
  s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @bool.list_mk_exists(@list.List([k, m, acc]), body),
    ]),
  )
}

///|
fn src_shift_rank() -> @tactics.Tactic raise {
  let k = src_num_var("k")
  let m = src_word_var("m")
  let acc = src_word_var("acc")
  seq([
    strip(),
    arw([]),
    @tactics.exists_tac(k),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([@proofutil.exs_term([k, m, acc]), arw([])]),
      ]),
    ),
  ])
}

///|
fn prove_src_shift_loop(
  code : @kernel.Term,
  bit_eq : @kernel.Thm,
) -> Fragment raise {
  let x = src_word_var("x")
  let ptr = src_word_var("ptr")
  let rm = src_word_var("rm")
  let t = src_word_var("t")
  let l5 = src_word_var("l5")
  let l6 = src_word_var("l6")
  let l7 = src_word_var("l7")
  let fp = src_frame_var()
  let rp = src_assertion("rp")
  let ls = @kernel.mk_var(
    "ls",
    @kernel.mk_type("list", @list.List([@kernel.type_of(rp)])),
  )
  let k = src_num_var("k")
  let rk = src_num_var("rk")
  let m = src_word_var("m")
  let acc = src_word_var("acc")
  let svars = [x, ptr, rm, t, l5, l6, l7, fp, rp, ls]
  let before = src_shift_inv(@basics.mk_eq(k, rk))
  let dec = src_shift_inv(@proofutil.app("<", [k, rk]))
  let init = src_shift_inv(@quote.elab_term(@quote.q("k < 33"), ctx=[k]))
  let done = src_shift_inv(@quote.elab_term(@quote.q("k == 0"), ctx=[k]))
  let ctx = [rk, m, acc, x]

  let step_vc = seq([
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("0 < rk"), ctx~),
      seq([
        @class.asm_cases_tac(@quote.elab_term(@quote.q("rk == 0"), ctx~)),
        @tactics.first(
          @list.List([
            solve(
              seq([
                @tactics.undisch_tac(
                  @quote.elab_term(
                    @quote.q("!((word(rk) : Word[32]) == word(0))"),
                    ctx~,
                  ),
                ),
                arw([]),
              ]),
            ),
            solve(@int.asm_arith_tac),
          ]),
        ),
      ]),
    ),
    @proofutil.exs_term([@quote.elab_term(@quote.q("rk - 1"), ctx~)]),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("32 - (rk - 1) == (32 - rk) + 1"), ctx~),
      @int.asm_arith_tac,
    ),
    @proofutil.have_tm(
      @quote.elab_term(
        @quote.q("8192 + ((32 - rk) + 1) == (8192 + (32 - rk)) + 1"),
        ctx~,
      ),
      @int.asm_arith_tac,
    ),
    @proofutil.have_tm(
      @quote.elab_term(
        @quote.q(
          "crc_bit(crc_bits(8192+(32-rk),word(2147483648))) == crc_bits((8192+(32-rk))+1,word(2147483648))",
        ),
        ctx~,
      ),
      seq([
        @tactics.conv_tac(@equal.rand_conv(@simp.rewr_conv(thm("crc_bits_add")))),
        rw([thm("crc_bits_one")]),
      ]),
    ),
    @proofutil.have_tm(
      @quote.elab_term(
        @quote.q("MOD(val(word_jshl(m,word(1))),EXP(2,(32-rk)+1)) == 0"),
        ctx~,
      ),
      seq([
        @tactics.match_mp_tac(thm("crc_shl1_mod")),
        arw([]),
        @int.asm_arith_tac,
      ]),
    ),
    @proofutil.have_tm(
      @quote.elab_term(
        @quote.q(
          "word_xor(word_xor(acc,word_mul(crc_bits(8192+(32-rk),word(2147483648)),word_jushr(m,word(31)))),crc_bits((8192+(32-rk))+1,word_jshl(m,word(1)))) == crc_bits(8192,x)",
        ),
        ctx~,
      ),
      seq([
        @tactics.mp_tac(
          @proofutil.at_q(
            "crc_shift_step",
            [
              @quote.q("8192+(32-rk)"),
              @quote.q("m"),
              @quote.q("acc"),
              @quote.q("crc_bits(8192+(32-rk),word(2147483648))"),
            ],
            ctx~,
          ),
        ),
        arw([]),
      ]),
    ),
    @proofutil.have_tm(
      @quote.elab_term(
        @quote.q("word_sub((word(rk) : Word[32]),word(1)) == word(rk - 1)"),
        ctx~,
      ),
      seq([
        @tactics.mp_tac(
          @proofutil.at_q(
            "crc_word_decrement",
            [@quote.q("rk"), @quote.q("0"), @quote.q("1")],
            ctx~,
          ),
        ),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("0 + 1 <= rk"), ctx~),
          @int.asm_arith_tac,
        ),
        arw([@arith.thm("SUB_0"), @arith.thm("ADD_CLAUSES")]),
      ]),
    ),
    arw([bit_eq]),
    @int.asm_arith_tac,
  ])

  let exit_vc = seq([
    @proofutil.have_tm(
      @quote.elab_term(
        @quote.q("val((word(rk) : Word[32])) == val((word(0) : Word[32]))"),
        ctx~,
      ),
      arw([]),
    ),
    @proofutil.have_tm(
      @quote.elab_term(
        @quote.q(
          "val((word(rk) : Word[32])) == rk && val((word(0) : Word[32])) == 0",
        ),
        ctx~,
      ),
      seq([
        rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
        calc(),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("rk < 4294967296"), ctx~),
          @int.asm_arith_tac,
        ),
        asimp([@arith.thm("MOD_LT")]),
      ]),
    ),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("rk == 0"), ctx~),
      @int.asm_arith_tac,
    ),
    @logic.subst_only("rk"),
    arw([]),
  ])

  // Build `CONS(dec, ls)` directly without passing a non-fixed `Array` to `src_fragment`.
  let start = @logic.fragment_start()
  let code_list = @lists.mk_list(
    @basics.dest_list(code),
    @kernel.type_of(@basics.dest_list(code).to_array()[0]),
  )
  let env = src_module_env()
  let labels = @proofutil.app("CONS", [dec, ls])
  let goal = src_all(
    env + svars + [rk],
    @proofutil.app("sl_triple_g", env + [rp, before, code_list, done, labels]),
  )
  let safe = @bool.spec_all(
    @logic.sym_prove_term(
      "crc_source_shift_step_body",
      goal,
      [],
      [@int.asm_arith_tac, step_vc, exit_vc],
      kind="lemma",
    ),
  )
  let body = Fragment::{
    safe,
    term: @logic.term_of_bound(src_ok_specs(), safe),
  }
  @logic.fragment_end("crc_source_shift_step_body", start)
  body.src_ranked(
    "crc_source_shift_loop",
    rk,
    @proofutil.nat(32),
    init,
    src_shift_rank(),
    src_shift_rank(),
  )
}

///|
fn src_stripe_sums_at_1024(
  ctx : Array[@kernel.Term],
) -> (@kernel.Term, @kernel.Term, @kernel.Term) raise {
  let s1 = @quote.elab_term(
    @quote.q("crc_upd(word(0),take(1024,drop(val(off)+i+1024,input)))"),
    ctx~,
  )
  let s2 = @quote.elab_term(
    @quote.q("crc_upd(word(0),take(1024,drop(val(off)+i+2048,input)))"),
    ctx~,
  )
  let s3 = @quote.elab_term(
    @quote.q("crc_upd(word(0),take(1024,drop(val(off)+i+3072,input)))"),
    ctx~,
  )
  (s1, s2, s3)
}

///|
fn src_comb_state(c0_tm : @kernel.Term) -> @kernel.Term raise {
  let s = src_state_vars()
  let i = src_num_var("i")
  let tmp = src_word_var("tmp")
  let l8 = src_word_var("l8")
  let l9 = src_word_var("l9")
  let r = src_num_var("r")
  let ctx = s.args() + src_update_domain_vars() + [i, tmp, l8, l9, r]
  let (lim, mem) = src_update_limits_and_mem(s)
  let (s1, s2, s3) = src_stripe_sums_at_1024(ctx)
  let ptr = @quote.elab_term(
    @quote.q("word_add(src,word(val(off)+i+1024))"),
    ctx~,
  )
  let rem = @quote.elab_term(@quote.q("(word(val(n)-i) : Word[32])"), ctx~)
  let regs = @proofutil.values_term([
    c0_tm,
    ptr,
    tmp,
    rem,
    src_word_var("t"),
    s1,
    s2,
    s3,
    l8,
    l9,
  ])
  let body = src_conjs([
    @basics.mk_eq(s.lc, regs),
    @quote.elab_term(
      @quote.q("i + 4096 <= val(n) && DIV(val(n) - i, 4096) == r"),
      ctx~,
    ),
    lim,
    mem,
  ])
  s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @bool.list_mk_exists(@list.List([i, tmp, l8, l9]), body),
    ]),
  )
}

///|
fn src_comb_shift_state(
  c0_tm : @kernel.Term,
  rank : @kernel.Term,
) -> @kernel.Term raise {
  let s = src_state_vars()
  let i = src_num_var("i")
  let k = src_num_var("k")
  let m = src_word_var("m")
  let acc = src_word_var("acc")
  let r = src_num_var("r")
  let ctx = s.args() + src_update_domain_vars() + [i, k, m, acc, r]
  let (lim, mem) = src_update_limits_and_mem(s)
  let (s1, s2, s3) = src_stripe_sums_at_1024(ctx)
  let ptr = @quote.elab_term(
    @quote.q("word_add(src,word(val(off)+i+1024))"),
    ctx~,
  )
  let rem = @quote.elab_term(@quote.q("(word(val(n)-i) : Word[32])"), ctx~)
  let p_reg = @quote.elab_term(
    @quote.q("crc_bits(8192+(32-k),word(2147483648))"),
    ctx~,
  )
  let regs = @proofutil.values_term([
    m,
    ptr,
    acc,
    rem,
    src_word_var("t"),
    s1,
    s2,
    s3,
    @proofutil.word32(k),
    p_reg,
  ])
  let shift_inv_eq = @kernel.vsubst(
    @list.List([(c0_tm, src_word_var("c0_ph"))]),
    @quote.elab_term(
      @quote.q(
        "k <= 32 && MOD(val(m),EXP(2,32-k)) == 0 && word_xor(acc,crc_bits(8192+(32-k),m)) == crc_bits(8192,c0_ph)",
      ),
      ctx=ctx + [src_word_var("c0_ph")],
    ),
  )
  let body = src_conjs([
    @basics.mk_eq(s.lc, regs),
    @quote.elab_term(
      @quote.q("i + 4096 <= val(n) && DIV(val(n) - i, 4096) == r"),
      ctx~,
    ),
    shift_inv_eq,
    rank,
    lim,
    mem,
  ])
  s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @bool.list_mk_exists(@list.List([i, k, m, acc]), body),
    ]),
  )
}

///|
fn src_combine_stage(
  stage : Int,
  rvars : Array[@kernel.Term],
  rp : @kernel.Term,
  c0_tm : @kernel.Term,
  ci_tm : @kernel.Term,
  ls : Array[@kernel.Term],
  enter_ops : Array[@kernel.Term],
  shift_loop : Fragment,
  xor_ops : Array[@kernel.Term],
) -> Fragment raise {
  let s = src_state_vars()
  let i = src_num_var("i")
  let k = src_num_var("k")
  let m = src_word_var("m")
  let acc = src_word_var("acc")
  let r = src_num_var("r")
  let ctx = s.args() + src_update_domain_vars() + [i, k, m, acc, r]
  let (lim, mem) = src_update_limits_and_mem(s)
  let (s1, s2, s3) = src_stripe_sums_at_1024(ctx)
  let ptr = @quote.elab_term(
    @quote.q("word_add(src,word(val(off)+i+1024))"),
    ctx~,
  )
  let rem = @quote.elab_term(@quote.q("(word(val(n)-i) : Word[32])"), ctx~)
  let next_c0 = @proofutil.app(
    "word_xor",
    [@proofutil.app("crc_bits", [@proofutil.nat(8192), c0_tm]), ci_tm],
  )
  let pre = src_comb_state(c0_tm)
  let mid_init = src_comb_shift_state(
    c0_tm,
    @quote.elab_term(@quote.q("k < 33"), ctx=[k]),
  )
  let mid_done = src_comb_shift_state(
    c0_tm,
    @quote.elab_term(@quote.q("k == 0"), ctx=[k]),
  )
  let post = src_comb_state(next_c0)

  let enter = src_fragment(
    "crc_source_combine_enter_\{stage}",
    rvars,
    rp,
    pre,
    enter_ops,
    mid_init,
    ls,
    [
      seq([
        @proofutil.exs_term([i, @proofutil.nat(32)]),
        arw([
          thm("crc_k1024"),
          @arith.thm("SUB_REFL"),
          @arith.thm("ADD_CLAUSES"),
          @arith.thm("EXP"),
          @arith.thm("MOD_1"),
          @words.thm("WORD_XOR_0"),
        ]),
        @int.asm_arith_tac,
      ]),
    ],
  )

  let finish = src_fragment(
    "crc_source_combine_xor_\{stage}",
    rvars,
    rp,
    mid_done,
    xor_ops,
    post,
    ls,
    [
      seq([
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([@arith.thm("SUB_0")]))),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("m == word(0)"), ctx=[m]),
          seq([@tactics.match_mp_tac(thm("crc_mod_2p32_zero")), arw([])]),
        ),
        @logic.subst_only("m"),
        @proofutil.have_tm(
          @basics.mk_eq(
            acc,
            @proofutil.app("crc_bits", [@proofutil.nat(8192), c0_tm]),
          ),
          seq([
            @tactics.rule_assum_tac(
              @simp.rewrite_rule(
                ths([thm("crc_bits_zero"), @words.thm("WORD_XOR_0")]),
              ),
            ),
            arw([]),
          ]),
        ),
        @proofutil.exs_term([i]),
        arw([]),
      ]),
    ],
  )

  let enter_a = @basics.strip_comb(@kernel.concl(enter.safe)).1.to_array()
  let finish_a = @basics.strip_comb(@kernel.concl(finish.safe)).1.to_array()
  let mid_init_tm = enter_a[7]
  let mid_done_tm = finish_a[5]
  let ls_tm = enter_a[8]

  let mem_fr = @basics.list_mk_abs(
    @list.List([s.gs, s.ms, s.h]),
    src_conjs([
      src_conjs([
        @quote.elab_term(
          @quote.q("i + 4096 <= val(n) && DIV(val(n) - i, 4096) == r"),
          ctx~,
        ),
        lim,
      ]),
      mem,
    ]),
  )
  let ls_var = @kernel.mk_var("ls", @kernel.type_of(ls_tm))
  let inst_map = @list.List([
    (c0_tm, src_word_var("x")),
    (ptr, src_word_var("ptr")),
    (rem, src_word_var("rm")),
    (s1, src_word_var("l5")),
    (s2, src_word_var("l6")),
    (s3, src_word_var("l7")),
    (mem_fr, src_frame_var()),
    (ls_tm, ls_var),
  ])
  let sh_safe_i = @equal.conv_rule(
    beta(),
    @kernel.inst_rule(inst_map, shift_loop.safe),
  )
  let sh_term_i = @equal.conv_rule(
    beta(),
    @kernel.inst_rule(inst_map, shift_loop.term),
  )
  let sh_a = @basics.strip_comb(@kernel.concl(sh_safe_i)).1.to_array()
  let sh_code = sh_a[6]
  let sh_b = @kernel.rand(@kernel.concl(sh_term_i))

  let ex_pre = @equal.rhs(
    @kernel.concl(
      beta()(
        s.bind(@bool.mk_exists(i, src_apply(sh_a[5], s.args()))),
      ),
    ),
  )
  let sh_safe = @tactics.prove(
    @proofutil.app(
      "sl_triple_g",
      sh_a[:5].to_owned() + [mid_init_tm, sh_code, mid_done_tm, ls_tm],
    ),
    seq([
      @tactics.match_mp_tac(thm("sl_pre_g")),
      @tactics.exists_tac(ex_pre),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            @logic.beta_goal(),
            strip(),
            @proofutil.exs_term([i]),
            arw([]),
            @proofutil.exs_term([k, m, acc]),
            arw([]),
          ]),
          seq([
            @logic.intro_tac(),
            @tactics.match_mp_tac(thm("sl_conseq_g")),
            @tactics.exists_tac(sh_a[5]),
            @tactics.exists_tac(sh_a[7]),
            @tactics.exists_tac(sh_a[8]),
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.first(
              @list.List([
                solve(@tactics.accept_tac(sh_safe_i)),
                solve(seq([@logic.beta_goal(), strip(), arw([])])),
                solve(
                  seq([
                    @logic.beta_goal(),
                    strip(),
                    arw([]),
                    @proofutil.exs_term([i, k, m, acc]),
                    arw([]),
                  ]),
                ),
                solve(rw([@lists.thm("LENGTH")])),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )

  let ok_tm = @kernel.concl(src_ok_specs())
  let hprop_ty = @quote.elab_type(
    @quote.qty("((Num) -> Option[Word[8]]) -> Bool"),
  )
  let heap_ty = @quote.elab_type(@quote.qty("(Num) -> Option[Word[8]]"))
  let fr_v = @kernel.mk_var("fr", hprop_ty)
  let j_v = src_num_var("j")
  let h1 = @kernel.mk_var("h1", heap_ty)
  let h2 = @kernel.mk_var("h2", heap_ty)
  let h1p = @kernel.mk_var("h1'", heap_ty)
  let h2p = @kernel.mk_var("h2'", heap_ty)
  let h1pp = @kernel.mk_var("h1''", heap_ty)
  let h2pp = @kernel.mk_var("h2''", heap_ty)
  let sh_term = @bool.mp(
    @tactics.prove(
      @bool.mk_imp(
        ok_tm,
        @proofutil.app(
          "sl_term",
          [sh_a[1], sh_a[2], sh_a[3], mid_init_tm, sh_code, sh_b],
        ),
      ),
      seq([
        @tactics.disch_tac,
        rw([thm("sl_term"), thm("keep"), thm("lift"), thm("star")]),
        strip(),
        @tactics.mp_tac(@bool.gen(i, @bool.disch(ok_tm, sh_term_i))),
        @tactics.disch_then(th => @tactics.mp_tac(@bool.spec(i, th))),
        arw([thm("sl_term"), thm("keep"), thm("lift"), thm("star")]),
        @tactics.disch_then(th => @tactics.match_mp_tac(th)),
        @proofutil.exs_term([fr_v]),
        arw([]),
        @proofutil.exs_term([j_v]),
        arw([]),
        @proofutil.exs_term([h1, h2]),
        arw([]),
        @logic.beta_goal(),
        @proofutil.exs_term([k, m, acc]),
        arw([]),
        @proofutil.exs_term([h1p, h2p]),
        arw([]),
        @proofutil.exs_term([h1pp, h2pp]),
        arw([]),
      ]),
    ),
    src_ok_specs(),
  )

  enter.src_then({ safe: sh_safe, term: sh_term }).src_then(finish)
}

///|
fn prove_update_source(bit_eq : @kernel.Thm) -> Unit raise {
  let code = crc32_update_raw_func.code_term()
  let s = src_state_vars()
  let domain_vars = src_update_domain_vars()
  let args = src_value_var("args")
  let rp = src_assertion("rp")
  let i = src_num_var("i")
  let j = src_num_var("j")
  let r = src_num_var("r")
  let rs = src_num_var("rs")
  let n = src_word_var("n")
  let zeros = src_zeros_term(5)
  let (lim, mem) = src_update_limits_and_mem(s)
  let ctx = s.args() + domain_vars + [args, i, j, r, rs]

  let fprop_pred = @basics.list_mk_abs(
    @list.List([args, s.gs, s.ms, s.h]),
    src_conjs([
      @quote.elab_term(
        @quote.q(
          "args == [V_num(ConstInt32(c)),V_num(ConstInt32(src)),V_num(ConstInt32(off)),V_num(ConstInt32(n)),V_num(ConstInt32(t))]",
        ),
        ctx~,
      ),
      lim,
      mem,
    ]),
  )
  let pre = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @basics.mk_eq(s.lc, @proofutil.app("APPEND", [args, zeros])),
      @quote.elab_term(
        @quote.q(
          "args == [V_num(ConstInt32(c)),V_num(ConstInt32(src)),V_num(ConstInt32(off)),V_num(ConstInt32(n)),V_num(ConstInt32(t))]",
        ),
        ctx~,
      ),
      lim,
      mem,
    ]),
  )
  let post = s.bind(
    src_conjs([
      @quote.elab_term(
        @quote.q(
          "vs == [V_num(ConstInt32(crc32_public(c,take(val(n),drop(val(off),input)))))]",
        ),
        ctx~,
      ),
      mem,
    ]),
  )

  // Decompose top-level `crc32_update_raw_func` body:
  // `ops[:8]` (entry), `ops[8]` (`Block(Empty, [Loop(Empty, fw_loop_ops)])`),
  // `ops[9]` (8-byte loop), `ops[10]` (1-byte loop), `ops[11:]` (final `xor -1`).
  let top_ops = @basics.dest_list(code).to_array()
  assert_eq(top_ops.length(), 14)
  let start_ops = top_ops[:8].to_owned()
  let fw_block_inner = @basics.dest_list(
    @basics.strip_comb(top_ops[8]).1.to_array()[1],
  ).to_array()
  assert_eq(fw_block_inner.length(), 1)
  let fw_loop_body_list = @basics.strip_comb(fw_block_inner[0]).1.to_array()[1]
  let fw_ops = @basics.dest_list(fw_loop_body_list).to_array()
  let eight_loop_body = @basics.strip_comb(top_ops[9]).1.to_array()[1]
  let tail_loop_body = @basics.strip_comb(top_ops[10]).1.to_array()[1]
  let finish_ops = top_ops[11:].to_owned()

  let init_inv = src_fold_inv(
    @quote.elab_term(@quote.q("val(n) - i < val(n) + 1"), ctx~),
  )
  let completed_inv = src_fold_inv(
    @quote.elab_term(@quote.q("val(n) <= i"), ctx~),
  )

  let vars_rp = domain_vars + [rp]
  let rvars = vars_rp + [r]

  let enter_frag = src_fragment(
    "crc_source_fold_enter",
    vars_rp + [args],
    rp,
    pre,
    start_ops,
    init_inv,
    [rp],
    [
      seq([
        @proofutil.exs_term([@proofutil.nat(0)]),
        rw([
          thm("crc_cursor_start"),
          @arith.thm("SUB_0"),
          @arith.thm("ADD_CLAUSES"),
          @words.thm("WORD_VAL"),
          @words.thm("WORD_ADD_0"),
        ]),
        @int.asm_arith_tac,
      ]),
    ],
    rws=[thm("xor_ones")],
  )

  // Decompose `fw_ops`: `fw_ops[:4]` is `LocalGet(3); I32Const(4096); I32LtU; BrIf(1)`,
  // followed by stripe setup + stripe loop + 3 shift-1024 combine stages + exit (`Br(0)`).
  let fw_guard_ops = fw_ops[:4].to_owned()
  let fw_rest = fw_ops[4:].to_owned()
  let (stripe_enter_ops, stripe_loop_code, after_stripe) = split_loop(
    @lists.mk_list(@list.List(fw_rest), @kernel.type_of(fw_rest[0])),
  )
  let (comb1_enter, sh1_code, after_sh1) = split_loop(
    @lists.mk_list(@list.List(after_stripe), @kernel.type_of(after_stripe[0])),
  )
  let (comb1_xor_and_comb2_enter, sh2_code, after_sh2) = split_loop(
    @lists.mk_list(@list.List(after_sh1), @kernel.type_of(after_sh1[0])),
  )
  let (comb2_xor_and_comb3_enter, sh3_code, after_sh3) = split_loop(
    @lists.mk_list(@list.List(after_sh2), @kernel.type_of(after_sh2[0])),
  )
  assert_true(@basics.aconv(sh1_code, sh2_code))
  assert_true(@basics.aconv(sh1_code, sh3_code))
  let comb1_xor = comb1_xor_and_comb2_enter[:4].to_owned()
  let comb2_enter = comb1_xor_and_comb2_enter[4:].to_owned()
  let comb2_xor = comb2_xor_and_comb3_enter[:4].to_owned()
  let comb3_enter = comb2_xor_and_comb3_enter[4:].to_owned()
  let comb3_xor = after_sh3[:4].to_owned()
  let fw_exit_ops = after_sh3[4:].to_owned()

  let lookups = [
    "low7", "low6", "low5", "high4", "low3", "low2", "low1", "high0", "low0",
  ]
  let lookup_rws = [thm("crc_slices_length")] +
    lookups.map(nm => thm("crc_lookup_" + nm))

  let shift_loop = prove_src_shift_loop(sh1_code, bit_eq)

  let fw_before = src_fold_inv(
    @quote.elab_term(@quote.q("DIV(val(n) - i, 4096) == r"), ctx~),
  )
  let fw_dec = src_fold_inv(
    @quote.elab_term(@quote.q("DIV(val(n) - i, 4096) < r"), ctx~),
  )
  // Inside `block { loop { ... } }`, label 0 is `fw_dec` (loop head), label 1 is `init_inv` (block exit), label 2 is `rp`.
  let fw_loop_ls = [fw_dec, init_inv, rp]
  let fw_entered = src_fold_inv(
    @quote.elab_term(
      @quote.q("i + 4096 <= val(n) && DIV(val(n) - i, 4096) == r"),
      ctx~,
    ),
  )

  let fw_guard = src_fragment(
    "crc_source_fourway_guard",
    rvars,
    rp,
    fw_before,
    fw_guard_ops,
    fw_entered,
    fw_loop_ls,
    [
      seq([src_fold_facts(), @proofutil.exs_term([i]), arw([]), @int.asm_arith_tac]),
      seq([src_fold_facts(), @proofutil.exs_term([i]), arw([]), @int.asm_arith_tac]),
    ],
  )

  let st_init = src_stripe_inv(
    @quote.elab_term(@quote.q("128 - j < 129"), ctx~),
  )
  let st_before = src_stripe_inv(
    @quote.elab_term(@quote.q("128 - j == rs"), ctx~),
  )
  let st_dec = src_stripe_inv(
    @quote.elab_term(@quote.q("128 - j < rs"), ctx~),
  )
  let st_done = src_stripe_inv(
    @quote.elab_term(@quote.q("128 <= j"), ctx~),
  )

  let fw_enter = src_fragment(
    "crc_source_fourway_enter",
    rvars,
    rp,
    fw_entered,
    stripe_enter_ops,
    st_init,
    fw_loop_ls,
    [
      seq([
        @proofutil.exs_term([i, @proofutil.nat(0)]),
        @proofutil.have_tm(
          @quote.elab_term(
            @quote.q("word_not((word(4294967295) : Word[32])) == word(0)"),
          ),
          seq([rw([@equal.gsym(thm("xor_ones"))]), @words.word_bitwise_tac]),
        ),
        arw([
          thm("crc_cursor_start"),
          @arith.thm("MULT_CLAUSES"),
          @arith.thm("SUB_0"),
          @arith.thm("ADD_CLAUSES"),
        ]),
        @int.asm_arith_tac,
      ]),
    ],
  )

  // Decompose `stripe_loop_code`: `[LocalGet(8), If(Empty, st_if_body, [])]`.
  // Each stripe ends with `I32Xor; I32Xor; I32Xor; LocalSet(0|5|6|7)`.
  let st_ops = @basics.dest_list(stripe_loop_code).to_array()
  assert_eq(st_ops.length(), 2)
  let st_if_body = @basics.dest_list(
    @basics.strip_comb(st_ops[1]).1.to_array()[1],
  ).to_array()
  let set_cuts : Array[Int] = []
  for idx, op in st_if_body {
    if idx >= 2 &&
      @logic.head_name(op) == "Local_set" &&
      @logic.head_name(st_if_body[idx - 1]) == "Binop" &&
      @logic.head_name(st_if_body[idx - 2]) == "Binop" {
      set_cuts.push(idx + 1)
    }
  }
  assert_eq(set_cuts, [88, 176, 264, 352])
  let st_s0_ops = st_if_body[:set_cuts[0]].to_owned()
  let st_s1_ops = st_if_body[set_cuts[0]:set_cuts[1]].to_owned()
  let st_s2_ops = st_if_body[set_cuts[1]:set_cuts[2]].to_owned()
  let st_s3_ops = st_if_body[set_cuts[2]:set_cuts[3]].to_owned()
  let st_adv_ops = st_if_body[set_cuts[3]:].to_owned()

  let st_loop_ls = [st_dec] + fw_loop_ls
  let st_if_ls = [st_done] + st_loop_ls
  let st_rules = ["st_crc_tab_load", "crc_source_input_load"] + @logic.step_rules
  let st_vars = rvars + [rs]

  let st_stage0 = src_stripe_stage(0, 0, 0, 0)
  let st_stage1 = src_stripe_stage(8, 0, 0, 0)
  let st_stage2 = src_stripe_stage(8, 8, 0, 0)
  let st_stage3 = src_stripe_stage(8, 8, 8, 0)
  let st_stage4 = src_stripe_stage(8, 8, 8, 8)

  let st_guard = src_fragment(
    "crc_source_stripe_guard",
    st_vars,
    rp,
    st_before,
    [st_ops[0]],
    src_guarded_pre(st_stage0, st_done),
    st_loop_ls,
    [
      seq([
        src_fold_facts(),
        @class.cond_cases_tac,
        seq([
          src_fold_facts(),
          @proofutil.exs_term([i, j]),
          arw([]),
          @int.asm_arith_tac,
        ]),
      ]),
    ],
  )
  let st_f0 = src_fragment(
    "crc_source_stripe_0",
    st_vars,
    rp,
    st_stage0,
    st_s0_ops,
    st_stage1,
    st_if_ls,
    src_one_stripe_vcs(0),
    rules=st_rules,
    rws=lookup_rws,
  )
  let st_f1 = src_fragment(
    "crc_source_stripe_1",
    st_vars,
    rp,
    st_stage1,
    st_s1_ops,
    st_stage2,
    st_if_ls,
    src_one_stripe_vcs(1024),
    rules=st_rules,
    rws=lookup_rws,
  )
  let st_f2 = src_fragment(
    "crc_source_stripe_2",
    st_vars,
    rp,
    st_stage2,
    st_s2_ops,
    st_stage3,
    st_if_ls,
    src_one_stripe_vcs(2048),
    rules=st_rules,
    rws=lookup_rws,
  )
  let st_f3 = src_fragment(
    "crc_source_stripe_3",
    st_vars,
    rp,
    st_stage3,
    st_s3_ops,
    st_stage4,
    st_if_ls,
    src_one_stripe_vcs(3072),
    rules=st_rules,
    rws=lookup_rws,
  )
  let st_adv = src_fragment(
    "crc_source_stripe_adv",
    st_vars,
    rp,
    st_stage4,
    st_adv_ops,
    st_done,
    st_if_ls,
    [
      seq([
        @logic.subst_only("rs"),
        src_fold_facts(),
        @proofutil.exs_term([
          i,
          @quote.elab_term(@quote.q("j + 1"), ctx=[j]),
        ]),
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("8 * (j + 1) == 8 * j + 8"), ctx=[j]),
          @int.asm_arith_tac,
        ),
        @proofutil.have_tm(
          @quote.elab_term(
            @quote.q(
              "word_sub((word(1024 - 8 * j) : Word[32]), word(8)) == word(1024 - (8 * j + 8))",
            ),
            ctx=[j],
          ),
          seq([
            @tactics.mp_tac(
              @proofutil.at_q(
                "crc_word_decrement",
                [@quote.q("1024"), @quote.q("8 * j"), @quote.q("8")],
                ctx=[j],
              ),
            ),
            @proofutil.have_tm(
              @quote.elab_term(@quote.q("8 * j + 8 <= 1024"), ctx=[j]),
              @int.asm_arith_tac,
            ),
            arw([]),
          ]),
        ),
        val_words_tac(),
        asimp([
          @arith.thm("ADD_CLAUSES"),
          @arith.thm("ADD_ASSOC"),
          @words.thm("WORD_ADD"),
          @words.thm("WORD_ADD_ASSOC"),
        ]),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let stripe_body = st_guard.src_then(
    st_f0
    .src_then(st_f1)
    .src_then(st_f2)
    .src_then(st_f3)
    .src_then(st_adv)
    .src_guarded(),
  )
  let stripe_loop = stripe_body.src_ranked(
    "crc_source_stripe_loop",
    rs,
    @proofutil.nat(128),
    st_init,
    src_stripe_rank(),
    src_stripe_rank(),
  )

  let s0 = @quote.elab_term(
    @quote.q("crc_cursor(c,input,val(off),i+1024)"),
    ctx~,
  )
  let (s1, s2, s3) = src_stripe_sums_at_1024(ctx)
  let pre_comb = src_comb_state(s0)
  let tmp_v = src_word_var("tmp")
  let l9_v = src_word_var("l9")
  let bridge_th = @tactics.prove(
    src_all(
      rvars + s.args(),
      @bool.mk_imp(src_apply(st_done, s.args()), src_apply(pre_comb, s.args())),
    ),
    seq([
      @logic.beta_goal(),
      strip(),
      @proofutil.have_tm(
        @quote.elab_term(@quote.q("j == 128"), ctx=[j]),
        @int.asm_arith_tac,
      ),
      @logic.subst_only("j"),
      arw([]),
      @proofutil.exs_term([
        i,
        tmp_v,
        @proofutil.word32(@proofutil.nat(0)),
        l9_v,
      ]),
      @proofutil.have_tm(
        @quote.elab_term(
          @quote.q("word_not((word(4294967295) : Word[32])) == word(0)"),
        ),
        seq([rw([@equal.gsym(thm("xor_ones"))]), @words.word_bitwise_tac]),
      ),
      @proofutil.have_tm(
        @quote.elab_term(@quote.q("8 * 128 == 1024")),
        calc(),
      ),
      arw([thm("crc_cursor"), @arith.thm("SUB_REFL")]),
    ]),
  )
  let bridge_spec = @bool.spec_all(bridge_th)
  let st_a = @basics.strip_comb(@kernel.concl(stripe_loop.safe)).1.to_array()
  let st_safe_bridged = @tactics.prove(
    @proofutil.app("sl_triple_g", st_a[:7].to_owned() + [pre_comb, st_a[8]]),
    seq([
      @tactics.match_mp_tac(thm("sl_conseq_g")),
      @tactics.exists_tac(st_a[5]),
      @tactics.exists_tac(st_a[7]),
      @tactics.exists_tac(st_a[8]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          solve(@tactics.accept_tac(stripe_loop.safe)),
          solve(seq([strip(), arw([])])),
          solve(seq([strip(), @tactics.match_mp_tac(bridge_spec), arw([])])),
          solve(rw([@lists.thm("LENGTH")])),
          solve(seq([strip(), arw([])])),
        ]),
      ),
    ]),
  )
  let stripe_bridged = Fragment::{
    safe: st_safe_bridged,
    term: stripe_loop.term,
  }

  let mk_comb_expr = (prev : @kernel.Term, sk : @kernel.Term) => {
    @proofutil.app(
      "word_xor",
      [@proofutil.app("crc_bits", [@proofutil.nat(8192), prev]), sk],
    )
  }
  let c1_tm = mk_comb_expr(s0, s1)
  let c2_tm = mk_comb_expr(c1_tm, s2)
  let c3_tm = mk_comb_expr(c2_tm, s3)
  let comb1 = src_combine_stage(
    1, rvars, rp, s0, s1, fw_loop_ls, comb1_enter, shift_loop, comb1_xor,
  )
  let comb2 = src_combine_stage(
    2, rvars, rp, c1_tm, s2, fw_loop_ls, comb2_enter, shift_loop, comb2_xor,
  )
  let comb3 = src_combine_stage(
    3, rvars, rp, c2_tm, s3, fw_loop_ls, comb3_enter, shift_loop, comb3_xor,
  )
  let post_comb = src_comb_state(c3_tm)

  let fw_exit = src_fragment(
    "crc_source_fourway_exit",
    rvars,
    rp,
    post_comb,
    fw_exit_ops,
    init_inv,
    fw_loop_ls,
    [
      seq([
        @logic.subst_only("r"),
        @proofutil.exs_term([
          @quote.elab_term(@quote.q("i + 4096"), ctx=[i]),
        ]),
        @proofutil.have_tm(
          @quote.elab_term(
            @quote.q("val(off) + i + 4096 <= LENGTH(input)"),
            ctx~,
          ),
          @int.asm_arith_tac,
        ),
        @proofutil.have_tm(
          @quote.elab_term(
            @quote.q("val(off) + i + 1024 + 3072 == val(off) + i + 4096"),
            ctx~,
          ),
          @int.asm_arith_tac,
        ),
        @proofutil.have_tm(
          @quote.elab_term(
            @quote.q("DIV(val(n) - (i + 4096), 4096) < DIV(val(n) - i, 4096)"),
            ctx~,
          ),
          seq([
            @proofutil.have_tm(
              @quote.elab_term(
                @quote.q("val(n) - (i + 4096) == (val(n) - i) - 4096"),
                ctx~,
              ),
              @int.asm_arith_tac,
            ),
            arw([]),
            @tactics.match_mp_tac(thm("crc_div4096_step")),
            @int.asm_arith_tac,
          ]),
        ),
        val_words_tac(),
        asimp([
          thm("crc_combine_4way"),
          thm("crc_word_decrement"),
          @arith.thm("ADD_CLAUSES"),
          @arith.thm("ADD_ASSOC"),
          @equal.gsym(@words.thm("WORD_ADD")),
          @equal.gsym(@words.thm("WORD_ADD_ASSOC")),
        ]),
        @int.asm_arith_tac,
      ]),
    ],
  )

  let fold_temps = ["tmp", "l5", "l6", "l7", "l8", "l9"].map(src_word_var)
  let fw_rank = () => {
    seq([
      strip(),
      arw([]),
      @tactics.exists_tac(
        @quote.elab_term(@quote.q("DIV(val(n) - i, 4096)"), ctx~),
      ),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            @tactics.mp_tac(
              @proofutil.at_q(
                "crc_div4096_mono",
                [@quote.q("val(n) - i"), @quote.q("val(n)")],
                ctx~,
              ),
            ),
            @proofutil.have_tm(
              @quote.elab_term(@quote.q("val(n) - i <= val(n)"), ctx~),
              @int.asm_arith_tac,
            ),
            arw([]),
            @int.asm_arith_tac,
          ]),
          seq([@proofutil.exs_term([i] + fold_temps), arw([])]),
        ]),
      ),
    ])
  }

  let fw_loop = fw_guard
    .src_then(fw_enter)
    .src_then(stripe_bridged)
    .src_then(comb1)
    .src_then(comb2)
    .src_then(comb3)
    .src_then(fw_exit)
    .src_ranked(
      "crc_source_fourway_loop",
      r,
      @quote.elab_term(@quote.q("DIV(val(n), 4096)"), ctx~),
      init_inv,
      fw_rank(),
      fw_rank(),
    )

  // Bound `(DIV(val(n), 4096) + 1) * C_fw` linearly before wrapping in `.src_block()`.
  let fw_ta = @basics.strip_comb(@kernel.concl(fw_loop.term)).1.to_array()
  let fw_iter_cost_tm = @equal.rhs(
    @kernel.concl(@calc_num.num_reduce_conv(@kernel.rand(fw_ta[5]))),
  )
  let fw_iter_cost = @nums.dest_small_numeral(fw_iter_cost_tm)
  let fw_slope = (fw_iter_cost + 4095L) / 4096L
  let a_num = src_num_var("a")
  let fw_lin_for = (arg : @kernel.Term) => {
    @proofutil.app(
      "+",
      [
        fw_iter_cost_tm,
        @proofutil.app("*", [@nums.mk_small_numeral(fw_slope), arg]),
      ],
    )
  }
  let fw_div_bound = @logic.lemma_term(
    "crc_source_div4096_bound",
    src_all(
      [a_num],
      @proofutil.app(
        "<=",
        [
          @proofutil.app(
            "*",
            [
              @quote.elab_term(@quote.q("DIV(a, 4096) + 1"), ctx=[a_num]),
              @kernel.rand(fw_ta[5]),
            ],
          ),
          fw_lin_for(a_num),
        ],
      ),
    ),
    seq([
      gen(),
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List([a_num, @proofutil.nat(4096)]),
          @arith.thm("DIVISION"),
        ),
      ),
      rw([@logic.arith_q(@quote.q("!(4096 == 0)"))]),
      @int.asm_arith_tac,
    ]),
  )
  let val_n = @proofutil.app("val", [n])
  let fw_term_lin = @bool.mp(
    @bool.mp(
      @bool.ispecl(
        @list.List(fw_ta + [fw_lin_for(val_n)]),
        thm("crc_term_mono"),
      ),
      @bool.ispec(val_n, fw_div_bound),
    ),
    fw_loop.term,
  )
  let fourway = Fragment::{ safe: fw_loop.safe, term: fw_term_lin }.src_block()

  let run_tail_loop = (
    k : Int,
    loop_code : @kernel.Term,
    after : @kernel.Term,
  ) => {
    let name = "crc_source_fold_\{k}"
    let before = src_fold_inv(
      @quote.elab_term(@quote.q("val(n) - i == r"), ctx~),
    )
    let dec = src_fold_inv(
      @quote.elab_term(@quote.q("val(n) - i < r"), ctx~),
    )
    let b = src_fragment(
      name,
      rvars,
      rp,
      before,
      @basics.dest_list(loop_code).to_array(),
      after,
      [dec, rp],
      src_fold_vcs(k),
      rules=[
        "st_crc_tab_load", "crc_source_input_load", "st_crc_byte_load",
      ] +
      @logic.step_rules,
      rws=lookup_rws,
    )
    b.src_ranked(
      name + "_loop",
      r,
      val_n,
      init_inv,
      src_fold_rank(),
      src_fold_rank(),
    )
  }
  let words_frag = run_tail_loop(8, eight_loop_body, init_inv)
  let bytes_frag = run_tail_loop(1, tail_loop_body, completed_inv)
  let end_frag = src_fragment(
    "crc_source_fold_finish",
    vars_rp,
    rp,
    completed_inv,
    finish_ops,
    post,
    [rp],
    [
      seq([
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("i == val(n)"), ctx~),
          @int.asm_arith_tac,
        ),
        arw([thm("crc32_public"), thm("crc_cursor")]),
      ]),
    ],
    rws=[thm("xor_ones")],
  )

  let full_proof = enter_frag
    .src_then(fourway)
    .src_then(words_frag)
    .src_then(bytes_frag)
    .src_then(end_frag)

  // Normalize the purely linear bound `raw_cost` to `A + B * val(n)`.
  let normalize_linear = (closed_th : @kernel.Thm) => {
    let raw_cost = @kernel.rand(@kernel.concl(closed_th))
    let c0_tm = @equal.rhs(
      @kernel.concl(
        @equal.thenc(@words.word_reduce_conv, @calc_num.num_reduce_conv)(
          @kernel.vsubst(
            @list.List([(@proofutil.word32(@proofutil.nat(0)), n)]),
            raw_cost,
          ),
        ),
      ),
    )
    let c1_tm = @equal.rhs(
      @kernel.concl(
        @equal.thenc(@words.word_reduce_conv, @calc_num.num_reduce_conv)(
          @kernel.vsubst(
            @list.List([(@proofutil.word32(@proofutil.nat(1)), n)]),
            raw_cost,
          ),
        ),
      ),
    )
    let c0_n = @nums.dest_small_numeral(c0_tm)
    let c1_n = @nums.dest_small_numeral(c1_tm)
    let slope_n = c1_n - c0_n
    let simp_cost = @proofutil.app(
      "+",
      [c0_tm, @proofutil.app("*", [@nums.mk_small_numeral(slope_n), val_n])],
    )
    let eq_th = @tactics.prove(
      @basics.mk_eq(raw_cost, simp_cost),
      @int.arith_tac,
    )
    @simp.pure_once_rewrite_rule(ths([eq_th]))(closed_th)
  }

  close_source_total(
    "crc32_update_source",
    crc32_update_raw_func,
    zeros,
    @kernel.type_of(fprop_pred),
    pre,
    post,
    domain_vars,
    args,
    full_proof,
    normalize_linear,
    code_doc="Inline crc32_update_raw from zlib.wasm/raw/crc32/crc32.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="For every public seed, borrowed input slice, and valid 8192-byte eight-slice CRC-32 table, inline WAT crc32_update_raw (4-way 4096-byte striped slicing + GF(2) shift-1024 combine + 8-byte slicing + 1-byte tail) preserves the table, input, and frame and terminates with the reflected IEEE CRC-32.",
  )
}

///|
fn prove_source() -> Unit raise {
  let bit_eq = prove_source_rules()
  prove_init_table_source(bit_eq)
  prove_update_source(bit_eq)
}

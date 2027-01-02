// Total-correctness proofs for all 7 `#hol.wat` source inline-WAT kernels in
// `zlib.wasm/gzip/internal/kernel/framing.wasm.mbt`:
// `preflight`, `fixed`, `terminated`, `header_count`, `header_end`, `trailer`,
// and `consumed`.
//
// Built directly from the lifted `@wasm.WasmFunc` values using typed
// `@kernel.Term`s and compile-time `@quote` elaboration, reusing the
// RFC 1952 specifications and separation-logic lemmas of `gzipproof`
// and `@compressspec`.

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
fn src_all(
  vars : Array[@kernel.Term],
  body : @kernel.Term,
) -> @kernel.Term raise {
  @bool.list_mk_forall(@list.List(vars), body)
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
  let n = src_num_var("n_step")
  @kernel.assume_rule(
    src_all([n], @proofutil.app("specs_ok", [n] + src_module_env())),
  )
}

///|
fn src_no_calls() -> @kernel.Term raise {
  let pred_ty = @quote.elab_type(
    @quote.qty(
      "(List[Value], List[Value], Num, (Num) -> Option[Word[8]]) -> Bool",
    ),
  )
  @basics.list_mk_abs(
    @list.List([
      src_num_var("addr"),
      @kernel.mk_var("P", pred_ty),
      @kernel.mk_var("Q", pred_ty),
    ]),
    @quote.elab_term(@quote.q("false")),
  )
}

///|
fn src_prove(
  tag : String,
  goal : @kernel.Term,
  tac : @tactics.Tactic,
) -> @kernel.Thm raise {
  @tactics.prove(goal, seq([tac, @logic.show_goal(tag)])) catch {
    e =>
      raise Failure(tag + ": " + e.to_string() + "\n  goal: " + @logic.show(goal))
  }
}

///|
fn src_use_words() -> @tactics.Tactic {
  @logic.use_eqs(t => {
    guard @logic.args_of(t, "=", 2) is Some([lhs, _]) else { return false }
    ["word_and", "word_add", "word_sub", "word_jushr", "word_jshl"].contains(
      @logic.head_name(lhs),
    )
  })
}

///|
fn source_rules() -> Unit raise {
  let _ = lemma_q(
    "gzip_zval",
    @quote.q("∀ m : Num, m < 4294967296 → val((word(m) : Word[32])) == m"),
    seq([
      strip(),
      rw([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]),
      calc(),
      asimp([@arith.thm("MOD_LT")]),
    ]),
  )
  let _ = lemma_q(
    "gzip_word_sub",
    @quote.q(
      "∀ a : Num, ∀ k : Num, k <= a → word_sub((word(a) : Word[32]),word(k)) == word(a-k)",
    ),
    seq([strip(), arw([@words.thm("WORD_SUB")])]),
  )
  let _ = lemma_q(
    "gzip_half",
    @quote.q(
      "∀ x : Word[8], ∀ y : Word[8], word_add((word_zx(x) : Word[32]),word_jshl(word_zx(y),word(8))) == word(val(x)+256*val(y))",
    ),
    seq([
      rw([
        @words.thm("word_jshl"),
        @words.thm("word_zx"),
        @equal.gsym(@words.thm("WORD_ADD")),
        @words.thm("WORD_SHL_WORD"),
        @words.thm("VAL_WORD"),
        @words.thm("DIMINDEX_32"),
      ]),
      calc(),
      rw([]),
    ]),
  )
  let _ = lemma_q(
    "gzip_sub_lt",
    @quote.q(
      "∀ x : Num, ∀ y : Num, ∀ z : Num, y <= x && x < 4294967296 && z < 4294967296 → (word_ult((word_sub(word(x),word(y)) : Word[32]),word(z)) == (x < y+z))",
    ),
    seq([
      strip(),
      @logic.have_q(@quote.q("(y : Num) < 4294967296"), @int.asm_arith_tac),
      rw([thm("val_ult"), @words.thm("VAL_WORD_SUB_CASES")]),
      asimp([thm("gzip_zval")]),
      @int.asm_arith_tac,
    ]),
  )
  let push = lemma_q(
    "gzip_push",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value],
        #|∀ R : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ ys : List[Value],
        #|∀ vs : List[Value], ∀ lc : List[Value], ∀ gs : List[Value],
        #|∀ ms : Num, ∀ h : (Num) -> Option[Word[8]],
        #|  (∃ xs : List[Value], vs == APPEND(xs,ys) && st(v,l,R,xs,lc,gs,ms,h)) ==
        #|  st(APPEND(v,ys),l,R,vs,lc,gs,ms,h)
      ),
    ),
    seq([rw([thm("st")]), @meson.meson_tac(ths([]))]),
  )
  let v_var = src_value_var("v")
  let l_var = src_value_var("l")
  let r_reg = @kernel.mk_var(
    "R",
    @quote.elab_type(
      @quote.qty("(List[Value], Num, (Num) -> Option[Word[8]]) -> Bool"),
    ),
  )
  let x_val = @kernel.mk_var("x", @quote.elab_type(@quote.qty("Value")))
  let y_val = @kernel.mk_var("y", @quote.elab_type(@quote.qty("Value")))
  let c_w32 = src_word_var("c")
  let pick = @proofutil.at_term("sl_select", [
    @proofutil.app("st", [v_var, l_var, r_reg]),
    @quote.elab_term(@quote.q("(NONE : Option[Valtype])")),
    x_val,
    y_val,
    c_w32,
  ])
  @logic.record(
    "gzip_select",
    @bool.gen_all(@simp.rewrite_rule(ths([push]))(pick)),
  )
  let (sassn_ty, _) = @basics.dest_fun_ty(
    @kernel.type_of(@proofutil.app("sl_triple_g", src_module_env())),
  )
  let rp = @kernel.mk_var("rp", sassn_ty)
  let env = src_module_env() + [rp]
  let s = src_state_vars()
  let r = src_num_var("r")
  let t = src_num_var("t")
  let limit = src_num_var("limit")
  let family = @basics.mk_fun_ty(@kernel.type_of(r), sassn_ty)
  let ranked = @kernel.mk_var("ranked", family)
  let smaller = @kernel.mk_var("smaller", family)
  let bs = @kernel.mk_var("bs", @quote.elab_type(@quote.qty("List[B_e]")))
  let post_var = @kernel.mk_var("q", sassn_ty)
  let pre_var = @kernel.mk_var("p", sassn_ty)
  let labels = @kernel.mk_var(
    "ls",
    @kernel.mk_type("list", @list.List([sassn_ty])),
  )
  let nil = @proofutil.value_list([])
  let rest = [s.lc, s.gs, s.ms, s.h]
  let apply_tm = (f : @kernel.Term, xs : Array[@kernel.Term]) => {
    @basics.list_mk_comb(f, @list.List(xs))
  }
  let conjs_tm = (xs : Array[@kernel.Term]) => {
    @bool.list_mk_conj(@list.List(xs))
  }
  let at_t = apply_tm(ranked, [t, nil] + rest)
  let inv = @basics.list_mk_abs(@list.List(rest), @bool.mk_exists(t, at_t))
  let none = @quote.elab_term(@quote.q("(NONE : Option[Valtype])"))
  let loop_rule = @equal.beta_rule(
    @proofutil.at_term(
      "sl_loop_g",
      env + [none, bs, inv, post_var, labels, nil],
    ),
  )
  let (_, res) = @basics.dest_imp(@kernel.concl(loop_rule))
  let (p_loop, _, post_loop, ls_loop) = @logic.triple_l_terms(res)
  let points = (pred : @kernel.Term, n : @kernel.Term) => {
    src_all(
      s.args(),
      @bool.mk_imp(
        apply_tm(pred, s.args()),
        conjs_tm([
          @basics.mk_eq(s.vs, nil),
          @bool.mk_exists(t, conjs_tm([@proofutil.app("<", [t, n]), at_t])),
        ]),
      ),
    )
  }
  let env_vars = env + [ranked, smaller, bs, post_var, labels, limit, pre_var]
  let ranked_r = @kernel.mk_comb(ranked, r)
  let smaller_r = @kernel.mk_comb(smaller, r)
  let branches = @proofutil.app("CONS", [smaller_r, labels])
  let body = @proofutil.app(
    "sl_triple_g",
    env + [ranked_r, bs, post_var, branches],
  )
  let loop_op = @proofutil.app("Loop", [@proofutil.app("Tbv", [none]), bs])
  let code = @lists.mk_list(@list.List([loop_op]), @kernel.type_of(loop_op))
  let loop_goal = src_all(
    env_vars,
    @bool.mk_imp(
      conjs_tm([
        src_all([r], body),
        src_all([r], points(smaller_r, r)),
        points(pre_var, @proofutil.app("+", [limit, @proofutil.nat(1)])),
      ]),
      @proofutil.app("sl_triple_g", env + [pre_var, code, post_var, labels]),
    ),
  )
  let tac = seq([strip(), subst_vars(), arw([]), @meson.asm_meson_tac(ths([]))])
  let conseq = (a : @kernel.Term, b : @kernel.Term, c : @kernel.Term) => {
    seq([
      @tactics.match_mp_tac(thm("sl_conseq_g")),
      @tactics.exists_tac(a),
      @tactics.exists_tac(b),
      @tactics.exists_tac(c),
      @tactics.repeat_tac(@tactics.conj_tac),
    ])
  }
  let lift = seq([
    @tactics.match_mp_tac(thm("sl_pre_g")),
    @tactics.exists_tac(
      s.bind(@bool.mk_exists(r, apply_tm(ranked_r, s.args()))),
    ),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        tac,
        seq([
          @logic.intro_tac(),
          conseq(ranked_r, post_var, branches),
          @tactics.first(
            @list.List([
              solve(rw([@lists.thm("LENGTH")])),
              solve(@tactics.first_assum(th => @tactics.match_accept_tac(th))),
              seq([
                @tactics.gen_tac,
                @tactics.struct_cases_tac(
                  @bool.spec(src_num_var("i"), @nums.thm("num_CASES")),
                ),
                rw([@lists.thm("EL"), @lists.thm("HD"), @lists.thm("TL")]),
                tac,
              ]),
            ]),
          ),
        ]),
      ]),
    ),
  ])
  let _ = @logic.lemma_term(
    "gzip_loop_safe",
    loop_goal,
    seq([
      gen(),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      conseq(p_loop, post_loop, ls_loop),
      @tactics.first(
        @list.List([
          solve(seq([@tactics.match_mp_tac(loop_rule), lift])),
          seq([rw([@lists.thm("APPEND")]), tac]),
        ]),
      ),
    ]),
  )
  let ptr = src_word_var("P")
  let bs_var = src_bytes_var("xs")
  let j_up = src_word_var("J")
  let al = src_num_var("al")
  let off = src_num_var("off")
  let fp = src_frame_var()
  let ctx_in = [v_var, l_var, ptr, bs_var, fp, j_up, al, off] + s.args()
  let base_frame = s.bind(
    @quote.elab_term(
      @quote.q("vs == v && lc == l && fp(gs,ms,h)"),
      ctx=ctx_in,
    ),
  )
  let base = @proofutil.at_term("sl_load_i32", [
    base_frame, ptr, al, off, bs_var,
  ])
  let base_args = @basics.strip_comb(@kernel.concl(@bool.undisch(base))).1.to_array()
  let direct = @logic.lemma_term(
    "gzip_input_direct",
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
            @tactics.try_tac(@proofutil.exs_term([v_var])),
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
        v_var,
        l_var,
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
  let _ = @logic.lemma_term(
    "gzip_input_slice",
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
          [
            @quote.q("val(P)"),
            @quote.q("xs"),
            @quote.q("val(J)+off"),
            @quote.q("4"),
          ],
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
}

///|
fn src_sub_test(
  x : @kernel.Term,
  y : @kernel.Term,
  z : @kernel.Term,
) -> @tactics.Tactic raise {
  seq([
    @tactics.mp_tac(@proofutil.at_term("gzip_sub_lt", [x, y, z])),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([@int.asm_arith_tac, @tactics.disch_then(t => both([t]))]),
    ),
  ])
}

///|
fn src_get_fact(
  name : String,
  args : Array[@kernel.Term],
  tac~ : @tactics.Tactic = @int.asm_arith_tac,
) -> @tactics.Tactic raise {
  seq([
    @tactics.mp_tac(@proofutil.at_term(name, args)),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([tac, @tactics.disch_then(t => @tactics.strip_assume_tac(t))]),
    ),
  ])
}

///|
priv struct SrcPiece {
  src_safe : @kernel.Thm
  src_term : @kernel.Thm
}

///|
fn src_fragment(
  name : String,
  rp : @kernel.Term,
  p : @kernel.Term,
  ops : Array[@kernel.Term],
  q_post : @kernel.Term,
  ls : @kernel.Term,
  vcs~ : Array[@tactics.Tactic] = [],
  rules~ : Array[String] = @logic.step_rules,
  rws~ : Array[@kernel.Thm] = [],
) -> SrcPiece raise {
  let start = @logic.fragment_start()
  defer @logic.fragment_end(name, start)
  let env = src_module_env()
  let be_ty = @quote.elab_type(@quote.qty("B_e"))
  let code = @lists.mk_list(@list.List(ops), be_ty)
  let target = @proofutil.app(
    "sl_triple_g",
    env + [rp, p, code, q_post, ls],
  )
  let qvars = @kernel.frees(target)
  let goal = @bool.list_mk_forall(qvars, target)
  let proof = @logic.sym_prove_local(
    name,
    goal,
    [],
    vcs,
    rules~,
    rws=[@lists.thm("APPEND"), @lists.thm("APPEND_NIL"), @class.thm("ETA_AX")] +
      star_rules() +
      rws,
  )
  let src_safe = @equal.conv_rule(@proofutil.beta(), @bool.specl(qvars, proof))
  { src_safe, src_term: @logic.term_of_bound(src_ok_specs(), src_safe) }
}

///|
fn SrcPiece::then_(a : SrcPiece, b : SrcPiece) -> SrcPiece raise {
  let rule = @drule.match_mp(thm("sl_seq_g"))(@bool.conj(a.src_safe, b.src_safe))
  let app_conv = @simp.pure_rewrite_conv(ths([@lists.thm("APPEND")]))
  let src_safe = @equal.conv_rule(
    @equal.rator_conv(@equal.rator_conv(@equal.rand_conv(app_conv))),
    rule,
  )
  {
    src_safe,
    src_term: @logic.term_seq(
      src_ok_specs(),
      a.src_safe,
      a.src_term,
      b.src_term,
    ),
  }
}

///|
fn SrcPiece::ranked(
  body : SrcPiece,
  name : String,
  rank : @kernel.Term,
  bound : @kernel.Term,
  p : @kernel.Term,
  dec : @tactics.Tactic,
  init : @tactics.Tactic,
) -> SrcPiece raise {
  let start = @logic.fragment_start()
  defer @logic.fragment_end(name, start)
  let a = @basics.strip_comb(@kernel.concl(body.src_safe)).1.to_array()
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
    @proofutil.beta(),
    @bool.ispecl(@list.List(args), thm("gzip_loop_safe")),
  )
  let (all_body, points) = @basics.dest_conj(
    @basics.dest_imp(@kernel.concl(rule)).0,
  )
  let (decrease, entry) = @basics.dest_conj(points)
  let dec_th = src_prove(name + ".dec", decrease, dec)
  let enter_th = src_prove(name + ".init", entry, init)
  let frozen = @equal.conv_rule(
    @proofutil.beta(),
    @bool.gen(rank, body.src_safe),
  )
  guard @basics.aconv(all_body, @kernel.concl(frozen)) else {
    raise Failure(
      name +
      " rank mismatch:\n  expected: " +
      @logic.show(all_body) +
      "\n  got:      " +
      @logic.show(@kernel.concl(frozen)),
    )
  }
  let src_safe = @bool.mp(
    rule,
    @bool.conj(frozen, @bool.conj(dec_th, enter_th)),
  )
  let project = (t : @kernel.Thm) => {
    let (xs, _) = @basics.strip_forall(@kernel.concl(t))
    @tactics.accept_tac(
      @bool.genl(
        xs,
        @bool.disch_all(@bool.conjunct2(@bool.undisch(@bool.spec_all(t)))),
      ),
    )
  }
  let src_term = @logic.loop_term(
    src_ok_specs(),
    @logic.total_g(body.src_safe, body.src_term),
    rank,
    bound,
    p,
    project(dec_th),
    project(enter_th),
  )
  @logic.record(name, @bool.gen_all(src_safe))
  { src_safe, src_term }
}

///|
fn close_gzip_source_total(
  prefix : String,
  func : @wasm.WasmFunc,
  zeros_tm : @kernel.Term,
  domain_vars : Array[@kernel.Term],
  args : @kernel.Term,
  proof : SrcPiece,
  target_bound : @kernel.Term,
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
    @proofutil.zeros_tac(),
  )
  let total = @logic.total_g(proof.src_safe, proof.src_term)
  let no_calls = src_no_calls()
  let n_step = src_num_var("n_step")
  let rest = env[1:].to_owned()
  let empty = src_prove(
    prefix + "_specs_ok",
    src_all([n_step], @proofutil.app("specs_ok", [n_step, no_calls] + rest)),
    rw([thm("specs_ok")]),
  )
  let specialized = @kernel.inst_rule(@list.List([(no_calls, env[0])]), total)
  let discharged = @bool.prove_hyp(empty, specialized)
  let raw_bound = @kernel.rand(@kernel.concl(discharged))
  let closed = if @basics.aconv(raw_bound, target_bound) {
    discharged
  } else {
    let eq_th = src_prove(
      prefix + "_cost_eq",
      @basics.mk_eq(raw_bound, target_bound),
      seq([calc(), @int.arith_tac]),
    )
    @simp.pure_once_rewrite_rule(ths([eq_th]))(discharged)
  }
  let ca = @basics.strip_comb(@kernel.concl(closed)).1.to_array()
  ca[6] = named
  let goal = @proofutil.app("sl_total_g", ca)
  let unfold = @simp.pure_once_rewrite_conv(ths([thm(prefix + "_code")]))
  let named_total = @kernel.eq_mp(@equal.sym(unfold(goal)), closed)
  let body = @equal.conv_rule(@proofutil.beta(), named_total)
  let root = @bool.genl(
    @list.List(rest + domain_vars + [args]),
    @bool.conj(thm(prefix + "_native"), @bool.conj(zeros, body)),
  )
  guard @kernel.hyp(root).is_empty() &&
    @kernel.frees(@kernel.concl(root)).is_empty() else {
    raise Failure("open gzip source theorem: " + prefix)
  }
  @logic.record(prefix + "_total", root, kind="theorem", doc=total_doc)
}

///|
fn prove_preflight_source() -> Unit raise {
  let s = src_state_vars()
  let nw = src_word_var("nw")
  let nt = src_word_var("nt")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let z0 = src_zeros_term(0)
  let zs = @kernel.mk_var("zs", @kernel.type_of(z0))
  let ctx = s.args() + [nw, nt, fp, args, zs]
  let pre0 = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,zs) &&
          #|args == [V_num(ConstInt32(nw)),V_num(ConstInt32(nt))] &&
          #|fp(gs,ms,h)
        ),
      ),
      ctx~,
    ),
  )
  let pre = @kernel.vsubst(@list.List([(z0, zs)]), pre0)
  let post = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == [V_num(ConstInt32(ggate(nw,nt)))] &&
          #|fp(gs,ms,h)
        ),
      ),
      ctx~,
    ),
  )
  let ls = @lists.mk_list(@list.List([post]), @kernel.type_of(post))
  let ops = @basics.dest_list(preflight_func.code_term()).to_array()
  let piece = src_fragment(
    "gzip_preflight_source_body",
    post,
    pre,
    ops,
    post,
    ls,
    rules=["gzip_select"] + @logic.step_rules,
    vcs=[
      seq([
        rw([thm("ggate"), thm("gor_zero"), thm("val_ult")]),
        val_words_tac(),
        @tactics.repeat_tac(@class.cond_cases_tac),
        arw([]),
        @int.asm_arith_tac,
      ]),
    ],
  )
  close_gzip_source_total(
    "gzip_preflight_source",
    preflight_func,
    z0,
    [nw, nt, fp],
    args,
    piece,
    @proofutil.nat(6),
    code_doc="Inline preflight from zlib.wasm/gzip/internal/kernel/framing.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="Inline WAT preflight checks that the workspace has at least 4096 bytes and the CRC-32 table has at least 8192 bytes, returning -4 or 0 in 6 steps.",
  )
}

///|
fn prove_fixed_source() -> Unit raise {
  let s = src_state_vars()
  let src = src_word_var("src")
  let input = src_bytes_var("input")
  let origin = src_num_var("origin")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let z1 = src_zeros_term(1)
  let zs = @kernel.mk_var("zs", @kernel.type_of(z1))
  let ctx = s.args() + [src, input, origin, fp, args, zs]
  let pre0 = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,zs) &&
          #|args == [
          #|  V_num(ConstInt32(src)),
          #|  V_num(ConstInt32(word(LENGTH(input)))),
          #|  V_num(ConstInt32(word(origin)))
          #|] &&
          #|(LENGTH(input) < 2147483648 && val(src)+LENGTH(input) <= 4294967296 &&
          #| origin <= LENGTH(input)) &&
          #|star(pts(val(src),input),fp(gs,ms),h)
        ),
      ),
      ctx~,
    ),
  )
  let pre = @kernel.vsubst(@list.List([(z1, zs)]), pre0)
  let post = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == [V_num(ConstInt32(gindex(gzip_fixed(input,origin))))] &&
          #|star(pts(val(src),input),fp(gs,ms),h)
        ),
      ),
      ctx~,
    ),
  )
  let ls = @lists.mk_list(@list.List([post]), @kernel.type_of(post))
  let x8 = @kernel.mk_var("x", @quote.elab_type(@quote.qty("Word[8]")))
  let magic = thm("gbyte_test")
  let tests = [
    (31, @logic.arith_q(@quote.q("31 < 4294967296"))),
    (139, @logic.arith_q(@quote.q("139 < 4294967296"))),
    (8, @logic.arith_q(@quote.q("8 < 4294967296"))),
  ].map(pair => {
    let (k, bound_th) = pair
    @bool.gen(
      x8,
      @bool.mp(
        @bool.ispecl(@list.List([x8, @proofutil.nat(k)]), magic),
        bound_th,
      ),
    )
  })
  let len_tm = @proofutil.app("LENGTH", [input])
  let a = src_sub_test(len_tm, origin, @proofutil.nat(10))
  let b = src_sub_test(len_tm, origin, @proofutil.nat(12))
  let read = seq([a, val_words_tac(), @int.asm_arith_tac])
  let extra = seq([b, val_words_tac(), @int.asm_arith_tac])
  let ge_rw = @logic.arith_q(@quote.q("∀ a : Num, ∀ b : Num, (a >= b) == !(a < b)"))
  let add11_rw = @logic.arith_q(@quote.q("∀ a : Num, a+11 == a+10+1"))
  let norm = seq([
    a,
    val_words_tac(),
    both(
      tests +
      [thm("val_uge"), thm("val_byte_zx"), @equal.gsym(thm("zbyte")), ge_rw],
    ),
    val_words_tac(),
    both([
      thm("gzip_half"),
      @words.thm("word_zx"),
      @equal.gsym(thm("zbyte")),
      add11_rw,
      @equal.gsym(thm("gzip_le16")),
    ]),
  ])
  let finish = seq([
    arw([
      thm("gzip_fixed"),
      thm("gzip_flag"),
      thm("gindex"),
      @equal.gsym(@words.thm("WORD_ADD")),
    ]),
    calc(),
    arw([]),
  ])
  let ok = seq([
    norm,
    @logic.have_q(
      @quote.q("origin + 10 <= LENGTH((input : List[Word[8]]))"),
      @int.asm_arith_tac,
    ),
  ])
  let bad = seq([ok, finish])
  let diff_tm = @proofutil.app("-", [len_tm, origin])
  let off10 = @proofutil.app("+", [origin, @proofutil.nat(10)])
  let off11 = @proofutil.app("+", [off10, @proofutil.nat(1)])
  let bound = seq([
    ok,
    b,
    @logic.have_q(
      @quote.q("origin + 12 <= LENGTH((input : List[Word[8]]))"),
      @int.asm_arith_tac,
    ),
    src_get_fact("gzip_word_sub", [len_tm, origin]),
    src_use_words(),
    src_get_fact("gzip_word_sub", [diff_tm, @proofutil.nat(12)]),
    src_use_words(),
    both([thm("val_ult"), thm("gzip_le16")]),
    @tactics.assume_tac(@proofutil.at_term("store_byte_bound", [input, off10])),
    @tactics.assume_tac(@proofutil.at_term("store_byte_bound", [input, off11])),
    val_words_tac(),
    both([@equal.gsym(thm("gzip_le16"))]),
  ])
  let ops = @basics.dest_list(fixed_func.code_term()).to_array()
  let piece = src_fragment(
    "gzip_fixed_source_body",
    post,
    pre,
    ops,
    post,
    ls,
    vcs=[
      seq([
        norm,
        @logic.have_q(
          @quote.q("!(origin + 10 <= LENGTH((input : List[Word[8]])))"),
          @int.asm_arith_tac,
        ),
        finish,
      ]),
      read,
      bad,
      read,
      bad,
      read,
      bad,
      read,
      bad,
      read,
      seq([
        ok,
        @logic.have_q(@quote.q("!(origin + 10 == 0)"), @int.asm_arith_tac),
        finish,
      ]),
      seq([
        ok,
        b,
        @logic.have_q(
          @quote.q("!(origin + 12 <= LENGTH((input : List[Word[8]])))"),
          @int.asm_arith_tac,
        ),
        finish,
      ]),
      extra,
      extra,
      seq([
        bound,
        @logic.have_q(
          @quote.q(
            "!(origin + 12 + gzip_le16((input : List[Word[8]]), origin + 10) <= LENGTH(input))",
          ),
          @int.asm_arith_tac,
        ),
        finish,
      ]),
      seq([
        bound,
        @logic.have_q(
          @quote.q(
            "origin + 12 + gzip_le16((input : List[Word[8]]), origin + 10) <= LENGTH(input)",
          ),
          @int.asm_arith_tac,
        ),
        @logic.have_q(
          @quote.q(
            "!(origin + 12 + gzip_le16((input : List[Word[8]]), origin + 10) == 0)",
          ),
          @int.asm_arith_tac,
        ),
        finish,
      ]),
    ],
  )
  close_gzip_source_total(
    "gzip_fixed_source",
    fixed_func,
    z1,
    [src, input, origin, fp],
    args,
    piece,
    @proofutil.nat(73),
    code_doc="Inline fixed from zlib.wasm/gzip/internal/kernel/framing.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="Inline WAT fixed validates the 10-byte RFC 1952 fixed header and skips an optional length-delimited FEXTRA field in at most 73 steps.",
  )
}

///|
fn prove_terminated_source() -> Unit raise {
  let s = src_state_vars()
  let src = src_word_var("src")
  let input = src_bytes_var("input")
  let origin = src_num_var("origin")
  let pos_v = src_num_var("pos")
  let mask = src_num_var("mask")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let r_var = src_num_var("r")
  let z0 = src_zeros_term(0)
  let zs = @kernel.mk_var("zs", @kernel.type_of(z0))
  let ctx = s.args() + [src, input, origin, pos_v, mask, fp, args, zs, r_var]
  let pre0 = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,zs) &&
          #|args == [
          #|  V_num(ConstInt32(src)),
          #|  V_num(ConstInt32(word(LENGTH(input)))),
          #|  V_num(ConstInt32(word(origin))),
          #|  V_num(ConstInt32(word(pos))),
          #|  V_num(ConstInt32(word(mask)))
          #|] &&
          #|(LENGTH(input) < 2147483648 && val(src)+LENGTH(input) <= 4294967296 &&
          #| origin+10 <= pos && pos <= LENGTH(input)) &&
          #|star(pts(val(src),input),fp(gs,ms),h)
        ),
      ),
      ctx~,
    ),
  )
  let pre = @kernel.vsubst(@list.List([(z0, zs)]), pre0)
  let post = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == [V_num(ConstInt32(gindex(gzip_string(input,origin,pos,mask))))] &&
          #|star(pts(val(src),input),fp(gs,ms),h)
        ),
      ),
      ctx~,
    ),
  )
  let i_v = src_num_var("i")
  let rank_pred = @kernel.mk_var(
    "rank_pred",
    @quote.elab_type(@quote.qty("(Num) -> Bool")),
  )
  let inv_tmpl = @quote.elab_term(
    @quote.q(
      (
        #|vs == NIL &&
        #|(∃ i : Num, ∃ tmp : Word[32],
        #|  lc == [
        #|    V_num(ConstInt32(src)),
        #|    V_num(ConstInt32(word(LENGTH(input)))),
        #|    V_num(ConstInt32(word(origin))),
        #|    V_num(ConstInt32(word(i))),
        #|    V_num(ConstInt32(tmp))
        #|  ] &&
        #|  (LENGTH(input) < 2147483648 && val(src)+LENGTH(input) <= 4294967296 &&
        #|   origin+10 <= pos && pos <= LENGTH(input)) &&
        #|  pos <= i && i <= LENGTH(input) && rank_pred(i) &&
        #|  gzip_nul(LENGTH(input)-i,input,i) == gzip_string(input,origin,pos,mask) &&
        #|  star(pts(val(src),input),fp(gs,ms),h))
      ),
    ),
    ctx=ctx + [rank_pred],
  )
  let mk_inv = (rank_q : @quote.Quote) => {
    let fn_tm = @kernel.mk_abs(i_v, @quote.elab_term(rank_q, ctx=ctx + [i_v]))
    let raw = @kernel.vsubst(@list.List([(fn_tm, rank_pred)]), inv_tmpl)
    s.bind(@equal.rhs(@kernel.concl(@proofutil.beta()(raw))))
  }
  let init = mk_inv(@quote.q("LENGTH(input) - i < LENGTH(input) + 1"))
  let inv = mk_inv(@quote.q("LENGTH(input) - i == r"))
  let dec = mk_inv(@quote.q("LENGTH(input) - i < r"))
  let stop = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL &&
          #|(∃ tmp : Word[32],
          #|  lc == [
          #|    V_num(ConstInt32(src)),
          #|    V_num(ConstInt32(word(LENGTH(input)))),
          #|    V_num(ConstInt32(word(origin))),
          #|    V_num(ConstInt32(word(gzip_string(input,origin,pos,mask)))),
          #|    V_num(ConstInt32(tmp))
          #|  ] &&
          #|  !(gzip_string(input,origin,pos,mask) == 0) &&
          #|  star(pts(val(src),input),fp(gs,ms),h))
        ),
      ),
      ctx~,
    ),
  )
  let ls = @lists.mk_list(@list.List([post]), @kernel.type_of(post))
  let loop_ls = @lists.mk_list(@list.List([dec, post]), @kernel.type_of(post))
  let (before, inner, tail) = split_loop(terminated_func.code_term())
  let flag_tac = seq([
    val_words_tac(),
    @logic.have_q(@quote.q("!(pos == 0)"), @int.asm_arith_tac),
    both([@words.thm("word_zx"), @equal.gsym(thm("zbyte"))]),
    arw([thm("gzip_string"), thm("gzip_flag"), thm("gindex")]),
  ])
  let enter = src_fragment(
    "gzip_terminated_source_enter",
    post,
    pre,
    before,
    init,
    ls,
    vcs=[
      seq([val_words_tac(), @int.asm_arith_tac]),
      flag_tac,
      seq([@proofutil.exs_term([pos_v]), flag_tac, @int.asm_arith_tac]),
    ],
  )
  let ge_rw = @logic.arith_q(@quote.q("∀ a : Num, ∀ b : Num, (a >= b) == !(a < b)"))
  let bounds = seq([both([thm("val_uge"), ge_rw]), val_words_tac()])
  let step_tac = seq([
    bounds,
    @logic.have_q(
      @quote.q("LENGTH((input : List[Word[8]])) - i == SUC(LENGTH(input) - (i + 1))"),
      @int.asm_arith_tac,
    ),
    @tactics.pop_assum(t => {
      both([
        t,
        thm("gzip_nul"),
        @equal.gsym(@words.thm("VAL_EQ_0")),
        thm("val_byte_zx"),
        @equal.gsym(thm("zbyte")),
      ])
    }),
    @tactics.pop_assum(t => both([t])),
  ])
  let body = src_fragment(
    "gzip_terminated_source_step",
    post,
    inv,
    @basics.dest_list(inner).to_array(),
    stop,
    loop_ls,
    vcs=[
      seq([
        bounds,
        @logic.have_q(
          @quote.q("LENGTH((input : List[Word[8]])) - i == 0"),
          @int.asm_arith_tac,
        ),
        @tactics.pop_assum(t => both([t, thm("gzip_nul")])),
        @logic.have_q(
          @quote.q("gzip_string((input : List[Word[8]]), origin, pos, mask) == 0"),
          @int.asm_arith_tac,
        ),
        @tactics.pop_assum(t => rw([t, thm("gindex")])),
      ]),
      seq([bounds, @int.asm_arith_tac]),
      seq([
        step_tac,
        @proofutil.exists_q(@quote.q("(i : Num) + 1")),
        arw([@equal.gsym(@words.thm("WORD_ADD"))]),
        @int.asm_arith_tac,
      ]),
      seq([
        step_tac,
        @logic.have_q(
          @quote.q("gzip_string((input : List[Word[8]]), origin, pos, mask) == i + 1"),
          @int.asm_arith_tac,
        ),
        @tactics.pop_assum(t => rw([t, @equal.gsym(@words.thm("WORD_ADD"))])),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let scan_rank = seq([
    strip(),
    arw([]),
    @proofutil.exists_q(
      @quote.q("LENGTH((input : List[Word[8]])) - (i : Num)"),
    ),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([
          @proofutil.exs_q([
            @quote.q("(i : Num)"),
            @quote.q("(tmp : Word[32])"),
          ]),
          arw([]),
        ]),
      ]),
    ),
  ])
  let scan = body.ranked(
    "gzip_terminated_source_loop",
    r_var,
    @proofutil.app("LENGTH", [input]),
    init,
    scan_rank,
    scan_rank,
  )
  let end = src_fragment(
    "gzip_terminated_source_exit",
    post,
    stop,
    tail,
    post,
    ls,
    vcs=[arw([thm("gindex")])],
  )
  let full = enter.then_(scan).then_(end)
  let target_bound = @quote.elab_term(
    @quote.q("28 + 17 * LENGTH(input)"),
    ctx=[input],
  )
  close_gzip_source_total(
    "gzip_terminated_source",
    terminated_func,
    z0,
    [src, input, origin, pos_v, mask, fp],
    args,
    full,
    target_bound,
    code_doc="Inline terminated from zlib.wasm/gzip/internal/kernel/framing.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="Inline WAT terminated scans an optional NUL-terminated FNAME or FCOMMENT field in at most 28 + 17 * LENGTH(input) steps.",
  )
}

///|
fn prove_header_count_source() -> Unit raise {
  let s = src_state_vars()
  let src = src_word_var("src")
  let input = src_bytes_var("input")
  let origin = src_num_var("origin")
  let pos_v = src_num_var("pos")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let z0 = src_zeros_term(0)
  let zs = @kernel.mk_var("zs", @kernel.type_of(z0))
  let ctx = s.args() + [src, input, origin, pos_v, fp, args, zs]
  let pre0 = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,zs) &&
          #|args == [
          #|  V_num(ConstInt32(src)),
          #|  V_num(ConstInt32(word(origin))),
          #|  V_num(ConstInt32(word(pos)))
          #|] &&
          #|(LENGTH(input) < 2147483648 && val(src)+LENGTH(input) <= 4294967296 &&
          #| origin+10 <= pos && pos <= LENGTH(input)) &&
          #|star(pts(val(src),input),fp(gs,ms),h)
        ),
      ),
      ctx~,
    ),
  )
  let pre = @kernel.vsubst(@list.List([(z0, zs)]), pre0)
  let post = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == [V_num(ConstInt32(word(gzip_count(input,origin,pos))))] &&
          #|star(pts(val(src),input),fp(gs,ms),h)
        ),
      ),
      ctx~,
    ),
  )
  let ls = @lists.mk_list(@list.List([post]), @kernel.type_of(post))
  let basics_tac = seq([
    val_words_tac(),
    both([
      @arith.thm("ADD_CLAUSES"),
      thm("gzip_half"),
      thm("val_uge"),
      thm("val_byte_zx"),
      @equal.gsym(thm("zbyte")),
    ]),
    val_words_tac(),
  ])
  let ops = @basics.dest_list(header_count_func.code_term()).to_array()
  let piece = src_fragment(
    "gzip_header_count_source_body",
    post,
    pre,
    ops,
    post,
    ls,
    rules=["gzip_select"] + @logic.step_rules,
    vcs=[
      seq([val_words_tac(), @int.asm_arith_tac]),
      seq([
        basics_tac,
        rw([
          thm("gzip_count"),
          thm("gzip_flag"),
          thm("zbyte"),
          @words.thm("word_zx"),
        ]),
        @logic.have_q(@quote.q("origin <= pos"), @int.asm_arith_tac),
        asimp([thm("gzip_word_sub")]),
        @class.cond_cases_tac,
        arw([]),
      ]),
    ],
  )
  close_gzip_source_total(
    "gzip_header_count_source",
    header_count_func,
    z0,
    [src, input, origin, pos_v, fp],
    args,
    piece,
    @proofutil.nat(9),
    code_doc="Inline header_count from zlib.wasm/gzip/internal/kernel/framing.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="Inline WAT header_count computes the FHCRC byte span (pos - origin when flag bit 1 is set, else 0) in 9 steps.",
  )
}

///|
fn prove_header_end_source() -> Unit raise {
  let s = src_state_vars()
  let src = src_word_var("src")
  let input = src_bytes_var("input")
  let origin = src_num_var("origin")
  let pos_v = src_num_var("pos")
  let nhead = src_num_var("nhead")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let z0 = src_zeros_term(0)
  let zs = @kernel.mk_var("zs", @kernel.type_of(z0))
  let ctx = s.args() + [src, input, origin, pos_v, nhead, fp, args, zs]
  let pre0 = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,zs) &&
          #|args == [
          #|  V_num(ConstInt32(src)),
          #|  V_num(ConstInt32(word(LENGTH(input)))),
          #|  V_num(ConstInt32(word(pos))),
          #|  V_num(ConstInt32(word(nhead))),
          #|  V_num(ConstInt32(crc32(take(nhead,drop(origin,input)))))
          #|] &&
          #|(LENGTH(input) < 2147483648 && val(src)+LENGTH(input) <= 4294967296 &&
          #| origin+10 <= pos && pos <= LENGTH(input) && nhead <= LENGTH(input)) &&
          #|star(pts(val(src),input),fp(gs,ms),h)
        ),
      ),
      ctx~,
    ),
  )
  let pre = @kernel.vsubst(@list.List([(z0, zs)]), pre0)
  let post = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == [V_num(ConstInt32(gheader(gzip_checked(input,origin,pos,nhead))))] &&
          #|star(pts(val(src),input),fp(gs,ms),h)
        ),
      ),
      ctx~,
    ),
  )
  let ls = @lists.mk_list(@list.List([post]), @kernel.type_of(post))
  let len_tm = @proofutil.app("LENGTH", [input])
  let sub2 = src_sub_test(len_tm, pos_v, @proofutil.nat(2))
  let ready = seq([
    sub2,
    val_words_tac(),
    @logic.have_q(@quote.q("!(pos == 0)"), @int.asm_arith_tac),
    src_get_fact("gzero", [nhead]),
    @tactics.pop_assum(t => both([t])),
    both([
      thm("gzip_half"),
      @equal.gsym(thm("zbyte")),
      @equal.gsym(thm("gzip_le16")),
    ]),
  ])
  let finish = seq([
    arw([
      thm("gzip_checked"),
      thm("gzip_hcrc"),
      thm("gheader"),
      @equal.gsym(@words.thm("WORD_ADD")),
    ]),
    calc(),
    arw([]),
  ])
  let full = seq([
    ready,
    @logic.have_q(
      @quote.q("pos + 2 <= LENGTH((input : List[Word[8]]))"),
      @int.asm_arith_tac,
    ),
  ])
  let bound = seq([sub2, val_words_tac(), @int.asm_arith_tac])
  let ops = @basics.dest_list(header_end_func.code_term()).to_array()
  let piece = src_fragment(
    "gzip_header_end_source_body",
    post,
    pre,
    ops,
    post,
    ls,
    vcs=[
      seq([ready, finish]),
      seq([
        ready,
        @logic.have_q(
          @quote.q("!(pos + 2 <= LENGTH((input : List[Word[8]])))"),
          @int.asm_arith_tac,
        ),
        finish,
      ]),
      bound,
      bound,
      seq([full, finish]),
      seq([full, finish]),
    ],
  )
  close_gzip_source_total(
    "gzip_header_end_source",
    header_end_func,
    z0,
    [src, input, origin, pos_v, nhead, fp],
    args,
    piece,
    @proofutil.nat(28),
    code_doc="Inline header_end from zlib.wasm/gzip/internal/kernel/framing.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="Inline WAT header_end validates an optional 16-bit FHCRC checksum against the low 16 bits of the header CRC-32 and returns the payload start offset or error status in at most 28 steps.",
  )
}

///|
fn prove_trailer_source() -> Unit raise {
  let hprop_ty = @quote.elab_type(
    @quote.qty("((Num) -> Option[Word[8]]) -> Bool"),
  )
  let cur_var = @kernel.mk_var("cur", hprop_ty)
  let gs_v = src_value_var("gs")
  let ms_v = src_num_var("ms")
  let fp_v = src_frame_var()
  let nested_fp = @proofutil.region_parts_term(gs_v, ms_v, [cur_var], fp_v)
  let read_rule = @equal.beta_rule(
    @proofutil.at_term("gzip_input_slice", [
      src_value_var("stack"),
      src_value_var("lc"),
      src_word_var("src"),
      src_bytes_var("input"),
      nested_fp,
      src_word_var("j"),
      src_num_var("al"),
      src_num_var("offset"),
    ]),
  )
  let focus = @equal.once_depth_conv(@logic.focus_region(1))
  let permuted = @equal.conv_rule(
    @equal.rand_conv(
      @equal.thenc(@equal.rator_conv(focus), @equal.rand_conv(focus)),
    ),
    read_rule,
  )
  @logic.record(
    "gzip_trailer_source_read_word",
    @bool.gen_all(@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(permuted)),
  )
  let sel_lemma = @logic.lemma_q(
    "gzip_trailer_source_select",
    @quote.q(
      (
        #|∀ l7 : Word[32], ∀ l5 : Word[32], ∀ l8 : Word[32], ∀ l4 : Word[32],
        #|  (word_or(wasm_bool(!(l7 == l5)),wasm_bool(!(l8 == l4))) == word(0)) ==
        #|  (l5 == l7 && l4 == l8)
      ),
    ),
    seq([gen(), rw([thm("gor_zero")]), @meson.meson_tac(ths([]))]),
  )
  let s = src_state_vars()
  let src = src_word_var("src")
  let work = src_word_var("work")
  let input = src_bytes_var("input")
  let out = src_bytes_var("out")
  let endpos = src_num_var("endpos")
  let pos_v = src_num_var("pos")
  let x = src_word_var("x")
  let y = src_word_var("y")
  let u = src_word_var("u")
  let v = src_word_var("v")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let z3 = src_zeros_term(3)
  let zs = @kernel.mk_var("zs", @kernel.type_of(z3))
  let ctx = s.args() +
    [src, work, input, out, endpos, pos_v, x, y, u, v, fp, args, zs]
  let pre0 = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,zs) &&
          #|args == [
          #|  V_num(ConstInt32(src)),
          #|  V_num(ConstInt32(word(LENGTH(input)))),
          #|  V_num(ConstInt32(work)),
          #|  V_num(ConstInt32(word(pos))),
          #|  V_num(ConstInt32(word(LENGTH(out)))),
          #|  V_num(ConstInt32(crc32(out)))
          #|] &&
          #|(LENGTH(input) < 2147483648 && val(src)+LENGTH(input) <= 4294967296 &&
          #| endpos <= LENGTH(input)) &&
          #|star(pts(val(src),input),
          #|  star(pts(val(work),serialise_i32(x)),
          #|    star(pts(val(work)+4,serialise_i32(y)),
          #|      star(pts(val(work)+8,serialise_i32(u)),
          #|        star(pts(val(work)+12,serialise_i32(v)),
          #|          star(pts(val(work)+4092,serialise_i32(word(endpos))),
          #|            fp(gs,ms)))))),h)
        ),
      ),
      ctx~,
    ),
  )
  let pre = @kernel.vsubst(@list.List([(z3, zs)]), pre0)
  let post = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == [V_num(ConstInt32(gret(gzip_trailer(input,out,endpos))))] &&
          #|(if endpos+8 <= LENGTH(input) {
          #|  star(pts(val(src),input),
          #|    star(pts(val(work),serialise_i32(word(endpos+8))),
          #|      star(pts(val(work)+4,serialise_i32(gzip_le32(input,endpos))),
          #|        star(pts(val(work)+8,serialise_i32(gzip_le32(input,endpos+4))),
          #|          star(pts(val(work)+12,serialise_i32(word(pos))),
          #|            star(pts(val(work)+4092,serialise_i32(word(endpos))),
          #|              fp(gs,ms)))))))
          #|} else {
          #|  star(pts(val(src),input),
          #|    star(pts(val(work),serialise_i32(x)),
          #|      star(pts(val(work)+4,serialise_i32(y)),
          #|        star(pts(val(work)+8,serialise_i32(u)),
          #|          star(pts(val(work)+12,serialise_i32(v)),
          #|            star(pts(val(work)+4092,serialise_i32(word(endpos))),
          #|              fp(gs,ms)))))))
          #|})(h)
        ),
      ),
      ctx~,
    ),
  )
  let ls = @lists.mk_list(@list.List([post]), @kernel.type_of(post))
  let len_tm = @proofutil.app("LENGTH", [input])
  let base = seq([
    src_sub_test(len_tm, endpos, @proofutil.nat(8)),
    val_words_tac(),
  ])
  let read = seq([base, @int.asm_arith_tac])
  let short = seq([
    base,
    @logic.have_q(
      @quote.q("!(endpos + 8 <= LENGTH((input : List[Word[8]])))"),
      @int.asm_arith_tac,
    ),
    take_star(),
    arw([thm("gzip_trailer"), thm("gret")] + star_rules()),
  ])
  let done = seq([
    base,
    @logic.have_q(
      @quote.q("endpos + 8 <= LENGTH((input : List[Word[8]]))"),
      @int.asm_arith_tac,
    ),
    arw([
      sel_lemma,
      thm("gzip_trailer"),
      thm("gzip_le32"),
      @arith.thm("ADD_CLAUSES"),
      @equal.gsym(@words.thm("WORD_ADD")),
    ]),
    @class.cond_cases_tac,
    take_star(),
    arw(
      [
        thm("gret"),
        @arith.thm("ADD_CLAUSES"),
        @equal.gsym(@words.thm("WORD_ADD")),
      ] +
      star_rules(),
    ),
  ])
  let ops = @basics.dest_list(trailer_func.code_term()).to_array()
  let piece = src_fragment(
    "gzip_trailer_source_body",
    post,
    pre,
    ops,
    post,
    ls,
    rules=["gzip_trailer_source_read_word", "gzip_select"] + @logic.step_rules,
    vcs=[short, read, read, done],
  )
  close_gzip_source_total(
    "gzip_trailer_source",
    trailer_func,
    z3,
    [src, work, input, out, endpos, pos_v, x, y, u, v, fp],
    args,
    piece,
    @proofutil.nat(41),
    code_doc="Inline trailer from zlib.wasm/gzip/internal/kernel/framing.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="Inline WAT trailer reads the raw cursor at work+4092, checks the 8-byte RFC 1952 CRC32 + ISIZE trailer, atomically publishes all four metadata words at work+0..12 when present, and returns the decoded byte count or error status in at most 41 steps.",
  )
}

///|
fn prove_consumed_source() -> Unit raise {
  let s = src_state_vars()
  let work = src_word_var("work")
  let n = src_word_var("n")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let z0 = src_zeros_term(0)
  let zs = @kernel.mk_var("zs", @kernel.type_of(z0))
  let ctx = s.args() + [work, n, fp, args, zs]
  let pre0 = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,zs) &&
          #|args == [V_num(ConstInt32(work))] &&
          #|star(pts(val(work),serialise_i32(n)),fp(gs,ms),h)
        ),
      ),
      ctx~,
    ),
  )
  let pre = @kernel.vsubst(@list.List([(z0, zs)]), pre0)
  let post = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == [V_num(ConstInt32(n))] &&
          #|star(pts(val(work),serialise_i32(n)),fp(gs,ms),h)
        ),
      ),
      ctx~,
    ),
  )
  let ls = @lists.mk_list(@list.List([post]), @kernel.type_of(post))
  let ops = @basics.dest_list(consumed_func.code_term()).to_array()
  let piece = src_fragment(
    "gzip_consumed_source_body",
    post,
    pre,
    ops,
    post,
    ls,
  )
  close_gzip_source_total(
    "gzip_consumed_source",
    consumed_func,
    z0,
    [work, n, fp],
    args,
    piece,
    @proofutil.nat(2),
    code_doc="Inline consumed from zlib.wasm/gzip/internal/kernel/framing.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="Inline WAT consumed loads the published consumed-byte cursor at work+0 in 2 steps while preserving the cell and frame.",
  )
}

///|
fn prove_source() -> Unit raise {
  section("Source inline-WAT kernels")
  prove_preflight_source()
  prove_fixed_source()
  prove_terminated_source()
  prove_header_count_source()
  prove_header_end_source()
  prove_trailer_source()
  prove_consumed_source()
}

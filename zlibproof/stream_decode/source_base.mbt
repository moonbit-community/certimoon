// Total-correctness proofs for the `#hol.wat` source inline-WAT kernels in
// `zlib.wasm/raw/stream_decode/memory.wasm.mbt` and `bits.wasm.mbt`:
// `inflate_init`, `read`, `put`, `width`, `byte_at`, `scan_nul`, `fill`, `copy`,
// `emit`, and `field`.
//
// Built directly from the lifted `@wasm.WasmFunc` values using typed
// `@kernel.Term`s and compile-time `@quote` elaboration (zero runtime WAT
// parsing and zero `parse_term`), reusing the existing mathematical definitions and
// separation-logic lemmas of `streamdecodeproof`.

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
fn src_nums_var(name : String) -> @kernel.Term raise {
  @kernel.mk_var(name, @quote.elab_type(@quote.qty("List[Num]")))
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
fn src_labels_term(
  rp : @kernel.Term,
  ls : Array[@kernel.Term],
) -> @kernel.Term raise {
  @lists.mk_list(@list.List(ls), @kernel.type_of(rp))
}

///|
fn src_all(
  vars : Array[@kernel.Term],
  body : @kernel.Term,
) -> @kernel.Term raise {
  @bool.list_mk_forall(@list.List(vars), body)
}

///|
fn src_conjs(parts_ : Array[@kernel.Term]) -> @kernel.Term raise {
  @bool.list_mk_conj(@list.List(parts_))
}

///|
fn src_apply(
  f : @kernel.Term,
  args : Array[@kernel.Term],
) -> @kernel.Term raise {
  @basics.list_mk_comb(f, @list.List(args))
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
  let n = src_num_var("n")
  @kernel.assume_rule(
    src_all([n], @proofutil.app("specs_ok", [n] + src_module_env())),
  )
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
  rules~ : Array[String] = ["sd_select"] + @logic.step_rules,
  chunks~ : Array[@kernel.Thm] = [],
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
    chunks~,
    rws=sd_stars() + [@class.thm("ETA_AX")] + rws,
  )
  let src_safe = normal(@bool.specl(qvars, proof))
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
    src_term: @logic.term_seq(src_ok_specs(), a.src_safe, a.src_term, b.src_term),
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
  let a = parts(@kernel.concl(body.src_safe))
  let labels = parts(a[8])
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
    sd_beta(),
    @bool.ispecl(@list.List(args), thm("sd_loop_safe")),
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
  let frozen = @equal.conv_rule(sd_beta(), @bool.gen(rank, body.src_safe))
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
fn src_prove(
  tag : String,
  goal : @kernel.Term,
  tac : @tactics.Tactic,
) -> @kernel.Thm raise {
  @tactics.prove(goal, seq([tac, @logic.show_goal(tag)])) catch {
    e => raise Failure(tag + ": " + e.to_string() + "\n  goal: " + @logic.show(goal))
  }
}

///|
fn SrcPiece::block(self : SrcPiece) -> SrcPiece raise {
  let a = parts(@kernel.concl(self.src_safe))
  let args = a[:8].to_owned() + [@kernel.rand(a[8])]
  let safe_rule = @bool.ispecl(@list.List(args), thm("sd_block_safe"))
  let term_rule = @bool.ispecl(
    @list.List(args + [@kernel.rand(@kernel.concl(self.src_term))]),
    thm("sd_block_term"),
  )
  let (p, rest) = @basics.dest_conj(
    @basics.dest_imp(@kernel.concl(safe_rule)).0,
  )
  let q_cond = @basics.dest_conj(rest).0
  let empty = (x : @kernel.Term) => {
    src_prove(
      "block_empty",
      x,
      seq([@logic.beta_goal(), rw([thm("st")]), strip, arw([])]),
    )
  }
  let ep = empty(p)
  let src_safe = @bool.mp(
    safe_rule,
    @bool.conj(ep, @bool.conj(empty(q_cond), self.src_safe)),
  )
  let src_term = @bool.mp(
    term_rule,
    @bool.conj(
      ep,
      @bool.conj(src_ok_specs(), @logic.total_g(self.src_safe, self.src_term)),
    ),
  )
  { src_safe, src_term }
}

///|
fn SrcPiece::guarded(self : SrcPiece) -> SrcPiece raise {
  let a = parts(@kernel.concl(self.src_safe))
  let args = a[:8].to_owned() + [@kernel.rand(a[8])]
  let nil = @bool.ispecl(
    @list.List(a[:5].to_owned() + [a[7], a[8]]),
    thm("sl_nil_g"),
  )
  let no = SrcPiece::{
    src_safe: nil,
    src_term: @logic.term_of_bound(src_ok_specs(), nil),
  }.block()
  let yes = self.block()
  let safe_rule = @bool.ispecl(@list.List(args), thm("sd_branch_safe"))
  let term_rule = @bool.ispecl(
    @list.List(args + [@kernel.rand(@kernel.concl(self.src_term))]),
    thm("sd_branch_term"),
  )
  {
    src_safe: normal(@bool.mp(safe_rule, @bool.conj(yes.src_safe, no.src_safe))),
    src_term: normal(@bool.mp(term_rule, @bool.conj(yes.src_term, no.src_term))),
  }
}

///|
fn src_guarded_pre(p : @kernel.Term, q_else : @kernel.Term) -> @kernel.Term raise {
  let s = src_state_vars()
  let flag = src_word_var("flag")
  let nil = @proofutil.value_list([])
  let rest = [s.lc, s.gs, s.ms, s.h]
  let then_b = @equal.rhs(
    @kernel.concl(sd_beta()(src_apply(p, [nil] + rest))),
  )
  let else_b = @equal.rhs(
    @kernel.concl(sd_beta()(src_apply(q_else, [nil] + rest))),
  )
  let then_v = @kernel.mk_var("then_b", @kernel.bool_ty)
  let else_v = @kernel.mk_var("else_b", @kernel.bool_ty)
  let cond0 = @quote.elab_term(
    @quote.q("if flag == word(0) { else_b } else { then_b }"),
    ctx=[flag, then_v, else_v],
  )
  let cond = @kernel.vsubst(
    @list.List([(then_b, then_v), (else_b, else_v)]),
    cond0,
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
/// General `If(Tbv(NONE), then_ops, else_ops)` combinator on `SrcPiece` where
/// `yes` proves `then_ops` under label stack `CONS(q, ls)` from `p_then` (`vs == NIL`),
/// `no` proves `else_ops` under label stack `CONS(q, ls)` from `p_else` (`vs == NIL`),
/// and both have postcondition `q` (`vs == NIL`).
fn src_if_empty(
  yes : SrcPiece,
  no : SrcPiece,
) -> (@kernel.Term, SrcPiece) raise {
  let s = src_state_vars()
  let flag = src_word_var("flag")
  let nil = @proofutil.value_list([])
  let ya = parts(@kernel.concl(yes.src_safe))
  let na = parts(@kernel.concl(no.src_safe))
  let p_then = ya[5]
  let p_else = na[5]
  let q_post = ya[7]
  let outer_ls = @kernel.rand(ya[8])
  let y_blk = yes.block()
  let n_blk = no.block()
  let rest = [s.lc, s.gs, s.ms, s.h]
  let then_b = @equal.rhs(
    @kernel.concl(sd_beta()(src_apply(p_then, [nil] + rest))),
  )
  let else_b = @equal.rhs(
    @kernel.concl(sd_beta()(src_apply(p_else, [nil] + rest))),
  )
  let then_v = @kernel.mk_var("then_b", @kernel.bool_ty)
  let else_v = @kernel.mk_var("else_b", @kernel.bool_ty)
  let cond0 = @quote.elab_term(
    @quote.q("if flag == word(0) { else_b } else { then_b }"),
    ctx=[flag, then_v, else_v],
  )
  let cond = @kernel.vsubst(
    @list.List([(then_b, then_v), (else_b, else_v)]),
    cond0,
  )
  let pre = s.bind(
    @bool.mk_exists(
      flag,
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.values_term([flag])),
        cond,
      ]),
    ),
  )
  let reg = @basics.list_mk_abs(@list.List([s.gs, s.ms, s.h]), cond)
  let lc0 = src_value_var("lc0")
  let reg0 = @kernel.vsubst(@list.List([(lc0, s.lc)]), reg)
  let st_pre = @proofutil.app("st", [nil, lc0, reg0])
  let none_vt = @quote.elab_term(@quote.q("(NONE : Option[Valtype])"))
  let tbv_none = @proofutil.app("Tbv", [none_vt])
  let if_op = @proofutil.app("If", [tbv_none, ya[6], na[6]])
  let if_code = @lists.mk_list(@list.List([if_op]), @kernel.type_of(if_op))
  let if_args = [nil, lc0, reg0, flag, tbv_none, ya[6], na[6]]
  let if_safe_rule = @bool.ispecl(
    @list.List(ya[:5].to_owned() + if_args + [q_post, outer_ls]),
    thm("sl_if_st_g"),
  )
  let pos_cond = @quote.elab_term(
    @quote.q("!(flag == word(0))"),
    ctx=[flag],
  )
  let neg_cond = @quote.elab_term(
    @quote.q("flag == word(0)"),
    ctx=[flag],
  )
  let basic_rws = [@lists.thm("APPEND"), thm("st")]
  let arm_safe = (cond_tm : @kernel.Term, blk : SrcPiece) => {
    let ba = parts(@kernel.concl(blk.src_safe))
    let ent = src_prove(
      "src_if_empty.arm_safe",
      @bool.mk_imp(
        cond_tm,
        src_all(
          s.args(),
          @bool.mk_imp(
            src_apply(st_pre, s.args()),
            src_apply(ba[5], s.args()),
          ),
        ),
      ),
      seq([
        @tactics.disch_tac,
        @logic.beta_goal(),
        arw(basic_rws),
        @logic.beta_goal(),
        @tactics.repeat_tac(@tactics.gen_tac),
        @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
        @logic.subst_vars(),
        arw([]),
      ]),
    )
    let stepped = @bool.mp(
      @bool.ispecl(
        @list.List(ba[:6].to_owned() + [st_pre] + ba[6:9].to_owned()),
        thm("sl_pre_g"),
      ),
      @bool.conj(@bool.undisch(ent), blk.src_safe),
    )
    @bool.disch(cond_tm, stepped)
  }
  let arm_term = (cond_tm : @kernel.Term, blk : SrcPiece) => {
    let ta = parts(@kernel.concl(blk.src_term))
    let ent = src_prove(
      "src_if_empty.arm_term",
      @bool.mk_imp(
        cond_tm,
        src_all(
          s.args(),
          @bool.mk_imp(
            src_apply(st_pre, s.args()),
            src_apply(ta[3], s.args()),
          ),
        ),
      ),
      seq([
        @tactics.disch_tac,
        @logic.beta_goal(),
        arw(basic_rws),
        @logic.beta_goal(),
        @tactics.repeat_tac(@tactics.gen_tac),
        @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
        @logic.subst_vars(),
        arw([]),
      ]),
    )
    let stepped = @bool.mp(
      @bool.ispecl(
        @list.List(ta[:3].to_owned() + [ta[3], st_pre, ta[4], ta[5]]),
        thm("sl_term_pre"),
      ),
      @bool.conj(@bool.undisch(ent), blk.src_term),
    )
    @bool.disch(cond_tm, stepped)
  }
  let y_s = arm_safe(pos_cond, y_blk)
  let n_s = arm_safe(neg_cond, n_blk)
  let reduce_app = @simp.pure_rewrite_rule(ths([@lists.thm("APPEND")]))
  let exact_safe = reduce_app(@bool.mp(if_safe_rule, @bool.conj(y_s, n_s)))
  let exact_term = reduce_app(
    @logic.if_term(
      arm_term(pos_cond, y_blk),
      arm_term(neg_cond, n_blk),
    ),
  )
  let exact_st = @proofutil.app(
    "st",
    [@proofutil.values_term([flag]), lc0, reg0],
  )
  let ex_st = s.bind(
    @bool.list_mk_exists(
      @list.List([flag, lc0]),
      src_apply(exact_st, s.args()),
    ),
  )
  let safe = src_prove(
    "src_if_empty.safe",
    @proofutil.app(
      "sl_triple_g",
      ya[:5].to_owned() + [pre, if_code, q_post, outer_ls],
    ),
    seq([
      @tactics.match_mp_tac(thm("sl_pre_g")),
      @tactics.exists_tac(ex_st),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            @logic.beta_goal(),
            rw(basic_rws),
            strip,
            @proofutil.exs_term([flag, s.lc]),
            arw([]),
          ]),
          seq([
            @logic.intro_tac(),
            @logic.intro_tac(),
            rw([@class.thm("ETA_AX")]),
            @tactics.accept_tac(exact_safe),
          ]),
        ]),
      ),
    ]),
  )
  let b_cost = @kernel.rand(@kernel.concl(exact_term))
  let f_var = @kernel.mk_var("f", @quote.elab_type(@quote.qty("Wframe")))
  let flocs = @proofutil.app("f_locs", [f_var])
  let exact_term_f = @kernel.inst_rule(@list.List([(flocs, lc0)]), exact_term)
  let ok_th = src_ok_specs()
  let ok_tm = @kernel.concl(ok_th)
  let rw_term = [
    thm("sl_term"),
    thm("keep"),
    thm("lift"),
    thm("star"),
    thm("st"),
  ]
  let hprop_ty = @quote.elab_type(
    @quote.qty("((Num) -> Option[Word[8]]) -> Bool"),
  )
  let heap_ty = @quote.elab_type(@quote.qty("(Num) -> Option[Word[8]]"))
  let fr_v = @kernel.mk_var("fr", hprop_ty)
  let j_v = src_num_var("j")
  let h1 = @kernel.mk_var("h1", heap_ty)
  let h2 = @kernel.mk_var("h2", heap_ty)
  let term = @bool.mp(
    src_prove(
      "src_if_empty.term",
      @bool.mk_imp(
        ok_tm,
        @proofutil.app(
          "sl_term",
          [ya[1], ya[2], ya[3], pre, if_code, b_cost],
        ),
      ),
      seq([
        @tactics.disch_tac,
        rw(rw_term),
        @logic.beta_goal(),
        strip,
        @logic.subst_only("vs"),
        @tactics.mp_tac(
          @bool.gen(flag, @bool.disch(ok_tm, exact_term_f)),
        ),
        @tactics.disch_then(th => @tactics.mp_tac(@bool.spec(flag, th))),
        arw(rw_term),
        @logic.beta_goal(),
        @tactics.disch_then(th => @tactics.match_mp_tac(th)),
        @proofutil.exs_term([fr_v]),
        arw([]),
        @proofutil.exs_term([j_v]),
        arw([]),
        @proofutil.exs_term([h1, h2]),
        arw([]),
      ]),
    ),
    ok_th,
  )
  (pre, { src_safe: normal(safe), src_term: normal(term) })
}

///|
fn SrcPiece::hide_vars(
  self : SrcPiece,
  vars : Array[@kernel.Term],
) -> SrcPiece raise {
  let mut safe = self.src_safe
  let mut total = @logic.total_g(self.src_safe, self.src_term)
  for x in vars.rev() {
    let sa = parts(@kernel.concl(safe))
    let spp = @kernel.mk_abs(x, sa[5])
    let sclause = @bool.ispecl(
      @list.List(sa[:5].to_owned() + [spp] + sa[6:].to_owned()),
      thm("sl_ex_g"),
    )
    safe = @bool.mp(normal(sclause), @bool.gen(x, safe))
    let a = parts(@kernel.concl(total))
    let pp = @kernel.mk_abs(x, a[5])
    let clause = @bool.ispecl(
      @list.List(a[:5].to_owned() + [pp] + a[6:].to_owned()),
      thm("sd_total_hide"),
    )
    total = @bool.mp(normal(clause), @bool.gen(x, total))
  }
  let original = parts(@kernel.concl(self.src_safe))
  let (existing_params, pred) = @basics.strip_abs(original[5])
  let s = src_state_vars()
  let (params, body) = if existing_params.length() == 5 {
    (existing_params, pred)
  } else {
    let sp = @list.List(s.args())
    (sp, @basics.list_mk_comb(original[5], sp))
  }
  let target_pre = @basics.list_mk_abs(
    params,
    @bool.list_mk_exists(@list.List(vars), body),
  )
  let sa = parts(@kernel.concl(safe))
  sa[5] = target_pre
  let snamed = @proofutil.app("sl_triple_g", sa)
  let safe_renamed = @kernel.eq_mp(
    @equal.alpha_rule(@kernel.concl(safe), snamed),
    safe,
  )
  let ta = parts(@kernel.concl(total))
  ta[5] = target_pre
  let named = @proofutil.app("sl_total_g", ta)
  let renamed = @kernel.eq_mp(
    @equal.alpha_rule(@kernel.concl(total), named),
    total,
  )
  let (_, term) = @bool.conj_pair(
    @simp.pure_once_rewrite_rule(ths([thm("sl_total_g")]))(renamed),
  )
  { src_safe: safe_renamed, src_term: term }
}

///|
fn SrcPiece::with_pre(
  self : SrcPiece,
  new_pre : @kernel.Term,
  tac : @tactics.Tactic,
) -> SrcPiece raise {
  let s = src_state_vars()
  let a = parts(@kernel.concl(self.src_safe))
  let ent = src_prove(
    "with_pre",
    src_all(
      s.args(),
      @bool.mk_imp(src_apply(new_pre, s.args()), src_apply(a[5], s.args())),
    ),
    seq([@logic.beta_goal(), tac]),
  )
  let src_safe = @bool.mp(
    @bool.ispecl(
      @list.List(a[:6].to_owned() + [new_pre] + a[6:9].to_owned()),
      thm("sl_pre_g"),
    ),
    @bool.conj(ent, self.src_safe),
  )
  let ta = parts(@kernel.concl(self.src_term))
  let ent_t = if @basics.aconv(a[5], ta[3]) {
    ent
  } else {
    src_prove(
      "with_pre.term",
      src_all(
        s.args(),
        @bool.mk_imp(src_apply(new_pre, s.args()), src_apply(ta[3], s.args())),
      ),
      seq([@logic.beta_goal(), tac]),
    )
  }
  let src_term = @bool.mp(
    @bool.ispecl(
      @list.List(ta[:3].to_owned() + [ta[3], new_pre, ta[4], ta[5]]),
      thm("sl_term_pre"),
    ),
    @bool.conj(ent_t, self.src_term),
  )
  { src_safe, src_term }
}

///|
fn SrcPiece::with_post(
  self : SrcPiece,
  new_post : @kernel.Term,
  tac : @tactics.Tactic,
) -> SrcPiece raise {
  let s = src_state_vars()
  let a = parts(@kernel.concl(self.src_safe))
  let post_ok = src_prove(
    "with_post",
    src_all(
      s.args(),
      @bool.mk_imp(src_apply(a[7], s.args()), src_apply(new_post, s.args())),
    ),
    seq([@logic.beta_goal(), tac]),
  )
  let conseq = @bool.ispecl(
    @list.List(
      a[:6].to_owned() + [a[5], a[6], a[7], new_post, a[8], a[8]],
    ),
    thm("sl_conseq_g"),
  )
  let need = @basics.dest_imp(@kernel.concl(conseq)).0
  let cs = @basics.conjuncts(need).to_array()
  let id_pre = @tactics.prove(cs[0], rw([]))
  let len_ok = @tactics.prove(cs[3], rw([]))
  let lab_ok = @tactics.prove(cs[4], seq([gen, @tactics.disch_tac, arw([])]))
  let src_safe = @bool.mp(
    conseq,
    @bool.conj(
      id_pre,
      @bool.conj(
        self.src_safe,
        @bool.conj(post_ok, @bool.conj(len_ok, lab_ok)),
      ),
    ),
  )
  { src_safe, src_term: self.src_term }
}

///|
/// Normalize a raw termination bound polynomial that is affine in `word_vars`
/// (evaluated via `val(x)`) into `c0 (+ c1 * val(x1) (+ c2 * val(x2)))`.
fn src_normalize_cost(
  word_vars : Array[@kernel.Term],
  closed_th : @kernel.Thm,
) -> @kernel.Thm raise {
  let raw_cost = @kernel.rand(@kernel.concl(closed_th))
  let eval_at = (assigns : Array[(Int, @kernel.Term)]) => {
    let subst_pairs = assigns.map(pair => {
      (@proofutil.word32(@proofutil.nat(pair.0)), pair.1)
    })
    let inst_tm = if subst_pairs.is_empty() {
      raw_cost
    } else {
      @kernel.vsubst(@list.List(subst_pairs), raw_cost)
    }
    @equal.rhs(
      @kernel.concl(
        @equal.thenc(@words.word_reduce_conv, @calc_num.num_reduce_conv)(
          inst_tm,
        ),
      ),
    )
  }
  let zeros = word_vars.map(v => (0, v))
  let c0_tm = eval_at(zeros)
  let c0_n = @nums.dest_small_numeral(c0_tm)
  let mut simp_cost = c0_tm
  for idx, v in word_vars {
    let point = zeros.copy()
    point[idx] = (1, v)
    let c1_tm = eval_at(point)
    let slope_n = @nums.dest_small_numeral(c1_tm) - c0_n
    let term_v = @proofutil.app(
      "*",
      [@nums.mk_small_numeral(slope_n), @proofutil.app("val", [v])],
    )
    simp_cost = @proofutil.app("+", [simp_cost, term_v])
  }
  let eq_th = src_prove(
    "src_normalize_cost",
    @basics.mk_eq(raw_cost, simp_cost),
    @int.arith_tac,
  )
  @simp.pure_once_rewrite_rule(ths([eq_th]))(closed_th)
}

///|
fn close_source_total(
  prefix : String,
  func : @wasm.WasmFunc,
  zeros_tm : @kernel.Term,
  pre : @kernel.Term,
  post : @kernel.Term,
  domain_vars : Array[@kernel.Term],
  args : @kernel.Term,
  proof : SrcPiece,
  cost_vars~ : Array[@kernel.Term] = [],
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
  let total = @logic.total_g(proof.src_safe, proof.src_term)
  let fprop_ty = @quote.elab_type(
    @quote.qty("(List[Value], List[Value], Num, (Num) -> Option[Word[8]]) -> Bool"),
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
  let empty = src_prove(
    "specs_ok_empty",
    src_all([n], @proofutil.app("specs_ok", [n, no_calls] + rest)),
    rw([thm("specs_ok")]),
  )
  let specialized = @kernel.inst_rule(
    @list.List([(no_calls, env[0]), (post, src_assertion("rp"))]),
    total,
  )
  let closed = src_normalize_cost(
    cost_vars,
    @bool.prove_hyp(empty, specialized),
  )
  ignore(pre)
  let ca = parts(@kernel.concl(closed))
  ca[6] = named
  let goal = @proofutil.app("sl_total_g", ca)
  let unfold = @simp.pure_once_rewrite_conv(ths([thm(prefix + "_code")]))
  let named_total = @kernel.eq_mp(@equal.sym(unfold(goal)), closed)
  let body = @equal.conv_rule(sd_beta(), named_total)
  let root = @bool.genl(
    @list.List(rest + domain_vars + [args]),
    @bool.conj(thm(prefix + "_native"), @bool.conj(zeros, body)),
  )
  guard @kernel.hyp(root).is_empty() &&
    @kernel.frees(@kernel.concl(root)).is_empty() else {
    raise Failure("open stream_decode source theorem: " + prefix)
  }
  @logic.record(prefix + "_total", root, kind="theorem", doc=total_doc)
}

///|
fn prove_leaf_memory_sources() -> Unit raise {
  let s = src_state_vars()
  let args = src_value_var("args")
  let rp = src_assertion("rp")
  let ls = src_labels_term(rp, [rp])
  let fp = src_frame_var()
  let z0 = src_zeros_term(0)

  // 1. `read`
  {
    let p = src_word_var("p")
    let j = src_word_var("j")
    let old = src_word_var("old")
    let ctx = s.args() + [p, j, old, fp, args]
    let pre = s.bind(
      @quote.elab_term(
        @quote.q(
          (
            #|vs == NIL && lc == APPEND(args,NIL) &&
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
    let ops = @basics.dest_list(read_func.code_term()).to_array()
    let frag = src_fragment(
      "sd_read_source_body",
      rp,
      pre,
      ops,
      post,
      ls,
      rws=[@lists.thm("APPEND_NIL")],
    )
    close_source_total(
      "sd_read_source",
      read_func,
      z0,
      pre,
      post,
      [p, j, old, fp],
      args,
      frag,
      code_doc="Inline read from zlib.wasm/raw/stream_decode/memory.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
      total_doc="Inline WAT read loads a 32-bit little-endian word at state + off in 4 reductions while preserving the cell and frame.",
    )
  }

  // 2. `put`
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
            #|vs == NIL && lc == APPEND(args,NIL) &&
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
            #|vs == NIL &&
            #|star(pts(val(word_add(p,j)),serialise_i32(x)),fp(gs,ms),h)
          ),
        ),
        ctx~,
      ),
    )
    let ops = @basics.dest_list(put_func.code_term()).to_array()
    let frag = src_fragment(
      "sd_put_source_body",
      rp,
      pre,
      ops,
      post,
      ls,
      rws=[@lists.thm("APPEND_NIL")],
    )
    close_source_total(
      "sd_put_source",
      put_func,
      z0,
      pre,
      post,
      [p, j, x, old, fp],
      args,
      frag,
      code_doc="Inline put from zlib.wasm/raw/stream_decode/memory.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
      total_doc="Inline WAT put writes a 32-bit little-endian word at state + off in 5 reductions while preserving the frame.",
    )
  }

  // 3. `width` and 4. `byte_at`
  for
    (fn_name, func, ptr_name, off_name, doc_target) in [
      ("width", width_func, "p", "j", "state"),
      ("byte_at", byte_at_func, "src", "off", "src"),
    ] {
    let p = src_word_var(ptr_name)
    let j = src_word_var(off_name)
    let data = src_bytes_var("data")
    let p_ph = src_word_var("p_ph")
    let j_ph = src_word_var("j_ph")
    let ctx = s.args() + [p_ph, j_ph, data, fp, args]
    let pre0 = s.bind(
      @quote.elab_term(
        @quote.q(
          (
            #|vs == NIL && lc == APPEND(args,NIL) &&
            #|args == [V_num(ConstInt32(p_ph)),V_num(ConstInt32(j_ph))] &&
            #|(val(p_ph)+LENGTH(data) <= 4294967296 && val(j_ph) < LENGTH(data)) &&
            #|star(pts(val(p_ph),data),fp(gs,ms),h)
          ),
        ),
        ctx~,
      ),
    )
    let post0 = s.bind(
      @quote.elab_term(
        @quote.q(
          (
            #|vs == [V_num(ConstInt32(word_zx(EL(val(j_ph),data))))] &&
            #|star(pts(val(p_ph),data),fp(gs,ms),h)
          ),
        ),
        ctx~,
      ),
    )
    let pre = @kernel.vsubst(@list.List([(p, p_ph), (j, j_ph)]), pre0)
    let post = @kernel.vsubst(@list.List([(p, p_ph), (j, j_ph)]), post0)
    let ops = @basics.dest_list(func.code_term()).to_array()
    let frag = src_fragment(
      "sd_" + fn_name + "_source_body",
      rp,
      pre,
      ops,
      post,
      ls,
      rws=[@lists.thm("APPEND_NIL")],
    )
    close_source_total(
      "sd_" + fn_name + "_source",
      func,
      z0,
      pre,
      post,
      [p, j, data, fp],
      args,
      frag,
      code_doc="Inline " +
        fn_name +
        " from zlib.wasm/raw/stream_decode/memory.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
      total_doc="Inline WAT " +
        fn_name +
        " zero-extends the unsigned byte at " +
        doc_target +
        " + " +
        off_name +
        " in 4 reductions while preserving the slice and frame.",
    )
  }

  // 5. `fill`
  {
    let p = src_word_var("p")
    let j = src_word_var("j")
    let x = src_word_var("x")
    let k = src_word_var("k")
    let old = src_bytes_var("old")
    let ctx = s.args() + [p, j, x, k, old, fp, args]
    let pre = s.bind(
      @quote.elab_term(
        @quote.q(
          (
            #|vs == NIL && lc == APPEND(args,NIL) &&
            #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(j)),V_num(ConstInt32(x)),V_num(ConstInt32(k))] &&
            #|(0 < val(k) && LENGTH(old) == val(k) && val(word_add(p,j))+val(k) <= 4294967296) &&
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
            #|vs == NIL &&
            #|star(pts(val(word_add(p,j)),REPLICATE(val(k),(word_zx(x) : Word[8]))),fp(gs,ms),h)
          ),
        ),
        ctx~,
      ),
    )
    let ops = @basics.dest_list(fill_func.code_term()).to_array()
    let frag = src_fragment(
      "sd_fill_source_body",
      rp,
      pre,
      ops,
      post,
      ls,
      rws=[@lists.thm("APPEND_NIL")],
    )
    close_source_total(
      "sd_fill_source",
      fill_func,
      z0,
      pre,
      post,
      [p, j, x, k, old, fp],
      args,
      frag,
      code_doc="Inline fill from zlib.wasm/raw/stream_decode/memory.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
      total_doc="Inline WAT fill overwrites state[off..off+n) with the low byte of v and preserves the frame.",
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
            #|vs == NIL && lc == APPEND(args,NIL) &&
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
            #|vs == NIL &&
            #|star(pts(val(word_add(p,j)),data),star(pts(val(word_add(src,i)),data),fp(gs,ms)),h)
          ),
        ),
        ctx~,
      ),
    )
    let ops = @basics.dest_list(copy_func.code_term()).to_array()
    let frag = src_fragment(
      "sd_copy_source_body",
      rp,
      pre,
      ops,
      post,
      ls,
      rules=["sd_copy_range"] + @logic.step_rules,
      rws=[@lists.thm("APPEND_NIL")],
    )
    close_source_total(
      "sd_copy_source",
      copy_func,
      z0,
      pre,
      post,
      [p, j, src, i, k, old, data, fp],
      args,
      frag,
      code_doc="Inline copy from zlib.wasm/raw/stream_decode/memory.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
      total_doc="Inline WAT copy copies src[start..start+n) into dst[off..off+n) for every byte count n (including n == 0) while preserving src and the frame.",
    )
  }
}

///|
fn prove_inflate_init_source() -> Unit raise {
  let s = src_state_vars()
  let p = src_word_var("p")
  let format = src_word_var("format")
  let len = src_word_var("len")
  let header = src_bytes_var("header")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let rp = src_assertion("rp")
  let ls = src_labels_term(rp, [rp])
  let z0 = src_zeros_term(0)
  let ctx = s.args() + [p, format, len, header, fp, args]

  let pre = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,NIL) &&
          #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(format))] &&
          #|(!(val(len) < 40960) → LENGTH(header) == 256 && val(p)+256 <= 4294967296) &&
          #|star(pts(val(p),header),star(pts(val(word_sub(p,word(4))),serialise_i32(len)),fp(gs,ms)),h)
        ),
      ),
      ctx~,
    ),
  )
  let post = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == [V_num(ConstInt32(FST(sd_init(len,format,header))))] &&
          #|star(pts(val(p),SND(sd_init(len,format,header))),star(pts(val(word_sub(p,word(4))),serialise_i32(len)),fp(gs,ms)),h)
        ),
      ),
      ctx~,
    ),
  )

  let top_ops = @basics.dest_list(inflate_init_func.code_term()).to_array()
  // Extract `fmt_ops = inner_else[10:13]` (`[LocalGet(1), I32Eqz, If(Empty, ...)]`).
  let outer_if_else = @basics.dest_list(parts(top_ops[6])[2]).to_array()
  let inner_if_else = @basics.dest_list(parts(outer_if_else[3])[2]).to_array()
  let fmt_ops = inner_if_else[10:13].to_owned()
  let fmt_code = @lists.mk_list(
    @list.List(fmt_ops),
    @quote.elab_type(@quote.qty("B_e")),
  )
  let xs = src_bytes_var("xs")
  let fmt_code_v = @kernel.mk_var("fmt_code_v", @kernel.type_of(fmt_code))
  let fmt_goal0 = @quote.elab_term(
    @quote.q(
      (
        #|∀ p : Word[32], ∀ format : Word[32], ∀ len : Word[32], ∀ xs : List[Word[8]],
        #|∀ fp : (List[Value],Num,(Num) -> Option[Word[8]]) -> Bool,
        #|  val(p)+256 <= 4294967296 && !(2 < val(format)) &&
        #|  xs == list_update(
        #|          APPEND(take(24,REPLICATE(256,(word(0) : Word[8]))),
        #|            APPEND(serialise_i32(format),drop(4,drop(24,REPLICATE(256,(word(0) : Word[8])))))),
        #|          45,word(128)) →
        #|  sl_triple(
        #|    st(NIL,[V_num(ConstInt32(p)),V_num(ConstInt32(format))],
        #|      (gs : List[Value]) => (ms : Num) =>
        #|        star(
        #|          pts(val(p),xs),
        #|          star(pts(val(word_sub(p,word(4))),serialise_i32(len)),fp(gs,ms)))),
        #|    fmt_code_v,
        #|    st(NIL,[V_num(ConstInt32(p)),V_num(ConstInt32(format))],
        #|      (gs : List[Value]) => (ms : Num) =>
        #|        star(pts(val(p),sd_initial_for(format)),
        #|          star(pts(val(word_sub(p,word(4))),serialise_i32(len)),fp(gs,ms)))))
      ),
    ),
    ctx=[p, format, len, xs, fp, fmt_code_v],
  )
  let fmt_goal = @kernel.vsubst(@list.List([(fmt_code, fmt_code_v)]), fmt_goal0)

  let zero_write = thm("sd_zero_store24")
  let z_inst = (k : Int) => {
    let k_tm = @proofutil.nat(k)
    let le_tm = @proofutil.app("<=", [k_tm, @proofutil.nat(2)])
    let eq0_tm = @basics.mk_eq(k_tm, @proofutil.nat(0))
    let th = @bool.mp(@bool.ispec(k_tm, zero_write), @int.arith_rule(le_tm))
    @simp.rewrite_rule(ths([@calc_num.num_reduce_conv(eq0_tm)]))(th)
  }
  let z_rws = [z_inst(0), z_inst(1), z_inst(2)]
  let fmt_cases_tm = @quote.elab_term(
    @quote.q("format == word(0) || format == word(1) || format == word(2)"),
    ctx=[format],
  )
  let check_tac = seq([
    @tactics.try_tac(@logic.subst_only("xs")),
    @tactics.rule_assum_tac(t => {
      @equal.conv_rule(
        @words.word_reduce_conv,
        @simp.rewrite_rule(
          ths([
            thm("wasm_bool_zero"),
            thm("val_ult"),
            thm("val_ugt"),
            @arith.thm("GT"),
            thm("star_left_comm"),
          ]),
        )(t),
      )
    }),
    @tactics.conv_tac(@words.word_reduce_conv),
    @tactics.try_tac(
      @logic.solve(
        arw([
          thm("sd_init"),
          @pair.thm("FST"),
          @pair.thm("SND"),
          thm("star_left_comm"),
        ]),
      ),
    ),
    @tactics.try_tac(
      @logic.solve(
        seq([
          @proofutil.have_tm(
            fmt_cases_tm,
            seq([
              rw([@equal.gsym(@words.thm("VAL_EQ"))]),
              @tactics.conv_tac(@words.word_reduce_conv),
              @int.asm_arith_tac,
            ]),
          ),
          @tactics.first_x_assum(u => @tactics.strip_assume_tac(u)),
          @tactics.first_assum(u => {
            if @basics.is_eq(@kernel.concl(u)) &&
              @basics.aconv(@equal.lhs(@kernel.concl(u)), format) {
              seq([
                @tactics.rule_assum_tac(t => {
                  @equal.conv_rule(
                    @words.word_reduce_conv,
                    @simp.rewrite_rule(ths([u] + z_rws))(t),
                  )
                }),
                arw(
                  [u] +
                  z_rws +
                  [
                    thm("sd_initial_for"),
                    thm("sd_initial"),
                    thm("sd_initial_zlib"),
                    thm("sd_initial_gzip"),
                    thm("length_list_update"),
                    @lists.thm("LENGTH_REPLICATE"),
                    thm("star_left_comm"),
                  ],
                ),
              ])
            } else {
              @tactics.no_tac
            }
          }),
          @tactics.conv_tac(@words.word_reduce_conv),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          arw([]),
          @tactics.try_tac(@int.asm_arith_tac),
        ]),
      ),
    ),
    @tactics.try_tac(@int.asm_arith_tac),
  ])

  let init_rules = @logic.step_rules +
    ["sd_header_byte", "sd_header_word", "sd_fill_header"]
  let fmt_chunk = @logic.sym_prove_local(
    "sd_inflate_init_source_fmt",
    fmt_goal,
    [],
    Array::make(7, check_tac),
    rules=init_rules,
    rws=sd_stars() + [@class.thm("ETA_AX")],
  )
  let frag = src_fragment(
    "sd_inflate_init_source_body",
    rp,
    pre,
    top_ops,
    post,
    ls,
    vcs=Array::make(7, check_tac),
    rules=init_rules,
    chunks=[fmt_chunk],
    rws=[@lists.thm("APPEND_NIL")],
  )
  close_source_total(
    "sd_inflate_init_source",
    inflate_init_func,
    z0,
    pre,
    post,
    [p, format, len, header, fp],
    args,
    frag,
    code_doc="Inline inflate_init from zlib.wasm/raw/stream_decode/memory.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="Inline WAT inflate_init validates the >= 40960-byte state header and format in {0, 1, 2} before zeroing the 256-byte state prefix and writing the format-specific initial phase, window size, and Adler seed.",
  )
}

///|
fn prove_scan_nul_source() -> Unit raise {
  let s = src_state_vars()
  let src = src_word_var("src")
  let off = src_word_var("off")
  let len = src_word_var("len")
  let base = src_word_var("base")
  let chunk = src_bytes_var("chunk")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let rp = src_assertion("rp")
  let k = src_num_var("k")
  let r = src_num_var("r")
  let z1 = src_zeros_term(1)
  let ctx = s.args() + [src, off, len, base, chunk, fp, args, k, r]

  let z1_v = src_value_var("z1_v")
  let pre0 = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,z1_v) &&
          #|args == [V_num(ConstInt32(src)),V_num(ConstInt32(off)),V_num(ConstInt32(len))] &&
          #|(word_add(src,off) == base && LENGTH(chunk) == val(len) && val(base)+LENGTH(chunk) <= 4294967296) &&
          #|star(pts(val(base),chunk),fp(gs,ms),h)
        ),
      ),
      ctx=ctx + [z1_v],
    ),
  )
  let pre = @kernel.vsubst(@list.List([(z1, z1_v)]), pre0)
  let post = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == [V_num(ConstInt32(word(sd_scan_nul(chunk))))] &&
          #|star(pts(val(base),chunk),fp(gs,ms),h)
        ),
      ),
      ctx~,
    ),
  )

  let mk_inv = (cond : @kernel.Term) => {
    let cond_v = @kernel.mk_var("cond_v", @kernel.bool_ty)
    let body0 = @quote.elab_term(
      @quote.q(
        (
          #|lc == [V_num(ConstInt32(base)),V_num(ConstInt32(off)),V_num(ConstInt32(len)),V_num(ConstInt32(word(k)))] &&
          #|word_add(src,off) == base && LENGTH(chunk) == val(len) && val(base)+LENGTH(chunk) <= 4294967296 &&
          #|k <= sd_scan_nul(chunk) && cond_v &&
          #|star(pts(val(base),chunk),fp(gs,ms),h)
        ),
      ),
      ctx=ctx + [cond_v],
    )
    let body = @kernel.vsubst(@list.List([(cond, cond_v)]), body0)
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        @bool.mk_exists(k, body),
      ]),
    )
  }

  let init_inv = mk_inv(
    @quote.elab_term(@quote.q("val(len) - k < val(len) + 1"), ctx~),
  )
  let loop_inv = mk_inv(
    @quote.elab_term(@quote.q("val(len) - k == r"), ctx~),
  )
  let dec_inv = mk_inv(
    @quote.elab_term(@quote.q("val(len) - k < r"), ctx~),
  )
  let done_inv = mk_inv(
    @quote.elab_term(@quote.q("k == sd_scan_nul(chunk)"), ctx~),
  )

  let top_ops = @basics.dest_list(scan_nul_func.code_term()).to_array()
  let blk_inner = @basics.dest_list(parts(top_ops[4])[1]).to_array()
  let loop_ops = @basics.dest_list(parts(blk_inner[0])[1]).to_array()

  let enter = src_fragment(
    "sd_scan_nul_source_enter",
    rp,
    pre,
    top_ops[:4].to_owned(),
    init_inv,
    src_labels_term(rp, [rp]),
    rws=[@lists.thm("APPEND")],
    vcs=[
      seq([
        @proofutil.exs_term([@proofutil.nat(0)]),
        arw([@arith.thm("LE_0"), @arith.thm("SUB_0")]),
        @int.asm_arith_tac,
      ]),
    ],
  )

  let zx_zero = thm("sd_zx8_zero")
  let len_bound = @equal.conv_rule(
    @calc_num.num_reduce_conv,
    @simp.rewrite_rule(ths([@words.thm("DIMINDEX_32")]))(
      @bool.ispec(len, @words.thm("VAL_BOUND")),
    ),
  )
  let vc_setup = seq([
    @tactics.assume_tac(len_bound),
    @tactics.strip_assume_tac(
      @proofutil.at_q("sd_scan_nul_bound", [@quote.q("chunk")], ctx=[chunk]),
    ),
    @tactics.rule_assum_tac(
      @simp.rewrite_rule(ths([thm("val_uge"), zx_zero])),
    ),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("val((word(k) : Word[32])) == k"), ctx=[k]),
      seq([@tactics.match_mp_tac(thm("zval")), @int.asm_arith_tac]),
    ),
    @tactics.first_x_assum(u => {
      if @basics.is_eq(@kernel.concl(u)) &&
        @logic.head_name(@equal.lhs(@kernel.concl(u))) == "val" {
        seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths([u]))), rw([u])])
      } else {
        @tactics.no_tac
      }
    }),
  ])
  let k_eq_tm = @quote.elab_term(@quote.q("k == sd_scan_nul(chunk)"), ctx~)
  let k_lt_tm = @quote.elab_term(@quote.q("k < sd_scan_nul(chunk)"), ctx~)
  let step = src_fragment(
    "sd_scan_nul_source_step",
    rp,
    loop_inv,
    loop_ops,
    done_inv,
    src_labels_term(rp, [dec_inv, done_inv, rp]),
    rws=[
      thm("wasm_bool_zero"),
      thm("val_uge"),
      zx_zero,
      @words.thm("VAL_WORD_0"),
      @words.thm("VAL_WORD_1"),
    ],
    vcs=[
      seq([
        vc_setup,
        @proofutil.have_tm(k_eq_tm, @int.asm_arith_tac),
        arw([@arith.thm("LE_REFL")]),
      ]),
      seq([vc_setup, @int.asm_arith_tac]),
      seq([
        vc_setup,
        @proofutil.have_tm(
          k_eq_tm,
          @tactics.thenl(
            @class.asm_cases_tac(k_lt_tm),
            @list.List([
              seq([
                @tactics.first_x_assum(u => {
                  if @basics.is_forall(@kernel.concl(u)) {
                    @tactics.mp_tac(@bool.spec(k, u))
                  } else {
                    @tactics.no_tac
                  }
                }),
                arw([]),
              ]),
              @int.asm_arith_tac,
            ]),
          ),
        ),
        arw([@arith.thm("LE_REFL")]),
      ]),
      seq([
        vc_setup,
        @proofutil.have_tm(
          k_lt_tm,
          @tactics.thenl(
            @class.asm_cases_tac(k_eq_tm),
            @list.List([
              seq([
                @tactics.first_x_assum(u => {
                  if @basics.is_imp(@kernel.concl(u)) {
                    @tactics.mp_tac(u)
                  } else {
                    @tactics.no_tac
                  }
                }),
                @tactics.thenl(
                  @tactics.ants_tac,
                  @list.List([
                    @int.asm_arith_tac,
                    seq([@tactics.disch_tac, @meson.asm_meson_tac(ths([]))]),
                  ]),
                ),
              ]),
              @int.asm_arith_tac,
            ]),
          ),
        ),
        @proofutil.exs_term([
          @quote.elab_term(@quote.q("k + 1"), ctx=[k]),
        ]),
        arw([@equal.gsym(@words.thm("WORD_ADD"))]),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let rank_tac = seq([
    strip,
    arw([]),
    @proofutil.exs_term([
      @quote.elab_term(@quote.q("val(len) - k"), ctx=[len, k]),
    ]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([@proofutil.exs_term([k]), arw([])]),
      ]),
    ),
  ])
  let loop_blk = step
    .ranked(
      "sd_scan_nul_source_loop",
      r,
      @proofutil.app("val", [len]),
      init_inv,
      rank_tac,
      rank_tac,
    )
    .block()
  let finish = src_fragment(
    "sd_scan_nul_source_ret",
    rp,
    done_inv,
    top_ops[5:].to_owned(),
    post,
    src_labels_term(rp, [rp]),
    vcs=[arw([])],
  )
  close_source_total(
    "sd_scan_nul_source",
    scan_nul_func,
    z1,
    pre,
    post,
    [src, off, len, base, chunk, fp],
    args,
    enter.then_(loop_blk).then_(finish),
    cost_vars=[len],
    code_doc="Inline scan_nul from zlib.wasm/raw/stream_decode/memory.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="Inline WAT scan_nul returns the offset k <= len of the first zero byte in src[off..off+len) (or len if none is present) while preserving the slice and frame.",
  )
}

///|
fn prove_emit_source() -> Unit raise {
  let s = src_state_vars()
  let p = src_word_var("p")
  let dst = src_word_var("dst")
  let off = src_word_var("off")
  let pos = src_word_var("pos")
  let d = src_word_var("d")
  let lit = src_word_var("lit")
  let n = src_word_var("n")
  let ring = src_bytes_var("ring")
  let buf = src_bytes_var("buf")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let rp = src_assertion("rp")
  let r = src_num_var("r")
  let z0 = src_zeros_term(0)

  let rs = src_bytes_var("rs")
  let ys = src_bytes_var("ys")
  let i = src_word_var("i")
  let j = src_word_var("j")
  let x = src_word_var("x")
  let k = src_word_var("k")
  let ctx = s.args() +
    [p, dst, off, pos, d, lit, n, ring, buf, fp, args, r, rs, ys, i, j, x, k]

  let pre = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,NIL) &&
          #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(dst)),V_num(ConstInt32(off)),
          #|         V_num(ConstInt32(pos)),V_num(ConstInt32(d)),V_num(ConstInt32(lit)),V_num(ConstInt32(n))] &&
          #|(0 < val(n) && val(pos) < 32768 && LENGTH(ring) == 32768 &&
          #| val(word_add(p,word(8192)))+32768 <= 4294967296 &&
          #| val(dst)+LENGTH(buf) <= 4294967296 && val(off)+val(n) <= LENGTH(buf)) &&
          #|star(pts(val(word_add(p,word(8192))),ring),star(pts(val(dst),buf),fp(gs,ms)),h)
        ),
      ),
      ctx~,
    ),
  )
  let post = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL &&
          #|star(pts(val(word_add(p,word(8192))),FST(sd_emit_run(val(n),off,pos,d,lit,ring,buf))),
          #|     star(pts(val(dst),SND(sd_emit_run(val(n),off,pos,d,lit,ring,buf))),fp(gs,ms)),h)
        ),
      ),
      ctx~,
    ),
  )

  let mk_inv = (rank_cond : @kernel.Term, picked : Bool) => {
    let next_tm = if picked {
      @quote.elab_term(@quote.q("sd_emit_byte(rs,j,d,x)"), ctx~)
    } else {
      x
    }
    let rk_v = @kernel.mk_var("rk_v", @kernel.bool_ty)
    let nx_v = src_word_var("nx_v")
    let body0 = @quote.elab_term(
      @quote.q(
        (
          #|lc == [V_num(ConstInt32(word_add(p,word(8192)))),V_num(ConstInt32(word_add(dst,i))),
          #|       V_num(ConstInt32(off)),V_num(ConstInt32(j)),V_num(ConstInt32(d)),
          #|       V_num(ConstInt32(nx_v)),V_num(ConstInt32(k))] &&
          #|rk_v &&
          #|0 < val(k) && val(j) < 32768 && LENGTH(rs) == 32768 &&
          #|val(word_add(p,word(8192)))+32768 <= 4294967296 &&
          #|val(dst)+LENGTH(ys) <= 4294967296 && val(i)+val(k) <= LENGTH(ys) &&
          #|sd_emit_run(val(k),i,j,d,x,rs,ys) == sd_emit_run(val(n),off,pos,d,lit,ring,buf) &&
          #|star(pts(val(word_add(p,word(8192))),rs),star(pts(val(dst),ys),fp(gs,ms)),h)
        ),
      ),
      ctx=ctx + [rk_v, nx_v],
    )
    let body = @kernel.vsubst(
      @list.List([(rank_cond, rk_v), (next_tm, nx_v)]),
      body0,
    )
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        @bool.list_mk_exists(@list.List([rs, ys, i, j, x, k]), body),
      ]),
    )
  }

  let at_start = mk_inv(
    @quote.elab_term(@quote.q("val(k) < val(n) + 1"), ctx~),
    false,
  )
  let before = mk_inv(
    @quote.elab_term(@quote.q("val(k) == r"), ctx~),
    false,
  )
  let after = mk_inv(
    @quote.elab_term(@quote.q("val(k) == r"), ctx~),
    true,
  )
  let back = mk_inv(
    @quote.elab_term(@quote.q("val(k) < r"), ctx~),
    false,
  )

  let top_ops = @basics.dest_list(emit_func.code_term()).to_array()
  let inner = @basics.dest_list(@kernel.rand(top_ops[8])).to_array()

  let enter = src_fragment(
    "sd_emit_source_enter",
    rp,
    pre,
    top_ops[:8].to_owned(),
    at_start,
    src_labels_term(rp, [rp]),
    rws=[@lists.thm("APPEND_NIL")],
    vcs=[
      seq([
        @proofutil.exs_term([ring, buf, off]),
        arw([]),
        @int.asm_arith_tac,
      ]),
    ],
  )
  let pick_vc = seq([
    @proofutil.exs_term([rs, ys, i, x]),
    @logic.subst_vars(),
    arw([thm("sd_emit_byte")]),
  ])
  let loop_ls = src_labels_term(rp, [back, rp])
  let part1 = src_fragment(
    "sd_emit_source_pick",
    rp,
    before,
    inner[:2].to_owned(),
    after,
    loop_ls,
    vcs=[rw([thm("sd_mod_window")]), pick_vc, pick_vc],
  )

  let ring_next = @quote.elab_term(
    @quote.q("list_update(rs,val(j),word_zx(sd_emit_byte(rs,j,d,x)))"),
    ctx~,
  )
  let dst_next = @quote.elab_term(
    @quote.q("list_update(ys,val(i),word_zx(sd_emit_byte(rs,j,d,x)))"),
    ctx~,
  )
  let inc_i = @quote.elab_term(@quote.q("word_add(i,word(1))"), ctx~)
  let take_unroll = @tactics.mp_tac(
    @proofutil.at_q(
      "sd_emit_unroll",
      [
        @quote.q("val(k)"),
        @quote.q("i"),
        @quote.q("j"),
        @quote.q("d"),
        @quote.q("x"),
        @quote.q("rs"),
        @quote.q("ys"),
      ],
      ctx~,
    ),
  )
  let dec_k = @tactics.mp_tac(
    @proofutil.at_q("sd_emit_decrement", [@quote.q("k")], ctx~),
  )
  let retry_vc = seq([
    @logic.subst_only("r"),
    @proofutil.exs_term([ring_next, dst_next, inc_i]),
    @proofutil.have_tm(
      @quote.elab_term(
        @quote.q(
          "val(word_sub(k,word(1))) == val(k)-1 && ((word_sub(k,word(1)) == word(0)) == (val(k) == 1))",
        ),
        ctx~,
      ),
      seq([dec_k, arw([])]),
    ),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("!(val(k) == 1)"), ctx~),
      seq([dec_k, arw([])]),
    ),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("val(word_add(i,word(1))) == val(i)+1"), ctx~),
      seq([
        @tactics.mp_tac(
          @proofutil.at_q("val_add_nowrap", [@quote.q("i"), @quote.q("word(1)")], ctx~),
        ),
        rw([@words.thm("VAL_WORD_1")]),
        @int.asm_arith_tac,
      ]),
    ),
    @proofutil.have_tm(
      @quote.elab_term(
        @quote.q(
          (
            #|sd_emit_run(val(k)-1,word_add(i,word(1)),word_and(word_add(j,word(1)),word(32767)),d,
            #|  sd_emit_byte(rs,j,d,x),
            #|  list_update(rs,val(j),word_zx(sd_emit_byte(rs,j,d,x))),
            #|  list_update(ys,val(i),word_zx(sd_emit_byte(rs,j,d,x)))) ==
            #|sd_emit_run(val(n),off,pos,d,lit,ring,buf)
          ),
        ),
        ctx~,
      ),
      seq([take_unroll, arw([]), @tactics.disch_tac, arw([])]),
    ),
    arw([
      thm("sd_mod_window"),
      thm("length_list_update"),
      @words.thm("WORD_ADD_ASSOC"),
    ]),
    @int.asm_arith_tac,
  ])
  let done_vc = seq([
    @logic.subst_only("r"),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("val(k) - 1 == 0"), ctx~),
      seq([
        dec_k,
        arw([@words.thm("VAL_WORD_0")]),
        @int.asm_arith_tac,
      ]),
    ),
    take_unroll,
    arw([]),
    rw([thm("sd_emit_run")]),
    @tactics.disch_tac,
    arw([@pair.thm("FST"), @pair.thm("SND")]),
  ])
  let part2 = src_fragment(
    "sd_emit_source_write",
    rp,
    after,
    inner[2:].to_owned(),
    post,
    loop_ls,
    rules=["sd_emit_store"] + @logic.step_rules,
    vcs=[@int.asm_arith_tac, retry_vc, done_vc],
  )
  let rank_tac = seq([
    strip,
    arw([]),
    @proofutil.exs_term([@proofutil.app("val", [k])]),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([@proofutil.exs_term([rs, ys, i, j, x, k]), arw([])]),
      ]),
    ),
  ])
  let loop_piece = part1
    .then_(part2)
    .ranked(
      "sd_emit_source_loop",
      r,
      @proofutil.app("val", [n]),
      at_start,
      rank_tac,
      rank_tac,
    )
  close_source_total(
    "sd_emit_source",
    emit_func,
    z0,
    pre,
    post,
    [p, dst, off, pos, d, lit, n, ring, buf, fp],
    args,
    enter.then_(loop_piece),
    cost_vars=[n],
    code_doc="Inline emit from zlib.wasm/raw/stream_decode/memory.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="Inline WAT emit writes n literal or ring-buffer match bytes into both the 32 KiB ring at state + 8192 and dst[off..off+n), reading each preceding ring byte before writing so overlapping distances (including 32768) match sd_emit_run.",
  )
}

///|
fn prove_field_source() -> Unit raise {
  let s = src_state_vars()
  let p = src_word_var("p")
  let src = src_word_var("src")
  let off = src_word_var("off")
  let len = src_word_var("len")
  let need = src_word_var("need")
  let used0 = src_word_var("used0")
  let hold0 = src_word_var("hold0")
  let bits0 = src_word_var("bits0")
  let acc0 = src_word_var("acc0")
  let got0 = src_word_var("got0")
  let input = src_bytes_var("input")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let rp = src_assertion("rp")
  let rank = src_num_var("rank")
  let k = src_num_var("k")
  let u = src_word_var("u")
  let r = src_word_var("r")
  let w = src_word_var("w")
  let a = src_word_var("a")
  let g = src_word_var("g")
  let t = src_word_var("t")
  let z6 = src_zeros_term(6)
  let ctx = s.args() +
    [
      p, src, off, len, need, used0, hold0, bits0, acc0, got0, input, fp, args,
      rank, k, u, r, w, a, g, t,
    ]

  let z6_v = src_value_var("z6_v")
  let pre0 = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == NIL && lc == APPEND(args,z6_v) &&
          #|args == [V_num(ConstInt32(p)),V_num(ConstInt32(src)),V_num(ConstInt32(off)),
          #|         V_num(ConstInt32(len)),V_num(ConstInt32(need))] &&
          #|(val(used0) <= val(len) && val(len) == LENGTH(input) &&
          #| val(word_add(src,off))+LENGTH(input) <= 4294967296) &&
          #|star(pts(val(word_add(src,off)),input),
          #|  star(pts(val(p)+0,serialise_i32(used0)),
          #|    star(pts(val(p)+48,serialise_i32(hold0)),
          #|      star(pts(val(p)+52,serialise_i32(bits0)),
          #|        star(pts(val(p)+64,serialise_i32(acc0)),
          #|          star(pts(val(p)+68,serialise_i32(got0)),fp(gs,ms)))))),h)
        ),
      ),
      ctx=ctx + [z6_v],
    ),
  )
  let pre = @kernel.vsubst(@list.List([(z6, z6_v)]), pre0)
  let post = s.bind(
    @quote.elab_term(
      @quote.q(
        (
          #|vs == [V_num(ConstInt32(
          #|  if word_ugt(need,SND(SND(SND(SND(sd_fread(val(need),need,len,input,used0,hold0,bits0,acc0,got0)))))) {
          #|    word(4294967295)
          #|  } else {
          #|    FST(SND(SND(SND(sd_fread(val(need),need,len,input,used0,hold0,bits0,acc0,got0)))))
          #|  }))] &&
          #|star(pts(val(word_add(src,off)),input),
          #|  star(pts(val(p)+0,serialise_i32(FST(sd_fread(val(need),need,len,input,used0,hold0,bits0,acc0,got0)))),
          #|    star(pts(val(p)+48,serialise_i32(FST(SND(sd_fread(val(need),need,len,input,used0,hold0,bits0,acc0,got0))))),
          #|      star(pts(val(p)+52,serialise_i32(FST(SND(SND(sd_fread(val(need),need,len,input,used0,hold0,bits0,acc0,got0)))))),
          #|        star(pts(val(p)+64,serialise_i32(
          #|          if word_ugt(need,SND(SND(SND(SND(sd_fread(val(need),need,len,input,used0,hold0,bits0,acc0,got0)))))) {
          #|            FST(SND(SND(SND(sd_fread(val(need),need,len,input,used0,hold0,bits0,acc0,got0)))))
          #|          } else { word(0) })),
          #|          star(pts(val(p)+68,serialise_i32(
          #|            if word_ugt(need,SND(SND(SND(SND(sd_fread(val(need),need,len,input,used0,hold0,bits0,acc0,got0)))))) {
          #|              SND(SND(SND(SND(sd_fread(val(need),need,len,input,used0,hold0,bits0,acc0,got0)))))
          #|            } else { word(0) })),
          #|            fp(gs,ms)))))),h)
        ),
      ),
      ctx~,
    ),
  )

  // In source `bits.wasm.mbt`: locals 5..10 are `[u, r, w, a, g, t]`!
  let mk_finv = (stage : Int, cond_opt : @kernel.Term?) => {
    let t_tm = if stage == 2 {
      @quote.elab_term(@quote.q("sd_fpart(need,g,w)"), ctx~)
    } else {
      t
    }
    let count_tm = match cond_opt {
      None => rank
      Some(_) => k
    }
    let cnt_v = src_num_var("cnt_v")
    let step_more = @quote.elab_term(
      @quote.q(
        (
          #|val(need) <= val(g) + cnt_v && val(g) < val(need) && !(w == word(0)) &&
          #|sd_fread(cnt_v - 1,need,len,input,u,
          #|  word_jushr(r,sd_fpart(need,g,w)),
          #|  word_sub(w,sd_fpart(need,g,w)),
          #|  word_or(a,word_jshl(word_and(r,word_sub(word_jshl(word(1),sd_fpart(need,g,w)),word(1))),g)),
          #|  word_add(g,sd_fpart(need,g,w))) ==
          #|sd_fread(val(need),need,len,input,used0,hold0,bits0,acc0,got0)
        ),
      ),
      ctx=ctx + [cnt_v],
    )
    let more0 = match stage {
      3 =>
        @quote.elab_term(
          @quote.q(
            "sd_fread(val(need),need,len,input,used0,hold0,bits0,acc0,got0) == (u,r,w,a,g)",
          ),
          ctx~,
        )
      0 =>
        @quote.elab_term(
          @quote.q(
            (
              #|val(need) <= val(g) + cnt_v &&
              #|sd_fread(cnt_v,need,len,input,u,r,w,a,g) ==
              #|sd_fread(val(need),need,len,input,used0,hold0,bits0,acc0,got0)
            ),
          ),
          ctx=ctx + [cnt_v],
        )
      _ => step_more
    }
    let more1 = @kernel.vsubst(@list.List([(count_tm, cnt_v)]), more0)
    let more = match cond_opt {
      None => more1
      Some(c_tm) => @bool.mk_exists(k, src_conjs([c_tm, more1]))
    }
    let t_v = src_word_var("t_v")
    let m_v = @kernel.mk_var("m_v", @kernel.bool_ty)
    let body0 = @quote.elab_term(
      @quote.q(
        (
          #|lc == [V_num(ConstInt32(p)),V_num(ConstInt32(word_add(src,off))),V_num(ConstInt32(off)),
          #|       V_num(ConstInt32(len)),V_num(ConstInt32(need)),
          #|       V_num(ConstInt32(u)),V_num(ConstInt32(r)),V_num(ConstInt32(w)),
          #|       V_num(ConstInt32(a)),V_num(ConstInt32(g)),V_num(ConstInt32(t_v))] &&
          #|val(u) <= val(len) && val(len) == LENGTH(input) &&
          #|val(word_add(src,off))+LENGTH(input) <= 4294967296 &&
          #|m_v &&
          #|star(pts(val(word_add(src,off)),input),
          #|  star(pts(val(p)+0,serialise_i32(used0)),
          #|    star(pts(val(p)+48,serialise_i32(hold0)),
          #|      star(pts(val(p)+52,serialise_i32(bits0)),
          #|        star(pts(val(p)+64,serialise_i32(acc0)),
          #|          star(pts(val(p)+68,serialise_i32(got0)),fp(gs,ms)))))),h)
        ),
      ),
      ctx=ctx + [t_v, m_v],
    )
    let body = @kernel.vsubst(
      @list.List([(t_tm, t_v), (more, m_v)]),
      body0,
    )
    let qvars = if stage == 2 {
      [u, r, w, a, g]
    } else {
      [u, r, w, a, g, t]
    }
    s.bind(
      src_conjs([
        @basics.mk_eq(s.vs, @proofutil.value_list([])),
        @bool.list_mk_exists(@list.List(qvars), body),
      ]),
    )
  }

  let start_inv = mk_finv(
    0,
    Some(@quote.elab_term(@quote.q("k < val(need) + 1"), ctx~)),
  )
  let entry_inv = mk_finv(0, None)
  let stage1_inv = mk_finv(1, None)
  let stage2_inv = mk_finv(2, None)
  let back_inv = mk_finv(
    0,
    Some(@quote.elab_term(@quote.q("k < rank"), ctx~)),
  )
  let leave_inv = mk_finv(3, None)

  let bit_ctx = [src_word_var("x"), src_word_var("y")]
  let uge_ule = @bool.gen_all(
    @words.bitblast_rule(
      @quote.elab_term(
        @quote.q("word_uge(x,y) == word_ule(y,x)"),
        ctx=bit_ctx,
      ),
    ),
  )
  let ult_ugt = @bool.gen_all(
    @words.bitblast_rule(
      @quote.elab_term(
        @quote.q("word_ult(x,y) == word_ugt(y,x)"),
        ctx=bit_ctx,
      ),
    ),
  )
  let eq_sym_u = @tactics.prove(
    @quote.elab_term(
      @quote.q("∀ x : Word[32], ∀ y : Word[32], (x == y) == (y == x)"),
    ),
    seq([
      gen,
      @tactics.eq_tac,
      strip,
      @tactics.first_assum(th => @tactics.accept_tac(@equal.sym(th))),
    ]),
  )

  let top_ops = @basics.dest_list(field_func.code_term()).to_array()
  let blk_inner = @basics.dest_list(parts(top_ops[19])[1]).to_array()
  let inner = @basics.dest_list(parts(blk_inner[0])[1]).to_array()

  let pre_frag = src_fragment(
    "sd_field_source_enter",
    rp,
    pre,
    top_ops[:19].to_owned(),
    start_inv,
    src_labels_term(rp, [rp]),
    rws=[@lists.thm("APPEND")],
    vcs=[
      seq([
        @proofutil.exs_term([@proofutil.app("val", [need])]),
        rw([]),
        @int.arith_tac,
      ]),
    ],
  )

  let stop_th = @proofutil.at_q(
    "sd_fread_stop",
    [
      @quote.q("rank"),
      @quote.q("need"),
      @quote.q("len"),
      @quote.q("input"),
      @quote.q("u"),
      @quote.q("r"),
      @quote.q("w"),
      @quote.q("a"),
      @quote.q("g"),
    ],
    ctx~,
  )
  let more_th = @proofutil.at_q(
    "sd_fread_more",
    [
      @quote.q("rank"),
      @quote.q("need"),
      @quote.q("len"),
      @quote.q("input"),
      @quote.q("u"),
      @quote.q("r"),
      @quote.q("w"),
      @quote.q("a"),
      @quote.q("g"),
    ],
    ctx~,
  )
  let done_vc = seq([
    @tactics.mp_tac(stop_th),
    @logic.subst_vars(),
    @tactics.try_tac(
      @tactics.first_assum(th => {
        if @basics.is_eq(@kernel.concl(th)) &&
          @basics.aconv(@equal.lhs(@kernel.concl(th)), u) &&
          @basics.aconv(@equal.rhs(@kernel.concl(th)), len) {
          rw([@equal.sym(th)])
        } else {
          @tactics.no_tac
        }
      }),
    ),
    arw([@equal.gsym(uge_ule)]),
  ])
  let lt_vc = seq([
    @tactics.undisch_tac(
      @quote.elab_term(@quote.q("!(u == len)"), ctx~),
    ),
    rw([@equal.gsym(@words.thm("VAL_EQ"))]),
    @int.asm_arith_tac,
  ])
  let advance_vc = seq([
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("val(g) < val(need)"), ctx~),
      seq([
        @tactics.undisch_tac(
          @quote.elab_term(@quote.q("!word_uge(g,need)"), ctx~),
        ),
        rw([uge_ule, thm("val_ule")]),
        @int.arith_tac,
      ]),
    ),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("0 < rank"), ctx~),
      @int.asm_arith_tac,
    ),
    @tactics.mp_tac(more_th),
    @logic.subst_vars(),
    @tactics.try_tac(
      @proofutil.have_tm(
        @quote.elab_term(@quote.q("!(len == u)"), ctx~),
        seq([
          @tactics.undisch_tac(@quote.elab_term(@quote.q("!(u == len)"), ctx~)),
          rw([eq_sym_u]),
        ]),
      ),
    ),
    arw([@equal.gsym(uge_ule)]),
    @tactics.disch_tac,
    arw([]),
  ])
  let refill_vc = seq([
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("val(word_add(u,word(1))) <= LENGTH(input)"), ctx~),
      seq([
        @proofutil.have_tm(
          @quote.elab_term(@quote.q("val(u) < LENGTH(input)"), ctx~),
          lt_vc,
        ),
        @tactics.mp_tac(@bool.ispec(len, @words.thm("VAL_BOUND"))),
        @tactics.mp_tac(
          @proofutil.at_q("val_add_nowrap", [@quote.q("u"), @quote.q("word(1)")], ctx~),
        ),
        rw([@words.thm("VAL_WORD_1"), @words.thm("DIMINDEX_32")]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        @int.asm_arith_tac,
      ]),
    ),
    @tactics.conv_tac(@words.word_reduce_conv),
    advance_vc,
  ])
  let part_vc = seq([arw([]), arw([thm("sd_fpart")])])
  let back_vc = seq([
    @proofutil.exs_term([
      @quote.elab_term(@quote.q("rank - 1"), ctx~),
    ]),
    @tactics.mp_tac(
      @proofutil.at_q(
        "sd_fpart_progress",
        [@quote.q("need"), @quote.q("g"), @quote.q("w")],
        ctx~,
      ),
    ),
    arw([@equal.gsym(uge_ule)]),
    @tactics.disch_tac,
    arw([]),
    @int.asm_arith_tac,
  ])

  let loop_ls = src_labels_term(rp, [back_inv, leave_inv, rp])
  let iter1 = src_fragment(
    "sd_field_source_iter1",
    rp,
    entry_inv,
    inner[:7].to_owned(),
    stage1_inv,
    loop_ls,
    rws=[uge_ule, thm("wasm_bool_zero")],
    vcs=[done_vc, done_vc, lt_vc, refill_vc, advance_vc],
  )
  let iter2 = src_fragment(
    "sd_field_source_iter2",
    rp,
    stage1_inv,
    inner[7:15].to_owned(),
    stage2_inv,
    loop_ls,
    rws=[thm("wasm_bool_zero")],
    vcs=[part_vc, part_vc],
  )
  let iter3 = src_fragment(
    "sd_field_source_iter3",
    rp,
    stage2_inv,
    inner[15:].to_owned(),
    leave_inv,
    loop_ls,
    vcs=[back_vc],
  )
  let field_rank = (hold_name : String) => {
    let hold_v = src_word_var(hold_name)
    seq([
      strip,
      arw([]),
      @proofutil.exs_term([k]),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          @int.asm_arith_tac,
          seq([
            @proofutil.exs_term([u, hold_v, w, a, g, t]),
            arw([]),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ])
  }
  let loop_blk = iter1
    .then_(iter2)
    .then_(iter3)
    .ranked(
      "sd_field_source_loop",
      rank,
      @proofutil.app("val", [need]),
      start_inv,
      field_rank("r'"),
      field_rank("r"),
    )
    .block()
  let post_frag = src_fragment(
    "sd_field_source_exit",
    rp,
    leave_inv,
    top_ops[20:].to_owned(),
    post,
    src_labels_term(rp, [rp]),
    rws=[@equal.gsym(ult_ugt), thm("wasm_bool_zero")],
  )
  close_source_total(
    "sd_field_source",
    field_func,
    z6,
    pre,
    post,
    [p, src, off, len, need, used0, hold0, bits0, acc0, got0, input, fp],
    args,
    pre_frag.then_(loop_blk).then_(post_frag),
    cost_vars=[need],
    code_doc="Inline field from zlib.wasm/raw/stream_decode/bits.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="Inline WAT field reads a resumable little-endian bit-field of 0..16 bits according to sd_fread, claiming a byte from src only when the bit reservoir is empty and saving partial bits across starvation (-1).",
  )
}

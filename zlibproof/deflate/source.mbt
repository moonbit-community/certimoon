// Total-correctness proofs for the 23 `#hol.wat` source inline-WAT kernels
// in `zlib.wasm/raw/deflate/*.mbt`, built directly from `@wasm.WasmFunc`
// values using typed `@kernel.Term`s and compile-time `@quote` elaboration
// (zero legacy WAT string parsing or `parse_term`).

///|
fn src_num_var(name : String) -> @kernel.Term raise {
  @kernel.mk_var(name, @quote.elab_type(@quote.qty("Num")))
}

///|
fn src_word_var(name : String) -> @kernel.Term raise {
  @kernel.mk_var(name, @quote.elab_type(@quote.qty("Word[32]")))
}

///|
fn src_bool_var(name : String) -> @kernel.Term {
  @kernel.mk_var(name, @kernel.bool_ty)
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
fn src_nums_var(name : String) -> @kernel.Term raise {
  @kernel.mk_var(name, @quote.elab_type(@quote.qty("List[Num]")))
}

///|
fn src_tokens_var(name : String) -> @kernel.Term raise {
  @kernel.mk_var(name, @quote.elab_type(@quote.qty("List[FixedToken]")))
}

///|
fn src_fields_var(name : String) -> @kernel.Term raise {
  @kernel.mk_var(name, @quote.elab_type(@quote.qty("List[(Num,Num)]")))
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
fn SrcStateVars::join_stack(
  self : SrcStateVars,
  stack_words : Array[@kernel.Term],
  lc_words : Array[@kernel.Term],
  fact : @kernel.Term,
  mem_h : @kernel.Term,
) -> @kernel.Term raise {
  self.bind(
    src_conjs([
      @basics.mk_eq(self.vs, @proofutil.values_term(stack_words)),
      @basics.mk_eq(self.lc, @proofutil.values_term(lc_words)),
      fact,
      mem_h,
    ]),
  )
}

///|
fn SrcStateVars::join(
  self : SrcStateVars,
  lc_words : Array[@kernel.Term],
  fact : @kernel.Term,
  mem_h : @kernel.Term,
) -> @kernel.Term raise {
  self.join_stack([], lc_words, fact, mem_h)
}

///|
fn SrcStateVars::exact_st(
  self : SrcStateVars,
  lc_words : Array[@kernel.Term],
  fact : @kernel.Term,
  mem_h : @kernel.Term,
) -> @kernel.Term raise {
  let r_pred = @basics.list_mk_abs(
    @list.List([self.gs, self.ms, self.h]),
    @bool.mk_conj(fact, mem_h),
  )
  @proofutil.app(
    "st",
    [@proofutil.value_list([]), @proofutil.values_term(lc_words), r_pred],
  )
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
fn src_exs(
  vars : Array[@kernel.Term],
  body : @kernel.Term,
) -> @kernel.Term raise {
  vars.rev_fold(init=body, (acc, v) => @bool.mk_exists(v, acc))
}

///|
fn src_conjs(parts : Array[@kernel.Term]) -> @kernel.Term raise {
  @bool.list_mk_conj(@list.List(parts))
}

///|
fn src_apply(
  fn_tm : @kernel.Term,
  args : Array[@kernel.Term],
) -> @kernel.Term raise {
  @basics.list_mk_comb(fn_tm, @list.List(args))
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
fn src_zeros_term(count : Int) -> @kernel.Term raise {
  @proofutil.value_list(
    Array::make(
      count,
      @proofutil.i32_term(@proofutil.word32(@proofutil.nat(0))),
    ),
  )
}

///|
fn src_return_value() -> @tactics.Tactic raise {
  let val_list_ty = @quote.elab_type(@quote.qty("List[Value]"))
  let step = seq([
    @proofutil.exs_term([@proofutil.value_list([])]),
    rw([@lists.thm("APPEND")]),
    @tactics.try_tac(
      @tactics.conv_tac(@equal.top_depth_conv(@ind_types.unwind_conv)),
    ),
    @tactics.try_tac(solve(arw([]))),
  ])
  g => {
    if @basics.is_exists(g.1) &&
      @kernel.type_of(@basics.dest_exists(g.1).0) == val_list_ty {
      step(g)
    } else {
      @tactics.all_tac(g)
    }
  }
}

///|
fn src_enter() -> @tactics.Tactic {
  seq([gen(), @tactics.disch_then(t => @tactics.strip_assume_tac(t))])
}

///|
fn src_exs_term(ts : Array[@kernel.Term]) -> @tactics.Tactic raise {
  let val_list_ty = @quote.elab_type(@quote.qty("List[Value]"))
  let nil_vals = @proofutil.value_list([])
  let peel_stack : @tactics.Tactic = g => {
    if (ts.is_empty() || @kernel.type_of(ts[0]) != val_list_ty) &&
      @basics.is_exists(g.1) {
      let (v0, body0) = @basics.dest_exists(g.1)
      if @kernel.type_of(v0) == val_list_ty &&
        @basics.is_exists(body0) &&
        @kernel.type_of(@basics.dest_exists(body0).0) == val_list_ty {
        return seq([
          @tactics.exists_tac(nil_vals),
          @tactics.exists_tac(nil_vals),
          rw([@lists.thm("APPEND")]),
          @tactics.try_tac(
            @tactics.conv_tac(@equal.top_depth_conv(@ind_types.unwind_conv)),
          ),
        ])(g)
      }
    }
    @tactics.all_tac(g)
  }
  let peel = @tactics.repeat_tac(
    g => {
      if !@basics.is_exists(g.1) && @basics.is_conj(g.1) {
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            solve(arw([thm("enc_empty_stack")])),
            @tactics.all_tac,
          ]),
        )(g)
      } else {
        raise Failure("src_exs_peel")
      }
    },
  )
  ts.fold(init=peel_stack, (acc, t) => {
    @tactics.then_tac(
      acc,
      seq([
        peel,
        g => {
          if @basics.is_exists(g.1) &&
            @kernel.type_of(@basics.dest_exists(g.1).0) == @kernel.type_of(t) {
            @tactics.exists_tac(t)(g)
          } else {
            @tactics.all_tac(g)
          }
        },
      ]),
    )
  })
}

///|
fn src_get_fact_tm(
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
fn src_get_fact_q(
  name : String,
  args : Array[@quote.Quote],
  ctx~ : Array[@kernel.Term] = [],
  tac~ : @tactics.Tactic = @int.asm_arith_tac,
) -> @tactics.Tactic raise {
  seq([
    @tactics.mp_tac(@proofutil.at_q(name, args, ctx~)),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([tac, @tactics.disch_then(t => @tactics.strip_assume_tac(t))]),
    ),
  ])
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
  labs_tail? : @kernel.Term,
) -> Fragment raise {
  let start = @logic.fragment_start()
  defer @logic.fragment_end(name, start)
  let code = @lists.mk_list(@list.List(ops), @kernel.type_of(ops[0]))
  let env = src_module_env()
  let tail = match labs_tail {
    Some(t) => t
    None => @lists.mk_list(@list.List([]), @kernel.type_of(rp))
  }
  let labels = ls.rev_fold(init=tail, (acc, x) => @lists.mk_cons(x, acc))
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
  let aa = @basics.strip_comb(@kernel.concl(a.safe)).1.to_array()
  let bb = @basics.strip_comb(@kernel.concl(b.safe)).1.to_array()
  let rule = @drule.match_mp(thm("sl_seq_g"))(@bool.conj(a.safe, b.safe)) catch {
    e => {
      let diffs : Array[String] = []
      for idx in [0, 1, 2, 3, 4, 8] {
        if !@basics.aconv(aa[idx], bb[idx]) {
          diffs.push(
            "arg[\{idx}]: " +
            @logic.show(aa[idx]) +
            " != " +
            @logic.show(bb[idx]),
          )
        }
      }
      if !@basics.aconv(aa[7], bb[5]) {
        diffs.push(
          "a.q != b.p: " + @logic.show(aa[7]) + " != " + @logic.show(bb[5]),
        )
      }
      raise Failure(
        "src_then mismatch (" + e.to_string() + "): " + diffs.join(" | "),
      )
    }
  }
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
    @bool.ispecl(@list.List(args), thm("enc_loop_safe")),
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
  let body_safe_b = @equal.conv_rule(beta(), body.safe)
  let body_term_b = @equal.conv_rule(beta(), body.term)
  let p_b = @equal.rhs(@kernel.concl(@equal.try_conv(beta())(p)))
  let term = @logic.loop_term(
    src_ok_specs(),
    @logic.total_g(body_safe_b, body_term_b),
    rank,
    bound,
    p_b,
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
  let safe_rule = @bool.ispecl(@list.List(args), thm("enc_block_safe"))
  let term_rule = @bool.ispecl(
    @list.List(args + [@kernel.rand(@kernel.concl(self.term))]),
    thm("enc_block_term"),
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
fn Fragment::src_block_st(f : Fragment) -> Fragment raise {
  let a = @basics.strip_comb(@kernel.concl(f.safe)).1.to_array()
  let stack = @basics.strip_comb(a[5]).1.to_array()
  let l0_want = @kernel.rand(@kernel.rator(a[8]))
  let rest = @kernel.rand(a[8])
  let ty = @quote.elab_term(@quote.q("(NONE : Option[Valtype])"))
  let rule = @bool.ispecl(
    @list.List(a[:5].to_owned() + stack + [ty, a[6], a[7], rest]),
    thm("sl_block_st_g"),
  )
  let l = @lists.thm
  let prem_args = @basics.strip_comb(@basics.dest_imp(@kernel.concl(rule)).0).1.to_array()
  let q_raw = prem_args[7]
  let l0_raw = @kernel.rand(@kernel.rator(prem_args[8]))
  let eq_q = @tactics.prove(
    @basics.mk_eq(q_raw, a[7]),
    seq([
      rw([@class.thm("FUN_EQ_THM"), l("APPEND")]),
      @tactics.conv_tac(beta()),
      rw([]),
    ]),
  )
  let eq_l = @tactics.prove(
    @basics.mk_eq(l0_raw, l0_want),
    seq([
      rw([
        @class.thm("FUN_EQ_THM"),
        l("APPEND"),
        thm("tbv_results"),
        l("LENGTH"),
        l("LENGTH_EQ_NIL"),
      ]),
      @tactics.conv_tac(beta()),
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.thenl(
        @tactics.eq_tac,
        @list.List([
          @tactics.disch_then(t => @tactics.accept_tac(@bool.conjunct2(t))),
          seq([
            @tactics.disch_tac,
            @tactics.conj_tac,
            @tactics.first(
              @list.List([
                @tactics.first_assum(t => @tactics.accept_tac(t)),
                seq([
                  @tactics.pop_assum(
                    t =>
                      @tactics.strip_assume_tac(
                        @simp.rewrite_rule(ths([thm("st"), l("APPEND")]))(t),
                      ),
                  ),
                  arw([]),
                ]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )
  let fix_prem = @equal.thenc(
    @equal.rator_conv(@equal.rand_conv(_ => eq_q)),
    @equal.rand_conv(@equal.rator_conv(@equal.rand_conv(_ => eq_l))),
  )
  let rule_fixed = @equal.conv_rule(
    @equal.rator_conv(@equal.rand_conv(fix_prem)),
    rule,
  )
  let safe = @bool.mp(rule_fixed, f.safe)
  let term = @logic.block_term(
    src_ok_specs(),
    @logic.total_g(f.safe, f.term),
    stack[0],
    ty,
  )
  { safe, term }
}

///|
fn Fragment::src_pre(
  f : Fragment,
  p : @kernel.Term,
  tac : @tactics.Tactic,
  assuming? : @kernel.Term,
) -> Fragment raise {
  let a = @basics.strip_comb(@kernel.concl(f.safe)).1.to_array()
  let args = a[:6].to_owned() + [p] + a[6:].to_owned()
  let rule = @bool.ispecl(@list.List(args), thm("sl_pre_g"))
  let term = @bool.ispecl(
    @list.List(
      a[1:4].to_owned() + [a[5], p, a[6], @kernel.rand(@kernel.concl(f.term))],
    ),
    thm("sl_term_pre"),
  )
  let need = @basics.dest_conj(@basics.dest_imp(@kernel.concl(rule)).0).0
  let proof = seq([@tactics.conv_tac(beta()), tac, @logic.show_goal("src_pre")])
  let point = match assuming {
    None => @tactics.prove(need, proof)
    Some(c) =>
      @bool.undisch(
        @tactics.prove(@bool.mk_imp(c, need), seq([@tactics.disch_tac, proof])),
      )
  }
  {
    safe: @bool.mp(rule, @bool.conj(point, f.safe)),
    term: @bool.mp(term, @bool.conj(point, f.term)),
  }
}

///|
fn Fragment::src_post(
  f : Fragment,
  q : @kernel.Term,
  tac : @tactics.Tactic,
) -> Fragment raise {
  let a = @basics.strip_comb(@kernel.concl(f.safe)).1.to_array()
  let args = a[:6].to_owned() + [a[5], a[6], a[7], q, a[8], a[8]]
  let rule = @bool.ispecl(@list.List(args), thm("sl_conseq_g"))
  let need = @basics.dest_imp(@kernel.concl(rule)).0
  let prove = @tactics.prove(
    need,
    seq([
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            gen(),
            @tactics.disch_tac,
            @tactics.first_assum(t => @tactics.accept_tac(t)),
          ]),
          @tactics.all_tac,
        ]),
      ),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([@tactics.accept_tac(f.safe), @tactics.all_tac]),
      ),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([@tactics.conv_tac(beta()), tac]),
          seq([rw([]), strip(), arw([])]),
        ]),
      ),
      @logic.show_goal("src_post"),
    ]),
  )
  { safe: @bool.mp(rule, prove), term: f.term }
}

///|
fn Fragment::src_returns(
  f : Fragment,
  q : @kernel.Term,
  tac : @tactics.Tactic,
) -> Fragment raise {
  let a = @basics.strip_comb(@kernel.concl(f.safe)).1.to_array()
  let rule = @bool.ispecl(
    @list.List(a[:5].to_owned() + [q] + a[5:].to_owned()),
    thm("sl_conseq_ret_g"),
  )
  let need = @basics.dest_conj(@basics.dest_imp(@kernel.concl(rule)).0).0
  let proof = @tactics.prove(
    need,
    seq([@tactics.conv_tac(beta()), tac, @logic.show_goal("src_returns")]),
  )
  {
    safe: @equal.conv_rule(beta(), @bool.mp(rule, @bool.conj(proof, f.safe))),
    term: @equal.conv_rule(beta(), f.term),
  }
}

///|
fn src_witness_tag(ty : @kernel.HolType) -> String raise {
  if ty == @quote.elab_type(@quote.qty("Num")) {
    "num"
  } else if ty == @quote.elab_type(@quote.qty("List[Num]")) {
    "widths"
  } else if ty == @quote.elab_type(@quote.qty("Word[32]")) {
    "word"
  } else if ty == @quote.elab_type(@quote.qty("List[Word[8]]")) {
    "bytes"
  } else if ty == @quote.elab_type(@quote.qty("List[Word[32]]")) {
    "words"
  } else if ty == @quote.elab_type(@quote.qty("List[FixedToken]")) {
    "tokens"
  } else if ty == @quote.elab_type(@quote.qty("List[(Num,Num)]")) {
    "fields"
  } else if ty == @kernel.bool_ty {
    "bool"
  } else {
    raise Failure("unknown source termination witness type")
  }
}

///|
fn Fragment::src_hide(
  f : Fragment,
  vars : Array[@kernel.Term],
) -> Fragment raise {
  let mut proof = f
  for x in vars.rev() {
    let a = @basics.strip_comb(@kernel.concl(proof.safe)).1.to_array()
    let q = @kernel.mk_abs(x, a[5])
    let tag = src_witness_tag(@kernel.type_of(x))
    let rule = @bool.ispecl(
      @list.List(a[:5].to_owned() + [q] + a[6:].to_owned()),
      thm("sl_ex_g"),
    )
    let term = @bool.ispecl(
      @list.List(
        a[1:4].to_owned() + [q, a[6], @kernel.rand(@kernel.concl(proof.term))],
      ),
      thm("enc_term_ex_" + tag),
    )
    proof = {
      safe: @bool.mp(@equal.beta_rule(rule), @bool.gen(x, proof.safe)),
      term: @bool.mp(@equal.beta_rule(term), @bool.gen(x, proof.term)),
    }
  }
  proof
}

///|
fn Fragment::src_skip(f : Fragment) -> Fragment raise {
  let a = @basics.strip_comb(@kernel.concl(f.safe)).1.to_array()
  let safe = @bool.ispecl(
    @list.List(a[:5].to_owned() + a[7:].to_owned()),
    thm("sl_nil_g"),
  )
  { safe, term: @logic.term_of_bound(src_ok_specs(), safe) }
}

///|
fn src_guarded_if(
  yes : Fragment,
  no : Fragment,
  exact_st : @kernel.Term,
  test_word : @kernel.Term,
  nz : @tactics.Tactic,
  z : @tactics.Tactic,
) -> Fragment raise {
  let zero_w = @proofutil.word32(@proofutil.nat(0))
  let eq_z = @basics.mk_eq(test_word, zero_w)
  let pos = @bool.mk_neg(eq_z)
  let neg = eq_z
  let y = yes.src_pre(exact_st, nz, assuming=pos).src_block_st()
  let n = no.src_pre(exact_st, z, assuming=neg).src_block_st()
  let a = @basics.strip_comb(@kernel.concl(y.safe)).1.to_array()
  let branch = (f : Fragment) => {
    @kernel.rand(
      @basics.dest_list(@logic.triple_l_terms(@kernel.concl(f.safe)).1).to_array()[0],
    )
  }
  let block = @basics.dest_list(a[6]).to_array()[0]
  let parts = @basics.strip_comb(exact_st).1.to_array() +
    [test_word, @kernel.rand(@kernel.rator(block)), branch(y), branch(n)]
  let rule = @bool.ispecl(
    @list.List(a[:5].to_owned() + parts + a[7:].to_owned()),
    thm("sl_if_st_g"),
  )
  let join = (u : @kernel.Thm, v : @kernel.Thm) => {
    @bool.conj(@bool.disch(pos, u), @bool.disch(neg, v))
  }
  let safe = @bool.mp(rule, join(y.safe, n.safe))
  let term = @logic.if_term(@bool.disch(pos, y.term), @bool.disch(neg, n.term))
  { safe, term }
}

///|
fn Fragment::src_unreachable_tail(
  self : Fragment,
  tail_ops : Array[@kernel.Term],
) -> Fragment raise {
  let a = @basics.strip_comb(@kernel.concl(self.safe)).1.to_array()
  let rest_code = @lists.mk_list(
    @list.List(tail_ops),
    @quote.elab_type(@quote.qty("B_e")),
  )
  let tail_safe = @bool.ispecl(
    @list.List(a[:5].to_owned() + [rest_code, a[4], a[8]]),
    thm("sl_false_g"),
  )
  self.src_then({
    safe: tail_safe,
    term: @logic.term_of_bound(src_ok_specs(), tail_safe),
  })
}

///|
fn src_fprop_ty() -> @kernel.HolType raise {
  @quote.elab_type(
    @quote.qty(
      "(List[Value], List[Value], Num, (Num) -> Option[Word[8]]) -> Bool",
    ),
  )
}

///|
/// Specialize an `If(Empty, bs1, bs2)` whose condition is a known constant
/// `word(value)` (`value == 0` selects `bs2`, `value != 0` selects `bs1`),
/// without requiring `step_bound` on the unreachable loop-containing arm.
fn Fragment::src_if_const(
  self : Fragment,
  exact_st : @kernel.Term,
  if_op : @kernel.Term,
  value : Int32,
  entry_tac : @tactics.Tactic,
) -> Fragment raise {
  let blk = self.src_pre(exact_st, entry_tac).src_block_st()
  let a = @basics.strip_comb(@kernel.concl(blk.safe)).1.to_array()
  let stack = @basics.strip_comb(exact_st).1.to_array()
  let if_parts = @basics.strip_comb(if_op).1.to_array()
  let val_w = @proofutil.word32(@proofutil.nat(value))
  let test_args = stack + [val_w] + if_parts
  let zero_w = @proofutil.word32(@proofutil.nat(0))
  let eq_z = @basics.mk_eq(val_w, zero_w)
  let rws = if value == 0 {
    [@lists.thm("APPEND"), @arith.thm("MAX")]
  } else {
    let nz = @tactics.prove(
      @bool.mk_neg(eq_z),
      seq([@tactics.conv_tac(@words.word_reduce_conv), rw([])]),
    )
    [nz, @lists.thm("APPEND"), @arith.thm("MAX")]
  }
  let reduce = @simp.rewrite_rule(ths(rws))
  let cond = @bool.ispecl(
    @list.List(a[:5].to_owned() + test_args + [a[7], a[8]]),
    thm("sl_if_st_g"),
  )
  let safe = @bool.mp(reduce(cond), reduce(blk.safe))
  let inner = @kernel.rand(@kernel.rand(@kernel.concl(blk.term)))
  let zero_n = @proofutil.nat(0)
  let bounds = if value == 0 { [zero_n, inner] } else { [inner, zero_n] }
  let rule = @bool.ispecl(
    @list.List(a[1:4].to_owned() + test_args + bounds),
    thm("sl_term_if"),
  )
  let term = @equal.conv_rule(
    @equal.rand_conv(@calc_num.num_reduce_conv),
    @bool.mp(reduce(rule), reduce(blk.term)),
  )
  { safe, term }
}

///|
fn src_combine_cases(
  cond_tm : @kernel.Term,
  yes : Fragment,
  no : Fragment,
) -> Fragment raise {
  let cases = @bool.spec(cond_tm, @class.thm("EXCLUDED_MIDDLE"))
  let safe = @bool.disj_cases(cases, yes.safe, no.safe)
  let left = @kernel.rand(@kernel.concl(yes.term))
  let right = @kernel.rand(@kernel.concl(no.term))
  let sum = @proofutil.app("+", [left, right])
  let widen = (t : @kernel.Thm) => {
    let args = @basics.strip_comb(@kernel.concl(t)).1.to_array()
    let rule = @bool.ispecl(@list.List(args + [sum]), thm("enc_term_mono"))
    let le = @basics.dest_imp(@kernel.concl(rule)).0
    @bool.mp(@bool.mp(rule, @tactics.prove(le, @int.arith_tac)), t)
  }
  let bound = @bool.disj_cases(cases, widen(yes.term), widen(no.term))
  let term = @equal.conv_rule(
    @equal.rand_conv(@calc_num.num_reduce_conv),
    bound,
  )
  { safe, term }
}

///|
fn Fragment::src_finish_return(
  self : Fragment,
  tac : @tactics.Tactic,
) -> Fragment raise {
  let a = @basics.strip_comb(@kernel.concl(self.safe)).1.to_array()
  let safe = @bool.ispecl(
    @list.List(a[:5].to_owned() + [a[8]]),
    thm("sl_return_g"),
  )
  let end_ : Fragment = {
    safe,
    term: @logic.term_of_bound(src_ok_specs(), safe),
  }
  let vs_v = src_value_var("vs")
  self.src_then(
    end_.src_pre(
      a[7],
      seq([
        strip(),
        @proofutil.exs_term([@proofutil.value_list([]), vs_v]),
        rw([@lists.thm("APPEND")]),
        tac,
      ]),
    ),
  )
}

///|
fn close_source_body(
  code_name : String,
  native_thm : @kernel.Thm,
  zeros_thm : @kernel.Thm,
  pre : @kernel.Term,
  post : @kernel.Term,
  domain_vars : Array[@kernel.Term],
  args : @kernel.Term,
  proof : Fragment,
) -> @kernel.Thm raise {
  let named = @equal.lhs(@kernel.concl(thm(code_name)))
  let env = src_module_env()
  let total = @logic.total_g(proof.safe, proof.term)
  let fprop_ty = src_fprop_ty()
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
  let closed0 = @bool.prove_hyp(empty, specialized)
  let closed = @equal.conv_rule(
    @equal.rand_conv(@calc_num.num_reduce_conv),
    closed0,
  )
  let labels = @lists.mk_list(@list.List([post]), @kernel.type_of(post))
  let goal = @proofutil.app(
    "sl_total_g",
    [no_calls] +
    rest +
    [post, pre, named, post, labels, @kernel.rand(@kernel.concl(closed))],
  )
  let unfold = @simp.pure_once_rewrite_conv(ths([thm(code_name)]))
  let named_total = @kernel.eq_mp(@equal.sym(unfold(goal)), closed)
  let body = @equal.conv_rule(beta(), named_total)
  let root = @bool.genl(
    @list.List(rest + domain_vars + [args]),
    @bool.conj(native_thm, @bool.conj(zeros_thm, body)),
  )
  guard @kernel.hyp(root).is_empty() &&
    @kernel.frees(@kernel.concl(root)).is_empty() else {
    raise Failure("open deflate source theorem: " + code_name)
  }
  root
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
  proof : Fragment,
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
  let root = close_source_body(
    prefix + "_code",
    thm(prefix + "_native"),
    zeros,
    pre,
    post,
    domain_vars,
    args,
    proof,
  )
  @logic.record(prefix + "_total", root, kind="theorem", doc=total_doc)
}

///|
fn src_rotate_step_rule(
  name : String,
  base_rule : String,
  depth : Int,
) -> Unit raise {
  let s = src_state_vars()
  let fp = src_frame_var()
  let hpred_ty = @quote.elab_type(
    @quote.qty("((Num) -> Option[Word[8]]) -> Bool"),
  )
  let r_vars = Array::makei(depth, k => @kernel.mk_var("r_rot_\{k}", hpred_ty))
  let framed_fp = @basics.list_mk_abs(
    @list.List([s.gs, s.ms, s.h]),
    @kernel.mk_comb(
      @proofutil.stars_term(r_vars, @proofutil.frame_term(fp, s.gs, s.ms)),
      s.h,
    ),
  )
  let base_eta = @simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(
    @equal.beta_rule(
      @kernel.inst_rule(
        @list.List([(framed_fp, fp)]),
        @bool.spec_all(thm(base_rule)),
      ),
    ),
  )
  let focus_d = @equal.once_depth_conv(@logic.focus_region(depth))
  let triple_rot = @equal.thenc(
    @equal.rator_conv(focus_d),
    @equal.rand_conv(focus_d),
  )
  let conv = if @basics.is_imp(@kernel.concl(base_eta)) {
    @equal.rand_conv(triple_rot)
  } else {
    triple_rot
  }
  let mut rot = base_eta
  for _ in 0..<depth {
    rot = @equal.conv_rule(conv, rot)
  }
  @logic.record(
    name,
    @bool.gen_all(@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(rot)),
  )
}

///|
/// Alignment-polymorphic memory step rules for source inline-WAT kernels
/// (natural alignment `align_log2 = 2` or `1` vs Binaryen's `align_log2 = 0`).
fn prove_source_access_rules() -> Unit raise {
  let w = @words.thm
  let base = src_word_var("base")
  let plus = @bool.gen_all(
    @words.bitblast_rule(
      @quote.elab_term(
        @quote.q("word_sub(base,word(4294967232)) == word_add(base,word(64))"),
        ctx=[base],
      ),
    ),
  )
  @logic.record(
    "src_freq_clear",
    @simp.rewrite_rule(ths([plus]))(thm("enc_freq_clear")),
  )
  let ctx = [
    src_value_var("v"),
    src_value_var("l"),
    base,
    src_word_var("tp"),
    src_words_var("tape"),
    src_frame_var(),
    src_words_var("scratch"),
    src_num_var("i"),
    src_num_var("j"),
    src_num_var("al"),
    src_word_var("freq"),
    src_words_var("weights"),
    src_word_var("data"),
    src_word_var("queue"),
    src_words_var("slots"),
  ]
  let ctx_jw = [
    src_value_var("v"),
    src_value_var("l"),
    src_word_var("queue"),
    src_words_var("slots"),
    src_frame_var(),
    src_word_var("lens"),
    src_words_var("weights"),
    src_word_var("j"),
    src_word_var("data"),
    src_num_var("al"),
    src_num_var("a"),
    src_bytes_var("ys"),
    src_bytes_var("old"),
    src_bytes_var("zs"),
    src_word_var("k"),
  ]

  let _ = @logic.lemma_q(
    "src_freq_token",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ base : Word[32], ∀ tp : Word[32],
        #|∀ tape : List[Word[32]], ∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ scratch : List[Word[32]], ∀ i : Num, ∀ al : Num,
        #|  val(tp)+131072 <= 4294967296 && LENGTH(tape) == 32768 && i < 32768 →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(tp,word(4*i))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(base),scratch),star(arr(val(tp),tape),fp(gs,ms)),h)),
        #|    [Load(T_i32,NONE,al,0)],
        #|    st(APPEND(v,[V_num(ConstInt32(EL(i,tape)))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(base),scratch),star(arr(val(tp),tape),fp(gs,ms)),h)))
      ),
    ),
    seq([
      strip(),
      @tactics.mp_tac(
        @equal.beta_rule(
          @proofutil.at_q(
            "st_arr_load_offset",
            [
              @quote.q("(v : List[Value])"),
              @quote.q("(l : List[Value])"),
              @quote.q("(tp : Word[32])"),
              @quote.q("(tape : List[Word[32]])"),
              @quote.q(
                "(gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) => star(arr(val((base : Word[32])),(scratch : List[Word[32]])),(fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool)(gs,ms),h)",
              ),
              @quote.q("(word((i : Num)) : Word[32])"),
              @quote.q("(al : Num)"),
              @quote.q("0"),
            ],
            ctx~,
          ),
        ),
      ),
      arw(
        [
          @class.thm("ETA_AX"),
          w("word_jshl"),
          w("VAL_WORD"),
          w("DIMINDEX_32"),
        ] +
        star_rules(),
      ),
      calc(),
      @proofutil.have_tm(
        @quote.elab_term(@quote.q("(i : Num) < 4294967296"), ctx~),
        @int.asm_arith_tac,
      ),
      asimp([
        w("WORD_SHL_WORD"),
        @arith.thm("MOD_LT"),
        @arith.thm("ADD_CLAUSES"),
      ]),
      calc(),
      arw(star_rules()),
    ]),
  )

  let _ = @logic.lemma_q(
    "src_leaf_load",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ freq : Word[32], ∀ weights : List[Word[32]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool, ∀ i : Num, ∀ al : Num,
        #|  val(freq)+4*LENGTH(weights) <= 4294967296 && i < LENGTH(weights) →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(freq,word(4*i))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(freq),weights),fp(gs,ms),h)),
        #|    [Load(T_i32,NONE,al,0)],
        #|    st(APPEND(v,[V_num(ConstInt32(EL(i,weights)))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(freq),weights),fp(gs,ms),h)))
      ),
    ),
    seq([
      strip(),
      @tactics.mp_tac(
        @proofutil.at_q(
          "st_arr_load_offset",
          [
            @quote.q("(v : List[Value])"),
            @quote.q("(l : List[Value])"),
            @quote.q("(freq : Word[32])"),
            @quote.q("(weights : List[Word[32]])"),
            @quote.q(
              "(fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool)",
            ),
            @quote.q("(word((i : Num)) : Word[32])"),
            @quote.q("(al : Num)"),
            @quote.q("0"),
          ],
          ctx~,
        ),
      ),
      arw([
        @class.thm("ETA_AX"),
        w("word_jshl"),
        w("VAL_WORD"),
        w("DIMINDEX_32"),
      ]),
      calc(),
      @proofutil.have_tm(
        @quote.elab_term(@quote.q("(i : Num) < 4294967296"), ctx~),
        @int.asm_arith_tac,
      ),
      asimp([
        w("WORD_SHL_WORD"),
        @arith.thm("MOD_LT"),
        @arith.thm("ADD_CLAUSES"),
      ]),
      calc(),
      arw([]),
    ]),
  )

  let _ = @logic.lemma_q(
    "src_leaf_store",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ freq : Word[32], ∀ weights : List[Word[32]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool, ∀ i : Num,
        #|∀ data : Word[32], ∀ al : Num,
        #|  val(freq)+4*LENGTH(weights) <= 4294967296 && i < LENGTH(weights) →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(freq,word(4*i)))),V_num(ConstInt32(data))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(freq),weights),fp(gs,ms),h)),
        #|    [Store(T_i32,NONE,al,0)],
        #|    st(v,l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(freq),list_update(weights,i,data)),fp(gs,ms),h)))
      ),
    ),
    seq([
      strip(),
      @tactics.mp_tac(
        @proofutil.at_q(
          "st_arr_store_offset",
          [
            @quote.q("(v : List[Value])"),
            @quote.q("(l : List[Value])"),
            @quote.q("(freq : Word[32])"),
            @quote.q("(weights : List[Word[32]])"),
            @quote.q(
              "(fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool)",
            ),
            @quote.q("(word((i : Num)) : Word[32])"),
            @quote.q("(al : Num)"),
            @quote.q("0"),
            @quote.q("(data : Word[32])"),
          ],
          ctx~,
        ),
      ),
      arw([
        @class.thm("ETA_AX"),
        w("word_jshl"),
        w("VAL_WORD"),
        w("DIMINDEX_32"),
      ]),
      calc(),
      @proofutil.have_tm(
        @quote.elab_term(@quote.q("(i : Num) < 4294967296"), ctx~),
        @int.asm_arith_tac,
      ),
      asimp([
        w("WORD_SHL_WORD"),
        @arith.thm("MOD_LT"),
        @arith.thm("ADD_CLAUSES"),
      ]),
      calc(),
      arw([]),
    ]),
  )

  let _ = @logic.lemma_q(
    "src_queue_load",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ queue : Word[32], ∀ i : Num,
        #|∀ slots : List[Word[32]], ∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ al : Num,
        #|  val(queue)+4*LENGTH(slots) <= 4294967296 && LENGTH(slots) <= 286 && i < LENGTH(slots) && 0 < i →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(queue,word_sub(word(4*i),word(4)))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(queue),slots),fp(gs,ms),h)),
        #|    [Load(T_i32,NONE,al,0)],
        #|    st(APPEND(v,[V_num(ConstInt32(EL(i-1,slots)))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(queue),slots),fp(gs,ms),h)))
      ),
    ),
    seq([
      strip(),
      @tactics.mp_tac(
        @equal.beta_rule(
          @proofutil.at_q(
            "st_arr_load_offset",
            [
              @quote.q("(v : List[Value])"),
              @quote.q("(l : List[Value])"),
              @quote.q("(queue : Word[32])"),
              @quote.q("(slots : List[Word[32]])"),
              @quote.q(
                "(fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool)",
              ),
              @quote.q("(word((i : Num)-1) : Word[32])"),
              @quote.q("(al : Num)"),
              @quote.q("0"),
            ],
            ctx~,
          ),
        ),
      ),
      src_get_fact_q(
        "enc_sub",
        [@quote.q("4*(i : Num)"), @quote.q("4")],
        ctx~,
      ),
      @proofutil.have_tm(
        @quote.elab_term(@quote.q("4*((i : Num)-1) == 4*i-4"), ctx~),
        @int.asm_arith_tac,
      ),
      arw([
        @class.thm("ETA_AX"),
        w("word_jshl"),
        w("VAL_WORD"),
        w("DIMINDEX_32"),
      ]),
      calc(),
      arw([w("WORD_SHL_WORD"), @arith.thm("ADD_CLAUSES")]),
      calc(),
      @proofutil.have_tm(
        @quote.elab_term(@quote.q("(i : Num)-1 < 4294967296"), ctx~),
        @int.asm_arith_tac,
      ),
      @proofutil.have_tm(
        @quote.elab_term(
          @quote.q("(i : Num)-1 < LENGTH((slots : List[Word[32]]))"),
          ctx~,
        ),
        @int.asm_arith_tac,
      ),
      asimp([@arith.thm("MOD_LT")]),
      arw([]),
    ]),
  )

  let _ = @logic.lemma_q(
    "src_queue_store",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ queue : Word[32], ∀ i : Num,
        #|∀ slots : List[Word[32]], ∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ data : Word[32], ∀ al : Num,
        #|  val(queue)+4*LENGTH(slots) <= 4294967296 && LENGTH(slots) <= 286 && i < LENGTH(slots) →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(queue,word(4*i)))),V_num(ConstInt32(data))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(queue),slots),fp(gs,ms),h)),
        #|    [Store(T_i32,NONE,al,0)],
        #|    st(v,l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(queue),list_update(slots,i,data)),fp(gs,ms),h)))
      ),
    ),
    seq([
      strip(),
      @tactics.mp_tac(
        @equal.beta_rule(
          @proofutil.at_q(
            "st_arr_store_offset",
            [
              @quote.q("(v : List[Value])"),
              @quote.q("(l : List[Value])"),
              @quote.q("(queue : Word[32])"),
              @quote.q("(slots : List[Word[32]])"),
              @quote.q(
                "(fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool)",
              ),
              @quote.q("(word((i : Num)) : Word[32])"),
              @quote.q("(al : Num)"),
              @quote.q("0"),
              @quote.q("(data : Word[32])"),
            ],
            ctx~,
          ),
        ),
      ),
      arw([
        @class.thm("ETA_AX"),
        w("word_jshl"),
        w("VAL_WORD"),
        w("DIMINDEX_32"),
      ]),
      calc(),
      arw([w("WORD_SHL_WORD"), @arith.thm("ADD_CLAUSES")]),
      calc(),
      @proofutil.have_tm(
        @quote.elab_term(@quote.q("(i : Num) < 4294967296"), ctx~),
        @int.asm_arith_tac,
      ),
      @proofutil.have_tm(
        @quote.elab_term(
          @quote.q("(i : Num) < LENGTH((slots : List[Word[32]]))"),
          ctx~,
        ),
        @int.asm_arith_tac,
      ),
      asimp([@arith.thm("MOD_LT")]),
      arw([]),
    ]),
  )

  let _ = @logic.lemma_q(
    "src_run_read",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ base : Word[32], ∀ slots : List[Word[32]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool, ∀ i : Num, ∀ al : Num,
        #|  val(base)+32768 <= 4294967296 && LENGTH(slots) == 8192 && i < 316 →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(base,word(6656+4*i))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(base),slots),fp(gs,ms),h)),
        #|    [Load(T_i32,NONE,al,0)],
        #|    st(APPEND(v,[V_num(ConstInt32(EL(1664+i,slots)))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(base),slots),fp(gs,ms),h)))
      ),
    ),
    seq([
      strip(),
      @tactics.mp_tac(
        @proofutil.at_q(
          "st_arr_load_offset",
          [
            @quote.q("(v : List[Value])"),
            @quote.q("(l : List[Value])"),
            @quote.q("(base : Word[32])"),
            @quote.q("(slots : List[Word[32]])"),
            @quote.q(
              "(fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool)",
            ),
            @quote.q("(word(1664+(i : Num)) : Word[32])"),
            @quote.q("(al : Num)"),
            @quote.q("0"),
          ],
          ctx~,
        ),
      ),
      val_words_tac(),
      arw([@class.thm("ETA_AX"), @arith.thm("ADD_CLAUSES")]),
      calc(),
      asimp([
        thm("enc_shl"),
        @logic.arith_q(@quote.q("2 < 32")),
        @equal.gsym(w("WORD_ADD_ASSOC")),
        @equal.gsym(w("WORD_ADD")),
        @logic.arith_q(@quote.q("∀ n : Num, 4*(1664+n) == 6656+4*n")),
      ]),
      calc(),
      rw([
        @arith.thm("ADD_CLAUSES"),
        @logic.arith_q(@quote.q("∀ n : Num, 4*(1664+n) == 6656+4*n")),
      ]),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, rw([])]),
      ),
    ]),
  )

  let _ = @logic.lemma_q(
    "src_run_lookahead",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ base : Word[32], ∀ slots : List[Word[32]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool, ∀ i : Num, ∀ j : Num, ∀ al : Num,
        #|  val(base)+32768 <= 4294967296 && LENGTH(slots) == 8192 && i+j < 316 →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(word_add(base,word(6656+4*i)),word_jshl(word(j),word(2)))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(base),slots),fp(gs,ms),h)),
        #|    [Load(T_i32,NONE,al,0)],
        #|    st(APPEND(v,[V_num(ConstInt32(EL(1664+(i+j),slots)))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(base),slots),fp(gs,ms),h)))
      ),
    ),
    seq([
      strip(),
      @tactics.mp_tac(
        @proofutil.at_q(
          "st_arr_load_offset",
          [
            @quote.q("(v : List[Value])"),
            @quote.q("(l : List[Value])"),
            @quote.q("(base : Word[32])"),
            @quote.q("(slots : List[Word[32]])"),
            @quote.q(
              "(fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool)",
            ),
            @quote.q("(word(1664+((i : Num)+(j : Num))) : Word[32])"),
            @quote.q("(al : Num)"),
            @quote.q("0"),
          ],
          ctx~,
        ),
      ),
      val_words_tac(),
      arw([@class.thm("ETA_AX"), @arith.thm("ADD_CLAUSES")]),
      calc(),
      asimp([
        thm("enc_shl"),
        @logic.arith_q(@quote.q("2 < 32")),
        @equal.gsym(w("WORD_ADD_ASSOC")),
        @equal.gsym(w("WORD_ADD")),
        @logic.arith_q(@quote.q("∀ n : Num, 4*(1664+n) == 6656+4*n")),
        @logic.arith_q(
          @quote.q("∀ n : Num, ∀ k : Num, 6656+4*(n+k) == 6656+4*n+4*k"),
        ),
      ]),
      calc(),
      rw([
        @arith.thm("ADD_CLAUSES"),
        @logic.arith_q(@quote.q("∀ n : Num, 4*(1664+n) == 6656+4*n")),
        @logic.arith_q(
          @quote.q("∀ n : Num, ∀ k : Num, 6656+4*(n+k) == 6656+4*n+4*k"),
        ),
      ]),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, rw([])]),
      ),
    ]),
  )

  let _ = @logic.lemma_q(
    "src_node_load_0",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ queue : Word[32], ∀ slots : List[Word[32]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool, ∀ i : Num, ∀ al : Num,
        #|  val(queue)+4608 <= 4294967296 && LENGTH(slots) == 1152 && i < 576 →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(queue,word(4*i))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(queue),slots),fp(gs,ms),h)),
        #|    [Load(T_i32,NONE,al,0)],
        #|    st(APPEND(v,[V_num(ConstInt32(EL(i,slots)))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(queue),slots),fp(gs,ms),h)))
      ),
    ),
    seq([
      strip(),
      @tactics.mp_tac(
        @proofutil.at_q(
          "st_arr_load_offset",
          [
            @quote.q("(v : List[Value])"),
            @quote.q("(l : List[Value])"),
            @quote.q("(queue : Word[32])"),
            @quote.q("(slots : List[Word[32]])"),
            @quote.q(
              "(fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool)",
            ),
            @quote.q("(word((i : Num)) : Word[32])"),
            @quote.q("(al : Num)"),
            @quote.q("0"),
          ],
          ctx~,
        ),
      ),
      val_words_tac(),
      arw([@class.thm("ETA_AX")]),
      calc(),
      asimp([
        thm("enc_shl"),
        @logic.arith_q(@quote.q("2 < 32")),
        @arith.thm("ADD_CLAUSES"),
      ]),
      calc(),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, rw([])]),
      ),
    ]),
  )

  let _ = @logic.lemma_q(
    "src_node_store_0",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ queue : Word[32], ∀ slots : List[Word[32]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool, ∀ i : Num,
        #|∀ data : Word[32], ∀ al : Num,
        #|  val(queue)+4608 <= 4294967296 && LENGTH(slots) == 1152 && i < 576 →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(queue,word(4*i)))),V_num(ConstInt32(data))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(queue),slots),fp(gs,ms),h)),
        #|    [Store(T_i32,NONE,al,0)],
        #|    st(v,l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(queue),list_update(slots,i,data)),fp(gs,ms),h)))
      ),
    ),
    seq([
      strip(),
      @tactics.mp_tac(
        @proofutil.at_q(
          "st_arr_store_offset",
          [
            @quote.q("(v : List[Value])"),
            @quote.q("(l : List[Value])"),
            @quote.q("(queue : Word[32])"),
            @quote.q("(slots : List[Word[32]])"),
            @quote.q(
              "(fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool)",
            ),
            @quote.q("(word((i : Num)) : Word[32])"),
            @quote.q("(al : Num)"),
            @quote.q("0"),
            @quote.q("(data : Word[32])"),
          ],
          ctx~,
        ),
      ),
      val_words_tac(),
      arw([@class.thm("ETA_AX")]),
      calc(),
      asimp([
        thm("enc_shl"),
        @logic.arith_q(@quote.q("2 < 32")),
        @arith.thm("ADD_CLAUSES"),
      ]),
      calc(),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, rw([])]),
      ),
    ]),
  )

  let _ = @logic.lemma_q(
    "src_node_store_2304",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ queue : Word[32], ∀ slots : List[Word[32]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool, ∀ i : Num,
        #|∀ data : Word[32], ∀ al : Num,
        #|  val(queue)+4608 <= 4294967296 && LENGTH(slots) == 1152 && i < 576 →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(queue,word(4*i)))),V_num(ConstInt32(data))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(queue),slots),fp(gs,ms),h)),
        #|    [Store(T_i32,NONE,al,2304)],
        #|    st(v,l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(queue),list_update(slots,i+576,data)),fp(gs,ms),h)))
      ),
    ),
    seq([
      strip(),
      @tactics.mp_tac(
        @proofutil.at_q(
          "st_arr_store_offset",
          [
            @quote.q("(v : List[Value])"),
            @quote.q("(l : List[Value])"),
            @quote.q("(queue : Word[32])"),
            @quote.q("(slots : List[Word[32]])"),
            @quote.q(
              "(fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool)",
            ),
            @quote.q("(word((i : Num)) : Word[32])"),
            @quote.q("(al : Num)"),
            @quote.q("2304"),
            @quote.q("(data : Word[32])"),
          ],
          ctx~,
        ),
      ),
      val_words_tac(),
      arw([@class.thm("ETA_AX")]),
      calc(),
      asimp([
        thm("enc_shl"),
        @logic.arith_q(@quote.q("2 < 32")),
        @arith.thm("ADD_CLAUSES"),
      ]),
      calc(),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, rw([])]),
      ),
    ]),
  )

  let _ = @logic.lemma_q(
    "src_node_width",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ queue : Word[32], ∀ slots : List[Word[32]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool,
        #|∀ lens : Word[32], ∀ weights : List[Word[32]], ∀ j : Word[32], ∀ data : Word[32], ∀ al : Num,
        #|  val(lens)+4*LENGTH(weights) <= 4294967296 && val(j) < LENGTH(weights) →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(lens,word_jshl(j,word(2))))),V_num(ConstInt32(data))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(queue),slots),star(arr(val(lens),weights),fp(gs,ms)),h)),
        #|    [Store(T_i32,NONE,al,0)],
        #|    st(v,l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(queue),slots),star(arr(val(lens),list_update(weights,val(j),data)),fp(gs,ms)),h)))
      ),
    ),
    seq([
      strip(),
      @tactics.mp_tac(
        @equal.beta_rule(
          @proofutil.at_q(
            "st_arr_store_offset",
            [
              @quote.q("(v : List[Value])"),
              @quote.q("(l : List[Value])"),
              @quote.q("(lens : Word[32])"),
              @quote.q("(weights : List[Word[32]])"),
              @quote.q(
                "(gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) => star(arr(val((queue : Word[32])),(slots : List[Word[32]])),(fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool)(gs,ms),h)",
              ),
              @quote.q("(j : Word[32])"),
              @quote.q("(al : Num)"),
              @quote.q("0"),
              @quote.q("(data : Word[32])"),
            ],
            ctx=ctx_jw,
          ),
        ),
      ),
      arw([@class.thm("ETA_AX")] + star_rules()),
      calc(),
      arw([@arith.thm("ADD_CLAUSES")] + star_rules()),
    ]),
  )

  let rule2304 = @proofutil.at_q(
    "sl_load_i32",
    [
      @quote.q(
        "(vs0 : List[Value]) => (ls : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) => vs0 == (v : List[Value]) && ls == (l : List[Value]) && star(star(pts((a : Num),(ys : List[Word[8]])),pts(a+LENGTH(ys)+4,(zs : List[Word[8]]))),((fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool)(gs,ms)),h)",
      ),
      @quote.q("(k : Word[32])"),
      @quote.q("(al : Num)"),
      @quote.q("2304"),
      @quote.q("(old : List[Word[8]])"),
    ],
    ctx=ctx_jw,
  )
  let part2304 = @basics.strip_comb(@basics.dest_imp(@kernel.concl(rule2304)).1).1.to_array()
  let _ = @logic.lemma_q(
    "src_parent_split",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ a : Num, ∀ ys : List[Word[8]],
        #|∀ old : List[Word[8]], ∀ zs : List[Word[8]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool, ∀ k : Word[32], ∀ al : Num,
        #|  LENGTH(old) == 4 && val(k)+2304 == a+LENGTH(ys) →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(k))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(pts(a,APPEND(ys,APPEND(old,zs))),fp(gs,ms),h)),
        #|    [Load(T_i32,NONE,al,2304)],
        #|    st(APPEND(v,[V_num(ConstInt32(deserialise_i32(old)))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(pts(a,APPEND(ys,APPEND(old,zs))),fp(gs,ms),h)))
      ),
    ),
    seq([
      strip(),
      @tactics.match_mp_tac(thm("sl_conseq")),
      @tactics.exists_tac(part2304[0]),
      @tactics.exists_tac(part2304[2]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          solve(seq([@tactics.match_mp_tac(rule2304), arw([])])),
          seq([
            gen(),
            rw([thm("st"), thm("star_pure_r"), @class.thm("ETA_AX")]),
            strip(),
            subst_vars(),
            @tactics.try_tac(
              @proofutil.exs_term([src_value_var("v")]),
            ),
            @tactics.mp_tac(
              @proofutil.at_q(
                "enc_parent_focus",
                [
                  @quote.q("(a : Num)"),
                  @quote.q("(ys : List[Word[8]])"),
                  @quote.q("(old : List[Word[8]])"),
                  @quote.q("(zs : List[Word[8]])"),
                ],
                ctx=ctx_jw,
              ),
            ),
            arw([]),
            @tactics.disch_tac,
            take_star(),
            arw([thm("star_assoc"), thm("star_pure_r"), @class.thm("ETA_AX")]),
          ]),
        ]),
      ),
    ]),
  )

  let parent_read = @logic.lemma_q(
    "src_parent_read",
    @quote.q(
      (
        #|∀ v : List[Value], ∀ l : List[Value], ∀ queue : Word[32], ∀ slots : List[Word[32]],
        #|∀ fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool, ∀ j : Word[32], ∀ al : Num,
        #|  val(queue)+4608 <= 4294967296 && LENGTH(slots) == 1152 && val(j) <= 2300 →
        #|  sl_triple(
        #|    st(APPEND(v,[V_num(ConstInt32(word_add(queue,j)))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(queue),slots),fp(gs,ms),h)),
        #|    [Load(T_i32,NONE,al,2304)],
        #|    st(APPEND(v,[V_num(ConstInt32(deserialise_i32(take(4,drop(val(j)+2304,words_bytes(slots))))))]),l,
        #|      (gs : List[Value]) => (ms : Num) => (h : (Num) -> Option[Word[8]]) =>
        #|        star(arr(val(queue),slots),fp(gs,ms),h)))
      ),
    ),
    seq([
      strip(),
      @tactics.mp_tac(
        @proofutil.at_q(
          "src_parent_split",
          [
            @quote.q("(v : List[Value])"),
            @quote.q("(l : List[Value])"),
            @quote.q("val((queue : Word[32]))"),
            @quote.q(
              "take(val((j : Word[32]))+2304,words_bytes((slots : List[Word[32]])))",
            ),
            @quote.q(
              "take(4,drop(val((j : Word[32]))+2304,words_bytes((slots : List[Word[32]]))))",
            ),
            @quote.q(
              "drop(4,drop(val((j : Word[32]))+2304,words_bytes((slots : List[Word[32]]))))",
            ),
            @quote.q(
              "(fp : (List[Value], Num, (Num) -> Option[Word[8]]) -> Bool)",
            ),
            @quote.q("word_add((queue : Word[32]),(j : Word[32]))"),
            @quote.q("(al : Num)"),
          ],
          ctx=ctx_jw,
        ),
      ),
      @proofutil.have_tm(
        @quote.elab_term(
          @quote.q(
            "val((j : Word[32]))+2304 <= LENGTH(words_bytes((slots : List[Word[32]]))) && (val(j)+2304)+4 <= LENGTH(words_bytes(slots)) && val((queue : Word[32]))+val(j) < 4294967296",
          ),
          ctx=ctx_jw,
        ),
        seq([arw([thm("length_words_bytes")]), @int.asm_arith_tac]),
      ),
      @logic.split_conjs(),
      asimp([
        thm("arr"),
        thm("val_add_nowrap"),
        thm("bulk_join"),
        thm("length_take"),
        thm("bulk_slice_length"),
        @arith.thm("ADD_ASSOC"),
      ]),
    ]),
  )
  @logic.record(
    "src_parent_previous",
    @equal.conv_rule(
      @equal.once_depth_conv(@simp.rewr_conv(w("WORD_ADD_SYM"))),
      parent_read,
    ),
  )
  src_rotate_step_rule("src_queue_load_1", "src_queue_load", 1)
  src_rotate_step_rule("src_queue_store_1", "src_queue_store", 1)
  src_rotate_step_rule("src_put_1", "enc_put", 1)
  src_rotate_step_rule("src_put_4", "enc_put", 4)
  src_rotate_step_rule("src_put_10", "enc_put", 10)
  src_rotate_step_rule("src_load_byte_offset_1", "st_load_byte_offset", 1)
  src_rotate_step_rule("src_arr_store_offset_3", "st_arr_store_offset", 3)
  let _ = @logic.lemma_q(
    "src_enc_lbits",
    @quote.q(
      "∀ s : Num, enc_lbits(s) == (if s >= 265 && s < 285 { DIV(s-261,4) } else { 0 })",
    ),
    seq([
      gen(),
      rw([thm("enc_lbits")]),
      @tactics.repeat_tac(@class.cond_cases_tac),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
}

// ============================================================================
// Batch 1: 10 loop-free source inline-WAT kernels
// ============================================================================

///|
fn prove_ptr_helper_source(
  prefix : String,
  func : @wasm.WasmFunc,
  code_doc : String,
  total_doc : String,
) -> Unit raise {
  let s = src_state_vars()
  let p = src_word_var("p")
  let zfact = src_bool_var("zfact")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let rp = src_assertion("rp")
  let domain_vars = [p, zfact, fp]
  let zeros = src_zeros_term(0)
  let ctx = s.args() + domain_vars + [args]
  let pre = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @basics.mk_eq(s.lc, @proofutil.app("APPEND", [args, zeros])),
      @quote.elab_term(@quote.q("args == [V_num(ConstInt32(p))]"), ctx~),
      zfact,
      @quote.elab_term(@quote.q("fp(gs,ms,h)"), ctx~),
    ]),
  )
  let post = s.bind(
    src_conjs([
      @quote.elab_term(@quote.q("vs == [V_num(ConstInt32(p))]"), ctx~),
      zfact,
      @quote.elab_term(@quote.q("fp(gs,ms,h)"), ctx~),
    ]),
  )
  let ops = @basics.dest_list(func.code_term()).to_array()
  let frag = src_fragment(
    prefix + "_body",
    domain_vars + [args, rp],
    rp,
    pre,
    ops,
    post,
    [rp],
    [],
  )
  close_source_total(
    prefix,
    func,
    zeros,
    pre,
    post,
    domain_vars,
    args,
    frag,
    code_doc~,
    total_doc~,
  )
}

///|
fn prove_end_view_source() -> Unit raise {
  let s = src_state_vars()
  let view = src_word_var("view")
  let res = src_word_var("res")
  let zfact = src_bool_var("zfact")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let rp = src_assertion("rp")
  let domain_vars = [view, res, zfact, fp]
  let zeros = src_zeros_term(0)
  let ctx = s.args() + domain_vars + [args]
  let pre = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @basics.mk_eq(s.lc, @proofutil.app("APPEND", [args, zeros])),
      @quote.elab_term(
        @quote.q("args == [V_num(ConstInt32(view)),V_num(ConstInt32(res))]"),
        ctx~,
      ),
      zfact,
      @quote.elab_term(@quote.q("fp(gs,ms,h)"), ctx~),
    ]),
  )
  let post = s.bind(
    src_conjs([
      @quote.elab_term(@quote.q("vs == [V_num(ConstInt32(res))]"), ctx~),
      zfact,
      @quote.elab_term(@quote.q("fp(gs,ms,h)"), ctx~),
    ]),
  )
  let ops = @basics.dest_list(end_view_func.code_term()).to_array()
  let frag = src_fragment(
    "deflate_end_view_source_body",
    domain_vars + [args, rp],
    rp,
    pre,
    ops,
    post,
    [rp],
    [],
  )
  close_source_total(
    "deflate_end_view_source",
    end_view_func,
    zeros,
    pre,
    post,
    domain_vars,
    args,
    frag,
    code_doc="Inline end_view from zlib.wasm/raw/deflate/standard.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="end_view consumes the temporary interior FixedArray view without reference-count traffic and returns its result argument unchanged.",
  )
}

///|
fn prove_block_size_source() -> Unit raise {
  let s = src_state_vars()
  let xs_v = src_bytes_var("xs")
  let zfact = src_bool_var("zfact")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let rp = src_assertion("rp")
  let domain_vars = [xs_v, zfact, fp]
  let zeros = src_zeros_term(0)
  let ctx = s.args() + domain_vars + [args]
  let pre = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @basics.mk_eq(s.lc, @proofutil.app("APPEND", [args, zeros])),
      @quote.elab_term(
        @quote.q("args == [V_num(ConstInt32(word(LENGTH(xs))))]"),
        ctx~,
      ),
      @quote.elab_term(@quote.q("zfact && LENGTH(xs) < 2147483648"), ctx~),
      @quote.elab_term(@quote.q("fp(gs,ms,h)"), ctx~),
    ]),
  )
  let post = s.bind(
    src_conjs([
      @quote.elab_term(
        @quote.q("vs == [V_num(ConstInt32(word(LENGTH(enc_part(xs)))))]"),
        ctx~,
      ),
      zfact,
      @quote.elab_term(@quote.q("fp(gs,ms,h)"), ctx~),
    ]),
  )
  let size_eq = @bool.conjuncts_rule(
    @proofutil.at_q("enc_partition", [@quote.q("xs")], ctx=[xs_v]),
  ).to_array()[3]
  let vc = seq([
    rw([thm("wasm_bool_zero"), thm("val_ugt"), size_eq]),
    val_words_tac(),
    @class.asm_cases_tac(
      @quote.elab_term(@quote.q("LENGTH(xs) > 32768"), ctx=[xs_v]),
    ),
    arw([]),
  ])
  let ops = @basics.dest_list(block_size_func.code_term()).to_array()
  let frag = src_fragment(
    "deflate_block_size_source_body",
    domain_vars + [args, rp],
    rp,
    pre,
    ops,
    post,
    [rp],
    [vc],
    rules=store_rules,
  )
  close_source_total(
    "deflate_block_size_source",
    block_size_func,
    zeros,
    pre,
    post,
    domain_vars,
    args,
    frag,
    code_doc="Inline block_size from zlib.wasm/raw/deflate/deflate.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="block_size clamps the remaining payload byte count to at most 32768 bytes (`LENGTH(enc_part(xs))`).",
  )
}

///|
fn src_history_vc(hlen : @kernel.Term, idx_v : @kernel.Term) -> @tactics.Tactic raise {
  let zero_n = @proofutil.nat(0)
  let win_n = @proofutil.nat(32768)
  seq([
    src_get_fact_tm("enc_test", [idx_v, zero_n]),
    rw([
      thm("zand_bool"),
      thm("wasm_bool_zero"),
      thm("val_ult"),
      thm("val_ugt"),
    ]),
    val_words_tac(),
    arw([]),
    @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([])])),
    @tactics.try_tac(solve(@int.asm_arith_tac)),
    @tactics.try_tac(seq([src_get_fact_tm("enc_sub", [hlen, win_n]), arw([])])),
    @tactics.try_tac(
      seq([src_get_fact_tm("enc_sub", [idx_v, win_n]), arw([])]),
    ),
    @proofutil.have_tm(
      @quote.elab_term(@quote.q("hlen - 32768 == 0"), ctx=[hlen]),
      @int.asm_arith_tac,
    ),
    arw([]),
  ])
}

///|
fn prove_history_size_source() -> Unit raise {
  let s = src_state_vars()
  let hlen = src_num_var("hlen")
  let idx_v = src_num_var("idx")
  let zfact = src_bool_var("zfact")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let rp = src_assertion("rp")
  let domain_vars = [hlen, idx_v, zfact, fp]
  let zeros = src_zeros_term(0)
  let ctx = s.args() + domain_vars + [args]
  let pre = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @basics.mk_eq(s.lc, @proofutil.app("APPEND", [args, zeros])),
      @quote.elab_term(
        @quote.q(
          "args == [V_num(ConstInt32(word(hlen))),V_num(ConstInt32(word(idx)))]",
        ),
        ctx~,
      ),
      @quote.elab_term(
        @quote.q(
          "zfact && hlen < 2147483648 && idx < 2147483648 && (!(idx == 0) → 32768 <= idx)",
        ),
        ctx~,
      ),
      @quote.elab_term(@quote.q("fp(gs,ms,h)"), ctx~),
    ]),
  )
  let post = s.bind(
    src_conjs([
      @quote.elab_term(
        @quote.q(
          "vs == [V_num(ConstInt32(word(if idx == 0 && hlen < 32768 { hlen } else { 32768 })))]",
        ),
        ctx~,
      ),
      zfact,
      @quote.elab_term(@quote.q("fp(gs,ms,h)"), ctx~),
    ]),
  )
  let ops = @basics.dest_list(history_size_func.code_term()).to_array()
  let frag = src_fragment(
    "deflate_history_size_source_body",
    domain_vars + [args, rp],
    rp,
    pre,
    ops,
    post,
    [rp],
    [src_history_vc(hlen, idx_v)],
    rules=store_rules,
  )
  close_source_total(
    "deflate_history_size_source",
    history_size_func,
    zeros,
    pre,
    post,
    domain_vars,
    args,
    frag,
    code_doc="Inline history_size from zlib.wasm/raw/deflate/entry.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="history_size selects the preset dictionary window length (clamped to 32768) on the first block and 32768 bytes on subsequent blocks.",
  )
}

///|
fn prove_history_ptr_source() -> Unit raise {
  let s = src_state_vars()
  let hp_v = src_word_var("hp")
  let hlen = src_num_var("hlen")
  let src_v = src_word_var("src")
  let idx_v = src_num_var("idx")
  let zfact = src_bool_var("zfact")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let rp = src_assertion("rp")
  let domain_vars = [hp_v, hlen, src_v, idx_v, zfact, fp]
  let zeros = src_zeros_term(0)
  let ctx = s.args() + domain_vars + [args]
  let pre = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @basics.mk_eq(s.lc, @proofutil.app("APPEND", [args, zeros])),
      @quote.elab_term(
        @quote.q(
          "args == [V_num(ConstInt32(hp)),V_num(ConstInt32(word(hlen))),V_num(ConstInt32(src)),V_num(ConstInt32(word(idx)))]",
        ),
        ctx~,
      ),
      @quote.elab_term(
        @quote.q(
          "zfact && hlen < 2147483648 && idx < 2147483648 && (!(idx == 0) → 32768 <= idx)",
        ),
        ctx~,
      ),
      @quote.elab_term(@quote.q("fp(gs,ms,h)"), ctx~),
    ]),
  )
  let post = s.bind(
    src_conjs([
      @quote.elab_term(
        @quote.q(
          "vs == [V_num(ConstInt32(if idx == 0 { word_add(hp,word(hlen-32768)) } else { word_add(src,word(idx-32768)) }))]",
        ),
        ctx~,
      ),
      zfact,
      @quote.elab_term(@quote.q("fp(gs,ms,h)"), ctx~),
    ]),
  )
  let ops = @basics.dest_list(history_ptr_func.code_term()).to_array()
  let frag = src_fragment(
    "deflate_history_ptr_source_body",
    domain_vars + [args, rp],
    rp,
    pre,
    ops,
    post,
    [rp],
    [src_history_vc(hlen, idx_v)],
    rules=store_rules,
  )
  close_source_total(
    "deflate_history_ptr_source",
    history_ptr_func,
    zeros,
    pre,
    post,
    domain_vars,
    args,
    frag,
    code_doc="Inline history_ptr from zlib.wasm/raw/deflate/entry.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="history_ptr selects the trailing 32 KiB of the preset dictionary on the first block and the preceding 32 KiB of input thereafter.",
  )
}

///|
fn prove_add_cl_leaf_source() -> Unit raise {
  let s = src_state_vars()
  let queue = src_word_var("queue")
  let freq = src_word_var("freq")
  let leaf = src_word_var("leaf")
  let old = src_word_var("old")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let rp = src_assertion("rp")
  let domain_vars = [queue, freq, leaf, old, fp]
  let zeros = src_zeros_term(1)
  let ctx = s.args() + domain_vars + [args]
  let mem_before = @quote.elab_term(
    @quote.q(
      "star(pts(val(queue),serialise_i32(leaf)),star(pts(val(word_add(freq,word_jshl(wasm_bool(word_and(leaf,word(511)) == word(0)),word(2)))),serialise_i32(old)),fp(gs,ms)),h)",
    ),
    ctx~,
  )
  let mem_after = @quote.elab_term(
    @quote.q(
      "star(pts(val(queue),serialise_i32(leaf)),star(pts(val(word_add(freq,word_jshl(wasm_bool(word_and(leaf,word(511)) == word(0)),word(2)))),serialise_i32(word(1))),fp(gs,ms)),h)",
    ),
    ctx~,
  )
  let pre = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @basics.mk_eq(s.lc, @proofutil.app("APPEND", [args, zeros])),
      @quote.elab_term(
        @quote.q("args == [V_num(ConstInt32(queue)),V_num(ConstInt32(freq))]"),
        ctx~,
      ),
      mem_before,
    ]),
  )
  let post = s.bind(
    src_conjs([
      @quote.elab_term(@quote.q("vs == [V_num(ConstInt32(word(1)))]"), ctx~),
      mem_after,
    ]),
  )
  let ops = @basics.dest_list(add_cl_leaf_func.code_term()).to_array()
  let frag = src_fragment(
    "deflate_add_cl_leaf_source_body",
    domain_vars + [args, rp],
    rp,
    pre,
    ops,
    post,
    [rp],
    [seq([take_star(), arw(star_rules())])],
  )
  close_source_total(
    "deflate_add_cl_leaf_source",
    add_cl_leaf_func,
    zeros,
    pre,
    post,
    domain_vars,
    args,
    frag,
    code_doc="Inline add_cl_leaf from zlib.wasm/raw/deflate/trees.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="add_cl_leaf inserts a second distinct code-length symbol (0 or 1) with frequency 1 when only one code-length leaf is active.",
  )
}

///|
fn prove_tail_source(gzip : Bool) -> Unit raise {
  let s = src_state_vars()
  let dst_v = src_word_var("dst")
  let buf_v = src_bytes_var("buf")
  let pref_v = src_bytes_var("prefix")
  let work_v = src_word_var("work")
  let crc_v = src_word_var("crc")
  let n_v = src_word_var("n")
  let id_v = src_num_var("id")
  let zfact = src_bool_var("zfact")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let rp = src_assertion("rp")
  let domain_vars = if gzip {
    [dst_v, buf_v, pref_v, work_v, crc_v, n_v, zfact, fp]
  } else {
    [dst_v, buf_v, pref_v, work_v, id_v, zfact, fp]
  }
  let zeros = src_zeros_term(0)
  let ctx = s.args() + domain_vars + [args]
  let args_eq = if gzip {
    @quote.elab_term(
      @quote.q(
        "args == [V_num(ConstInt32(dst)),V_num(ConstInt32(word(LENGTH(prefix)))),V_num(ConstInt32(word(LENGTH(buf)))),V_num(ConstInt32(crc)),V_num(ConstInt32(n)),V_num(ConstInt32(work))]",
      ),
      ctx~,
    )
  } else {
    @quote.elab_term(
      @quote.q(
        "args == [V_num(ConstInt32(dst)),V_num(ConstInt32(word(LENGTH(prefix)))),V_num(ConstInt32(word(LENGTH(buf)))),V_num(ConstInt32(word(id))),V_num(ConstInt32(work))]",
      ),
      ctx~,
    )
  }
  let req = if gzip {
    @quote.elab_term(
      @quote.q(
        "zfact && LENGTH(buf) < 2147483648 && val(dst)+LENGTH(buf) <= 4294967296 && LENGTH(prefix) <= LENGTH(buf)",
      ),
      ctx~,
    )
  } else {
    @quote.elab_term(
      @quote.q(
        "zfact && LENGTH(buf) < 2147483648 && val(dst)+LENGTH(buf) <= 4294967296 && LENGTH(prefix) <= LENGTH(buf) && id < 4294967296",
      ),
      ctx~,
    )
  }
  let mem_before = @quote.elab_term(
    @quote.q(
      "star(enc_out(dst,buf,prefix),star(pts(val(work)+4,serialise_i32(word(LENGTH(prefix)))),fp(gs,ms)),h)",
    ),
    ctx~,
  )
  let ret_tm = if gzip {
    @quote.elab_term(
      @quote.q(
        "vs == [V_num(ConstInt32(if LENGTH(prefix)+8 <= LENGTH(buf) { word(LENGTH(prefix)+8) } else { word(4294967294) }))]",
      ),
      ctx~,
    )
  } else {
    @quote.elab_term(
      @quote.q(
        "vs == [V_num(ConstInt32(if LENGTH(prefix)+4 <= LENGTH(buf) { word(LENGTH(prefix)+4) } else { word(4294967294) }))]",
      ),
      ctx~,
    )
  }
  let mem_after = if gzip {
    @quote.elab_term(
      @quote.q(
        (
          #|star(
          #|  enc_out(dst,buf,if LENGTH(prefix)+8 <= LENGTH(buf) { APPEND(prefix,APPEND(serialise_i32(crc),serialise_i32(n))) } else { prefix }),
          #|  star(
          #|    pts(val(work)+4,serialise_i32(word(LENGTH(if LENGTH(prefix)+8 <= LENGTH(buf) { APPEND(prefix,APPEND(serialise_i32(crc),serialise_i32(n))) } else { prefix })))),
          #|    fp(gs,ms)),
          #|  h)
        ),
      ),
      ctx~,
    )
  } else {
    @quote.elab_term(
      @quote.q(
        (
          #|star(
          #|  enc_out(dst,buf,if LENGTH(prefix)+4 <= LENGTH(buf) { APPEND(prefix,store_be32(id)) } else { prefix }),
          #|  star(
          #|    pts(val(work)+4,serialise_i32(word(LENGTH(if LENGTH(prefix)+4 <= LENGTH(buf) { APPEND(prefix,store_be32(id)) } else { prefix })))),
          #|    fp(gs,ms)),
          #|  h)
        ),
      ),
      ctx~,
    )
  }
  let pre = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @basics.mk_eq(s.lc, @proofutil.app("APPEND", [args, zeros])),
      args_eq,
      req,
      mem_before,
    ]),
  )
  let post = s.bind(src_conjs([ret_tm, zfact, mem_after]))
  let width = if gzip { 8 } else { 4 }
  let cap_tm = @quote.elab_term(@quote.q("LENGTH(buf)"), ctx=[buf_v])
  let pos_tm = @quote.elab_term(@quote.q("LENGTH(prefix)"), ctx=[pref_v])
  let ok_cond = if gzip {
    @quote.elab_term(
      @quote.q("LENGTH(prefix)+8 <= LENGTH(buf)"),
      ctx=[pref_v, buf_v],
    )
  } else {
    @quote.elab_term(
      @quote.q("LENGTH(prefix)+4 <= LENGTH(buf)"),
      ctx=[pref_v, buf_v],
    )
  }
  let begin = seq([
    src_get_fact_tm("enc_sub", [cap_tm, pos_tm]),
    both([thm("val_ult"), thm("wasm_bool_zero")]),
    @tactics.first_assum(t => {
      if @logic.head_name(@kernel.concl(t)) == "=" {
        both([t])
      } else {
        @tactics.no_tac
      }
    }),
    val_words_tac(),
  ])
  let short = seq([
    src_return_value(),
    begin,
    @proofutil.have_tm(@bool.mk_neg(ok_cond), @int.asm_arith_tac),
    take_star(),
    arw(star_rules()),
  ])
  let write = seq([
    begin,
    src_get_fact_tm("enc_dest", [dst_v, pos_tm]),
    arw([@lists.thm("LENGTH_APPEND"), @lists.thm("LENGTH")]),
    @int.asm_arith_tac,
  ])
  let finish = seq([
    begin,
    @proofutil.have_tm(ok_cond, @int.asm_arith_tac),
    take_star(),
    arw(bytes_rules()),
    calc(),
    val_words_tac(),
    rw([@words.thm("WORD_VAL")] + star_rules()),
  ])
  let func = if gzip { end_gzip_func } else { end_zlib_func }
  let prefix = if gzip {
    "deflate_end_gzip_source"
  } else {
    "deflate_end_zlib_source"
  }
  let ops = @basics.dest_list(func.code_term()).to_array()
  ignore(rp)
  let frag = src_fragment(
    prefix + "_body",
    domain_vars + [args],
    post,
    pre,
    ops,
    post,
    [post],
    [short] + Array::make(width, write) + [finish],
    rules=store_rules,
  )
  close_source_total(
    prefix,
    func,
    zeros,
    pre,
    post,
    domain_vars,
    args,
    frag,
    code_doc=if gzip {
      "Inline end_gzip from zlib.wasm/raw/deflate/deflate.wasm.mbt, encoded structurally from `@wasm.WasmFunc`."
    } else {
      "Inline end_zlib from zlib.wasm/raw/deflate/deflate.wasm.mbt, encoded structurally from `@wasm.WasmFunc`."
    },
    total_doc=if gzip {
      "end_gzip appends the 8-byte little-endian CRC-32 and ISIZE trailer when capacity permits and updates work[1], returning -2 on overflow."
    } else {
      "end_zlib appends the 4-byte big-endian Adler-32 trailer when capacity permits and updates work[1], returning -2 on overflow."
    },
  )
}

///|
fn prove_begin_frame_source() -> Unit raise {
  let s = src_state_vars()
  let dst_v = src_word_var("dst")
  let buf_v = src_bytes_var("buf")
  let size_v = src_num_var("size")
  let id_v = src_num_var("id")
  let work_v = src_word_var("work")
  let m0 = src_word_var("m0")
  let m1 = src_word_var("m1")
  let m2 = src_word_var("m2")
  let m3 = src_word_var("m3")
  let m4 = src_word_var("m4")
  let m5 = src_word_var("m5")
  let zfact = src_bool_var("zfact")
  let fp = src_frame_var()
  let args = src_value_var("args")
  let rp = src_assertion("rp")
  let domain_vars = [
    dst_v, buf_v, size_v, id_v, work_v, m0, m1, m2, m3, m4, m5, zfact, fp,
  ]
  let zeros = src_zeros_term(0)
  let ctx = s.args() + domain_vars + [args]
  let req = @quote.elab_term(
    @quote.q(
      "zfact && LENGTH(buf) < 2147483648 && val(dst)+LENGTH(buf) <= 4294967296 && id < 4294967296 && enc_size(size)",
    ),
    ctx~,
  )
  let zero_w = @proofutil.word32(@proofutil.nat(0))
  let ctl_cells = (ws : Array[@kernel.Term]) => {
    ws.mapi((i, w_tm) => @proofutil.cell_term(work_v, i * 4, w_tm))
  }
  let head_mem_tm = (out_bytes : @kernel.Term, ws : Array[@kernel.Term]) => {
    @kernel.mk_comb(
      @proofutil.stars_term(
        [@proofutil.app("enc_out", [dst_v, buf_v, out_bytes])] + ctl_cells(ws),
        @proofutil.frame_term(fp, s.gs, s.ms),
      ),
      s.h,
    )
  }
  let nil_b = @quote.elab_term(@quote.q("(NIL : List[Word[8]])"))
  let pre = s.bind(
    src_conjs([
      @basics.mk_eq(s.vs, @proofutil.value_list([])),
      @basics.mk_eq(s.lc, @proofutil.app("APPEND", [args, zeros])),
      @quote.elab_term(
        @quote.q(
          "args == [V_num(ConstInt32(dst)),V_num(ConstInt32(word(LENGTH(buf)))),V_num(ConstInt32(word(size))),V_num(ConstInt32(word(id))),V_num(ConstInt32(work))]",
        ),
        ctx~,
      ),
      req,
      head_mem_tm(nil_b, [m0, m1, m2, m3, m4, m5]),
    ]),
  )
  let post_len_w = @quote.elab_term(
    @quote.q("(word(if LENGTH(buf) < size { 0 } else { size }) : Word[32])"),
    ctx~,
  )
  let post_data = @quote.elab_term(
    @quote.q(
      "if LENGTH(buf) < size { (NIL : List[Word[8]]) } else { enc_head(size,id) }",
    ),
    ctx~,
  )
  let post = s.bind(
    src_conjs([
      @quote.elab_term(
        @quote.q(
          "vs == [V_num(ConstInt32(if LENGTH(buf) < size { word(4294967294) } else { word(size) }))]",
        ),
        ctx~,
      ),
      zfact,
      head_mem_tm(
        post_data,
        [zero_w, post_len_w, zero_w, zero_w, zero_w, zero_w],
      ),
    ]),
  )
  let lc_words = [
    dst_v,
    @quote.elab_term(@quote.q("(word(LENGTH(buf)) : Word[32])"), ctx~),
    @quote.elab_term(@quote.q("(word(size) : Word[32])"), ctx~),
    @quote.elab_term(@quote.q("(word(id) : Word[32])"), ctx~),
    work_v,
  ]
  let size_w = @quote.elab_term(@quote.q("(word(size) : Word[32])"), ctx~)
  let committed_ws = [zero_w, size_w, zero_w, zero_w, zero_w, zero_w]
  let j0 = s.join(
    lc_words,
    src_conjs([
      req,
      @quote.elab_term(@quote.q("!(LENGTH(buf) < size)"), ctx~),
    ]),
    head_mem_tm(nil_b, committed_ws),
  )
  let j1 = s.join(
    lc_words,
    src_conjs([
      req,
      @quote.elab_term(@quote.q("!(LENGTH(buf) < size) && !(size == 10)"), ctx~),
    ]),
    head_mem_tm(nil_b, committed_ws),
  )
  let j2 = s.join(
    lc_words,
    src_conjs([
      req,
      @quote.elab_term(@quote.q("!(LENGTH(buf) < size) && size == 6"), ctx~),
    ]),
    head_mem_tm(
      @quote.elab_term(@quote.q("([word(120)] : List[Word[8]])")),
      committed_ws,
    ),
  )
  let start_vc = seq([
    src_get_fact_tm("enc_size_bound", [size_v], tac=arw([])),
    both([
      thm("wasm_bool_zero"),
      thm("val_ult"),
      thm("val_uge"),
      @logic.arith_q(@quote.q("∀ x : Num, ∀ y : Num, (x >= y) == !(x < y)")),
    ]),
    val_words_tac(),
    take_star(),
    arw(star_rules() + [@class.thm("ETA_AX")]),
  ])
  let begin_vc = seq([
    @tactics.rule_assum_tac(
      @simp.rewrite_rule(
        ths([thm("enc_size"), @equal.gsym(@words.thm("VAL_EQ"))]),
      ),
    ),
    val_words_tac(),
  ])
  let write_vc = seq([begin_vc, @int.asm_arith_tac])
  let finish_vc = seq([
    @tactics.try_tac(src_return_value()),
    take_star(),
    arw(
      bytes_rules() + [thm("enc_head"), thm("store_ghead"), thm("store_zhead")],
    ),
    calc(),
    val_words_tac(),
    rw([@words.thm("WORD_VAL")] + star_rules()),
  ])
  let done_vc = (k : Int32) => {
    seq([
      begin_vc,
      @tactics.thenl(
        @tactics.subgoal_then(
          @basics.mk_eq(size_v, @proofutil.nat(k)),
          t => @tactics.subst_all_tac(t),
        ),
        @list.List([@int.asm_arith_tac, finish_vc]),
      ),
    ])
  }
  let ops = @basics.dest_list(begin_frame_func.code_term()).to_array()
  let fvars = domain_vars + [args, rp]
  let c0 = src_fragment(
    "src_begin_frame_0",
    fvars,
    post,
    pre,
    ops[:27].to_owned(),
    j0,
    [post],
    [seq([src_return_value(), start_vc]), start_vc],
    rules=store_rules,
  )
  let c1 = src_fragment(
    "src_begin_frame_1",
    domain_vars,
    post,
    j0,
    ops[27:31].to_owned(),
    j1,
    [post],
    Array::make(10, write_vc) + [done_vc(10), write_vc],
    rules=store_rules,
  )
  let c2 = src_fragment(
    "src_begin_frame_2",
    domain_vars,
    post,
    j1,
    ops[31:43].to_owned(),
    j2,
    [post],
    [done_vc(0), write_vc, write_vc, done_vc(2), done_vc(6)],
    rules=store_rules,
  )
  let c3 = src_fragment(
    "src_begin_frame_3",
    domain_vars,
    post,
    j2,
    ops[43:].to_owned(),
    post,
    [post],
    Array::make(5, write_vc) + [finish_vc],
    rules=store_rules,
  )
  let frag = c0.src_then(c1).src_then(c2).src_then(c3)
  close_source_total(
    "deflate_begin_frame_source",
    begin_frame_func,
    zeros,
    pre,
    post,
    domain_vars,
    args,
    frag,
    code_doc="Inline begin_frame from zlib.wasm/raw/deflate/deflate.wasm.mbt, encoded structurally from `@wasm.WasmFunc`.",
    total_doc="begin_frame initializes all six workspace control words and atomically writes the 0-, 2-, 6-, or 10-byte raw/zlib/gzip header when capacity suffices.",
  )
}

///|
fn prove_source() -> Unit raise {
  section("Inline WAT DEFLATE kernel total correctness (source*.mbt)")
  prove_source_access_rules()
  // Batch 1: 10 loop-free kernels
  prove_ptr_helper_source(
    "deflate_source_ptr_source",
    source_ptr_func,
    "Inline source_ptr from zlib.wasm/raw/deflate/entry.mbt, encoded structurally from `@wasm.WasmFunc`.",
    "source_ptr returns the borrowed Bytes payload base address unchanged.",
  )
  prove_ptr_helper_source(
    "deflate_output_ptr_source",
    output_ptr_func,
    "Inline output_ptr from zlib.wasm/raw/deflate/entry.mbt, encoded structurally from `@wasm.WasmFunc`.",
    "output_ptr returns the borrowed FixedArray[Byte] payload base address unchanged.",
  )
  prove_end_view_source()
  prove_block_size_source()
  prove_history_size_source()
  prove_history_ptr_source()
  prove_add_cl_leaf_source()
  prove_tail_source(false)
  prove_tail_source(true)
  prove_begin_frame_source()
  // Batch 2: 6 tree-builder kernels
  prove_source_trees()
  // Batch 3: 5 dynamic-Huffman kernels
  prove_source_dynamic()
  // Batch 4: lazy hash-chain LZ77 matcher kernel
  prove_source_matcher()
  // Batch 5: basic_block kernel (Store, Fast, and Standard fallback modes)
  prove_source_block()
  ignore(src_apply)
}

// Keep safety and termination proofs together. The latter may assume the
// native equations and validity of the table until all bodies are linked.

///|
priv struct Piece {
  safe : @kernel.Thm
  term : @kernel.Thm
}

///|
fn module_ok() -> @kernel.Thm raise {
  @kernel.assume_rule(
    tm(
      "∀ n : Num, specs_ok(n,se_spec(\{inst}),(fs : List[Cl]),(tabs : List[(Tab_t,List[V_ref])]),inst)",
    ),
  )
}

///|
fn parts(t : @kernel.Term) -> Array[@kernel.Term] {
  @basics.strip_comb(t).1.to_array()
}

///|
fn normal(proof : @kernel.Thm) -> @kernel.Thm raise {
  @equal.conv_rule(se_beta(), proof)
}

///|
fn Piece::then_(a : Piece, b : Piece) -> Piece raise {
  a.join_with(b, module_ok())
}

///|
fn Piece::join_with(a : Piece, b : Piece, ok : @kernel.Thm) -> Piece raise {
  let raw = @drule.match_mp(thm("sl_seq_g"))(@bool.conj(a.safe, b.safe))
  let app = @simp.pure_rewrite_conv(ths([@lists.thm("APPEND")]))
  let safe = @equal.conv_rule(
    @equal.rator_conv(@equal.rator_conv(@equal.rand_conv(app))),
    raw,
  )
  { safe, term: @logic.term_seq(ok, a.safe, a.term, b.term), }
}

///|
fn Piece::pre(
  f : Piece,
  p : @kernel.Term,
  tac : @tactics.Tactic,
  assuming? : @kernel.Term,
) -> Piece raise {
  let a = parts(@kernel.concl(f.safe))
  let rule = @bool.ispecl(
    @list.List(a[:6].to_owned() + [p] + a[6:].to_owned()),
    thm("sl_pre_g"),
  )
  let term = @bool.ispecl(
    @list.List(
      a[1:4].to_owned() + [a[5], p, a[6], @kernel.rand(@kernel.concl(f.term))],
    ),
    thm("sl_term_pre"),
  )
  let need = @basics.dest_conj(@basics.dest_imp(@kernel.concl(rule)).0).0
  let prove = seq([@tactics.conv_tac(se_beta()), tac, @logic.show_goal("pre")])
  let point = match assuming {
    None => @tactics.prove(need, prove)
    Some(c) =>
      @bool.undisch(
        @tactics.prove(@bool.mk_imp(c, need), seq([@tactics.disch_tac, prove])),
      )
  }
  {
    safe: @bool.mp(rule, @bool.conj(point, f.safe)),
    term: @bool.mp(term, @bool.conj(point, f.term)),
  }
}

///|
fn se_stars() -> Array[@kernel.Thm] {
  ["star_assoc", "star_comm", "star_left_comm"].map(thm)
}

///|
fn scalar_piece(
  name : String,
  body : @kernel.Term,
  from : @kernel.Term,
  ops : Array[@kernel.Term],
  until : @kernel.Term,
  vcs~ : Array[@tactics.Tactic] = [],
  rws~ : Array[@kernel.Thm] = [],
  afters~ : Array[String] = [],
) -> Piece raise {
  let (vars, triple) = @basics.strip_forall(body)
  let a = parts(triple)
  let code = @lists.mk_list(@list.List(ops), @kernel.type_of(tm("Drop")))
  let target = @basics.list_mk_icomb(
    "sl_triple_g",
    @list.List(a[:5].to_owned() + [from, code, until, a[8]]),
  )
  let proof = @logic.sym_prove_term(
    "se_" + name,
    @bool.list_mk_forall(vars, target),
    [],
    vcs,
    rules=["enc_select"] + @logic.step_rules,
    rws=se_stars() + [@class.thm("ETA_AX")] + rws,
    afters~,
    kind="lemma",
  )
  let safe = normal(@bool.specl(vars, proof))
  { safe, term: @logic.term_of_bound(module_ok(), safe), }
}

///|
priv struct Calls {
  specs : Map[String, @kernel.Thm]
  bounds : Map[String, @kernel.Thm]
}

///|
fn Calls::call(
  self : Calls,
  body : @kernel.Term,
  name : String,
  args : Array[String],
  locals : Array[String],
  prefix~ : Array[String] = [],
) -> Piece raise {
  let a = parts(@basics.strip_forall(body).1)
  let spec = @bool.ispecl(@list.List(([inst] + args).map(tm)), self.specs[name])
  let pq = parts(@kernel.concl(spec))
  let index = @kernel.rand(pq[1])
  let vs = tm("(\{values(prefix)} : List[Value])")
  let lc = tm(values(locals))
  let apply = @bool.ispecl(
    @list.List(a[:5].to_owned() + [index, pq[2], pq[3], vs, lc, a[8]]),
    thm("sl_call_g"),
  )
  let bind = args.map(tm) + [vs, lc]
  let term = if self.bounds.get(name) is Some(t) {
    @bool.ispecl(@list.List(bind), t)
  } else {
    @bool.mp(
      @bool.ispecl(
        @list.List(a[1:4].to_owned() + bind),
        thm("se_" + name + "_call_term"),
      ),
      @kernel.assume_rule(tm(native_fact)),
    )
  }
  { safe: normal(@bool.mp(apply, spec)), term: normal(term), }
}

///|
/// Turn a body cost into a cost for an actual Call with an arbitrary
/// operand stack prefix and arbitrary caller locals.
fn Calls::add(
  self : Calls,
  f : Contract,
  safety : @kernel.Thm,
  term : @kernel.Thm,
) -> Unit raise {
  let (vars, _) = @basics.strip_forall(@kernel.concl(safety))
  let safe = @bool.specl(vars, safety)
  let total = @bool.gen(tm("(args : List[Value])"), @logic.total_g(safe, term))
  let table = @kernel.assume_rule(tm(native_fact))
  let rows = @bool.conjuncts_rule(
    @simp.pure_rewrite_rule(ths([thm("se_natives")]))(table),
  ).to_array()
  let vs = tm("(vs0 : List[Value])")
  let lc = tm("(lc0 : List[Value])")
  let spec = @bool.ispecl(
    @list.List(([inst] + f.terms()).map(tm)),
    self.specs[f.name],
  )
  let call = @logic.call_term(
    module_ok(),
    spec,
    rows[f.index],
    total,
    vs,
    lc,
    tm("(\{f.zeros()} : List[Value])"),
    zeros_tac(),
    arity_tac(),
  )
  self.bounds[f.name] = @bool.genl(
    @list.List(vars.to_array()[3:vars.length() - 1].to_owned() + [vs, lc]),
    call,
  )
}

///|
fn Calls::finish(self : Calls, f : Contract, body : Piece) -> @kernel.Thm raise {
  let (vars, goal) = @basics.strip_forall(tm(f.goal()))
  let safe = lemma(
    "se_" + f.name + "_native",
    f.goal(),
    seq([
      gen,
      @simp.pure_rewrite_tac(ths([thm(code(roles[f.index]))])),
      @logic.beta_goal(),
      @tactics.accept_tac(normal(body.safe)),
    ]),
    kind="theorem",
  )
  let t = parts(@kernel.concl(body.term))
  t[3] = parts(goal)[5]
  t[4] = parts(goal)[6]
  let folded = @equal.conv_rule(
    @equal.rator_conv(
      @equal.rand_conv(_ => @equal.sym(thm(code(roles[f.index])))),
    ),
    body.term,
  )
  let word = @basics.list_mk_icomb("sl_term", @list.List(t))
  let exact = @kernel.eq_mp(@equal.sym(se_beta()(word)), normal(folded))
  assert_eq(vars.length(), 4 + f.vars.length())
  self.add(f, safe, exact)
  safe
}

///|
fn Calls::close(self : Calls, module_th : @kernel.Thm) -> Unit raise {
  let table = @kernel.assume_rule(tm(native_fact))
  let ok = @bool.mp(@bool.spec_all(module_th), table)
  for name, call in self.bounds {
    let (vars, _) = @basics.strip_forall(@kernel.concl(call))
    let bound = @bool.prove_hyp(ok, @bool.specl(vars, call))
    let closed = @bool.genl(
      @list.List(mod_args.map(tm) + vars.to_array()),
      @bool.disch(@kernel.concl(table), bound),
    )
    assert_true(@kernel.hyp(closed).is_empty(), msg=name)
    @logic.record("se_" + name + "_call_term", closed, kind="theorem")
  }
}

///|
fn Piece::hide(self : Piece, v : String, tag : String) -> Piece raise {
  let x = tm(v)
  let a = parts(@kernel.concl(self.safe))
  let q = @kernel.mk_abs(x, a[5])
  let rule = @bool.ispecl(
    @list.List(a[:5].to_owned() + [q] + a[6:].to_owned()),
    thm("sl_ex_g"),
  )
  let term = @bool.ispecl(
    @list.List(
      a[1:4].to_owned() + [q, a[6], @kernel.rand(@kernel.concl(self.term))],
    ),
    thm("enc_term_ex_" + tag),
  )
  {
    safe: @bool.mp(@equal.beta_rule(rule), @bool.gen(x, self.safe)),
    term: @bool.mp(@equal.beta_rule(term), @bool.gen(x, self.term)),
  }
}

///|
fn finish_at(body : @kernel.Term) -> Piece raise {
  let a = parts(@basics.strip_forall(body).1)
  let safe = normal(
    @bool.ispecl(@list.List(a[:5].to_owned() + [a[7], a[8]]), thm("sl_nil_g")),
  )
  { safe, term: @logic.term_of_bound(module_ok(), safe), }
}

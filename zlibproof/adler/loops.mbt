// Project a ranked body proof to ordinary safety by existentially
// hiding its rank. The same body, with the rank visible, feeds sl_loop_term.

///|
fn value_var(name : String) -> Term raise {
  @kernel.mk_var(name, elab_type(qty("List[Value]")))
}

///|
priv struct StateVars {
  vs : Term
  lc : Term
  gs : Term
  ms : Term
  h : Term
}

///|
fn state_vars() -> StateVars raise {
  {
    vs: value_var("vs"),
    lc: value_var("lc"),
    gs: value_var("gs"),
    ms: num_var("ms"),
    h: @kernel.mk_var("h", elab_type(qty("(Num) -> Option[Word[8]]"))),
  }
}

///|
fn StateVars::args(self : StateVars) -> Array[Term] {
  [self.vs, self.lc, self.gs, self.ms, self.h]
}

///|
fn StateVars::bind(self : StateVars, body : Term) -> Term raise {
  @basics.list_mk_abs(@list.List(self.args()), body)
}

///|
/// Take the module environment's types from the actual triple signature.
fn module_env() -> Array[Term] raise {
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
fn assertion(name : String) -> Term raise {
  // The first argument after the module environment is the return assertion.
  let (ty, _) = @basics.dest_fun_ty(
    @kernel.type_of(app("sl_triple_g", module_env())),
  )
  @kernel.mk_var(name, ty)
}

///|
fn apply(f : Term, args : Array[Term]) -> Term raise {
  @basics.list_mk_comb(f, @list.List(args))
}

///|
fn adler_rank_safety() -> Unit raise {
  let rp = assertion("rp")
  let env = module_env() + [rp]
  let s = state_vars()
  let r = num_var("r")
  let t = num_var("t")
  let limit = num_var("limit")
  let family = @basics.mk_fun_ty(@kernel.type_of(r), @kernel.type_of(rp))
  let ranked = @kernel.mk_var("ranked", family)
  let smaller = @kernel.mk_var("smaller", family)
  let bs = @kernel.mk_var("bs", elab_type(qty("List[B_e]")))
  let post_var = assertion("q")
  let pre_var = assertion("p")
  let labels = @kernel.mk_var(
    "ls",
    @kernel.mk_type("list", @list.List([@kernel.type_of(rp)])),
  )
  let nil = value_list([])
  let rest = [s.lc, s.gs, s.ms, s.h]
  let at_t = apply(ranked, [t, nil] + rest)
  let inv = @basics.list_mk_abs(@list.List(rest), @bool.mk_exists(t, at_t))
  let none = elab_term(q("(NONE : Option[Valtype])"))
  let loop_rule = @equal.beta_rule(
    at_term("sl_loop_g", env + [none, bs, inv, post_var, labels, nil]),
  )
  let (_, res) = @basics.dest_imp(@kernel.concl(loop_rule))
  let (p, _, post, ls) = @logic.triple_l_terms(res)
  let points = (pred : Term, n : Term) => {
    all(
      s.args(),
      mk_imp(
        apply(pred, s.args()),
        conjs([mk_eq(s.vs, nil), @bool.mk_exists(t, conjs([lt(t, n), at_t]))]),
      ),
    )
  }
  let env_vars = env + [ranked, smaller, bs, post_var, labels, limit, pre_var]
  let ranked_r = @kernel.mk_comb(ranked, r)
  let smaller_r = @kernel.mk_comb(smaller, r)
  let branches = app("CONS", [smaller_r, labels])
  let body = app("sl_triple_g", env + [ranked_r, bs, post_var, branches])
  let loop_op = app("Loop", [app("Tbv", [none]), bs])
  let code = @lists.mk_list(@list.List([loop_op]), @kernel.type_of(loop_op))
  let goal = all(
    env_vars,
    mk_imp(
      conjs([
        all([r], body),
        all([r], points(smaller_r, r)),
        points(pre_var, add(limit, nat(1))),
      ]),
      app("sl_triple_g", env + [pre_var, code, post_var, labels]),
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
    @tactics.exists_tac(s.bind(@bool.mk_exists(r, apply(ranked_r, s.args())))),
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
              solve(@tactics.first_assum(t => @tactics.match_accept_tac(t))),
              seq([
                @tactics.gen_tac,
                @tactics.struct_cases_tac(
                  @bool.spec(num_var("i"), @nums.thm("num_CASES")),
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
  let _ = lemma_term(
    "adler_loop_safe",
    goal,
    seq([
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      conseq(p, post, ls),
      @tactics.first(
        @list.List([
          solve(seq([@tactics.match_mp_tac(loop_rule), lift])),
          seq([rw([@lists.thm("APPEND")]), tac]),
        ]),
      ),
    ]),
  )
}

///|
priv struct Fragment {
  safe : @kernel.Thm
  term : @kernel.Thm
}

///|
fn ok_specs() -> @kernel.Thm raise {
  let n = num_var("n")
  @kernel.assume_rule(all([n], app("specs_ok", [n] + module_env())))
}

///|
fn Fragment::then_(a : Fragment, b : Fragment) -> Fragment raise {
  let rule = @drule.match_mp(thm("sl_seq_g"))(@bool.conj(a.safe, b.safe))
  let app = @simp.pure_rewrite_conv(ths([@lists.thm("APPEND")]))
  let safe = @equal.conv_rule(
    @equal.rator_conv(@equal.rator_conv(@equal.rand_conv(app))),
    rule,
  )
  { safe, term: @logic.term_seq(ok_specs(), a.safe, a.term, b.term), }
}

///|
fn fragment(
  name : String,
  vars : Array[Term],
  rp : Term,
  p : Term,
  ops : Array[@kernel.Term],
  q : Term,
  ls : Array[Term],
  vcs : Array[@tactics.Tactic],
  rules~ : Array[String] = @logic.step_rules,
  rws~ : Array[@kernel.Thm] = [],
) -> Fragment raise {
  let start = @logic.fragment_start()
  defer @logic.fragment_end(name, start)
  let code = @lists.mk_list(@list.List(ops), @kernel.type_of(ops[0]))
  let env = module_env()
  let labels = @lists.mk_list(@list.List(ls), @kernel.type_of(rp))
  let goal = all(env + vars, app("sl_triple_g", env + [rp, p, code, q, labels]))
  let safe = @bool.spec_all(
    @logic.sym_prove_term(name, goal, [], vcs, rules~, rws~, kind="lemma"),
  )
  { safe, term: @logic.term_of_bound(ok_specs(), safe), }
}

///|
fn Fragment::ranked(
  body : Fragment,
  name : String,
  rank : Term,
  bound : Term,
  p : Term,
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
    @bool.ispecl(@list.List(args), thm("adler_loop_safe")),
  )
  let (all, points) = @basics.dest_conj(@basics.dest_imp(@kernel.concl(rule)).0)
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
  guard @basics.aconv(all, @kernel.concl(frozen)) else {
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
    ok_specs(),
    @logic.total_g(body.safe, body.term),
    rank,
    bound,
    p,
    project(dec_th),
    project(enter_th),
  )
  @logic.record(name, @bool.gen_all(safe))
  { safe, term, }
}

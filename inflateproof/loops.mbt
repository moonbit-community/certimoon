// Project a ranked body proof to ordinary safety by existentially
// hiding its rank. The same body, with the rank visible, feeds sl_loop_term.

///|
pub let state_lambda : String = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "

///|
let state_all : String = "∀ vs : List[Value], ∀ lc : List[Value], ∀ gs : List[Value], ∀ ms : Num, ∀ h : \{heap}, "

///|
let family_ty : String = "(Num,List[Value],List[Value],List[Value],Num,\{heap}) -> Bool"

///|
fn rank_safety() -> Unit raise {
  let env = [
    "(G : \{@logic.specs_ty})",
    "(fs : List[Cl])",
    "(tabs : List[(Tab_t,List[V_ref])])",
    "(inst : Inst)",
    "(rp : \{sassn})",
  ]
  let inv = "(lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => ∃ t : Num, (ranked : \{family_ty})(t,NIL,lc,gs,ms,h)"
  let loop_rule = @equal.beta_rule(
    at(
      "sl_loop_g",
      env +
      [
        "(NONE : Option[Valtype])",
        "(bs : List[B_e])",
        inv,
        "(q : \{sassn})",
        "(ls : List[\{sassn}])",
        "(NIL : List[Value])",
      ],
    ),
  )
  let (prem, res) = @basics.dest_imp(@kernel.concl(loop_rule))
  let (head, _, _, labels) = @logic.triple_l_terms(prem)
  let (p, _, post, ls) = @logic.triple_l_terms(res)
  let points = (s : String, n : String) => {
    "(\{state_all}\{s}(vs,lc,gs,ms,h) → vs == NIL && (∃ t : Num, t < \{n} && ranked(t,NIL,lc,gs,ms,h)))"
  }
  let env_vars = "∀ G : \{@logic.specs_ty}, \{module_vars}∀ rp : \{sassn}, ∀ ranked : \{family_ty}, ∀ smaller : \{family_ty}, ∀ bs : List[B_e], ∀ q : \{sassn}, ∀ ls : List[\{sassn}], ∀ limit : Num, ∀ p : \{sassn}, "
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
      tm("\{state_lambda}∃ r : Num, (ranked : \{family_ty})(r,vs,lc,gs,ms,h)"),
    ),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        tac,
        seq([
          @logic.intro_tac(),
          conseq(
            tm("(ranked : \{family_ty})((r : Num))"),
            tm("(q : \{sassn})"),
            tm(
              "CONS((smaller : \{family_ty})((r : Num)),(ls : List[\{sassn}]))",
            ),
          ),
          @tactics.first(
            @list.List([
              solve(rw([@lists.thm("LENGTH")])),
              solve(@tactics.first_assum(t => @tactics.match_accept_tac(t))),
              seq([
                @tactics.gen_tac,
                @tactics.struct_cases_tac(
                  @bool.spec(tm("(i : Num)"), @nums.thm("num_CASES")),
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
  let _ = lemma(
    "zloop_safe",
    env_vars +
    "(∀ r : Num, sl_triple_g(G,fs,tabs,inst,rp,ranked(r),bs,q,CONS(smaller(r),ls))) && (∀ r : Num, \{points("smaller(r)","r")}) && \{points("p","(limit+1)")} → sl_triple_g(G,fs,tabs,inst,rp,p,[Loop(Tbv(NONE),bs)],q,ls)",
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
  ignore(head)
  ignore(labels)
}

///|
pub(all) struct Fragment {
  safe : @kernel.Thm
  term : @kernel.Thm
}

///|
pub fn beta() -> @equal.Conv {
  @equal.try_conv(@equal.redepth_conv(@equal.beta_conv))
}

///|
fn ok_specs() -> @kernel.Thm raise {
  @kernel.assume_rule(
    tm(
      "∀ n : Num, specs_ok(n,(G : \{@logic.specs_ty}),(fs : List[Cl]),(tabs : List[(Tab_t,List[V_ref])]),(inst : Inst))",
    ),
  )
}

///|
pub fn Fragment::then_(a : Fragment, b : Fragment) -> Fragment raise {
  let rule = @drule.match_mp(thm("sl_seq_g"))(@bool.conj(a.safe, b.safe))
  let app = @simp.pure_rewrite_conv(ths([@lists.thm("APPEND")]))
  let safe = @equal.conv_rule(
    @equal.rator_conv(@equal.rator_conv(@equal.rand_conv(app))),
    rule,
  )
  { safe, term: @logic.term_seq(ok_specs(), a.safe, a.term, b.term), }
}

///|
pub fn split_loop(
  code : @kernel.Term,
) -> (Array[@kernel.Term], @kernel.Term, Array[@kernel.Term]) raise {
  let ops = @basics.dest_list(code).to_array()
  for i, op in ops {
    if @logic.head_name(op) == "Loop" {
      return (ops[:i].to_owned(), @kernel.rand(op), ops[i + 1:].to_owned())
    }
  }
  raise Failure("expected a loop")
}

///|
pub fn fragment(
  name : String,
  vars : String,
  rp : String,
  p : String,
  ops : Array[@kernel.Term],
  q : String,
  ls : String,
  vcs : Array[@tactics.Tactic],
  rules~ : Array[String] = @logic.step_rules,
  rws~ : Array[@kernel.Thm] = [],
) -> Fragment raise {
  let start = @logic.fragment_start()
  defer @logic.fragment_end(name, start)
  let code = @lists.mk_list(@list.List(ops), @kernel.type_of(ops[0]))
  // Insert the extracted instructions directly, without printing and reparsing.
  let slot = tm("(fragment_ops : List[B_e])")
  let template = tm(
    "∀ G : \{@logic.specs_ty}, \{module_vars}\{vars}sl_triple_g(G,fs,tabs,inst,\{rp},\{p},(fragment_ops : List[B_e]),\{q},\{ls})",
  )
  let safe = @bool.spec_all(
    @logic.sym_prove_term(
      fragment_name(name),
      @kernel.vsubst(@list.List([(code, slot)]), template),
      [],
      vcs,
      rules~,
      rws~,
      kind="lemma",
    ),
  )
  { safe, term: @logic.term_of_bound(ok_specs(), safe), }
}

///|
pub fn Fragment::ranked(
  body : Fragment,
  name : String,
  variable : String,
  limit : String,
  pre : String,
  dec : @tactics.Tactic,
  init : @tactics.Tactic,
) -> Fragment raise {
  let start = @logic.fragment_start()
  defer @logic.fragment_end(name, start)
  let a = @basics.strip_comb(@kernel.concl(body.safe)).1.to_array()
  let labels = @basics.strip_comb(a[8]).1.to_array()
  let rank = tm("(\{variable} : Num)")
  let bound = tm(limit)
  let p = tm(pre)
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
    @bool.ispecl(@list.List(args), thm("zloop_safe")),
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
  @logic.record(fragment_name(name), @bool.gen_all(safe))
  { safe, term, }
}

///|
/// Expose the (otherwise existential) locals at block entry to the
/// exact-state termination rule. The outer frame remains arbitrary.
fn block_rules() -> Unit raise {
  let env = "∀ G : \{@logic.specs_ty}, \{module_vars}∀ rp : \{sassn}, ∀ p : \{sassn}, ∀ bs : List[B_e], ∀ q : \{sassn}, ∀ ls : List[\{sassn}], "
  let nil = "(NIL : List[Value])"
  let ot = "(NONE : Option[Valtype])"
  let args = [
    "(G : \{@logic.specs_ty})",
    "(fs : List[Cl])",
    "(tabs : List[(Tab_t,List[V_ref])])",
    "(inst : Inst)",
    "(rp : \{sassn})",
  ]
  let p = "(p : \{sassn})"
  let q = "(q : \{sassn})"
  let code = "(bs : List[B_e])"
  let ls = "(ls : List[\{sassn}])"
  let label = "CONS(\{q},\{ls})"
  let needs = (s : String) => "(\{state_all}\{s}(vs,lc,gs,ms,h) → vs == NIL)"
  let block = "[Block(Tbv(NONE),bs)]"
  let rule = at("sl_block_g", args + [ot, code, p, q, q, ls, nil])
  let (pre, _, post, _) = @logic.triple_l_terms(
    @basics.dest_imp(@kernel.concl(rule)).1,
  )
  let _ = lemma(
    "zblock_safe",
    env +
    "\{needs("p")} && \{needs("q")} && sl_triple_g(G,fs,tabs,inst,rp,p,bs,q,CONS(q,ls)) → sl_triple_g(G,fs,tabs,inst,rp,p,\{block},q,ls)",
    seq([
      strip(),
      @tactics.match_mp_tac(thm("sl_conseq_g")),
      @tactics.exists_tac(pre),
      @tactics.exists_tac(post),
      exs([ls]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          solve(
            seq([
              @tactics.match_mp_tac(rule),
              arw([
                thm("tbv_results"),
                @lists.thm("LENGTH_EQ_NIL"),
                @lists.thm("LENGTH"),
              ]),
            ]),
          ),
          seq([rw([@lists.thm("APPEND")]), @meson.asm_meson_tac(ths([]))]),
        ]),
      ),
    ]),
  )
  let exact = "st(NIL,(lc0 : List[Value]),\{p}(NIL,lc0))"
  let term = at(
    "sl_term_block",
    args +
    [
      nil,
      "(lc0 : List[Value])",
      "\{p}(NIL,(lc0 : List[Value]))",
      code,
      ot,
      q,
      label,
      "(b : Num)",
    ],
  )
  let hyps = "(∀ n : Num, specs_ok(n,G,fs,tabs,inst)) && sl_total_g(G,fs,tabs,inst,rp,p,bs,q,CONS(q,ls),b)"
  let entail = seq([exs([p]), arw([thm("st")]), strip(), subst_vars(), arw([])])
  let exact_bound = lemma(
    "zblock_exact",
    env +
    "∀ b : Num, ∀ lc0 : List[Value], \{hyps} → sl_term(fs,tabs,inst,\{exact},\{block},2+b)",
    seq([
      rw([thm("sl_total_g")]),
      strip(),
      @tactics.match_mp_tac(term),
      arw([thm("sl_total_g")]),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([@tactics.match_mp_tac(thm("sl_pre_g")), entail]),
          seq([@tactics.match_mp_tac(thm("sl_term_pre")), entail]),
        ]),
      ),
    ]),
  )
  let exact_bound = specialize(
    exact_bound,
    args + [p, code, q, ls, "(b : Num)", "f_locs((f : Wframe))"],
  )
  let rw_term = [
    thm("sl_term"),
    thm("keep"),
    thm("lift"),
    thm("star"),
    thm("st"),
  ]
  let _ = lemma(
    "zblock_term",
    env +
    "∀ b : Num, \{needs("p")} && \{hyps} → sl_term(fs,tabs,inst,p,\{block},2+b)",
    seq([
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      rw(rw_term),
      strip(),
      have("(vs : List[Value]) == NIL", @meson.asm_meson_tac(ths([]))),
      @logic.subst_only("vs"),
      @tactics.mp_tac(exact_bound),
      arw(rw_term),
      @tactics.disch_then(t => @tactics.match_mp_tac(t)),
      exs(["(fr : \{hprop})"]),
      arw([]),
      exs(["(j : Num)"]),
      arw([]),
      exs(["(h1 : \{heap})", "(h2 : \{heap})"]),
      arw([]),
    ]),
  )
}

///|
pub fn Fragment::block(body : Fragment) -> Fragment raise {
  let a = @basics.strip_comb(@kernel.concl(body.safe)).1.to_array()
  let args = a[:8].to_owned() + [@kernel.rand(a[8])]
  let safe = @bool.ispecl(@list.List(args), thm("zblock_safe"))
  let term = @bool.ispecl(
    @list.List(args + [@kernel.rand(@kernel.concl(body.term))]),
    thm("zblock_term"),
  )
  let (p, rest) = @basics.dest_conj(@basics.dest_imp(@kernel.concl(safe)).0)
  let q = @basics.dest_conj(rest).0
  let empty = (x : @kernel.Term) => {
    @tactics.prove(x, seq([@logic.beta_goal(), strip(), arw([])]))
  }
  let ep = empty(p)
  {
    safe: @bool.mp(safe, @bool.conj(ep, @bool.conj(empty(q), body.safe))),
    term: @bool.mp(
      term,
      @bool.conj(
        ep,
        @bool.conj(ok_specs(), @logic.total_g(body.safe, body.term)),
      ),
    ),
  }
}

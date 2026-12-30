// Project a ranked body proof to ordinary safety by existentially
// hiding its rank. The same body, with the rank visible, feeds sl_loop_term.

///|
let state_lambda : String = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "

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
    "crc_loop_safe",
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
  // Generic block wrapper for safety + termination when pre and post/break have vs == NIL.
  let bvars = "∀ G : \{@logic.specs_ty}, \{module_vars}∀ rp : \{sassn}, ∀ p : \{sassn}, ∀ bs : List[B_e], ∀ q : \{sassn}, ∀ ls : List[\{sassn}], "
  let nil_only = (s : String) => "(\{state_all}\{s}(vs,lc,gs,ms,h) → vs == NIL)"
  let p_var = "(p : \{sassn})"
  let q_var = "(q : \{sassn})"
  let bs_var = "(bs : List[B_e])"
  let ls_var = "(ls : List[\{sassn}])"
  let ot = "(NONE : Option[Valtype])"
  let nil_v = "(NIL : List[Value])"
  let block_code = "[Block(Tbv(NONE),bs)]"
  let rule = at("sl_block_g", env + [ot, bs_var, p_var, q_var, q_var, ls_var, nil_v])
  let (b_pre, _, b_post, _) = @logic.triple_l_terms(@basics.dest_imp(@kernel.concl(rule)).1)
  let _ = lemma(
    "crc_block_safe",
    bvars +
    "\{nil_only("p")} && \{nil_only("q")} && sl_triple_g(G,fs,tabs,inst,rp,p,bs,q,CONS(q,ls)) → sl_triple_g(G,fs,tabs,inst,rp,p,\{block_code},q,ls)",
    seq([
      strip(),
      @tactics.match_mp_tac(thm("sl_conseq_g")),
      @tactics.exists_tac(b_pre),
      @tactics.exists_tac(b_post),
      exs([ls_var]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          solve(
            seq([
              @tactics.match_mp_tac(rule),
              arw([thm("tbv_results"), @lists.thm("LENGTH_EQ_NIL"), @lists.thm("LENGTH")]),
            ]),
          ),
          seq([rw([@lists.thm("APPEND")]), @meson.asm_meson_tac(ths([]))]),
        ]),
      ),
    ]),
  )
  let exact = "st(NIL,(lc0 : List[Value]),\{p_var}(NIL,lc0))"
  let bterm = at(
    "sl_term_block",
    env + [
      nil_v,
      "(lc0 : List[Value])",
      "\{p_var}(NIL,(lc0 : List[Value]))",
      bs_var,
      ot,
      q_var,
      "CONS(\{q_var},\{ls_var})",
      "(b : Num)",
    ],
  )
  let hyps = "(∀ n : Num, specs_ok(n,G,fs,tabs,inst)) && sl_total_g(G,fs,tabs,inst,rp,p,bs,q,CONS(q,ls),b)"
  let entail = seq([exs([p_var]), arw([thm("st")]), strip(), subst_vars(), arw([])])
  let exact_bound = lemma(
    "crc_block_exact",
    bvars +
    "∀ b : Num, ∀ lc0 : List[Value], \{hyps} → sl_term(fs,tabs,inst,\{exact},\{block_code},2+b)",
    seq([
      rw([thm("sl_total_g")]),
      strip(),
      @tactics.match_mp_tac(bterm),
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
  let exact_bound = @bool.ispecl(
    @list.List((env + [p_var, bs_var, q_var, ls_var, "(b : Num)", "f_locs((f : Wframe))"]).map(tm)),
    exact_bound,
  )
  let rw_term = [thm("sl_term"), thm("keep"), thm("lift"), thm("star"), thm("st")]
  let _ = lemma(
    "crc_block_term",
    bvars +
    "∀ b : Num, \{nil_only("p")} && \{hyps} → sl_term(fs,tabs,inst,p,\{block_code},2+b)",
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
  // Guarded if-without-else wrapper (same pattern as inflateproof/branch.mbt).
  let branch_pre = state_lambda +
    "∃ flag : Word[32], vs == \{values(["flag"])} && (if flag == word(0) { \{q_var}(NIL,lc,gs,ms,h) } else { \{p_var}(NIL,lc,gs,ms,h) })"
  let reg = region(
    "(h : \{heap}) => if (flag : Word[32]) == word(0) { \{q_var}(NIL,(l : List[Value]),gs,ms,h) } else { \{p_var}(NIL,l,gs,ms,h) }",
  )
  let if_args = [
    nil_v, "(l : List[Value])", reg, "(flag : Word[32])", "Tbv(NONE)",
    bs_var, "(NIL : List[B_e])",
  ]
  let basic = [@lists.thm("APPEND"), thm("st")]
  let if_op = "[If(Tbv(NONE),bs,NIL)]"
  let skip_code = "[Block(Tbv(NONE),NIL)]"
  let safe_str = (a : String, code : String) => "sl_triple_g(G,fs,tabs,inst,rp,\{a},\{code},q,ls)"
  let term_str = (a : String, code : String, cost : String) => "sl_term(fs,tabs,inst,\{a},\{code},\{cost})"
  let sub = (name : String) => {
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List(
        [p_var, q_var].map(s => {
          seq([
            @tactics.disch_tac,
            @tactics.match_mp_tac(thm(name)),
            exs([s]),
            @tactics.conj_tac,
            arw(basic),
            strip(),
            subst_vars(),
            arw([]),
          ])
        }),
      ),
    )
  }
  let if_exact = "st(\{values(["flag"])},l,\{reg})"
  let if_facts = "\{term_str("p", block_code, "2+b")} && \{term_str("q", skip_code, "2+0")}"
  let if_safe_rule = @simp.rewrite_rule(ths([@lists.thm("APPEND")]))(
    at("sl_if_st_g", env + if_args + [q_var, ls_var]),
  )
  let _ = lemma(
    "crc_branch_safe",
    bvars + "\{safe_str("p", block_code)} && \{safe_str("q", skip_code)} → \{safe_str(branch_pre, if_op)}",
    seq([
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      @tactics.match_mp_tac(thm("sl_pre_g")),
      exs([
        state_lambda +
        "∃ flag : Word[32], ∃ l : List[Value], \{if_exact}(vs,lc,gs,ms,h)",
      ]),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([rw(basic), strip(), exs(["(flag : Word[32])", "(lc : List[Value])"]), arw([])]),
          seq([
            @logic.intro_tac(),
            @logic.intro_tac(),
            rw([@class.thm("ETA_AX")]),
            @tactics.match_mp_tac(if_safe_rule),
            sub("sl_pre_g"),
          ]),
        ]),
      ),
    ]),
  )
  let if_term_rule = @simp.rewrite_rule(
    ths([
      @lists.thm("APPEND"),
      @tactics.prove(
        tm("∀ n : Num, MAX(n,0) == n"),
        seq([rw([@arith.thm("MAX")]), gen(), @class.cond_cases_tac, @int.asm_arith_tac]),
      ),
    ]),
  )(at("sl_term_if", env[1:4].to_owned() + if_args + ["(b : Num)", "0"]))
  let if_each = lemma(
    "crc_branch_exact",
    bvars + "∀ b : Num, ∀ flag : Word[32], ∀ l : List[Value], \{if_facts} → \{term_str(if_exact, if_op, "3+b")}",
    seq([
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      @tactics.match_mp_tac(if_term_rule),
      sub("sl_term_pre"),
    ]),
  )
  let if_exact_term = @bool.ispecl(
    @list.List((env + [p_var, bs_var, q_var, ls_var, "(b : Num)", "(flag : Word[32])", "f_locs((f : Wframe))"]).map(tm)),
    if_each,
  )
  let _ = lemma(
    "crc_term_mono",
    module_vars +
    "∀ p : \{sassn}, ∀ ops : List[B_e], ∀ i : Num, ∀ j : Num, i <= j → sl_term(fs,tabs,inst,p,ops,i) → sl_term(fs,tabs,inst,p,ops,j)",
    seq([
      rw([thm("sl_term")]),
      strip(),
      @tactics.match_mp_tac(thm("bounded_mono")),
      exs(["(i : Num)"]),
      arw([]),
      @tactics.first_assum(@tactics.match_mp_tac),
      exs(["(fr : \{hprop})"]),
      arw([]),
    ]),
  )
  let _ = lemma(
    "crc_div4096_mono",
    "∀ a : Num, ∀ b : Num, a <= b → DIV(a,4096) <= DIV(b,4096)",
    seq([
      strip(),
      @tactics.mp_tac(@bool.ispecl(@list.List([tm("(a : Num)"), tm("4096")]), @arith.thm("DIVISION"))),
      @tactics.mp_tac(@bool.ispecl(@list.List([tm("(b : Num)"), tm("4096")]), @arith.thm("DIVISION"))),
      rw([arith("!(4096 == 0)")]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "crc_div4096_step",
    "∀ a : Num, 4096 <= a → DIV(a - 4096, 4096) < DIV(a, 4096)",
    seq([
      strip(),
      @tactics.mp_tac(@bool.ispecl(@list.List([tm("(a : Num) - 4096"), tm("4096")]), @arith.thm("DIVISION"))),
      @tactics.mp_tac(@bool.ispecl(@list.List([tm("(a : Num)"), tm("4096")]), @arith.thm("DIVISION"))),
      rw([arith("!(4096 == 0)")]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "crc_div4096_bound",
    "∀ a : Num, (DIV(a,4096) + 1) * 39249 <= 39249 + 10 * a",
    seq([
      gen(),
      @tactics.mp_tac(@bool.ispecl(@list.List([tm("(a : Num)"), tm("4096")]), @arith.thm("DIVISION"))),
      rw([arith("!(4096 == 0)")]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "crc_branch_term",
    bvars + "∀ b : Num, \{if_facts} → \{term_str(branch_pre, if_op, "3+b")}",
    seq([
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      rw(rw_term),
      strip(),
      @logic.subst_only("vs"),
      @tactics.mp_tac(if_exact_term),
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
priv struct Fragment {
  safe : @kernel.Thm
  term : @kernel.Thm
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
  vars : String,
  rp : String,
  p : String,
  ops : Array[@kernel.Term],
  q : String,
  ls : String,
  vcs : Array[@tactics.Tactic],
  rules~ : Array[String] = @logic.step_rules,
  chunks~ : Array[@kernel.Thm] = [],
  rws~ : Array[@kernel.Thm] = [],
) -> Fragment raise {
  let start = @logic.fragment_start()
  defer @logic.fragment_end(name, start)
  let code = @term_syntax.print_term(
    @lists.mk_list(@list.List(ops), @kernel.type_of(ops[0])),
  )
  let safe = @bool.spec_all(
    sym_prove(
      name,
      "∀ G : \{@logic.specs_ty}, \{module_vars}\{vars}sl_triple_g(G,fs,tabs,inst,\{rp},\{p},\{code},\{q},\{ls})",
      [],
      vcs,
      rules~,
      chunks~,
      rws~,
      kind="lemma",
    ),
  )
  { safe, term: @logic.term_of_bound(ok_specs(), safe), }
}

///|
fn Fragment::ranked(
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
    @bool.ispecl(@list.List(args), thm("crc_loop_safe")),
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

///|
fn Fragment::block(self : Fragment) -> Fragment raise {
  let a = @basics.strip_comb(@kernel.concl(self.safe)).1.to_array()
  let args = a[:8].to_owned() + [@kernel.rand(a[8])]
  let safe_rule = @bool.ispecl(@list.List(args), thm("crc_block_safe"))
  let term_rule = @bool.ispecl(
    @list.List(args + [@kernel.rand(@kernel.concl(self.term))]),
    thm("crc_block_term"),
  )
  let (p, rest) = @basics.dest_conj(@basics.dest_imp(@kernel.concl(safe_rule)).0)
  let q = @basics.dest_conj(rest).0
  let empty = (x : @kernel.Term) => {
    @tactics.prove(x, seq([@logic.beta_goal(), strip(), arw([])]))
  }
  let ep = empty(p)
  let safe = @bool.mp(safe_rule, @bool.conj(ep, @bool.conj(empty(q), self.safe)))
  let term = @bool.mp(
    term_rule,
    @bool.conj(ep, @bool.conj(ok_specs(), @logic.total_g(self.safe, self.term))),
  )
  { safe, term, }
}

///|
fn Fragment::guarded(self : Fragment) -> Fragment raise {
  let a = @basics.strip_comb(@kernel.concl(self.safe)).1.to_array()
  let args = a[:8].to_owned() + [@kernel.rand(a[8])]
  let nil = @bool.ispecl(
    @list.List(a[:5].to_owned() + [a[7], a[8]]),
    thm("sl_nil_g"),
  )
  let no = Fragment::{ safe: nil, term: @logic.term_of_bound(ok_specs(), nil), }.block()
  let yes = self.block()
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

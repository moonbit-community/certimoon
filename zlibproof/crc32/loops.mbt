// Project a ranked body proof to ordinary safety by existentially
// hiding its rank. The same body, with the rank visible, feeds sl_loop_term.

///|
let module_vars : String = "∀ fs : List[Cl], ∀ tabs : List[(Tab_t,List[V_ref])], ∀ inst : Inst, "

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

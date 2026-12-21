// The optimizer lowers a conditional skip to an if with an empty else.
// Lift both block proofs to the same conditional assertion. The condition
// is still on the operand stack at this cut.

///|
fn branch_pre(p : String, q : String) -> String {
  state_lambda +
  "∃ flag : Word[32], vs == \{values(["flag"])} && (if flag == word(0) { (\{q})(NIL,lc,gs,ms,h) } else { (\{p})(NIL,lc,gs,ms,h) })"
}

///|
fn guarded_pre(p : String, q : String) -> String {
  let nil = (s : String) => {
    s
    .strip_prefix(state_lambda)
    .unwrap()
    .to_owned()
    .replace_all(old="vs == NIL", new="(NIL : List[Value]) == NIL")
  }
  state_lambda +
  "∃ flag : Word[32], vs == \{values(["flag"])} && (if flag == word(0) { \{nil(q)} } else { \{nil(p)} })"
}

///|
fn branch_rules() -> Unit raise {
  let env = "∀ G : \{@logic.specs_ty}, \{module_vars}∀ rp : \{sassn}, ∀ p : \{sassn}, ∀ bs : List[B_e], ∀ q : \{sassn}, ∀ ls : List[\{sassn}], "
  let es = [
    "(G : \{@logic.specs_ty})",
    "(fs : List[Cl])",
    "(tabs : List[(Tab_t,List[V_ref])])",
    "(inst : Inst)",
    "(rp : \{sassn})",
  ]
  let p = "(p : \{sassn})"
  let q = "(q : \{sassn})"
  let ls = "(ls : List[\{sassn}])"
  let pre = branch_pre(p, q)
  let reg = region(
    "(h : \{heap}) => if (flag : Word[32]) == word(0) { \{q}(NIL,(l : List[Value]),gs,ms,h) } else { \{p}(NIL,l,gs,ms,h) }",
  )
  let args = [
    "(NIL : List[Value])", "(l : List[Value])", reg, "(flag : Word[32])", "Tbv(NONE)",
    "(bs : List[B_e])", "(NIL : List[B_e])",
  ]
  let basic = [@lists.thm("APPEND"), thm("st")]
  let op = "[If(Tbv(NONE),bs,NIL)]"
  let arm = "[Block(Tbv(NONE),bs)]"
  let skip = "[Block(Tbv(NONE),NIL)]"
  let safe = (a : String, code : String) => {
    "sl_triple_g(G,fs,tabs,inst,rp,\{a},\{code},q,ls)"
  }
  let term = (a : String, code : String, cost : String) => {
    "sl_term(fs,tabs,inst,\{a},\{code},\{cost})"
  }
  let sub = (name : String) => {
    seq([
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List(
          [p, q].map(s => {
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
      ),
    ])
  }
  let exact = "st(\{values(["flag"])},l,\{reg})"
  let has = "∀ flag : Word[32], ∀ l : List[Value], "
  let facts = "\{term("p",arm,"2+b")} && \{term("q",skip,"2+0")}"
  let safe_rule = @simp.rewrite_rule(ths([@lists.thm("APPEND")]))(
    at("sl_if_st_g", es + args + [q, ls]),
  )
  let _ = lemma(
    "zbranch_safe",
    env + "\{safe("p",arm)} && \{safe("q",skip)} → \{safe(pre,op)}",
    seq([
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      @tactics.match_mp_tac(thm("sl_pre_g")),
      exs([
        state_lambda +
        "∃ flag : Word[32], ∃ l : List[Value], \{exact}(vs,lc,gs,ms,h)",
      ]),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            rw(basic),
            strip(),
            exs(["(flag : Word[32])", "(lc : List[Value])"]),
            arw([]),
          ]),
          seq([
            @logic.intro_tac(),
            @logic.intro_tac(),
            rw([@class.thm("ETA_AX")]),
            @tactics.match_mp_tac(safe_rule),
            sub("sl_pre_g"),
          ]),
        ]),
      ),
    ]),
  )
  let term_rule = @simp.rewrite_rule(
    ths([
      @lists.thm("APPEND"),
      @tactics.prove(
        tm("∀ n : Num, MAX(n,0) == n"),
        seq([
          rw([@arith.thm("MAX")]),
          gen(),
          @class.cond_cases_tac,
          @int.asm_arith_tac,
        ]),
      ),
    ]),
  )(at("sl_term_if", es[1:4].to_owned() + args + ["(b : Num)", "0"]))
  let each = lemma(
    "zbranch_exact",
    env + "∀ b : Num, \{has}\{facts} → \{term(exact,op,"3+b")}",
    seq([
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      @tactics.match_mp_tac(term_rule),
      sub("sl_term_pre"),
    ]),
  )
  let exact_term = specialize(
    each,
    es +
    [
      p, "(bs : List[B_e])", q, ls, "(b : Num)", "(flag : Word[32])", "f_locs((f : Wframe))",
    ],
  )
  let unfold = ["sl_term", "keep", "lift", "star", "st"].map(thm)
  let _ = lemma(
    "zbranch_term",
    env + "∀ b : Num, \{facts} → \{term(pre,op,"3+b")}",
    seq([
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      rw(unfold),
      strip(),
      @logic.subst_only("vs"),
      @tactics.mp_tac(exact_term),
      arw(unfold),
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
fn Fragment::guarded(body : Fragment) -> Fragment raise {
  let a = @basics.strip_comb(@kernel.concl(body.safe)).1.to_array()
  let args = a[:8].to_owned() + [@kernel.rand(a[8])]
  let nil = @bool.ispecl(
    @list.List(a[:5].to_owned() + [a[7], a[8]]),
    thm("sl_nil_g"),
  )
  let no = Fragment::{ safe: nil, term: @logic.term_of_bound(ok_specs(), nil), }.block()
  let yes = body.block()
  let safe = @bool.ispecl(@list.List(args), thm("zbranch_safe"))
  let term = @bool.ispecl(
    @list.List(args + [@kernel.rand(@kernel.concl(body.term))]),
    thm("zbranch_term"),
  )
  let norm = (t : @kernel.Thm) => @equal.conv_rule(beta(), t)
  {
    safe: norm(@bool.mp(safe, @bool.conj(yes.safe, no.safe))),
    term: norm(@bool.mp(term, @bool.conj(yes.term, no.term))),
  }
}

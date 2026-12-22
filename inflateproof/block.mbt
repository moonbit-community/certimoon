///|
fn term_pre(
  term : @kernel.Thm,
  p : @kernel.Term,
  tac : @tactics.Tactic,
) -> @kernel.Thm raise {
  let args = @basics.strip_comb(@kernel.concl(term)).1.to_array()
  let rule = @bool.ispecl(
    @list.List(args[:4].to_owned() + [p] + args[4:].to_owned()),
    thm("sl_term_pre"),
  )
  let hyp = @basics.dest_conj(@basics.dest_imp(@kernel.concl(rule)).0).0
  @bool.mp(
    rule,
    @bool.conj(
      @tactics.prove(hyp, seq([tac, @logic.show_goal("term_pre")])),
      term,
    ),
  )
}

///|
pub fn prove_raw(code : @kernel.Term, framed~ : Bool) -> Fragment raise {
  active_leaf.val = Some({code,framed})
  defer { active_leaf.val = None }
  let inner = member_header().then_(member_loop()).then_(member_trailer())
  let f = raw_spec(framed)
  let q = tm(member_q())
  let nil = tm("(NIL : List[Value])")
  let ot = tm("SOME(T_num(T_i32))")
  let a = @basics.strip_comb(@kernel.concl(inner.safe)).1.to_array()
  let ls = tm("[\{member_q()}]")
  let block = @bool.ispecl(
    @list.List(a[:5].to_owned() + [ot, a[6], a[5], q, q, ls, nil]),
    thm("sl_block_g"),
  )
  let arity = @basics.dest_conj(@basics.dest_imp(@kernel.concl(block)).0).0
  let size = @tactics.prove(
    arity,
    seq([
      @logic.beta_goal(),
      strip(),
      arw([thm("tbv_results"), @lists.thm("LENGTH")]),
      @logic.show_goal("size"),
    ]),
  )
  let raw = @bool.mp(block, @bool.conj(size, inner.safe))
  let (p, block_code, post, _) = @logic.triple_l_terms(@kernel.concl(raw))
  let entry = body_pre("(\{f.pre})", "(args : List[Value])", f.zeros())
  let pre = tm(if framed { member_pre() } else { entry })
  let goal = @basics.list_mk_icomb(
    "sl_triple_g",
    @list.List(a[:5].to_owned() + [pre, block_code, q, ls]),
  )
  let ent = seq([
    rw([thm("st"), @lists.thm("APPEND")]),
    strip(),
    subst_vars(),
    arw([@lists.thm("APPEND")]),
    @int.asm_arith_tac,
  ])
  let safe = @tactics.prove(
    goal,
    seq([
      @tactics.match_mp_tac(thm("sl_conseq_g")),
      @tactics.exists_tac(p),
      @tactics.exists_tac(post),
      @tactics.exists_tac(ls),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(@list.List([@tactics.accept_tac(raw), ent])),
      @logic.show_goal("block"),
    ]),
  )
  let r = region("(h : \{heap}) => ((zfact : Bool) && \{limits} && \{raw_setup(framed)}) && \{memory(original,frame)}(h)")
  let st = tm("st(NIL,\{initial_locals()},\{r})")
  let lift = @bool.ispecl(
    @list.List(a[:6].to_owned() + [st] + a[6:].to_owned()),
    thm("sl_pre_g"),
  )
  let imp = @basics.dest_conj(@basics.dest_imp(@kernel.concl(lift)).0).0
  let s = @bool.mp(
    lift,
    @bool.conj(
      @tactics.prove(imp, seq([ent, @logic.show_goal("imp")])),
      inner.safe,
    ),
  )
  let wrapped = @logic.block_term(
    ok_specs(),
    @logic.total_g(s, term_pre(inner.term, st, ent)),
    nil,
    ot,
  )
  let block : Fragment = { safe, term: term_pre(wrapped, pre, ent), }
  if !framed { return block }
  let ops = @basics.dest_list(member_code()).to_array()
  let init = fragment("zraw_origin",raw_vars+"∀ args : List[Value], ",member_q(),
    entry,ops[:ops.length()-1].to_owned(),member_pre(),"[\{member_q()}]",[])
  init.then_(block)
}

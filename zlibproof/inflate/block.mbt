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
pub fn prove_raw(code : @kernel.Term, framed~ : Bool, ranged~ : Bool = false) -> Fragment raise {
  active_leaf.val = Some({code,framed,ranged,source:false})
  defer { active_leaf.val = None }
  let inner = member_header().then_(member_loop()).then_(member_trailer())
  let f = if ranged { range_spec() } else { raw_spec(framed) }
  let r = region("(h : \{heap}) => ((zfact : Bool) && \{limits} && \{raw_setup(framed)}) && \{memory(original,seed_frame)}(h)")
  result_block(inner,f,member_q(),initial_locals(),r)
}

///|
fn prove_source_raw_inner(code : @kernel.Term) -> Fragment raise {
  active_leaf.val = Some({ code, framed: true, ranged: false, source: true })
  defer { active_leaf.val = None }
  member_header().then_(member_loop()).then_(member_trailer())
}

///|
/// Lift an extracted i32 result block, including its early branches,
/// from the exact initialized locals to the native body contract.
pub fn result_block(
  inner : Fragment,
  f : FunctionSpec,
  postcondition : String,
  locals : String,
  assertion : String,
) -> Fragment raise {
  let q = tm(postcondition)
  let nil = tm("(NIL : List[Value])")
  let ot = tm("SOME(T_num(T_i32))")
  let a = @basics.strip_comb(@kernel.concl(inner.safe)).1.to_array()
  let ls = tm("[\{postcondition}]")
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
  let pre = tm(entry)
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
  let st = tm("st(NIL,\{locals},\{assertion})")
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
  block
}

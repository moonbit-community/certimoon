// An arm is checked at an arbitrary label stack. Specialize the label
// for the synthetic Block introduced by Wasm If only after composing it.

///|
fn arbitrary_labels(body : @kernel.Term) -> @kernel.Term raise {
  let (vars, goal) = @basics.strip_forall(body)
  let labels = tm("(labs : List[" + @logic.sassn + "])")
  @bool.list_mk_forall(
    vars,
    @bool.mk_forall(labels, @kernel.mk_comb(@kernel.rator(goal), labels)),
  )
}

///|
fn Piece::post_under(
  self : Piece,
  target : @kernel.Term,
  condition : @kernel.Term,
  tac : @tactics.Tactic,
  hyp : @kernel.Term,
) -> Piece raise {
  let a = parts(@kernel.concl(self.safe))
  let args = a[:6].to_owned() + [a[5], a[6], a[7], target, a[8], a[8]]
  let rule = @bool.ispecl(@list.List(args), thm("sl_conseq_g"))
  let need = @basics.dest_imp(@kernel.concl(rule)).0
  let proof = @tactics.prove(
    @bool.mk_imp(hyp, @bool.mk_imp(condition, need)),
    seq([
      @tactics.disch_tac,
      @tactics.disch_tac,
      @tactics.thenl(@tactics.conj_tac, @list.List([rw([]), @tactics.all_tac])),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([@tactics.accept_tac(self.safe), @tactics.all_tac]),
      ),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([@tactics.conv_tac(sd_beta()), tac]),
          seq([rw([]), strip, arw([])]),
        ]),
      ),
    ]),
  )
  let guarded = if @basics.aconv(hyp, tm("true")) {
    @bool.mp(proof, @class.taut(hyp))
  } else {
    @bool.undisch(proof)
  }
  { safe: @bool.mp(rule, @bool.undisch(guarded)), term: self.term, }
}

///|
fn Piece::block(
  self : Piece,
  ty : @kernel.Term,
  saved? : (@kernel.Term, @kernel.Term),
) -> Piece raise {
  let a = parts(@kernel.concl(self.safe))
  let stack = parts(a[5])
  let post = match saved {
    None => a[7]
    Some((vs, q)) => {
      stack[0] = vs
      q
    }
  }
  // A jump to the enclosing loop also needs access to the label
  // below this block. Keep that tail fixed while checking the arm.
  let open_stack = @kernel.is_var(a[8])
  let outer = if open_stack { a[8] } else { parts(a[8])[1] }
  let rule = @bool.ispecl(
    @list.List(a[:5].to_owned() + stack + [ty, a[6], post, outer]),
    thm("sl_block_st_g"),
  )
  let app = @simp.pure_rewrite_rule(
    ths([@lists.thm("APPEND")] + [@class.thm("ETA_AX")]),
  )
  let normalized = app(normal(rule))
  let label = @kernel.rand(@basics.dest_imp(@kernel.concl(normalized)).0)
  let bind = if open_stack {
    (label, a[8])
  } else {
    (parts(label)[0], parts(a[8])[0])
  }
  let supplied = if @basics.aconv(bind.0, bind.1) {
    app(normal(self.safe))
  } else {
    app(normal(@kernel.inst_rule(@list.List([bind]), self.safe)))
  }
  let safe = @bool.mp(normalized, supplied)
  let term = @logic.block_term(
    module_ok(),
    @logic.total_g(self.safe, self.term),
    stack[0],
    ty,
  )
  { safe, term, }
}

///|
fn branch(
  op : @kernel.Term,
  c : String,
  yes : Piece,
  no : Piece,
  post : @kernel.Term,
  hyp? : @kernel.Term,
  prefix~ : Array[String] = [],
) -> Piece raise {
  let h = match hyp {
    Some(t) => t
    None => tm("true")
  }
  let test_ = word(c)
  let pos = tm("!(\{test_} == word(0))")
  let neg = tm("\{test_} == word(0)")
  let op_args = parts(op)
  let ty = @kernel.rand(op_args[0])
  // Wasm evaluates each arm on an empty stack. The enclosing block
  // restores the saved operands below the result of that arm.
  let arm = (piece : Piece, test_ : @kernel.Term) => {
    if prefix.is_empty() {
      piece.post_under(post, test_, arw([thm("st")]), h).block(ty)
    } else {
      let vs = tm(values(prefix))
      let lift = tm(
        "(q : \{@logic.sassn}) => (v : List[Value]) => (l : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => q(APPEND(\{values(prefix)},v),l,gs,ms,h)",
      )
      let goal = @equal.rhs(
        @kernel.concl(sd_beta()(@kernel.mk_comb(lift, post))),
      )
      piece
      .post_under(
        goal,
        test_,
        seq([arw([thm("st")]), strip, arw([@lists.thm("APPEND")])]),
        h,
      )
      .block(ty, saved=(vs, post))
    }
  }
  let y = arm(yes, pos)
  let n = arm(no, neg)
  let a = parts(@kernel.concl(y.safe))
  let args = a[:5].to_owned() +
    parts(a[5]) +
    [tm(test_)] +
    op_args +
    [a[7], a[8]]
  let cond = @bool.ispecl(@list.List(args), thm("sl_if_st_g"))
  let safe = @bool.mp(
    cond,
    @bool.conj(@bool.disch(pos, y.safe), @bool.disch(neg, n.safe)),
  )
  let term = @logic.if_term(@bool.disch(pos, y.term), @bool.disch(neg, n.term))
  let reduce = @simp.pure_rewrite_rule(ths([@lists.thm("APPEND")]))
  { safe: reduce(safe), term: reduce(term), }
}

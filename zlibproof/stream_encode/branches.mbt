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
) -> Piece raise {
  let a = parts(@kernel.concl(self.safe))
  let args = a[:6].to_owned() + [a[5], a[6], a[7], target, a[8], a[8]]
  let rule = @bool.ispecl(@list.List(args), thm("sl_conseq_g"))
  let need = @basics.dest_imp(@kernel.concl(rule)).0
  let proof = @tactics.prove(
    @bool.mk_imp(condition, need),
    seq([
      @tactics.disch_tac,
      @tactics.thenl(@tactics.conj_tac, @list.List([rw([]), @tactics.all_tac])),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([@tactics.accept_tac(self.safe), @tactics.all_tac]),
      ),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([@tactics.conv_tac(se_beta()), tac]),
          seq([rw([]), strip, arw([])]),
        ]),
      ),
      @logic.show_goal("branch result"),
    ]),
  )
  { safe: @bool.mp(rule, @bool.undisch(proof)), term: self.term, }
}

///|
fn Piece::block(self : Piece, ty : @kernel.Term) -> Piece raise {
  let a = parts(@kernel.concl(self.safe))
  let stack = parts(a[5])
  // A jump to the enclosing loop also needs access to the label
  // below this block. Keep that tail fixed while checking the arm.
  let open_stack = @kernel.is_var(a[8])
  let outer = if open_stack { a[8] } else { parts(a[8])[1] }
  let rule = @bool.ispecl(
    @list.List(a[:5].to_owned() + stack + [ty, a[6], a[7], outer]),
    thm("sl_block_st_g"),
  )
  let app = @simp.pure_rewrite_rule(
    ths([@lists.thm("APPEND"), @class.thm("ETA_AX")]),
  )
  let normalized = app(normal(rule))
  let label = @kernel.rand(@basics.dest_imp(@kernel.concl(normalized)).0)
  let bind = if open_stack {
    (label, a[8])
  } else {
    (parts(label)[0], parts(a[8])[0])
  }
  let supplied = app(normal(@kernel.inst_rule(@list.List([bind]), self.safe)))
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
) -> Piece raise {
  let test_ = word(c)
  let pos = tm("!(\{test_} == word(0))")
  let neg = tm("\{test_} == word(0)")
  let op_args = parts(op)
  let ty = @kernel.rand(op_args[0])
  let y = yes.post_under(post, pos, arw([thm("st")])).block(ty)
  let n = no.post_under(post, neg, arw([thm("st")])).block(ty)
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

///|
/// The other branch can contain calls. Its precondition contradicts the
/// known guard, so it costs zero steps and needs no callee assumptions.
fn Piece::only(
  self : Piece,
  op : @kernel.Term,
  test_ : String,
  take : Bool,
  contra? : @tactics.Tactic,
) -> Piece raise {
  let pos = tm("!(\{word(test_)} == word(0))")
  let neg = tm("\{word(test_)} == word(0)")
  let op_args = parts(op)
  let ty = @kernel.rand(op_args[0])
  let target = if take { neg } else { pos }
  let other = @basics.dest_list(op_args[if take { 2 } else { 1 }]).to_array()
  let dead = impossible(parts(@kernel.concl(self.safe)), other)
  let default_contra = seq([
    @tactics.rule_assum_tac(
      @simp.rewrite_rule(
        ths([
          @wasm.thm("wasm_bool"),
          @words.thm("WORD_OR_EQ_0"),
          @words.thm("WORD_OR_0"),
        ]),
      ),
    ),
    @tactics.rule_assum_tac(t => @equal.conv_rule(@words.word_reduce_conv, t)),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([]))),
    arw([thm("st")]),
    strip,
    @tactics.first_assum(t => @tactics.contr_tac(t)),
  ])
  let skip = dead.pre(
    self.entry(),
    contra.unwrap_or(default_contra),
    assuming=target,
  )
  let y = (if take { self } else { skip }).block(ty)
  let n = (if take { skip } else { self }).block(ty)
  let a = parts(@kernel.concl(y.safe))
  let args = a[:5].to_owned() +
    parts(a[5]) +
    [tm(word(test_))] +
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

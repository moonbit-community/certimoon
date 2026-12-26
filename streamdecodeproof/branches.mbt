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
fn sd_with_lab(body : @kernel.Term, head : @kernel.Term) -> @kernel.Term raise {
  let (vars, goal) = @basics.strip_forall(body)
  let a = parts(goal)
  a[8] = @basics.list_mk_icomb("CONS", @list.List([head, a[8]]))
  @bool.list_mk_forall(vars, @basics.list_mk_icomb("sl_triple_g", @list.List(a)))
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
          seq([@tactics.conv_tac(sd_beta()), tac, @logic.show_goal("post_under")]),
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
  let cond_step = if @basics.aconv(condition, tm("true")) {
    @bool.mp(guarded, @class.taut(condition))
  } else {
    @bool.undisch(guarded)
  }
  { safe: @bool.mp(rule, cond_step), term: self.term, }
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
  } else if @kernel.is_var(bind.1) {
    app(normal(@kernel.inst_rule(@list.List([bind]), self.safe)))
  } else {
    let sa = parts(@kernel.concl(self.safe))
    let target_labs = @basics.list_mk_icomb("CONS", @list.List([bind.0, outer]))
    let conseq = @bool.ispecl(
      @list.List(sa[:6].to_owned() + [sa[5], sa[6], sa[7], sa[7], sa[8], target_labs]),
      thm("sl_conseq_g"),
    )
    let need = @basics.dest_imp(@kernel.concl(conseq)).0
    let c = @basics.conjuncts(need).to_array()
    let pre_ok = @tactics.prove(c[0], rw([]))
    let post_ok = @tactics.prove(c[2], rw([]))
    let len_ok = @tactics.prove(c[3], rw([@lists.thm("LENGTH")]))
    let lab_ok = @tactics.prove(
      c[4],
      seq([
        @tactics.x_gen_tac(tm("(i : Num)")),
        @tactics.thenl(
          @tactics.struct_cases_tac(@bool.spec(tm("(i : Num)"), @nums.thm("num_CASES"))),
          @list.List([
            seq([
              rw([@lists.thm("EL"), @lists.thm("HD")]),
              @logic.beta_goal(),
              @tactics.first(
                @list.List([
                  @logic.solve(
                    seq([
                      rw([thm("tbv_results"), @lists.thm("APPEND")]),
                      @tactics.repeat_tac(@tactics.gen_tac),
                      @tactics.disch_then(u => @tactics.assume_tac(@bool.conjunct2(u))),
                      @tactics.thenl(
                        @tactics.conj_tac,
                        @list.List([
                          seq([
                            @tactics.first_x_assum(u => @tactics.assume_tac(@simp.rewrite_rule(ths([thm("st")]))(u))),
                            @tactics.repeat_tac(@tactics.first_x_assum(@tactics.choose_tac)),
                            @tactics.first_x_assum(u => @tactics.assume_tac(@bool.conjunct1(u))),
                            arw([@lists.thm("LENGTH"), @lists.thm("APPEND")]),
                          ]),
                          @tactics.first_assum(u => @tactics.accept_tac(u)),
                        ]),
                      ),
                    ]),
                  ),
                  @logic.solve(
                    seq([
                      rw([thm("st"), thm("tbv_results"), @lists.thm("LENGTH"), @lists.thm("APPEND")]),
                      strip,
                      arw([@lists.thm("LENGTH"), @lists.thm("APPEND")]),
                    ]),
                  ),
                  @logic.show_goal("block_lab_ok"),
                ]),
              ),
            ]),
            seq([
              rw([@lists.thm("EL"), @lists.thm("TL")]),
              @tactics.repeat_tac(@tactics.gen_tac),
              @tactics.disch_then(u => @tactics.accept_tac(@bool.conjunct2(u))),
            ]),
          ]),
        ),
      ]),
    )
    let ok = @bool.conj(pre_ok, @bool.conj(self.safe, @bool.conj(post_ok, @bool.conj(len_ok, lab_ok))))
    app(normal(@bool.mp(conseq, ok)))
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
  let star_frame_pure = @tactics.prove(
    tm("∀ c : Bool, ∀ q : \{@logic.hprop}, ∀ r : \{@logic.hprop}, star(r,(h1 : \{heap}) => c && q(h1)) == ((h : \{heap}) => c && star(r,q,h))"),
    rw([@class.thm("FUN_EQ_THM"), thm("star_pure_r")]),
  )
  // Wasm evaluates each arm on an empty stack. The enclosing block
  // restores the saved operands below the result of that arm.
  let arm = (piece : Piece, test_ : @kernel.Term) => {
    if prefix.is_empty() {
      piece.post_under(
        post,
        test_,
        @tactics.first(
          @list.List([
            @logic.solve(rw([])),
            seq([
              arw([thm("st"), star_frame_pure, thm("star_pure"), thm("star_pure_r"), @class.thm("ETA_AX"), @lists.thm("APPEND")]),
              @tactics.try_tac(
                seq([
                  @tactics.repeat_tac(@tactics.gen_tac),
                  @tactics.disch_then(@tactics.strip_assume_tac),
                  @tactics.repeat_tac(@tactics.conj_tac),
                  @tactics.try_tac(@logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u)))),
                  @tactics.try_tac(@logic.solve(arw([]))),
                  @tactics.try_tac(
                    @logic.solve(
                      seq([
                        @tactics.first_x_assum(u => {
                          let hd = @basics.strip_comb(@kernel.concl(u)).0
                          if @kernel.is_const(hd) &&
                            @kernel.dest_const(hd).0 == "star" {
                            let offs = [0, 4, 12, 20, 36, 124, 128, 132].map(k => {
                              @words.word_reduce_conv(tm("val((word(\{k}) : Word[32]))"))
                            })
                            @tactics.assume_tac(@simp.rewrite_rule(ths(sd_stars() + offs))(u))
                          } else {
                            @tactics.no_tac
                          }
                        }),
                        rw(sd_stars()),
                        @tactics.first_assum(u => @tactics.accept_tac(u)),
                      ]),
                    ),
                  ),
                ]),
              ),
              @logic.show_goal("branch_post"),
            ]),
          ]),
        ),
        h,
      ).block(ty)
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

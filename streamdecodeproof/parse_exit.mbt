// A zero phase is a request for input. The Br_if 2 instruction leaves
// both If blocks and the enclosing Block. Its target receives the saved
// reader state, before the reload of the phase in local 10.

///|
fn Piece::on_labels(self : Piece, labels : @kernel.Term) -> Piece raise {
  let labs = tm("(labs : List[\{@logic.sassn}])")
  {
    safe: normal(@kernel.inst_rule(@list.List([(labels, labs)]), self.safe)),
    term: self.term,
  }
}

///|
fn OutputPath::parse_exit(
  self : OutputPath,
  start : Piece,
  choice : Piece,
  read : Piece,
  saved : @kernel.Term,
  pending : String,
  starved : String,
  guard_ : @kernel.Term,
) -> Unit raise {
  let block = sd_arms(ops(Control::Done.contract())[37], 1)[0]
  let code = sd_pass_code()
  let other = sd_arms(code[23], 2)
  let parser = sd_arms(other[4], 2)
  let cons = (x : @kernel.Term, xs : @kernel.Term) => {
    @basics.list_mk_icomb("CONS", @list.List([x, xs]))
  }
  let outer = cons(sd_exit_label(saved), tm("(labs : List[\{@logic.sassn}])"))
  let middle = cons(tm("(skip1 : \{@logic.sassn})"), outer)
  let inner = cons(tm("(skip2 : \{@logic.sassn})"), middle)
  let dead = tm(@logic.sa_false)
  let body = sd_jump_context(self.body, inner, dead)
  let a = parts(@basics.strip_forall(body).1)
  let rule = normal(
    @bool.ispecl(
      @list.List(
        a[:5].to_owned() +
        parts(saved) +
        [tm(word(starved)), tm("2"), tm("(NIL : List[B_e])"), dead, inner],
      ),
      thm("sl_br_if_st_g"),
    ),
  )
  let (take, skip) = @basics.dest_conj(@basics.dest_imp(@kernel.concl(rule)).0)
  let taken = @tactics.prove(
    take,
    seq([
      @tactics.disch_tac,
      @tactics.match_mp_tac(thm("sl_br_st_g")),
      rw([
        @lists.thm("LENGTH"),
        @lists.thm("EL"),
        @lists.thm("TL"),
        @lists.thm("HD"),
        arith("2 == SUC(SUC(0))"),
        arith("∀ n : Num, SUC(SUC(0)) < SUC(SUC(SUC(n)))"),
      ]),
      gen,
      @tactics.disch_tac,
      sd_witness(["(NIL : List[Value])", "(NIL : List[Value])"]),
      @logic.beta_goal(),
      arw([
        @lists.thm("APPEND"),
        thm("st"),
        thm("tbv_results"),
        @lists.thm("LENGTH"),
      ]),
    ]),
  )
  let (zero, rest) = @basics.dest_imp(skip)
  let stop = @bool.mk_neg(zero)
  let bad = @bool.mp(
    @bool.not_elim(@kernel.assume_rule(stop)),
    @kernel.assume_rule(zero),
  )
  let skipped = @bool.disch(zero, @bool.contr(rest, bad))
  let safe = normal(
    @simp.rewrite_rule(ths([@lists.thm("APPEND")]))(
      @bool.mp(rule, @bool.conj(taken, skipped)),
    ),
  )
  let jump = Piece::{ safe, term: @logic.term_of_bound(module_ok(), safe), }
  let parsed = read
    .on_labels(inner)
    .then_(jump)
    .then_(sd_dead_code(body, parser[7:].to_owned()))
  let h = @bool.mk_conj(guard_, stop)
  let which = sd_pass_arm(
    body,
    other[4],
    pending,
    false,
    parsed.under_pair(h),
    h,
  )
  let selected = choice.on_labels(middle).under_pair(h).then_(which)
  let top = sd_pass_arm(
    sd_jump_context(self.body, middle, dead),
    code[23],
    sd_is_phase(4),
    false,
    selected,
    h,
  )
  let cmp = self
    .scalar(start.exit_(), code[20:23].to_owned(), top.entry())
    .on_labels(outer)
  let tail = sd_dead_code(
    sd_jump_context(self.body, outer, saved),
    code[24:].to_owned(),
  )
  let pass = start
    .on_labels(outer)
    .under_pair(h)
    .then_(cmp)
    .then_(top)
    .then_(tail)
    .block(@kernel.rand(parts(block)[0]))
  sd_fragment_total(
    "sd_" + self.name + "_starved_total",
    pass.guarded(h).uniform(),
  )
}

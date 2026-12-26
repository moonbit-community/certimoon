// A stored run checks the input count first. When it equals the offered
// length, br_if exits the surrounding block. Even an empty destination
// cannot take precedence over this branch.

///|
fn sd_jump_context(
  body : @kernel.Term,
  labels : @kernel.Term,
  post : @kernel.Term,
) -> @kernel.Term raise {
  let (vars, t) = @basics.strip_forall(body)
  let a = parts(t)
  a[7] = post
  a[8] = labels
  @bool.list_mk_forall(
    vars,
    @basics.list_mk_icomb("sl_triple_g", @list.List(a)),
  )
}

///|
fn sd_exit_label(post : @kernel.Term) -> @kernel.Term raise {
  let label = tm(
    "(post : \{@logic.sassn}) => \{state_lambda} LENGTH(vs) == LENGTH(tbv_results((NONE : Option[Valtype]))) && post(vs,lc,gs,ms,h)",
  )
  @equal.rhs(@kernel.concl(sd_beta()(@kernel.mk_comb(label, post))))
}

///|
fn sd_stored_exhausted(pass : Piece, suffix : Piece) -> Unit raise {
  let code = ops(sd_raw_proto())
  let block = sd_arms(code[16], 1)[0]
  let ins = sd_pass_code()
  let top = ins[23]
  let arm = sd_arms(top, 1)
  let pre = pass.exit_()
  let regs = sd_pass_regs()
  let raw = sd_is_phase(4)
  let empty = "wasm_bool(\{word("n")} == \{regs[10]})"
  let iszero = tm("\{word(empty)} == word(0)")
  let guard_ = tm("!(\{word(raw)} == word(0)) && !(\{word(empty)} == word(0))")
  let labels = tm("(labs : List[\{@logic.sassn}])")
  let outer = @basics.list_mk_icomb(
    "CONS",
    @list.List([sd_exit_label(pre), labels]),
  )
  let inner = @basics.list_mk_icomb(
    "CONS",
    @list.List([tm("(skip : \{@logic.sassn})"), outer]),
  )
  let context = sd_dispatch_context()
  let dead = tm(@logic.sa_false)
  let body = sd_jump_context(context, inner, dead)
  let a = parts(@basics.strip_forall(body).1)
  let rule = normal(
    @bool.ispecl(
      @list.List(
        a[:5].to_owned() +
        parts(pre) +
        [tm(word(empty)), tm("1"), tm("(NIL : List[B_e])"), dead, inner],
      ),
      thm("sl_br_if_st_g"),
    ),
  )
  let need = @basics.dest_imp(@kernel.concl(rule)).0
  let (take, skip) = @basics.dest_conj(need)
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
        arith("1 == SUC(0)"),
        arith("∀ n : Num, SUC(0) < SUC(SUC(n))"),
      ]),
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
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
  let cant = @bool.conjunct2(@kernel.assume_rule(guard_))
  let bad = @bool.mp(@bool.not_elim(cant), @kernel.assume_rule(iszero))
  let skipped = @bool.disch(iszero, @bool.contr(@basics.dest_imp(skip).1, bad))
  let safe = normal(
    @simp.rewrite_rule(ths([@lists.thm("APPEND")]))(
      @bool.mp(rule, @bool.conj(taken, skipped)),
    ),
  )
  let jump = Piece::{ safe, term: @logic.term_of_bound(module_ok(), safe), }
  let cmp = scalar_piece(
    "stored_exhausted",
    body,
    pre,
    arm[:3].to_owned(),
    jump.entry(),
    rws=sd_exp_rws(),
  )
  let selected = cmp.then_(jump).then_(sd_dead_code(body, arm[4:].to_owned()))
  let gate = sd_pass_arm(body, top, raw, true, selected, guard_)
  let rest = sd_jump_context(context, outer, pre)
  let decide = scalar_piece(
    "stored_exit_test",
    rest,
    pre,
    ins[20:23].to_owned(),
    gate.entry(),
    rws=sd_exp_rws(),
  )
  let first = Piece::{
    safe: normal(@kernel.inst_rule(@list.List([(outer, labels)]), pass.safe)),
    term: pass.term,
  }
  let full = first
    .then_(decide)
    .then_(gate)
    .then_(sd_dead_code(rest, ins[24:].to_owned()))
    .block(@kernel.rand(parts(block)[0]))
  let held = full.guarded(guard_).guarded(sd_active_tests())
  sd_fragment_total("sd_stored_exhausted_total", held)
  let tail = suffix.specialize(
    [9, 10, 12].map(i => (regs[i], sd_dispatch_regs()[i])),
  )
  sd_last_pass("stored_exhausted", held, tail)
}

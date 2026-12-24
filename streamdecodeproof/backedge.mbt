// Br 1 jumps past the inner block and re-enters the loop with an empty
// operand stack. Use the exact post-state as the loop label so that
// consequence can subsequently hide the private locals.

///|
fn sd_pass_back(
  name : String,
  run : Piece,
  guard_ : @kernel.Term,
) -> Unit raise {
  let a = parts(@kernel.concl(run.safe))
  let cons = (x : @kernel.Term, xs : @kernel.Term) => {
    @basics.list_mk_icomb("CONS", @list.List([x, xs]))
  }
  let labels = cons(tm("(skip : \{@logic.sassn})"), cons(a[7], a[8]))
  let init = Piece::{
    safe: @kernel.inst_rule(@list.List([(labels, a[8])]), run.safe),
    term: run.term,
  }
  let dead = tm(@logic.sa_false)
  let rule = normal(
    @bool.ispecl(
      @list.List(a[:5].to_owned() + parts(a[7]) + [tm("1"), dead, labels]),
      thm("sl_br_st_g"),
    ),
  )
  let need = @basics.dest_imp(@kernel.concl(rule)).0
  let jump = @tactics.prove(
    need,
    seq([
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
      sd_witness(["(NIL : List[Value])", "(NIL : List[Value])"]),
      @logic.beta_goal(),
      arw([@lists.thm("APPEND"), thm("st")]),
    ]),
  )
  let safe = @bool.mp(rule, jump)
  let br = Piece::{ safe, term: @logic.term_of_bound(module_ok(), safe), }
  let loop_ = ops(Control::Done.contract())[37]
  let block = sd_arms(loop_, 1)[0]
  let pass = init.then_(br).block(@kernel.rand(parts(block)[0]))
  assert_true(
    @basics.aconv(parts(@kernel.concl(pass.safe))[6], parts(loop_)[1]),
    msg=name,
  )
  sd_fragment_total(
    "sd_" + name + "_pass_total",
    pass.guarded(guard_).uniform(),
  )
}

///|
fn sd_on(test_ : String, yes : Bool) -> String {
  let eq = "\{word(test_)} == word(0)"
  if yes {
    "!(\{eq})"
  } else {
    eq
  }
}

///|
fn OutputPath::gate(
  self : OutputPath,
  code : Array[@kernel.Term],
  at_ : Int32,
  test_ : String,
  yes : Bool,
  arm : Piece,
  guard_ : @kernel.Term,
) -> Piece raise {
  let branch_ = sd_pass_arm(self.body, code[at_], test_, yes, arm, guard_)
  self
  .scalar(arm.entry(), code[at_ - 3:at_].to_owned(), branch_.entry())
  .then_(branch_)
}

///|
fn OutputPath::prefix(
  self : OutputPath,
  ctx : Calls,
  guard_ : @kernel.Term,
) -> Piece raise {
  let code = sd_pass_code()
  let pre = sd_exp_view(self.regs, [], self.memory())
  let empty = self.scalar(pre, [], pre)
  let done = self.gate(code, 3, sd_is_phase(10), false, empty, guard_)
  let failed = self.gate(code, 7, sd_is_phase(11), false, empty, guard_)
  let (read, _) = self.span(ctx, code[8:20].to_owned())
  done.then_(failed).then_(read)
}

///|
/// Match copy skips the token test. Only a token phase reads cell 108.
fn OutputPath::pending(
  self : OutputPath,
  ctx : Calls,
  copy : Bool,
  token : Bool,
  guard_ : @kernel.Term,
) -> Piece raise {
  let other = sd_arms(sd_pass_code()[23], 2)
  let select = other[3]
  let arm = if copy {
    self.span(ctx, sd_arms(select, 1)).0
  } else {
    let rest = sd_arms(select, 2)
    let result = self.span(ctx, sd_arms(rest[3], if token { 1 } else { 2 })).0
    self.gate(rest, 3, sd_is_phase(8), token, result, guard_)
  }
  self.gate(other, 3, sd_is_phase(9), copy, arm, guard_)
}

///|
fn OutputPath::output_pass(
  self : OutputPath,
  ctx : Calls,
  stored : Bool,
  literal : Bool,
  effect : Piece,
) -> Unit raise {
  let code = sd_pass_code()
  let top = code[23]
  let other = sd_arms(top, 2)
  let arm = if stored { sd_arms(top, 1) } else { sd_arms(other[4], 1) }
  let full = "wasm_bool(\{word("cap")} == \{self.fields[4]})"
  let empty = "wasm_bool(\{word("n")} == \{self.fields[0]})"
  let select = if literal {
    "wasm_bool(\{self.fields[108]} == word(1))"
  } else {
    "word(1)"
  }
  let tests = [
    sd_on(sd_is_phase(10), false),
    sd_on(sd_is_phase(11), false),
    sd_on(sd_is_phase(4), stored),
    sd_on(full, false),
  ]
  if stored {
    tests.push(sd_on(empty, false))
  } else {
    tests.push(sd_on(sd_is_phase(9), !literal))
    if literal {
      tests.push(sd_on(sd_is_phase(8), true))
    }
    tests.push(sd_on(select, true))
  }
  let guard_ = tm(tests.join(" && "))
  let prefix = self.prefix(ctx, guard_)
  let fixed = prefix.exit_()
  let skip = self.scalar(fixed, [], fixed)
  let check = self.gate(
    arm,
    if stored {
      7
    } else {
      3
    },
    full,
    false,
    skip,
    guard_,
  )
  let selected = if stored {
    sd_have_stored(self.body, arm, empty, fixed, guard_, name="copy_available")
    .then_(check)
    .then_(effect)
  } else {
    let output = self.gate(arm, 7, sd_is_phase(9), !literal, effect, guard_)
    let which = sd_pass_arm(
      self.body,
      other[4],
      select,
      true,
      check.then_(output),
      guard_,
    )
    self.pending(ctx, !literal, literal, guard_).then_(which)
  }
  let dispatch = self.gate(code, 23, sd_is_phase(4), stored, selected, guard_)
  sd_pass_back(self.name, prefix.then_(dispatch), guard_)
}

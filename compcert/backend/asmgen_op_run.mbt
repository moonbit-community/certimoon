// CompCert v3.18, riscV/Asmgenproof1.v. See asmgen.mbt for the license.
// In the RV64 instruction semantics a translated operation can write
// its destination, PC and X31. This suffices for the weaker Coq guarantee
// about data registers outside destroyed_by_op.

///|
fn define_asmgen_op_result() -> Unit raise {
  def("asmgen_op_result", asmgen_exec_args + (
    #|∀ c : Asm_code, ∀ rs : Asm_regset, ∀ m : Mem, ∀ k : Asm_code, ∀ d : Asm_preg, ∀ v : Val,
    #|asmgen_op_result(ge, tf, c, rs, m, k, d, v) ==
    #| (∃ rs' : Asm_regset, asmgen_exec_straight(ge, tf, c, rs, m, k, rs', m) &&
    #|  val_lessdef(v, rs'(d)) &&
    #|  (∀ r : Asm_preg, !(r == Asm_PC) → !(r == d) → !(r == Asm_IR(Asm_X31)) → rs'(r) == rs(r)))
  ))
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  for (name, word, suffix) in [("neg", "Vint", ""), ("negl", "Vlong", "l")] {
    lemma("asmgen_" + name, (
      $|∀ x : Val, val_sub\{suffix}(\{word}(integers_zero), x) == val_\{name}(x)
    ), seq([
      gens, cases_on("x", "Val", "val"), rw([
        thm("val_sub" + suffix), thm("val_" + name), thm("integers_sub_zero_r"), thm("archi_ptr64"),
      ]),
    ]))
  }
}

///|
fn asmgen_op_updates() -> Array[@kernel.Thm] raise {
  let diff = @ind_types.distinctness("asm_preg")
  [
    thm("asm_nextinstr"), thm("emap_set"), diff, @equal.gsym(diff), @ind_types.injectivity("asm_preg"),
    thm("asm_get0w"), thm("asm_get0l"), thm("asmgen_neg"), thm("asmgen_negl"),
    thm("val_maketotal"), @bool.conjunct1(thm("val_lessdef_rules")),
  ]
}

///|
/// Run a known, nonempty sequence ending in k. Each intermediate register
/// file is read from the equation for asm_exec_instr. The kernel checks
/// each PC increment and that the memory argument remains unchanged.
fn asmgen_run_prefix(
  args : Array[@kernel.Term], updates : Array[@kernel.Thm],
) -> (@kernel.Thm, @kernel.Term) raise {
  let ge = args[0]
  let tf = args[1]
  let m = args[4]
  let reduce = @simp.rewrite_rule(@list.List(asmgen_exec_instr_rules()[1:].to_owned() + updates))
  let execute = thm("asm_exec_instr")
  let one = thm("asmgen_exec_straight_one")
  fn run(code : @kernel.Term, rs : @kernel.Term) -> (@kernel.Thm, @kernel.Term) raise {
    let i = @kernel.rand(@kernel.rator(code))
    let tail = @kernel.rand(code)
    let equation = reduce(@bool.specl(@list.List([ge, tf, i, rs, m]), execute))
    let next = @kernel.rand(@kernel.rator(@equal.rhs(@kernel.concl(equation))))
    let step = @bool.mp(@bool.specl(@list.List([ge, tf, i, tail, rs, m, next, m]), one), equation)
    let pc = @tactics.prove(@basics.dest_imp(@kernel.concl(step)).0, rw(updates))
    let first = @bool.mp(step, pc)
    if @basics.aconv(tail, args[5]) {
      (first, next)
    } else {
      let (rest, final_regs) = run(tail, next)
      (cminorgen_apply("asmgen_exec_straight_trans", [first, rest]), final_regs)
    }
  }
  run(args[2], args[3])
}

///|
fn asmgen_run_op(extra : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  let updates = asmgen_op_updates() + extra
  g => {
    let args = @basics.strip_comb(g.1).1.to_array()
    let (run, final_regs) = asmgen_run_prefix(args, updates)
    seq([
      rw([thm("asmgen_op_result")]), @tactics.exists_tac(final_regs),
      rw([run] + updates), @tactics.repeat_tac(@tactics.strip_tac), kildall_asm_rw([]),
    ])(g)
  }
}

///|
/// Load constants, arithmetic immediates and pointer offsets all have
/// execution lemmas with the operands and continuation in code order.
/// A relocated symbol loads the base first and then adds the offset.
fn asmgen_run_immediate(scratch : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  let updates = asmgen_op_updates() + scratch
  let diff = @ind_types.distinctness("asm_ireg")
  let shift = @equal.gsym(thm("genv_shift_symbol_address"))
  g => {
    let args = @basics.strip_comb(g.1).1.to_array()
    let prefix = if tailcall_head("CONS", args[2]) {
      args[5] = @kernel.rand(args[2])
      let (run, mid) = asmgen_run_prefix(args, updates)
      args[2] = args[5]
      args[3] = mid
      Some(run)
    } else {
      None
    }
    let (op, operands) = @basics.strip_comb(args[2])
    let rule = @bool.specl(@list.List([args[0], args[1]] + operands.to_array() +
      [args[3], args[4]]), thm(@kernel.dest_const(op).0 + "_correct"))
    let result = if @basics.is_imp(@kernel.concl(rule)) {
      let ok = @bool.eqt_elim(@simp.rewrite_conv(@list.List(scratch + [diff]))(
        @basics.dest_imp(@kernel.concl(rule)).0))
      @bool.mp(rule, ok)
    } else {
      rule
    }
    asmgen_ireg_choose("out", result, a => {
      let run = match prefix {
        Some(first) => cminorgen_apply("asmgen_exec_straight_trans", [first, a[0]])
        None => a[0]
      }
      let value = @simp.rewrite_rule(@list.List(updates + [shift, thm("integers_add_zero_l")]))(a[1])
      seq([
        rw([thm("asmgen_op_result")]), @tactics.exists_tac(@common.tm("(out : Asm_regset)")),
        rw([run, value, @bool.conjunct1(thm("val_lessdef_rules"))]),
        @tactics.repeat_tac(@tactics.strip_tac),
        @simp.asm_simp_tac(@list.List([a[2]] + updates)),
      ])
    })(g)
  }
}

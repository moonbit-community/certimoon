// CompCert v3.18, riscV/Op.v, section SOUNDNESS. Each successful opcode
// checks the value operands selected by its evaluator's list pattern.

///|
fn op_subst_vars() -> @tactics.Tactic {
  @tactics.repeat_tac(@tactics.first_x_assum(th => {
    let (l, r) = @kernel.dest_eq(@kernel.concl(th))
    if @kernel.is_var(l) && !@basics.free_in(l, r) { return @tactics.subst_all_tac(th) }
    if @kernel.is_var(r) && !@basics.free_in(r, l) { return @tactics.subst_all_tac(@equal.sym(th)) }
    raise Failure("not a variable equation")
  }))
}

///|
/// Select the evaluator's scalar operations before reducing their value
/// matches. Keeping the list of rewrite rules local to each case avoids
/// rewriting the complete evaluator table for every input constructor.
fn op_scalar_rules(goal : @kernel.Term) -> Array[@kernel.Thm] raise {
  let ops = @basics.find_terms(t => {
    if !@kernel.is_const(t) { return false }
    let name = @kernel.dest_const(t).0
    name.has_prefix("val_") && !["val_has_type", "val_inject", "val_inject_list", "val_opt_inject"].contains(name)
  }, goal)
  ops.to_array().map(c => thm(@kernel.dest_const(c).0))
}

///|
/// RISC-V and Cminor use the same scalar Val operations. First reduce
/// known result types and then split just the operands of the operation
/// that remains. The evaluator's result variable is named v in both.
fn op_scalar_typing() -> @tactics.Tactic raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let none = @ind_types.distinctness("option")
  let some = @ind_types.injectivity("option")
  let ht = thm("val_has_type")
  let ptr = [thm("tptr"), thm("archi_ptr64")]
  let sym = @tactics.prove(
    @common.tm("∀ ge : Genv[F, V], ∀ id : Positive, ∀ ofs : Word[64], val_has_type(genv_symbol_address(ge, id, ofs), tptr)"),
    seq([gens, rw([thm("genv_symbol_address")]), @tactics.struct_cases_tac(@bool.ispec(@common.tm("genv_find_symbol((ge : Genv[F, V]), id)"), @ind_types.cases("option"))), rw([ht] + ptr)]),
  )
  let sel = @tactics.prove(
    @common.tm("∀ ob : Option[Bool], ∀ a : Val, ∀ b : Val, ∀ t : Typ, val_has_type(val_select(ob, a, b, t), t)"),
    seq([gens, cases_on("ob", "Option[Bool]", "option"), rw([thm("val_select")]), rw([thm("normalize_type")]), cases_on("t", "Typ", "typ"), rw([ht])]),
  )
  let cmp = @tactics.prove(
    @common.tm("∀ ob : Option[Bool], val_has_type(val_of_optbool(ob), Tint)"),
    seq([gens, cases_on("ob", "Option[Bool]", "option"), rw([thm("val_of_optbool"), thm("val_of_bool"), thm("vtrue"), thm("vfalse"), ht]),
      @tactics.try_tac(@class.cond_cases_tac), rw([ht])]),
  )
  let converted : Array[@kernel.Thm] = []
  for p in [("Vint", "Word[32]", "Tint"), ("Vlong", "Word[64]", "Tlong")] {
    let (ctor, width, typ) = p
    converted.push(@tactics.prove(
      @common.tm("∀ r : Option[\{width}], ∀ v : Val, option_map(\{ctor}, r) == SOME(v) → val_has_type(v, \{typ})"),
      seq([gens, cases_on("r", "Option[\{width}]", "option"), rw([thm("option_map"), none, some]), strip, op_subst_vars(), rw([ht])]),
    ))
  }
  let scalar : @tactics.Tactic = g => {
    let rules = op_scalar_rules(g.1)
    let inputs = @kernel.frees(g.1).to_array().filter(v =>
      @kernel.type_of(v) == @kernel.type_of(@common.tm("Vundef")) && @kernel.dest_var(v).0 != "v")
    let split = inputs.map(v => @tactics.struct_cases_tac(@bool.ispec(v, @ind_types.cases("val"))))
    seq(split + [rw(rules + ptr + [none, some]), @tactics.repeat_tac(@class.cond_cases_tac),
      rw([none, some]), strip, op_subst_vars(), @tactics.try_tac(seq([rw([ht] + ptr), @tactics.no_tac])), @meson.asm_meson_tac(@list.List(converted))])(g)
  }
  seq([
    @tactics.try_tac(seq([strip, op_subst_vars(), rw([sym, sel, cmp, thm("type_add"), thm("type_addl")]), @tactics.no_tac])),
    scalar,
  ])
}

///|
fn prove_op_typing() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let none = @ind_types.distinctness("option")
  let some = @ind_types.injectivity("option")
  let shapes = @bool.ispec(@common.tm("(vl : List[Val])"), val_list_shapes())
  lemma(
    "type_of_operation_sound",
    "∀ ge : Genv[F, V], ∀ op : Operation, ∀ vl : List[Val], ∀ sp : Val, ∀ v : Val, ∀ m : Mem, !(op == Omove) → eval_operation(ge, sp, op, vl, m) == SOME(v) → val_has_type(v, SND(type_of_operation(op)))",
    seq([gens, cases_on("op", "Operation", "operation"), rw([thm("eval_operation"), thm("eval_operation_with_symbols"), thm("type_of_operation"), @pair.thm("SND")]),
      @tactics.struct_cases_tac(shapes), rw([none, some]),
      op_scalar_typing()]),
  )
}

// CompCert v3.18, riscV/Op.v, sections EVAL_COMPAT, EVAL_LESSDEF and
// EVAL_INJECT. The two global environments can have distinct payload types.

///|
let op_injection_type : String = "(Positive) -> Option[(Positive, Int)]"

///|
fn op_meson(rules : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @meson.asm_meson_tac(@list.List(rules))
}

///|
fn prove_op_inject() -> Unit raise {
  let f = "∀ f : \{op_injection_type}, "
  let ge = "∀ ge : Genv[F, V], "
  let envs = f + "∀ ge1 : Genv[F1, V1], ∀ ge2 : Genv[F2, V2], "
  let args = "∀ sp1 : Val, ∀ vl1 : List[Val], ∀ sp2 : Val, ∀ vl2 : List[Val], ∀ v1 : Val, "
  let sp = "val_inject(f, sp1, sp2)"
  let vals = "val_inject_list(f, vl1, vl2)"
  let mm = "∀ m1 : Mem, ∀ m2 : Mem, "
  let cp = "val_inject_pointers(f, mem_valid_pointer(m1), mem_valid_pointer(m2))"
  let ca = "∀ c : Condition, ∀ vl1 : List[Val], ∀ vl2 : List[Val], ∀ b : Bool, "
  let cond = "eval_condition(c, vl1, m1) == SOME(b) → eval_condition(c, vl2, m2) == SOME(b)"
  let globals = (kind : String, op : String) => "(∀ id : Positive, ∀ ofs : Word[64], MEM(id, globals_\{kind}(\{op})) → val_inject(f, genv_symbol_address(ge1, id, ofs), genv_symbol_address(ge2, id, ofs)))"
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let shape = val_list_shapes()
  let lists = (v : String) => @tactics.struct_cases_tac(@bool.ispec(@common.tm("(\{v} : List[Val])"), shape))
  let red = [
    thm("val_inject_list_nil"), thm("val_inject_list_cons"), @ind_types.distinctness("list"),
    @ind_types.distinctness("option"), @ind_types.injectivity("option"),
  ]
  let addr = "eval_addressing(ge1, sp1, addr, vl1) == SOME(v1) → (∃ v2 : Val, eval_addressing(ge2, sp2, addr, vl2) == SOME(v2) && val_inject(f, v1, v2))"
  lemma("eval_addressing_inj", envs + "∀ addr : Addressing, " + args + "\{globals("addressing", "addr")} → \{sp} → \{vals} → \{addr}",
    seq([gens, cases_on("addr", "Addressing", "addressing"), lists("vl1"), lists("vl2"),
      rw(red + [thm("eval_addressing"), thm("eval_addressing_with_symbols"), thm("globals_addressing"), @lists.thm("MEM")]),
      strip, op_subst_vars(), op_meson([thm("offset_ptr_inject")])]))
  let maps = "∀ p : Option[Bool], ∀ q : Option[Bool], (∀ b : Bool, p == SOME(b) → q == SOME(b)) → (∀ b : Bool, option_map((x : Bool) => !x, p) == SOME(b) → option_map((x : Bool) => !x, q) == SOME(b))"
  lemma("eval_condition_negation_inj", maps,
    seq([gens, cases_on("p", "Option[Bool]", "option"), cases_on("q", "Option[Bool]", "option"), rw(red + [thm("option_map")]), op_meson([])]))
  lemma("eval_condition_inj", f + mm + ca + "\{cp} → \{vals} → \{cond}",
    seq([gens, cases_on("c", "Condition", "condition"), lists("vl1"), lists("vl2"), rw(red + [thm("eval_condition")]),
      strip, op_meson(["cmp_bool_inject", "cmpu_bool_inject", "cmpl_bool_inject", "cmplu_bool_inject", "cmpf_bool_inject", "cmpfs_bool_inject", "val_inject_int_l", "val_inject_long_l", "eval_condition_negation_inj"].map(thm))]))
  lemma("op_mapped_pointer_inject", f + "∀ a : Positive, ∀ ofs : Word[64], ∀ b : Positive, ∀ d : Int, f(a) == SOME((b, d)) → val_inject(f, Vptr(a, ofs), Vptr(b, integers_add(ofs, integers_repr(d))))",
    seq([gens, @tactics.disch_tac, rw([thm("val_inject_ptr_l"), @ind_types.injectivity("val")]),
      @tactics.exists_tac(@common.tm("(b : Positive)")), @tactics.exists_tac(@common.tm("(d : Int)")), @simp.asm_rewrite_tac(@list.List([]))]))
  let gl = "meminj_preserves_globals(ge, f)"
  let fixed = @bool.gen_all(@simp.rewrite_rule(@list.List([@equal.sym(thm("integers_zero")), thm("integers_add_zero")]))(
    @bool.ispecl(@list.List(["(f : \{op_injection_type})", "(b : Positive)", "(ofs : Word[64])", "(b : Positive)", "int_of_num(0)"].map(@common.tm)), thm("op_mapped_pointer_inject"))))
  lemma("symbol_address_inject", ge + f + "∀ id : Positive, ∀ ofs : Word[64], \{gl} → val_inject(f, genv_symbol_address(ge, id, ofs), genv_symbol_address(ge, id, ofs))",
    seq([gens, rw([thm("meminj_preserves_globals"), thm("genv_symbol_address")]), strip,
      @tactics.disj_cases_then(@tactics.strip_assume_tac)(@bool.ispec(@common.tm("genv_find_symbol((ge : Genv[F, V]), id)"), @ind_types.cases("option"))),
      @simp.asm_rewrite_tac(@list.List([thm("val_inject_undef_l")])), op_meson([fixed])]))
}

///|
fn prove_operation_inj() -> Unit raise {
  let f = "∀ f : \{op_injection_type}, "
  let mm = "∀ m1 : Mem, ∀ m2 : Mem, "
  let ctx = "val_inject_pointers(f, mem_valid_pointer(m1), mem_valid_pointer(m2))"
  let ins = "val_inject_list(f, vl1, vl2)"
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let opts = thm("val_opt_inject")
  let some = @ind_types.injectivity("option")
  let none = @ind_types.distinctness("option")
  let inj = ["undef", "int", "long", "float", "single", "ptr"].map(k => thm("val_inject_" + k + "_l"))
  let listred = [thm("val_inject_list_nil"), thm("val_inject_list_cons"), @ind_types.distinctness("list")]
  let nil_result = @tactics.prove(@common.tm(f + "∀ r : Option[Val], val_opt_inject(f, NONE, r)"),
    seq([gens, cases_on("r", "Option[Val]", "option"), rw([opts])]))
  let both_some = @tactics.prove(@common.tm(f + "∀ x : Val, ∀ y : Val, val_opt_inject(f, SOME(x), SOME(y)) == val_inject(f, x, y)"), rw([opts]))
  let red = [nil_result, both_some, none, some]
  let lifts : Array[@kernel.Thm] = []
  for conv in [("Vint", "Word[32]"), ("Vlong", "Word[64]")] {
    let (ctor, ty) = conv
    lifts.push(@tactics.prove(@common.tm(f + "∀ r : Option[\{ty}], val_opt_inject(f, option_map(\{ctor}, r), option_map(\{ctor}, r))"),
      seq([gens, cases_on("r", "Option[\{ty}]", "option"), rw(red + inj + [thm("option_map")])])))
  }
  let cond = "∀ c : Condition, ∀ vl1 : List[Val], ∀ vl2 : List[Val], "
  let p = "eval_condition(c, vl1, m1)"
  let q = "eval_condition(c, vl2, m2)"
  lemma("eval_condition_inj_result", f + mm + cond + "\{ctx} → \{ins} → \{p} == NONE || \{p} == \{q}",
    seq([gens, @tactics.disj_cases_then(@tactics.strip_assume_tac)(@bool.ispec(@common.tm("eval_condition((c : Condition), vl1, m1)"), @ind_types.cases("option"))),
      @simp.asm_rewrite_tac(@list.List([none])), op_meson([thm("eval_condition_inj")])]))
  lemma("op_of_optbool_inject", f + "∀ p : Option[Bool], ∀ q : Option[Bool], p == NONE || p == q → val_inject(f, val_of_optbool(p), val_of_optbool(q))",
    seq([gens, cases_on("p", "Option[Bool]", "option"), rw([none]), strip, op_subst_vars(), rw([thm("val_of_optbool"), thm("vtrue"), thm("vfalse")] + inj),
      @tactics.try_tac(@class.cond_cases_tac), rw(inj)]))
  let shape = val_list_shapes()
  let lists = (v : String) => @tactics.struct_cases_tac(@bool.ispec(@common.tm("(\{v} : List[Val])"), shape))
  let env = f + "∀ ge1 : Genv[F1, V1], ∀ ge2 : Genv[F2, V2], " + mm + "∀ op : Operation, ∀ sp1 : Val, ∀ vl1 : List[Val], ∀ sp2 : Val, ∀ vl2 : List[Val], "
  let premises = "\{ctx} → (∀ id : Positive, ∀ ofs : Word[64], MEM(id, globals_operation(op)) → val_inject(f, genv_symbol_address(ge1, id, ofs), genv_symbol_address(ge2, id, ofs))) → val_inject(f, sp1, sp2) → \{ins} → "
  let r1 = "eval_operation(ge1, sp1, op, vl1, m1)"
  let r2 = "eval_operation(ge2, sp2, op, vl2, m2)"
  let cp = thm("eval_condition_inj_result")
  let strong = [("val_add", "add_inject"), ("val_sub", "sub_inject"), ("val_addl", "addl_inject"), ("val_subl", "subl_inject"), ("val_offset_ptr", "offset_ptr_inject"), ("val_longofwords", "longofwords_inject"), ("val_loword", "loword_inject"), ("val_hiword", "hiword_inject")]
  let scalar : @tactics.Tactic = g => {
    let mut body = g.1
    while @basics.is_imp(body) { body = @basics.dest_imp(body).1 }
    let args = @basics.strip_comb(body).1.to_array()
    let src = args[1]
    let head = @basics.strip_comb(src).0
    let op = if @kernel.is_const(head) { @kernel.dest_const(head).0 } else { "" }
    if op == "val_select" || op == "val_of_optbool" {
      return seq([strip, op_meson([cp, thm("select_inject"), thm("op_of_optbool_inject"), thm("val_inject_list_cons"), thm("val_inject_list_nil")])])(g)
    }
    for item in strong {
      if op == item.0 { return seq([strip, op_meson([thm(item.1)] + inj)])(g) }
    }
    if !op.has_prefix("val_") { return seq([strip, op_meson(inj)])(g) }
    let vars = @kernel.frees(src).to_array().filter(v => @kernel.type_of(v) == @kernel.type_of(@common.tm("Vundef")))
    let split = vars.map(v => @tactics.struct_cases_tac(@bool.ispec(v, @ind_types.cases("val"))))
    let ops = op_scalar_rules(src)
    let rules = red + inj + ops + [thm("archi_ptr64")]
    seq(split + [rw(inj), strip, op_subst_vars(), rw(rules + lifts),
      @tactics.repeat_tac(@class.cond_cases_tac), @simp.asm_rewrite_tac(@list.List(rules + lifts))])(g)
  }
  lemma("eval_operation_opt_inj", env + premises + "val_opt_inject(f, \{r1}, \{r2})",
    seq([gens, cases_on("op", "Operation", "operation"),
      rw([thm("eval_operation"), thm("eval_operation_with_symbols"), thm("globals_operation"), @lists.thm("MEM")]),
      lists("vl1"), rw(red), lists("vl2"), rw(red + listred + inj), scalar]))
  lemma("eval_operation_inj", env + "∀ v1 : Val, " + premises + "\{r1} == SOME(v1) → (∃ v2 : Val, \{r2} == SOME(v2) && val_inject(f, v1, v2))",
    seq([gens, @tactics.disch_then(c => @tactics.disch_then(gl =>
      @tactics.disch_then(stack => @tactics.disch_then(vl => {
        let success = @bool.mp(@bool.mp(@bool.mp(@bool.mp(@bool.spec_all(thm("eval_operation_opt_inj")), c), gl), stack), vl)
        let results = @simp.rewrite_rule(@list.List([thm("val_opt_inject_result")]))(success)
        @tactics.accept_tac(@bool.ispec(@common.tm("(v1 : Val)"), results))
      }))))]))
}

///|
fn prove_op_inject_instances() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let zero = [@equal.sym(thm("integers_zero")), thm("integers_add_zero"), thm("integers_add_zero_l"), thm("integers_unsigned_zero"), @int.thm("INT_ADD_RID")]
  let f = "∀ f : \{op_injection_type}, "
  let id = "(b : Positive) => SOME((b, int_of_num(0)))"
  let ge = "∀ ge : Genv[F, V], "
  let mm = "∀ m1 : Mem, ∀ m2 : Mem, "
  let ctx = "mem_valid_pointer(m1), mem_valid_pointer(m2)"
  let weak = @tactics.prove(@common.tm("∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, val_weak_valid_ptr(mem_valid_pointer(m), b, ofs) == mem_weak_valid_pointer(m, b, ofs)"),
    rw([thm("val_weak_valid_ptr"), thm("mem_weak_valid_pointer")]))
  let range = @bool.gen_all(@simp.rewrite_rule(@list.List([@words.thm("DIMINDEX_64")]))(@bool.ispec(@common.tm("(ofs : Word[64])"), thm("integers_unsigned_range_2"))))
  lemma("op_pointers_extends", mm + "mem_extends(m1, m2) → val_inject_pointers(\{id}, \{ctx})",
    seq([gens, @tactics.disch_tac, rw([thm("val_inject_pointers"), weak, @ind_types.injectivity("option"), @pair.thm("PAIR_EQ")]),
      strip, op_subst_vars(), rw(zero), op_meson([range, thm("mem_valid_pointer_extends"), thm("mem_weak_valid_pointer_extends")])]))
  let injected = "mem_inject(f, m1, m2)"
  lemma("op_pointers_inject", f + mm + "\{injected} → val_inject_pointers(f, \{ctx})",
    seq([gens, @tactics.disch_tac, rw([thm("val_inject_pointers"), weak]), @tactics.repeat_tac(@tactics.conj_tac),
      op_meson(["op_mapped_pointer_inject", "mem_valid_pointer_inject_val", "mem_weak_valid_pointer_inject_val", "mem_weak_valid_pointer_inject_no_overflow", "mem_different_pointers_inject"].map(thm))]))
  let ca = "∀ cond : Condition, ∀ vl1 : List[Val], ∀ vl2 : List[Val], ∀ r : Bool, "
  let condition_result = "eval_condition(cond, vl1, m1) == SOME(r) → eval_condition(cond, vl2, m2) == SOME(r)"
  let vals = "val_inject_list(f, vl1, vl2)"
  let ld = "val_lessdef_list(vl1, vl2)"
  let ext = "mem_extends(m1, m2)"
  let lift = (name : String) => @bool.ispec(@common.tm("(\{id})"), thm(name))
  lemma("eval_condition_lessdef", mm + ca + "\{ld} → \{ext} → \{condition_result}",
    seq([rw([thm("val_inject_list_lessdef")]), op_meson([lift("eval_condition_inj"), thm("op_pointers_extends")])]))
  lemma("eval_condition_inject", f + mm + ca + "\{vals} → \{injected} → \{condition_result}", op_meson([thm("eval_condition_inj"), thm("op_pointers_inject")]))
  let reflexive = @bool.gen_all(@simp.rewrite_rule(@list.List([thm("val_inject_lessdef")]))(@tactics.prove(@common.tm("∀ v : Val, val_lessdef(v, v)"), rw([thm("val_lessdef_iff")]))))
  let gl = "meminj_preserves_globals(ge, f)"
  let frames = "∀ sp1 : Positive, ∀ sp2 : Positive, ∀ delta : Int, "
  let source = "Vptr(sp1, integers_zero)"
  let dest = "Vptr(sp2, integers_zero)"
  let frame = "f(sp1) == SOME((sp2, delta))"
  for item in [("operation", "op", "Operation"), ("addressing", "addr", "Addressing")] {
    let (kind, name, datatype) = item
    let op = "eval_" + kind
    let has_memory = kind == "operation"
    let (ms, m1, m2) = if has_memory { (mm, ", m1", ", m2") } else { ("", "", "") }
    let args = "∀ \{name} : \{datatype}, ∀ vl1 : List[Val], ∀ vl2 : List[Val], ∀ v1 : Val, "
    let extends = if has_memory { "\{ext} → " } else { "" }
    let inj = if has_memory { "\{injected} → " } else { "" }
    let success = (sp : String) => "\{op}(ge, \{sp}, \{name}, vl1\{m1}) == SOME(v1) → "
    let result = (sp : String, operation : String, relation : String) => "(∃ v2 : Val, \{op}(ge, \{sp}, \{operation}, vl2\{m2}) == SOME(v2) && \{relation})"
    let g = "(ge : Genv[F, V])"
    let fterm = "(f : \{op_injection_type})"
    let mems = if has_memory { ["(m1 : Mem)", "(m2 : Mem)"] } else { [] }
    let opcode = "(\{name} : \{datatype})"
    let generic = (mi : String, s1 : String, s2 : String) => @bool.ispecl(
      @list.List(([mi, g, g] + mems + [opcode, s1, "(vl1 : List[Val])", s2, "(vl2 : List[Val])", "(v1 : Val)"]).map(@common.tm)), thm(op + "_inj"))
    let symbol = @common.tm("genv_symbol_address(\{g}, (id : Positive), (ofs : Word[64]))")
    let membership = @common.tm("MEM((id : Positive), globals_\{kind}(\{opcode}))")
    let globals = (h : @kernel.Thm) => @bool.genl(@list.List(["(id : Positive)", "(ofs : Word[64])"].map(@common.tm)), @bool.disch(membership, h))
    let memory = (rule : @kernel.Thm, proof : (@kernel.Thm) -> @tactics.Tactic raise) => {
      if has_memory {
        @tactics.disch_then(h => proof(@bool.mp(rule, h)))
      } else { proof(rule) }
    }
    let id_rule = generic("(\{id})", "(sp : Val)", "(sp : Val)")
    let reflexive_globals = globals(@bool.ispec(symbol, reflexive))
    let reflexive_stack = @bool.ispec(@common.tm("(sp : Val)"), reflexive)
    let ext_rule = @bool.ispecl(@list.List(["(m1 : Mem)", "(m2 : Mem)"].map(@common.tm)), thm("op_pointers_extends"))
    lemma(op + "_lessdef", ge + "∀ sp : Val, " + ms + args + "\{ld} → " + extends + success("sp") + result("sp", name, "val_lessdef(v1, v2)"),
      seq([gens, rw([thm("val_inject_list_lessdef"), thm("val_inject_lessdef")]),
        @tactics.disch_then(vl => memory(ext_rule, ctx => {
          let evaluator = if has_memory { @bool.mp(id_rule, ctx) } else { id_rule }
          @tactics.accept_tac(@bool.mp(@bool.mp(@bool.mp(evaluator, reflexive_globals), reflexive_stack), vl))
        }))]))
    let symbol_rule = @bool.ispecl(@list.List([g, fterm, "(id : Positive)", "(ofs : Word[64])"].map(@common.tm)), thm("symbol_address_inject"))
    let shifted = @simp.rewrite_rule(@list.List([thm("integers_add_zero_l")]))(@bool.ispecl(@list.List([fterm, "(sp1 : Positive)", "(integers_zero : Word[64])", "(sp2 : Positive)", "(delta : Int)"].map(@common.tm)), thm("op_mapped_pointer_inject")))
    let inject_rule = @bool.ispecl(@list.List([fterm, "(m1 : Mem)", "(m2 : Mem)"].map(@common.tm)), thm("op_pointers_inject"))
    let transfer = generic(fterm, "Vptr((sp1 : Positive), integers_zero)", "Vptr((sp2 : Positive), integers_repr((delta : Int)))")
    lemma(op + "_inject", ge + f + frames + ms + args + "\{gl} → \{frame} → \{vals} → " + inj + success(source) + result(dest, "shift_stack_\{kind}(delta, \{name})", "val_inject(f, v1, v2)"),
      seq([gens, rw([thm("eval_shift_stack_" + kind)]), @tactics.disch_then(global => @tactics.disch_then(frame => @tactics.disch_then(vl => memory(inject_rule, ctx => {
        let evaluator = if has_memory { @bool.mp(transfer, ctx) } else { transfer }
        let syms = globals(@bool.mp(symbol_rule, global))
        @tactics.accept_tac(@bool.mp(@bool.mp(@bool.mp(evaluator, syms), @bool.mp(shifted, frame)), vl))
      }))))]))
  }
}

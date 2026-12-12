// Kernel-checked execution of the following CompCert C program.
// int helper(int x) { return (1 ? 0 : 1, x + 23); }
// int main(void) { return helper(19); }

///|
test "Cstrategy returns 42 from a call, a conditional under comma, and a simple sum" {
  @cfrontend.build()
  let th = @cfrontend.thm
  let rw = (rules : Array[@kernel.Thm]) => @simp.rewrite_tac(@list.List(rules))
  let seq = (tactics : Array[@tactics.Tactic]) => @tactics.every(@list.List(tactics))
  let conjoin = (premises : Array[@kernel.Thm]) => {
    let mut proof = premises[premises.length() - 1]
    for i = premises.length() - 2; i >= 0; i = i - 1 {
      proof = @bool.conj(premises[i], proof)
    }
    proof
  }
  let term = @common.tm
  let witnesses : Array[(@kernel.Term, @kernel.Thm)] = []
  let choose = (name : String, existence : @kernel.Thm) => {
    let (binder, body) = @basics.dest_exists(@kernel.concl(existence))
    let witness = @kernel.mk_var(name, @kernel.type_of(binder))
    witnesses.push((witness, existence))
    @kernel.assume_rule(@kernel.vsubst(@list.List([(witness, binder)]), body))
  }
  // Memory witnesses remain hypotheses until the complete run is closed.
  let prove_term = (goal : @kernel.Term, tactic : @tactics.Tactic) => {
    @tactics.tac_proof((@list.List([]), goal), tactic) catch {
      e => raise Failure(@common.show(goal) + ": " + e.to_string())
    }
  }
  let prove = (goal : String, tactic : @tactics.Tactic) => prove_term(term(goal), tactic)
  let spec = (rule : @kernel.Thm, args : Array[String]) => {
    @bool.ispecl(@list.List(args.map(arg => term(arg))), rule) catch {
      e => raise Failure("Cannot specialize " + @common.show(@kernel.concl(rule)) +
        " with " + args.join(", ") + ": " + e.to_string())
    }
  }
  let clause = (relation : String, index : Int) =>
    @bool.conjuncts_rule(th(relation + "_rules")).to_array()[index]
  let mp = (rule : String, fact : @kernel.Thm) => @drule.match_mp(th(rule))(fact)
  let rewrite = (fact : @kernel.Thm, rules : Array[@kernel.Thm]) =>
    @simp.rewrite_rule(@list.List(rules))(fact)

  let zero = "int_of_num(0)"
  let four = "int_of_num(4)"
  let ty = "ctypes_type_int32s"
  let empty = "csem_empty_env"
  let stop = "Csem_Kstop"
  let val = (n : Int) => "Vint((word(\{n}) : Word[32]))"
  let eval = (v : String, t : String) => "Csyntax_Eval(\{v}, \{t})"
  let read = (x : String, t : String) => "Csyntax_Evalof(\{x}, \{t})"
  let variable = (id : String, t : String) => "Csyntax_Evar(\{id}, \{t})"
  let ptr = (b : String) => "Vptr(\{b}, integers_zero)"
  let ret = (a : String) => "Csyntax_Sreturn(SOME(\{a}))"
  let x_id = "XH"
  let helper_id = "XO(XH)"
  let x = variable(x_id, ty)
  let literal = (n : Int) => eval(val(n), ty)
  let sum = "Csyntax_Ebinop(Cop_Oadd, \{read(x, ty)}, \{literal(23)}, \{ty})"
  let test_expr = "Csyntax_Econdition(\{literal(1)}, \{literal(0)}, \{literal(1)}, \{ty})"
  let comma = (a : String) => "Csyntax_Ecomma(\{a}, \{sum}, \{ty})"
  let helper_body = ret(comma(test_expr))
  let x_vars = "[(\{x_id}, \{ty})]"
  let helper = "Csyntax_Mkfunction(\{ty}, cc_default, \{x_vars}, NIL, \{helper_body})"
  let function_type = "Ctypes_Tfunction([\{ty}], \{ty}, cc_default)"
  let argument = "Csyntax_Econs(\{eval(val(19), ty)}, Csyntax_Enil)"
  let call = (fn_expr : String) => "Csyntax_Ecall(\{fn_expr}, \{argument}, \{ty})"
  let helper_var = variable(helper_id, function_type)
  let main_body = ret(call(read(helper_var, function_type)))
  let main = "Csyntax_Mkfunction(\{ty}, cc_default, NIL, NIL, \{main_body})"
  let defs = "([(XH, Gfun(Ctypes_Internal(\{main}))), (\{helper_id}, Gfun(Ctypes_Internal(\{helper})))] : List[(Positive, Globdef[Csyntax_fundef, Ctypes_type])])"
  let program = "(Ctypes_Build_program(\{defs}, [XH], XH, NIL, ptree_empty) : Csyntax_program)"
  let ast = "(Mkprogram(\{defs}, [XH], XH) : Program[Csyntax_fundef, Ctypes_type])"
  let ge = "csem_globalenv(\{program})"
  let projected_ge = "csem_genv_genv(\{ge})"

  let program_wf = prove(
    "ctypes_program_wf(NIL, ptree_empty)",
    rw(["ctypes_program_wf", "ctypes_build_composite_env", "ctypes_add_composite_definitions"].map(th)),
  )
  let fields = @bool.mp(spec(th("ctypes_mk_program_fields"),
    [defs, "[XH]", "XH", "(NIL : List[Ctypes_composite_definition])", "(ptree_empty : Ctypes_composite_env)"]), program_wf)
  let projection_rules = [fields, th("ctypes_program_of_program"), th("csem_globalenv"),
    th("csem_genv_genv"), th("csem_genv_cenv"), th("prog_defs"), th("prog_public"), th("prog_main")]
  let find_function = (id : String, f : String, name : String) => {
    let glob = "(Gfun(Ctypes_Internal(\{f})) : Globdef[Csyntax_fundef, Ctypes_type])"
    let bound = prove(
      "ptree_get(\{id}, prog_defmap(\{ast})) == SOME(\{glob})",
      @simp.simp_tac(@list.List(projection_rules + [
        th("prog_defmap"), th("ptree_of_list"), th("fold_left"), @pair.thm("FST"), @pair.thm("SND"),
        th("ptree_gss"), th("ptree_gso"), @ind_types.distinctness("positive"),
      ])),
    )
    let present = @kernel.eq_mp(spec(th("genv_find_def_symbol"), [ast, id, glob]), bound)
    @bool.conj_pair(choose(name, present))
  }
  let (main_symbol, main_def) = find_function("XH", main, "main_global")
  let (helper_symbol, helper_def) = find_function(helper_id, helper, "helper_global")

  let range = (memory : String, block : String, hi : String) =>
    "mem_range_perm(\{memory}, \{block}, \{zero}, \{hi}, Cur, Freeable)"
  let range_equations = [th("mem_range_perm"), th("mem_perm")]
  let alloc = (mem : String, hi : String, output : String, block : String) => {
    let allocated = choose(block, choose(output, spec(@pair.thm("PAIR_SURJECTIVE"),
      ["mem_alloc(\{mem}, \{zero}, \{hi})"])))
    let perm = mp("mem_perm_alloc_2", allocated)
    let offset = term("(ofs : Int)")
    let perms = @bool.gen(offset, @bool.specl(@list.List([offset, term("Cur")]), perm))
    let freeable = prove(range("(\{output} : Mem)", "(\{block} : Positive)", hi),
      seq([rw([th("mem_range_perm")]), @tactics.accept_tac(perms)]))
    (allocated, freeable)
  }
  let reserve_global = (mem : String, output : String) => {
    let (allocated, freeable) = alloc(mem, "int_of_num(1)", output + "_allocated", output + "_block")
    let dropped = choose(output, spec(mp("mem_range_perm_drop_2", freeable), ["Nonempty"]))
    [allocated, dropped]
  }
  let globals = reserve_global("mem_empty", "first_global_mem") +
    reserve_global("(first_global_mem : Mem)", "init_mem")
  let mem0 = "(init_mem : Mem)"
  let initialized = prove("genv_init_mem(\{ast}) == SOME(\{mem0})",
    rw(globals + projection_rules + [th("genv_init_mem"), th("genv_alloc_globals"),
      th("genv_alloc_global"), @pair.thm("SND")]))
  let bmain = "(main_global : Positive)"
  let bhelper = "(helper_global : Positive)"
  let start = "Csem_Callstate(Ctypes_Internal(\{main}), NIL, \{stop}, \{mem0})"
  let type_rules = [
    th("csyntax_type_of_fundef"), th("csyntax_type_of_function"), th("ctypes_type_of_params"),
    th("csyntax_fn_params"), th("csyntax_fn_return"), th("csyntax_fn_callconv"),
    @lists.thm("MAP"), @pair.thm("SND"),
  ]
  let main_fd = "Ctypes_Internal(\{main})"
  let initial_rule = spec(th("csem_initial_state_rules"), [program, bmain, main_fd, mem0])
  let initial_mem = prove("genv_init_mem(ctypes_program_of_program(\{program})) == SOME(\{mem0})",
    rw(projection_rules + [initialized]))
  let entry_symbol = prove(
    "genv_find_symbol(\{projected_ge}, ctypes_prog_main(\{program})) == SOME(\{bmain})",
    rw(projection_rules + [main_symbol]),
  )
  let entry_funct = prove("genv_find_funct_ptr(\{projected_ge}, \{bmain}) == SOME(\{main_fd})",
    rw(projection_rules + [th("genv_find_funct_ptr"), main_def]))
  let entry_type = prove("csyntax_type_of_fundef(\{main_fd}) == Ctypes_Tfunction(NIL, \{ty}, cc_default)",
    rw(type_rules))
  let initially = @bool.mp(initial_rule, conjoin([initial_mem, entry_symbol, entry_funct, entry_type]))


  // Allocate and bind the helper's single parameter, and prove its readback.
  let bx = "(x_block : Positive)"
  let mx = "(x_allocated : Mem)"
  let mb = "(argument_bound : Mem)"
  let mf = "(callee_freed : Mem)"
  let env = "ptree_set(\{x_id}, (\{bx}, \{ty}), \{empty})"
  let (alloc_x, range_x) = alloc(mem0, four, "x_allocated", "x_block")
  let aligned = @int.integer_rule(term("∀ n : Int, divides(n, \{zero})"))
  let writable = prove(
    "mem_valid_access(\{mx}, Mint32, \{bx}, \{zero}, Writable)",
    seq([
      @tactics.match_mp_tac(th("mem_valid_access_freeable_any")),
      rw([th("mem_valid_access"), th("size_chunk"), @int.thm("INT_ADD_LID"), range_x, aligned]),
    ]),
  )
  let stored = choose("argument_bound", spec(mp("mem_valid_access_store", writable), [val(19)]))
  let bound_range = prove(range(mb, bx, four), seq([
    rw(range_equations + [mp("mem_store_access", stored)]),
    @tactics.accept_tac(rewrite(range_x, range_equations)),
  ]))
  let freed = choose("callee_freed", mp("mem_range_perm_free", bound_range))
  let env_rules = ["csem_blocks_of_env", "csem_block_of_binding", "csem_empty_env",
    "ptree_empty", "ptree_set", "ptree_set0", "ptree_set'", "ptree_elements", "ptree_xelements'",
    "prev", "prev_append", "ctypes_sizeof", "ctypes_type_int32s"].map(th) +
    [@lists.thm("MAP"), @pair.thm("FST"), @pair.thm("SND")]
  let free_helper = prove("mem_free_list(\{mb}, csem_blocks_of_env(\{ge}, \{env})) == SOME(\{mf})",
    rw([freed, th("mem_free_list")] + env_rules))
  let free_main = prove("mem_free_list(\{mf}, csem_blocks_of_env(\{ge}, \{empty})) == SOME(\{mf})",
    rw([th("mem_free_list")] + env_rules))

  let apply = (relation : String, index : Int, args : Array[String], premises : Array[@kernel.Thm]) => {
    let rule = @equal.beta_rule(spec(clause(relation, index), args))
    if premises.is_empty() { rule } else { @bool.mp(rule, conjoin(premises)) }
  }
  let by_rewrite = (rule : @kernel.Thm, rules : Array[@kernel.Thm]) => {
    let (premise, _) = @basics.dest_imp(@kernel.concl(rule))
    @bool.mp(rule, prove_term(premise, rw(rules)))
  }
  let eval_goal = (goal : String, rules : Array[@kernel.Thm]) =>
    prove(goal, @tactics.conv_tac(cfrontend_eval(rules)))
  let access = ["ctypes_type_is_volatile", "ctypes_access_mode", "ctypes_attr_of_type",
    "ctypes_attr_volatile", "ctypes_noattr", "ctypes_type_int32s"].map(th)
  let int_access = eval_goal("ctypes_access_mode(\{ty}) == Ctypes_By_value(Mint32)", access)
  let nonvolatile = eval_goal("!ctypes_type_is_volatile(\{ty})", access)
  let fits = eval_goal("\{zero} + size_chunk(Mint32) <= two_power_nat(64)",
    [th("size_chunk"), th("two_power_nat")])
  let at_zero = [th("integers_unsigned_zero"), fits]
  let z = "(integers_zero : Word[64])"
  let nil = "(NIL : List[Event])"
  let storev = prove("mem_storev(Mint32, \{mx}, \{ptr(bx)}, \{val(19)}) == SOME(\{mb})",
    rw([th("mem_storev"), stored] + at_zero))
  let assigned = apply("csem_assign_loc", 0, [ge, ty, mx, bx, z, val(19), "Mint32", mb],
    [int_access, nonvolatile, storev])
  let loadv = eval_goal("mem_loadv(Mint32, \{mb}, \{ptr(bx)}) == SOME(\{val(19)})",
    [th("mem_loadv"), th("val_load_result"), mp("mem_load_store_same", stored)] + at_zero)
  let deref_x = apply("csem_deref_loc", 0, [ge, ty, mb, bx, z, "Mint32", val(19)],
    [int_access, nonvolatile, loadv])
  let no_vars = "(NIL : List[(Positive, Ctypes_type)])"
  let no_values = "(NIL : List[Val])"
  let x_get = prove("ptree_get(\{x_id}, \{env}) == SOME((\{bx}, \{ty}))", rw([th("ptree_gss")]))
  let size = eval_goal("ctypes_sizeof(csem_genv_cenv(\{ge}), \{ty}) == \{four}", access + [th("ctypes_sizeof")])
  let alloc_nil = (e : String, m : String) => apply("csem_alloc_variables", 0, [ge, e, m], [])
  let bind_nil = (e : String, m : String) => apply("csem_bind_parameters", 0, [ge, e, m], [])
  let allocated = apply("csem_alloc_variables", 1,
    [ge, empty, mem0, x_id, ty, no_vars, mx, bx, mx, env],
    [rewrite(alloc_x, [@equal.gsym(size)]), alloc_nil(env, mx)])
  let bound = apply("csem_bind_parameters", 1,
    [ge, env, mx, x_id, ty, no_vars, val(19), no_values, val(19), bx, mb, mb],
    [x_get, assigned, bind_nil(env, mb)])
  let entry = (f : String, k : String, e : String, alloc_mem : String, entry_mem : String,
    args : String, alloc_fact : @kernel.Thm, bind_fact : @kernel.Thm) => {
    let rule = spec(clause("csem_sstep", 35), [ge, f, args, k, mem0, e, alloc_mem, entry_mem])
    by_rewrite(rule, [alloc_fact, bind_fact, th("csyntax_fn_params"), th("csyntax_fn_vars"),
      @lists.thm("APPEND"), th("csyntax_var_names"), @lists.thm("MAP"), @pair.thm("FST"),
      th("list_norepet_nil_iff"), th("list_norepet_cons_iff"), @lists.thm("MEM")])
  }
  let int_cast = (value : String, memory : String) =>
    prove("cop_sem_cast(\{value}, \{ty}, \{ty}, \{memory}) == SOME(\{value})",
      @tactics.conv_tac(cop_eval()))
  let add = prove(
    "cop_sem_binary_operation(csem_genv_cenv(\{ge}), Cop_Oadd, \{val(19)}, \{ty}, \{val(23)}, \{ty}, \{mb}) == SOME(\{val(42)})",
    @tactics.conv_tac(cop_eval()),
  )
  let truth = prove("cop_bool_val(\{val(1)}, \{ty}, \{mb}) == SOME(T)", @tactics.conv_tac(cop_eval()))
  let type_of = th("csyntax_typeof")
  let simple_value = (e : String, m : String, v : String) =>
    apply("cstrategy_eval_simple_rvalue", 0, [ge, e, m, v, ty], [])
  let simple_read = (e : String, m : String, a : String, t : String, b : String, v : String,
    location : @kernel.Thm, reading : @kernel.Thm, quiet : @kernel.Thm) =>
    by_rewrite(spec(clause("cstrategy_eval_simple_rvalue", 1), [ge, e, m, b, z, "Ctypes_Full", a, t, v]),
      [type_of, location, reading, quiet])
  let local_x = apply("cstrategy_eval_simple_lvalue", 1, [ge, env, mb, x_id, ty, bx], [x_get])
  let read_x = simple_read(env, mb, x, ty, bx, val(19), local_x, deref_x, nonvolatile)
  let sum_eval = by_rewrite(spec(clause("cstrategy_eval_simple_rvalue", 4),
    [ge, env, mb, "Cop_Oadd", read(x, ty), literal(23), ty, val(19), val(23), val(42)]),
    [type_of, read_x, simple_value(env, mb, val(23)), add])

  let global_lookup = prove("genv_find_symbol(\{projected_ge}, \{helper_id}) == SOME(\{bhelper})",
    rw(projection_rules + [helper_symbol]))
  let local_missing = prove("ptree_get(\{helper_id}, \{empty}) == NONE", rw([th("csem_empty_env"), th("ptree_gempty")]))
  let global_fn = apply("cstrategy_eval_simple_lvalue", 2, [ge, empty, mem0, helper_id, function_type, bhelper],
    [local_missing, global_lookup])
  let by_reference = eval_goal("ctypes_access_mode(\{function_type}) == Ctypes_By_reference", access)
  let quiet_fn = eval_goal("!ctypes_type_is_volatile(\{function_type})", access)
  let deref_fn = apply("csem_deref_loc", 2, [ge, function_type, mem0, bhelper, z], [by_reference])
  let read_fn = simple_read(empty, mem0, helper_var, function_type, bhelper, ptr(bhelper), global_fn, deref_fn, quiet_fn)
  let helper_fd = "Ctypes_Internal(\{helper})"
  let helper_found = prove("genv_find_funct(\{projected_ge}, \{ptr(bhelper)}) == SOME(\{helper_fd})",
    rw(projection_rules + [th("genv_find_funct_find_funct_ptr"), th("genv_find_funct_ptr"), helper_def]))
  let typed_helper = prove("csyntax_type_of_fundef(\{helper_fd}) == \{function_type}", rw(type_rules))
  let classified = eval_goal("cop_classify_fun(\{function_type}) == Cop_fun_case_f([\{ty}], \{ty}, cc_default)",
    [th("cop_classify_fun")])
  let no_args = apply("cstrategy_eval_simple_list", 0, [ge, empty, mem0], [])
  let arg_values = "[\{val(19)}]"
  let evaluated_args = by_rewrite(spec(clause("cstrategy_eval_simple_list", 1),
    [ge, empty, mem0, literal(19), "Csyntax_Enil", ty, "(NIL : List[Ctypes_type])", val(19), no_values, val(19)]),
    [type_of, simple_value(empty, mem0, val(19)), int_cast(val(19), mem0), no_args])

  let rv = "Csem_RV"
  let id = "((x : Csyntax_expr) => x)"
  let top = spec(clause("cstrategy_leftcontext", 0), [rv])
  let comma_context = "((a : Csyntax_expr) => \{comma("a")})"
  let left_comma = apply("cstrategy_leftcontext", 20, [rv, id, sum, ty], [top])
  let main_return = "Csem_Kreturn(\{stop})"
  let caller = "Csem_Kcall(\{main}, \{empty}, \{id}, \{ty}, \{main_return})"
  let helper_return = "Csem_Kreturn(\{caller})"
  let called = by_rewrite(@equal.beta_rule(spec(clause("cstrategy_estep", 14),
    [ge, main, id, read(helper_var, function_type), argument, ty, main_return,
      empty, mem0, "[\{ty}]", ty, "cc_default", ptr(bhelper), arg_values, helper_fd])),
    [top, type_of, classified, read_fn, evaluated_args, helper_found, typed_helper])
  let chosen = by_rewrite(@equal.beta_rule(spec(clause("cstrategy_estep", 6),
    [ge, helper, comma_context, literal(1), literal(0), literal(1), ty, helper_return,
      env, mb, val(1), "T"])),
    [left_comma, simple_value(env, mb, val(1)), type_of, truth])
  let chosen = rewrite(chosen, [])
  let paren = by_rewrite(@equal.beta_rule(spec(clause("cstrategy_estep", 13),
    [ge, helper, comma_context, literal(0), ty, ty, helper_return, env, mb, val(0), val(0)])),
    [left_comma, simple_value(env, mb, val(0)), type_of, int_cast(val(0), mb)])
  let comma_done = by_rewrite(@equal.beta_rule(spec(clause("cstrategy_estep", 12),
    [ge, helper, id, literal(0), sum, ty, helper_return, env, mb, val(0)])),
    [top, simple_value(env, mb, val(0)), type_of])
  let sum_step = spec(clause("cstrategy_estep", 0), [ge, helper, sum, helper_return, env, mb, val(42), ty])
  let (sum_premise, _) = @basics.dest_imp(@kernel.concl(sum_step))
  let summed = @bool.mp(sum_step, prove_term(sum_premise,
    @tactics.conv_tac(cfrontend_eval([sum_eval, type_of]))))
  let returned = (f : String, k : String, e : String, m : String, out : String, free : @kernel.Thm) => {
    let rule = spec(clause("csem_sstep", 27), [ge, f, val(42), ty, k, e, m, val(42), out])
    by_rewrite(rule, [th("csyntax_fn_return"), int_cast(val(42), m), free])
  }
  let path = [
    entry(main, stop, empty, mem0, mem0, no_values, alloc_nil(empty, mem0), bind_nil(empty, mem0)),
    apply("csem_sstep", 26, [ge, main, call(read(helper_var, function_type)), stop, empty, mem0], []),
    called,
    entry(helper, caller, env, mx, mb, arg_values, allocated, bound),
    apply("csem_sstep", 26, [ge, helper, comma(test_expr), caller, env, mb], []),
    chosen, paren, comma_done, summed,
    returned(helper, caller, env, mb, mf, free_helper),
    apply("csem_sstep", 37, [ge, val(42), main, empty, id, ty, main_return, mf], []),
    returned(main, stop, empty, mf, mf, free_main),
  ]

  cfrontend_assert_eval(cfrontend_eval([th("cstrategy_simple")]), "cstrategy_simple(\{comma(test_expr)})", "F")
  // Instantiate immediate safety inversion on the concrete conditional.
  let red = by_rewrite(spec(clause("csem_rred", 9),
    [ge, val(1), ty, literal(0), literal(1), ty, "T", "mem_empty"]),
    [prove("cop_bool_val(\{val(1)}, \{ty}, mem_empty) == SOME(T)", @tactics.conv_tac(cop_eval()))])
  let nondet_top = spec(clause("csem_context", 0), [rv])
  let imm = apply("csem_imm_safe", 3, [ge, empty, rv, id, test_expr, "mem_empty", nil,
    "Csyntax_Eparen(if T { \{literal(0)} } else { \{literal(1)} }, \{ty}, \{ty})", "mem_empty"],
    [red, nondet_top])
  let inverted = @bool.mp(spec(th("cstrategy_imm_safe_inv"), [ge, empty, rv, test_expr, "mem_empty"]), imm)
  let reduced_inversion = @equal.conv_rule(cfrontend_eval([th("cstrategy_invert_expr_prop")]), inverted)
  assert_true(@kernel.hyp(reduced_inversion).is_empty())
  assert_true(@kernel.frees(@kernel.concl(reduced_inversion)).is_empty())
  assert_true(@basics.aconv(
    @kernel.concl(reduced_inversion),
    term("∃ b : Bool, cop_bool_val(\{val(1)}, \{ty}, mem_empty) == SOME(b)"),
  ))

  let finish = "Csem_Returnstate(\{val(42)}, \{stop}, \{mf})"
  let relation = term("cstrategy_step")
  let g = term(ge)
  let last = term(finish)
  let concat = prove("NIL == eapp(NIL, NIL)", rw([th("eapp"), @lists.thm("APPEND")]))
  let mut run = rewrite(@bool.ispecl(@list.List([relation, g, last]), th("smallstep_star_refl")), [th("e0")])
  for i = path.length() - 1; i >= 0; i = i - 1 {
    let selected = rewrite(@equal.beta_rule(path[i]), [th("csyntax_fn_body"), th("csem_call_cont")])
    let (head, args) = @basics.strip_comb(@kernel.concl(selected))
    let operands = args.to_array()
    let source = operands[1]
    let target = operands[3]
    let relation_goal = (r : String) => @basics.list_mk_icomb(r, args)
    let disjunction = if @kernel.dest_const(head).0 == "cstrategy_estep" {
      @bool.disj1(selected, relation_goal("csem_sstep"))
    } else {
      @bool.disj2(relation_goal("cstrategy_estep"), selected)
    }
    let combined = @kernel.eq_mp(@equal.sym(
      @simp.rewrite_conv(@list.List([th("cstrategy_step")]))(relation_goal("cstrategy_step")),
    ), disjunction)
    let prepend = @bool.ispecl(
      @list.List([relation, g, source, term(nil), target, term(nil), last, term(nil)]), th("smallstep_star_left"))
    run = @bool.mp(@bool.mp(@bool.mp(prepend, combined), run), concat)
  }
  let semantics = "cstrategy_semantics(\{program})"
  let semantics_fields = ["cstrategy_semantics", "smallstep_semantics_gen",
    "smallstep_initial_state", "smallstep_step", "smallstep_globalenv", "smallstep_final_state"].map(th)
  let result = term(
    "∃ start : Csem_state, ∃ finish : Csem_state, smallstep_initial_state(\{semantics})(start) && smallstep_star(smallstep_step(\{semantics}), smallstep_globalenv(\{semantics}), start, NIL, finish) && smallstep_final_state(\{semantics})(finish, (word(42) : Word[32]))",
  )
  let finished = spec(th("csem_final_state_rules"), ["(word(42) : Word[32])", mf])
  let (first, tail) = @basics.dest_exists(result)
  let remaining = @kernel.vsubst(@list.List([(term(start), first)]), tail)
  let (final_var, body) = @basics.dest_exists(remaining)
  let instance = @kernel.vsubst(@list.List([(last, final_var)]), body)
  let projections = @simp.rewrite_conv(@list.List(semantics_fields))(instance)
  let execution = @kernel.eq_mp(@equal.sym(projections), conjoin([initially, run, finished]))
  let mut proof = @bool.exists_rule(result, term(start), @bool.exists_rule(remaining, last, execution))
  for i = witnesses.length() - 1; i >= 0; i = i - 1 {
    let (witness, exists) = witnesses[i]
    proof = @bool.choose_rule(witness, exists, proof)
  }
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}

///|
test "Cstrategy inversion predicate reduces every Coq match arm" {
  @cfrontend.build()
  let th = @cfrontend.thm
  let eval = cfrontend_eval([th("cstrategy_invert_expr_prop"), th("csyntax_typeof"),
    th("cstrategy_exprlist_all_values")])
  let ge = "(ge : Csem_genv)"
  let e = "(e : Csem_env)"
  let m = "(m : Mem)"
  let ce = "csem_genv_cenv(\{ge})"
  let symbols = "csem_genv_genv(\{ge})"
  let v1 = "Csyntax_Eval(v1, ty1)"
  let v2 = "Csyntax_Eval(v2, ty2)"
  let loc = "Csyntax_Eloc(b, ofs, bf, ty1)"
  let ptr = "∃ b' : Positive, ∃ ofs' : Word[64], (v1 : Val) == Vptr(b', ofs')"
  let boolean = "∃ truth : Bool, cop_bool_val(v1, ty1, \{m}) == SOME(truth)"
  let values = "cstrategy_exprlist_all_values(rl)"
  let deref = "csem_deref_loc(\{ge}, ty1, \{m}, b, ofs, bf, t, v)"
  let field = (offset : String) => (
    $|∃ b' : Positive, ∃ ofs' : Word[64], (v1 : Val) == Vptr(b', ofs') &&
    $|  (∃ co : Ctypes_composite, ∃ delta : Int, ∃ bf' : Ctypes_bitfield,
    $|    ptree_get(id, \{ce}) == SOME(co) &&
    $|    \{offset}(\{ce}, f, ctypes_co_members(co)) == OK((delta, bf')))
  )
  for (expr, expected) in [
    (loc, "F"),
    ("Csyntax_Evar(id, ty)", "∃ b : Positive, ptree_get(id, \{e}) == SOME((b, (ty : Ctypes_type))) || (ptree_get(id, \{e}) == NONE && genv_find_symbol(\{symbols}, id) == SOME(b))"),
    ("Csyntax_Ederef(\{v1}, ty)", ptr),
    ("Csyntax_Eaddrof(\{loc}, ty)", "(bf : Ctypes_bitfield) == Ctypes_Full"),
    ("Csyntax_Efield(Csyntax_Eval(v1, Ctypes_Tstruct(id, attr)), f, ty)", field("ctypes_field_offset")),
    ("Csyntax_Efield(Csyntax_Eval(v1, Ctypes_Tunion(id, attr)), f, ty)", field("ctypes_union_field_offset")),
    ("Csyntax_Efield(Csyntax_Eval(v1, Ctypes_Tvoid), f, ty)", "F"),
    (v1, "F"),
    ("Csyntax_Evalof(\{loc}, ty)", "(ty1 : Ctypes_type) == ty && (∃ t : List[Event], ∃ v : Val, csem_deref_loc(\{ge}, ty, \{m}, b, ofs, bf, t, v))"),
    ("Csyntax_Eunop(op, \{v1}, ty)", "∃ v : Val, cop_sem_unary_operation(op, v1, ty1, \{m}) == SOME(v)"),
    ("Csyntax_Ebinop(op, \{v1}, \{v2}, ty)", "∃ v : Val, cop_sem_binary_operation(\{ce}, op, v1, ty1, v2, ty2, \{m}) == SOME(v)"),
    ("Csyntax_Ecast(\{v1}, ty)", "∃ v : Val, cop_sem_cast(v1, ty1, ty, \{m}) == SOME(v)"),
    ("Csyntax_Eseqand(\{v1}, r2, ty)", boolean),
    ("Csyntax_Eseqor(\{v1}, r2, ty)", boolean),
    ("Csyntax_Econdition(\{v1}, r1, r2, ty)", boolean),
    ("Csyntax_Eassign(\{loc}, \{v2}, ty)",
      (
        $|∃ v : Val, ∃ m' : Mem, ∃ v' : Val, ∃ t : List[Event],
        $|  ty == ty1 && cop_sem_cast(v2, ty2, ty1, \{m}) == SOME(v) &&
        $|  csem_assign_loc(\{ge}, ty1, \{m}, b, ofs, bf, v, t, m', v')
      )),
    ("Csyntax_Eassignop(op, \{loc}, \{v2}, tyres, ty)", "∃ t : List[Event], ∃ v : Val, ty == ty1 && \{deref}"),
    ("Csyntax_Epostincr(id, \{loc}, ty)", "∃ t : List[Event], ∃ v : Val, ty == ty1 && csem_deref_loc(\{ge}, ty, \{m}, b, ofs, bf, t, v)"),
    ("Csyntax_Ecomma(\{v1}, r2, ty)", "csyntax_typeof(r2) == ty"),
    ("Csyntax_Eparen(\{v1}, ty2, ty)", "∃ v : Val, cop_sem_cast(v1, ty1, ty2, \{m}) == SOME(v)"),
    ("Csyntax_Ecall(\{v1}, rl, ty)",
      (
        $|\{values} → (∃ tyargs : List[Ctypes_type], ∃ tyres : Ctypes_type, ∃ cc : Calling_convention,
        $|  ∃ fd : Csyntax_fundef, ∃ vl : List[Val], cop_classify_fun(ty1) == Cop_fun_case_f(tyargs, tyres, cc) &&
        $|  genv_find_funct(\{symbols}, v1) == SOME(fd) && csem_cast_arguments(\{m}, rl, tyargs, vl) &&
        $|  csyntax_type_of_fundef(fd) == Ctypes_Tfunction(tyargs, tyres, cc))
      )),
    ("Csyntax_Ebuiltin(ef, tyargs, rl, ty)",
      (
        $|\{values} → (∃ vl : List[Val], ∃ t : List[Event], ∃ v : Val, ∃ m' : Mem,
        $|  csem_cast_arguments(\{m}, rl, tyargs, vl) &&
        $|  external_call(ef, genv_to_senv(\{symbols}), vl, \{m}, t, v, m'))
      )),
    ("Csyntax_Ebinop(op, \{v1}, Csyntax_Evar(id, ty2), ty)", "T"),
    ("Csyntax_Esizeof(ty1, ty)", "T"),
  ] {
    cfrontend_assert_eval(eval, "cstrategy_invert_expr_prop(\{ge}, \{e}, \{expr}, \{m})", expected)
  }
  let all = "cstrategy_exprlist_all_values"
  cfrontend_assert_eval(eval, "\{all}(Csyntax_Enil)", "T")
  cfrontend_assert_eval(eval, "\{all}(Csyntax_Econs(\{v1}, rl))", "\{all}(rl)")
  cfrontend_assert_eval(eval, "\{all}(Csyntax_Econs(Csyntax_Evar(id, ty), rl))", "F")
}

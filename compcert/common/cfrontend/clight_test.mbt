// Kernel-checked execution of a closed Clight program. Main sets a
// temporary to 19, then passes and reuses it as the result of a call.
// The callee stores x + 23 in a local and returns it from case 42 of a
// switch inside a conditional. The alternate entry proof binds x in memory.

///|
fn clight_fixture() -> @kernel.Thm raise {
  let th = @cfrontend.thm
  let rw = (rules : Array[@kernel.Thm]) => @simp.rewrite_tac(@list.List(rules))
  let seq = (tactics : Array[@tactics.Tactic]) => @tactics.every(@list.List(tactics))
  let meson = (rules : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(rules))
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
  let prove = (goal : String, tactic : @tactics.Tactic) => {
    @tactics.tac_proof((@list.List([]), term(goal)), tactic) catch {
      e => raise Failure(goal + ": " + e.to_string())
    }
  }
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
  let empty = "clight_empty_env"
  let temp_empty = "(ptree_empty : Clight_temp_env)"
  let stop = "Clight_Kstop"
  let nil = "(NIL : List[Event])"
  let skip = "Clight_Sskip"
  let word = (n : Int) => "(word(\{n}) : Word[32])"
  let val = (n : Int) => "Vint(\{word(n)})"
  let constant = (n : Int) => "Clight_Econst_int(\{word(n)}, \{ty})"
  let variable = (id : String, t : String) => "Clight_Evar(\{id}, \{t})"
  let temp = (id : String) => "Clight_Etempvar(\{id}, \{ty})"
  let ptr = (b : String) => "Vptr(\{b}, integers_zero)"
  let ret = (x : String) => "Clight_Sreturn(SOME(\{x}))"
  let sequence = (first : String, second : String) => "Clight_Ssequence(\{first}, \{second})"
  let x_id = "XH"
  let y_id = "XO(XH)"
  let t_id = "XH"
  let helper_id = "XO(XH)"
  let x = temp(x_id)
  let y = variable(y_id, ty)
  let t = temp(t_id)
  let sum = "Clight_Ebinop(Cop_Oadd, \{x}, \{constant(23)}, \{ty})"
  let assignment = "Clight_Sassign(\{y}, \{sum})"
  let success = ret(y)
  let failure = ret(constant(0))
  let default = "Clight_LScons(NONE, \{failure}, Clight_LSnil)"
  let cases = "Clight_LScons(SOME(int_of_num(42)), \{success}, \{default})"
  let switch_stmt = "Clight_Sswitch(\{y}, \{cases})"
  let conditional = "Clight_Sifthenelse(\{y}, \{switch_stmt}, \{failure})"
  let helper_body = sequence(assignment, conditional)
  let x_vars = "[(\{x_id}, \{ty})]"
  let y_vars = "[(\{y_id}, \{ty})]"
  let helper = "Clight_Mkfunction(\{ty}, cc_default, \{x_vars}, \{y_vars}, NIL, \{helper_body})"
  let function_type = "Ctypes_Tfunction([\{ty}], \{ty}, cc_default)"
  let helper_var = variable(helper_id, function_type)
  let set_arg = "Clight_Sset(\{t_id}, \{constant(19)})"
  let call = "Clight_Scall(SOME(\{t_id}), \{helper_var}, [\{t}])"
  let after_set = sequence(call, ret(t))
  let main = "Clight_Mkfunction(\{ty}, cc_default, NIL, NIL, [(\{t_id}, \{ty})], \{sequence(set_arg, after_set)})"
  let defs = "([(XH, Gfun(Ctypes_Internal(\{main}))), (\{helper_id}, Gfun(Ctypes_Internal(\{helper})))] : List[(Positive, Globdef[Clight_fundef, Ctypes_type])])"
  let program = "(Ctypes_Build_program(\{defs}, [XH], XH, NIL, ptree_empty) : Clight_program)"
  let ast = "(Mkprogram(\{defs}, [XH], XH) : Program[Clight_fundef, Ctypes_type])"
  let ge = "clight_globalenv(\{program})"
  let projected_ge = "clight_genv_genv(\{ge})"
  let cenv = "clight_genv_cenv(\{ge})"
  let sem = "clight_semantics2(\{program})"

  let program_wf = prove(
    "ctypes_program_wf(NIL, ptree_empty)",
    rw(["ctypes_program_wf", "ctypes_build_composite_env", "ctypes_add_composite_definitions"].map(th)),
  )
  let fields = @bool.mp(spec(th("ctypes_mk_program_fields"),
    [defs, "[XH]", "XH", "(NIL : List[Ctypes_composite_definition])", "(ptree_empty : Ctypes_composite_env)"]), program_wf)
  let projection_rules = [fields, th("ctypes_program_of_program"), th("clight_globalenv"),
    th("clight_genv_genv"), th("clight_genv_cenv"), th("prog_defs"), th("prog_public"), th("prog_main")]
  let find_function = (id : String, f : String, name : String) => {
    let glob = "(Gfun(Ctypes_Internal(\{f})) : Globdef[Clight_fundef, Ctypes_type])"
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
  let start = "Clight_Callstate(Ctypes_Internal(\{main}), NIL, \{stop}, \{mem0})"
  let type_rules = [
    th("clight_type_of_fundef"), th("clight_type_of_function"), th("ctypes_type_of_params"),
    th("clight_fn_params"), th("clight_fn_return"), th("clight_fn_callconv"),
    @lists.thm("MAP"), @pair.thm("SND"),
  ]
  let main_fd = "Ctypes_Internal(\{main})"
  let initial_rule = spec(th("clight_initial_state_rules"), [program, bmain, main_fd, mem0])
  let initial_mem = prove("genv_init_mem(ctypes_program_of_program(\{program})) == SOME(\{mem0})",
    rw(projection_rules + [initialized]))
  let entry_symbol = prove(
    "genv_find_symbol(\{projected_ge}, ctypes_prog_main(\{program})) == SOME(\{bmain})",
    rw(projection_rules + [main_symbol]),
  )
  let entry_funct = prove("genv_find_funct_ptr(\{projected_ge}, \{bmain}) == SOME(\{main_fd})",
    rw(projection_rules + [th("genv_find_funct_ptr"), main_def]))
  let entry_type = prove("clight_type_of_fundef(\{main_fd}) == Ctypes_Tfunction(NIL, \{ty}, cc_default)",
    rw(type_rules))
  let initially = @bool.mp(initial_rule, conjoin([initial_mem, entry_symbol, entry_funct, entry_type]))

  let aligned = @int.integer_rule(term("∀ n : Int, divides(n, \{zero})"))
  let store = (m : String, b : String, freeable : @kernel.Thm, v : String, out : String) => {
    let writable = prove(
      "mem_valid_access(\{m}, Mint32, \{b}, \{zero}, Writable)",
      seq([
        @tactics.match_mp_tac(th("mem_valid_access_freeable_any")),
        rw([th("mem_valid_access"), th("size_chunk"), @int.thm("INT_ADD_LID"), freeable, aligned]),
      ]),
    )
    choose(out, spec(mp("mem_valid_access_store", writable), [v]))
  }

  let apply = (relation : String, index : Int, args : Array[String], premises : Array[@kernel.Thm]) => {
    let instance = @equal.beta_rule(spec(clause(relation, index), args))
    if premises.is_empty() { instance } else { @bool.mp(instance, conjoin(premises)) }
  }
  let apply_rewriting = (name : String, rule : @kernel.Thm, equations : Array[@kernel.Thm]) => {
    let (lhs, _) = @basics.dest_imp(@kernel.concl(rule))
    let premise = @tactics.tac_proof((@list.List([]), lhs), seq([
      rw(equations),
      goal => raise Failure(@common.show(goal.1)),
    ])) catch {
      Failure(msg) => raise Failure(name + ": " + msg)
      e => raise e
    }
    @bool.mp(rule, premise)
  }
  let simplify_goal = (goal : String, rules : Array[@kernel.Thm]) =>
    prove(goal, @tactics.conv_tac(cfrontend_eval(rules)))
  let evaluate_cop = (goal : String) =>
    prove(goal, @tactics.conv_tac(cop_eval(extra=[th("clight_typeof")])))
  let z = "(integers_zero : Word[64])"
  let fits = simplify_goal("\{zero} + size_chunk(Mint32) <= two_power_nat(64)",
    [th("size_chunk"), th("two_power_nat")])
  let at_zero = [th("integers_unsigned_zero"), fits]
  let access = [th("ctypes_access_mode"), th("ctypes_type_int32s")]
  let int_access = simplify_goal("ctypes_access_mode(\{ty}) == Ctypes_By_value(Mint32)", access)
  let assign_loc = (m : String, b : String, v : String, out : String, stored : @kernel.Thm) => {
    let storev = prove("mem_storev(Mint32, \{m}, \{ptr(b)}, \{v}) == SOME(\{out})",
      rw([th("mem_storev"), stored] + at_zero))
    apply("clight_assign_loc", 0, [cenv, ty, m, b, z, v, "Mint32", out], [int_access, storev])
  }
  let local_binding = (id : String, block : String, env : String) => {
    prove("ptree_get(\{id}, \{env}) == SOME((\{block}, \{ty}))",
      rw([th("ptree_gsspec"), th("ptree_gss"), @ind_types.distinctness("positive")]))
  }
  let no_vars = "(NIL : List[(Positive, Ctypes_type)])"
  let no_values = "(NIL : List[Val])"
  let formals = "[\{val(19)}]"
  let append = @lists.thm("APPEND")
  let size = simplify_goal("ctypes_sizeof(\{cenv}, \{ty}) == \{four}",
    [th("ctypes_sizeof"), th("ctypes_type_int32s")])
  let alloc_nil = (e : String, m : String) => apply("clight_alloc_variables", 0, [ge, e, m], [])
  let alloc_cons = (e : String, m : String, id : String, rest : String, next_mem : String,
    block : String, out : String, out_env : String, allocated : @kernel.Thm, afterward : @kernel.Thm) =>
    apply("clight_alloc_variables", 1, [ge, e, m, id, ty, rest, next_mem, block, out, out_env],
      [rewrite(allocated, [@equal.gsym(size)]), afterward])
  let entry_rules = [
    "clight_fn_params", "clight_fn_vars", "clight_fn_temps", "clight_var_names",
    "list_norepet_nil_iff", "list_norepet_cons_iff", "list_disjoint",
    "clight_bind_parameter_temps", "clight_create_undef_temps",
  ].map(th) + [append, @lists.thm("MAP"), @lists.thm("MEM"), @pair.thm("FST"), @ind_types.distinctness("positive")]

  // Semantics2 allocates y and passes x in a temporary.
  let by = "(y_block : Positive)"
  let my = "(y_allocated : Mem)"
  let ms = "(y_stored : Mem)"
  let mf = "(callee_freed : Mem)"
  let env_y = "ptree_set(\{y_id}, (\{by}, \{ty}), \{empty})"
  let (alloc_y, range_y) = alloc(mem0, four, "y_allocated", "y_block")
  let allocate_y = alloc_cons(empty, mem0, y_id, no_vars, my, by, my, env_y, alloc_y, alloc_nil(env_y, my))
  let stored = store(my, by, range_y, val(42), "y_stored")
  let write_y = assign_loc(my, by, val(42), ms, stored)
  let writable_y = prove(range(ms, by, four), seq([
    rw([th("mem_range_perm"), th("mem_perm"), mp("mem_store_access", stored)]),
    @tactics.accept_tac(rewrite(range_y, [th("mem_range_perm"), th("mem_perm")])),
  ]))
  let freed = choose("callee_freed", mp("mem_range_perm_free", writable_y))
  let env_rules = ["clight_blocks_of_env", "clight_block_of_binding", "clight_empty_env",
    "ptree_empty", "ptree_set", "ptree_set0", "ptree_set'", "ptree_elements", "ptree_xelements'",
    "prev", "prev_append", "ctypes_sizeof", "ctypes_type_int32s", "mem_free_list"].map(th) +
    [@lists.thm("MAP"), @pair.thm("FST"), @pair.thm("SND")]
  let free_y = prove("mem_free_list(\{ms}, clight_blocks_of_env(\{ge}, \{env_y})) == SOME(\{mf})",
    rw([freed] + env_rules))
  let free_main = prove("mem_free_list(\{mf}, clight_blocks_of_env(\{ge}, \{empty})) == SOME(\{mf})", rw(env_rules))
  let read_y = simplify_goal("mem_loadv(Mint32, \{ms}, \{ptr(by)}) == SOME(\{val(42)})",
    [th("mem_loadv"), th("val_load_result"), mp("mem_load_store_same", stored)] + at_zero)
  let deref_y = apply("clight_deref_loc", 0, [ty, ms, by, z, "Mint32", val(42)], [int_access, read_y])
  let y_get = local_binding(y_id, by, env_y)

  // For semantics1 both x and y are allocated. The first binding is
  // still writable after the second allocation, so bind_parameters stores 19.
  let bx = "(x_block : Positive)"
  let by1 = "(entry1_y_block : Positive)"
  let mx = "(x_allocated : Mem)"
  let mxy = "(entry1_allocated : Mem)"
  let mb = "(entry1_bound : Mem)"
  let env_x = "ptree_set(\{x_id}, (\{bx}, \{ty}), \{empty})"
  let env_xy = "ptree_set(\{y_id}, (\{by1}, \{ty}), \{env_x})"
  let (alloc_x, range_x) = alloc(mem0, four, "x_allocated", "x_block")
  let (alloc_y1, _) = alloc(mx, four, "entry1_allocated", "entry1_y_block")
  let only_y1 = alloc_cons(env_x, mx, y_id, no_vars, mxy, by1, mxy, env_xy, alloc_y1, alloc_nil(env_xy, mxy))
  let alloc_xy = alloc_cons(empty, mem0, x_id, y_vars, mx, bx, mxy, env_xy, alloc_x, only_y1)
  let x_after_alloc = prove(range(mxy, bx, four), seq([
    rw([th("mem_range_perm")]),
    meson([mp("mem_perm_alloc_1", alloc_y1), rewrite(range_x, [th("mem_range_perm")])]),
  ]))
  let bound = store(mxy, bx, x_after_alloc, val(19), "entry1_bound")
  let bind_nil = apply("clight_bind_parameters", 0, [ge, env_xy, mb], [])
  let bind_x = apply("clight_bind_parameters", 1,
    [ge, env_xy, mxy, x_id, ty, no_vars, val(19), no_values, bx, mb, mb],
    [local_binding(x_id, bx, env_xy), assign_loc(mxy, bx, val(19), mb, bound), bind_nil])
  let local_entry = apply_rewriting("function_entry1",
    spec(th("clight_function_entry1_rules"), [ge, helper, formals, mem0, env_xy, temp_empty, mb, mxy]),
    [alloc_xy, bind_x] + entry_rules,
  )

  let temps = (id : String, value : String, le : String) => "ptree_set(\{id}, \{value}, \{le})"
  let main_le = temps(t_id, "Vundef", temp_empty)
  let arg_le = temps(t_id, val(19), main_le)
  let result_le = temps(t_id, val(42), arg_le)
  let helper_le = temps(x_id, val(19), temp_empty)
  let entry2 = "clight_function_entry2(\{ge})"
  let step = (rule : Int, args : Array[String], premises : Array[@kernel.Thm]) =>
    apply("clight_step", rule, [ge, entry2] + args, premises)
  let enter = (f : String, values : String, k : String, e : String, le : String, m : String, alloc_vars : @kernel.Thm) => {
    let entered = apply_rewriting("function_entry2",
      spec(th("clight_function_entry2_rules"), [ge, f, values, mem0, e, le, m]),
      [alloc_vars] + entry_rules,
    )
    step(22, [f, values, k, mem0, e, le, m], [entered])
  }
  let temp_lookup = (id : String, v : String, le : String) =>
    prove("ptree_get(\{id}, \{le}) == SOME(\{v})", rw([th("ptree_gss")]))
  let eval_args = (e : String, le : String, m : String) => [ge, e, le, m]
  let eval_temp = (e : String, le : String, m : String, id : String, v : String) =>
    apply("clight_eval_expr", 4, eval_args(e, le, m) + [id, ty, v], [temp_lookup(id, v, le)])
  let cast = (v : String, expr : String, t : String, m : String) =>
    evaluate_cop("cop_sem_cast(\{v}, clight_typeof(\{expr}), \{t}, \{m}) == SOME(\{v})")
  let eval_const = (e : String, le : String, m : String, n : Int) =>
    apply("clight_eval_expr", 0, eval_args(e, le, m) + [word(n), ty], [])
  let eval_y_loc = (m : String) =>
    apply("clight_eval_lvalue", 0, eval_args(env_y, helper_le, m) + [y_id, by, ty], [y_get])
  let eval_y = apply_rewriting("read y",
    spec(clause("clight_eval_expr", 11), eval_args(env_y, helper_le, ms) + [y, by, z, "Ctypes_Full", val(42)]),
    [eval_y_loc(ms), deref_y, th("clight_typeof")],
  )
  let add = evaluate_cop(
    "cop_sem_binary_operation(\{cenv}, Cop_Oadd, \{val(19)}, clight_typeof(\{x}), \{val(23)}, clight_typeof(\{constant(23)}), \{my}) == SOME(\{val(42)})",
  )
  let eval_sum = apply("clight_eval_expr", 7,
    eval_args(env_y, helper_le, my) + ["Cop_Oadd", x, constant(23), ty, val(19), val(23), val(42)],
    [eval_temp(env_y, helper_le, my, x_id, val(19)), eval_const(env_y, helper_le, my, 23), add])

  // Resolve the function designator, then evaluate and cast its argument list.
  let global_lookup = prove("genv_find_symbol(\{projected_ge}, \{helper_id}) == SOME(\{bhelper})",
    rw(projection_rules + [helper_symbol]))
  let local_missing = prove("ptree_get(\{helper_id}, \{empty}) == NONE", rw([th("clight_empty_env"), th("ptree_gempty")]))
  let eval_fn_loc = apply("clight_eval_lvalue", 1,
    eval_args(empty, arg_le, mem0) + [helper_id, bhelper, function_type], [local_missing, global_lookup])
  let by_reference = simplify_goal("ctypes_access_mode(\{function_type}) == Ctypes_By_reference", access)
  let deref_fn = apply("clight_deref_loc", 1, [function_type, mem0, bhelper, z], [by_reference])
  let eval_fn = apply_rewriting("read helper",
    spec(clause("clight_eval_expr", 11), eval_args(empty, arg_le, mem0) + [helper_var, bhelper, z, "Ctypes_Full", ptr(bhelper)]),
    [eval_fn_loc, deref_fn, th("clight_typeof")],
  )
  let helper_fd = "Ctypes_Internal(\{helper})"
  let helper_found = prove("genv_find_funct(\{projected_ge}, \{ptr(bhelper)}) == SOME(\{helper_fd})",
    rw(projection_rules + [th("genv_find_funct_find_funct_ptr"), th("genv_find_funct_ptr"), helper_def]))
  let typed_helper = prove("clight_type_of_fundef(\{helper_fd}) == \{function_type}", rw(type_rules))
  let classified = simplify_goal("cop_classify_fun(clight_typeof(\{helper_var})) == Cop_fun_case_f([\{ty}], \{ty}, cc_default)",
    [th("cop_classify_fun"), th("clight_typeof")])
  let call_args = eval_args(empty, arg_le, mem0)
  let eval_args_nil = apply("clight_eval_exprlist", 0, call_args, [])
  let eval_call_args = apply("clight_eval_exprlist", 1,
    call_args + [t, "(NIL : List[Clight_expr])", ty, "(NIL : List[Ctypes_type])", val(19), val(19), no_values],
    [eval_temp(empty, arg_le, mem0, t_id, val(19)), cast(val(19), t, ty, mem0), eval_args_nil])

  let kreturn = "Clight_Kseq(\{ret(t)}, \{stop})"
  let caller = "Clight_Kcall(SOME(\{t_id}), \{main}, \{empty}, \{arg_le}, \{kreturn})"
  let kset = "Clight_Kseq(\{after_set}, \{stop})"
  let kassign = "Clight_Kseq(\{conditional}, \{caller})"
  let kswitch = "Clight_Kswitch(\{caller})"
  let case_tail = sequence(failure, skip)
  let kcase = "Clight_Kseq(\{case_tail}, \{kswitch})"
  let bool_value = evaluate_cop("cop_bool_val(\{val(42)}, clight_typeof(\{y}), \{ms}) == SOME(T)")
  let switch_value = evaluate_cop("cop_sem_switch_arg(\{val(42)}, clight_typeof(\{y})) == SOME(int_of_num(42))")
  let returned = (f : String, a : String, k : String, e : String, le : String,
    m : String, out : String, eval : @kernel.Thm, free : @kernel.Thm) => {
    let rule = spec(clause("clight_step", 15), [ge, entry2, f, a, k, e, le, m, val(42), val(42), out])
    let types = [th("clight_typeof"), th("clight_fn_return")]
    let cast_value = rewrite(cast(val(42), a, ty, m), types)
    apply_rewriting("step_return_1", rule, [eval, free, cast_value] + types)
  }
  let sum_cast = rewrite(cast(val(42), sum, ty, my), [th("clight_typeof")])
  let path = [
    // step_internal_function, step_seq, step_set, step_skip_seq, step_seq, step_call
    enter(main, no_values, stop, empty, main_le, mem0, alloc_nil(empty, mem0)),
    step(4, [main, set_arg, after_set, stop, empty, main_le, mem0], []),
    step(1, [main, t_id, constant(19), kset, empty, main_le, mem0, val(19)], [eval_const(empty, main_le, mem0, 19)]),
    step(5, [main, after_set, stop, empty, arg_le, mem0], []),
    step(4, [main, call, ret(t), stop, empty, arg_le, mem0], []),
    step(2, [main, "SOME(\{t_id})", helper_var, "[\{t}]", kreturn, empty, arg_le, mem0,
      "[\{ty}]", ty, "cc_default", ptr(bhelper), formals, helper_fd],
      [classified, eval_fn, eval_call_args, helper_found, typed_helper]),
    // step_internal_function, step_seq, step_assign, step_skip_seq
    enter(helper, formals, caller, env_y, helper_le, my, allocate_y),
    step(4, [helper, assignment, conditional, caller, env_y, helper_le, my], []),
    apply_rewriting("step_assign",
      spec(clause("clight_step", 0), [ge, entry2, helper, y, sum, kassign, env_y, helper_le, my,
        by, z, "Ctypes_Full", val(42), val(42), ms]),
      [eval_y_loc(my), eval_sum, sum_cast, write_y, th("clight_typeof")],
    ),
    step(5, [helper, conditional, caller, env_y, helper_le, ms], []),
    // step_ifthenelse, step_switch, step_seq, step_return_1
    step(8, [helper, y, switch_stmt, failure, caller, env_y, helper_le, ms, val(42), "T"], [eval_y, bool_value]),
    step(17, [helper, y, cases, caller, env_y, helper_le, ms, val(42), "int_of_num(42)"], [eval_y, switch_value]),
    step(4, [helper, success, case_tail, kswitch, env_y, helper_le, ms], []),
    returned(helper, y, kcase, env_y, helper_le, ms, mf, eval_y, free_y),
    // step_returnstate, step_skip_seq, step_return_1
    step(24, [val(42), "SOME(\{t_id})", main, empty, arg_le, kreturn, mf], []),
    step(5, [main, ret(t), stop, empty, result_le, mf], []),
    returned(main, t, stop, empty, result_le, mf, mf, eval_temp(empty, result_le, mf, t_id, val(42)), free_main),
  ]
  let finish = "Clight_Returnstate(\{val(42)}, \{stop}, \{mf})"
  let relation = term("clight_step2")
  let g = term(ge)
  let last = term(finish)
  let concat = prove("\{nil} == eapp(NIL, NIL)", rw([th("eapp"), append]))
  let mut run = rewrite(@bool.ispecl(@list.List([relation, g, last]), th("smallstep_star_refl")), [th("e0")])
  let step_equations = [
    "clight_fn_body", "clight_call_cont", "clight_set_opttemp", "clight_select_switch",
    "clight_select_switch_case", "clight_select_switch_default", "clight_seq_of_labeled_statement",
  ].map(th)
  for i = path.length() - 1; i >= 0; i = i - 1 {
    let selected = rewrite(path[i], step_equations)
    let (_, args) = @basics.strip_comb(@kernel.concl(selected))
    let operands = args.to_array()
    let source = operands[2]
    let target = operands[4]
    let step2_goal = @basics.list_mk_comb(relation, @list.List([g, source, term(nil), target]))
    let as_step2 = @kernel.eq_mp(@equal.sym(
      @simp.rewrite_conv(@list.List([th("clight_step2")]))(step2_goal),
    ), selected)
    let prepend = @bool.ispecl(
      @list.List([relation, g, source, term(nil), target, term(nil), last, term(nil)]), th("smallstep_star_left"),
    )
    run = @bool.mp(@bool.mp(@bool.mp(prepend, as_step2), run), concat) catch {
      Failure(msg) => raise Failure("Clight transition \{i + 1}: " + msg)
      e => raise e
    }
  }
  let finished = spec(th("clight_final_state_rules"), [word(42), mf])
  let semantics_rules = [
    "clight_semantics2", "smallstep_semantics_gen", "smallstep_initial_state", "smallstep_final_state",
    "smallstep_step", "smallstep_globalenv",
  ].map(th)
  let goal = (
    $|∃ start : Clight_state, ∃ finish : Clight_state, ∃ m0 : Mem, ∃ e : Clight_env, ∃ m1 : Mem,
    $|smallstep_initial_state(\{sem}, start) &&
    $|smallstep_star(smallstep_step(\{sem}), smallstep_globalenv(\{sem}), start, NIL, finish) &&
    $|smallstep_final_state(\{sem}, finish, \{word(42)}) &&
    $|genv_init_mem(ctypes_program_of_program(\{program})) == SOME(m0) &&
    $|clight_function_entry1(\{ge}, \{helper}, \{formals}, m0, e, \{temp_empty}, m1)
  )
  let mut proof = prove(goal, seq(
    [start, finish, mem0, env_xy, mb].map(witness => @tactics.exists_tac(term(witness))) +
    [rw(semantics_rules), @tactics.accept_tac(conjoin([initially, run, finished, initial_mem, local_entry]))]
  ))
  for i = witnesses.length() - 1; i >= 0; i = i - 1 {
    let (witness, exists) = witnesses[i]
    proof = @bool.choose_rule(witness, exists, proof)
  }
  proof
}

///|
test "Clight semantics2 returns 42 and semantics1 binds the callee parameter in memory" {
  @cfrontend.build()
  let proof = clight_fixture()
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}

// Kernel-checked execution of CompCert C, using the source-level program
// int helper(int x) { int y; y = x + 23; if (y) return y; else return 0; }
// int main(void) { return helper(19); }

///|
test "CompCert C returns 42 after a parameterized call, local reads and writes, and a conditional" {
  @cfrontend.build()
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
  let empty = "csem_empty_env"
  let stop = "Csem_Kstop"
  let val = (n : Int) => "Vint((word(\{n}) : Word[32]))"
  let eval = (v : String, t : String) => "Csyntax_Eval(\{v}, \{t})"
  let read = (x : String, t : String) => "Csyntax_Evalof(\{x}, \{t})"
  let variable = (id : String, t : String) => "Csyntax_Evar(\{id}, \{t})"
  let ptr = (b : String) => "Vptr(\{b}, integers_zero)"
  let loc = (b : String, t : String) => "Csyntax_Eloc(\{b}, integers_zero, Ctypes_Full, \{t})"
  let ret = (x : String) => "Csyntax_Sreturn(SOME(\{x}))"
  let x_id = "XH"
  let y_id = "XO(XH)"
  let helper_id = "XO(XH)"
  let x = variable(x_id, ty)
  let y = variable(y_id, ty)
  let binop = (left : String) => "Csyntax_Ebinop(Cop_Oadd, \{left}, \{eval(val(23), ty)}, \{ty})"
  let assign = (left : String, right : String) => "Csyntax_Eassign(\{left}, \{right}, \{ty})"
  let assignment = "Csyntax_Sdo(\{assign(y, binop(read(x, ty)))})"
  let on_true = ret(read(y, ty))
  let on_false = ret(eval(val(0), ty))
  let conditional = "Csyntax_Sifthenelse(\{read(y, ty)}, \{on_true}, \{on_false})"
  let helper_body = "Csyntax_Ssequence(\{assignment}, \{conditional})"
  let helper = "Csyntax_Mkfunction(\{ty}, cc_default, [(\{x_id}, \{ty})], [(\{y_id}, \{ty})], \{helper_body})"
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

  // Allocate x and y, and initialize x with the actual argument.
  let bx = "(x_block : Positive)"
  let by = "(y_block : Positive)"
  let mx = "(x_allocated : Mem)"
  let mxy = "(both_allocated : Mem)"
  let mb = "(argument_bound : Mem)"
  let ms = "(local_stored : Mem)"
  let mf = "(callee_freed : Mem)"
  let env_x = "ptree_set(\{x_id}, (\{bx}, \{ty}), \{empty})"
  let env = "ptree_set(\{y_id}, (\{by}, \{ty}), \{env_x})"
  let (alloc_x, range_x) = alloc(mem0, four, "x_allocated", "x_block")
  let (alloc_y, range_y) = alloc(mx, four, "both_allocated", "y_block")
  let two_blocks = prove("!(\{bx} == \{by})", seq([
    meson([mp("mem_fresh_block_alloc", alloc_y), mp("mem_valid_new_block", alloc_x)]),
  ]))
  let x_after_alloc = prove(range(mxy, bx, four), seq([
    rw([th("mem_range_perm")]),
    meson([mp("mem_perm_alloc_1", alloc_y), rewrite(range_x, [th("mem_range_perm")])]),
  ]))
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
  let bound = store(mxy, bx, x_after_alloc, val(19), "argument_bound")
  let preserve_range = (stored : @kernel.Thm, freeable : @kernel.Thm, mem : String, b : String) =>
    prove(range(mem, b, four), seq([
      rw(range_equations + [mp("mem_store_access", stored)]),
      @tactics.accept_tac(rewrite(freeable, range_equations)),
    ]))
  let y_after_bind = preserve_range(bound, range_y, mb, by)
  let stored = store(mb, by, y_after_bind, val(42), "local_stored")
  let x_after_store = preserve_range(stored, preserve_range(bound, x_after_alloc, mb, bx), ms, bx)
  let y_after_store = preserve_range(stored, y_after_bind, ms, by)

  // PTree.elements orders the binding of y before x in this environment.
  let middle = "(y_freed : Mem)"
  let free_y = choose("y_freed", mp("mem_range_perm_free", y_after_store))
  let x_after_free = prove(range(middle, bx, four), seq([
    rw([th("mem_range_perm"), mp("mem_free_perm", free_y), two_blocks]),
    @tactics.accept_tac(rewrite(x_after_store, [th("mem_range_perm")])),
  ]))
  let free_x = choose("callee_freed", mp("mem_range_perm_free", x_after_free))
  let env_rules = ["csem_blocks_of_env", "csem_block_of_binding", "csem_empty_env",
    "ptree_empty", "ptree_set", "ptree_set0", "ptree_set'", "ptree_elements", "ptree_xelements'",
    "prev", "prev_append", "ctypes_sizeof", "ctypes_type_int32s"].map(th) +
    [@lists.thm("MAP"), @pair.thm("FST"), @pair.thm("SND")]
  let free_locals = prove("mem_free_list(\{ms}, csem_blocks_of_env(\{ge}, \{env})) == SOME(\{mf})",
    rw([free_x, free_y, th("mem_free_list")] + env_rules))
  let free_main = prove("mem_free_list(\{mf}, csem_blocks_of_env(\{ge}, \{empty})) == SOME(\{mf})",
    rw([th("mem_free_list")] + env_rules))

  let simplify_goal = (goal : String, rules : Array[@kernel.Thm]) =>
    prove(goal, @tactics.conv_tac(cfrontend_eval(rules)))
  let apply = (relation : String, index : Int, args : Array[String], premises : Array[@kernel.Thm]) => {
    let instance = @equal.beta_rule(spec(clause(relation, index), args))
    if premises.is_empty() { instance } else {
      @bool.mp(instance, conjoin(premises))
    }
  }
  let access = ["ctypes_type_is_volatile", "ctypes_access_mode", "ctypes_attr_of_type",
    "ctypes_attr_volatile", "ctypes_noattr", "ctypes_type_int32s"].map(th)
  let int_access = simplify_goal("ctypes_access_mode(\{ty}) == Ctypes_By_value(Mint32)", access)
  let nonvolatile = simplify_goal("!ctypes_type_is_volatile(\{ty})", access)
  let fits = simplify_goal("\{zero} + size_chunk(Mint32) <= two_power_nat(64)",
    [th("size_chunk"), th("two_power_nat")])
  let at_zero = [th("integers_unsigned_zero"), fits]
  let assigned = (before : String, block : String, v : String, after : String, written : @kernel.Thm) => {
    let storev = prove("mem_storev(Mint32, \{before}, \{ptr(block)}, \{v}) == SOME(\{after})",
      rw([th("mem_storev"), written] + at_zero))
    apply("csem_assign_loc", 0, [ge, ty, before, block, "(integers_zero : Word[64])", v, "Mint32", after],
      [int_access, nonvolatile, storev])
  }
  let deref = (m : String, block : String, v : String, written : @kernel.Thm) => {
    let load = mp("mem_load_store_same", written)
    let loadv = simplify_goal("mem_loadv(Mint32, \{m}, \{ptr(block)}) == SOME(\{v})",
      [th("mem_loadv"), th("val_load_result"), load] + at_zero)
    apply("csem_deref_loc", 0, [ge, ty, m, block, "(integers_zero : Word[64])", "Mint32", v],
      [int_access, nonvolatile, loadv])
  }
  let write_x = assigned(mxy, bx, val(19), mb, bound)
  let write_y = assigned(mb, by, val(42), ms, stored)
  let read_x = deref(mb, bx, val(19), bound)
  let read_y = deref(ms, by, val(42), stored)
  let no_vars = "(NIL : List[(Positive, Ctypes_type)])"
  let no_values = "(NIL : List[Val])"
  let x_vars = "[(\{x_id}, \{ty})]"
  let y_vars = "[(\{y_id}, \{ty})]"
  let x_get = prove("ptree_get(\{x_id}, \{env}) == SOME((\{bx}, \{ty}))",
    rw([th("ptree_gsspec"), th("ptree_gss"), @ind_types.distinctness("positive")]))
  let y_get = prove("ptree_get(\{y_id}, \{env}) == SOME((\{by}, \{ty}))", rw([th("ptree_gss")]))
  let size = simplify_goal("ctypes_sizeof(csem_genv_cenv(\{ge}), \{ty}) == \{four}",
    [th("ctypes_sizeof"), th("ctypes_type_int32s")])
  let alloc_y_typed = rewrite(alloc_y, [@equal.gsym(size)])
  let alloc_x_typed = rewrite(alloc_x, [@equal.gsym(size)])
  let alloc_nil = (e : String, m : String) => apply("csem_alloc_variables", 0, [ge, e, m], [])
  let only_y = apply("csem_alloc_variables", 1,
    [ge, env_x, mx, y_id, ty, no_vars, mxy, by, mxy, env],
    [alloc_y_typed, alloc_nil(env, mxy)])
  let alloc_both = apply("csem_alloc_variables", 1,
    [ge, empty, mem0, x_id, ty, y_vars, mx, bx, mxy, env], [alloc_x_typed, only_y])
  let bind_nil = (e : String, m : String) => apply("csem_bind_parameters", 0, [ge, e, m], [])
  let bind_x = apply("csem_bind_parameters", 1,
    [ge, env, mxy, x_id, ty, no_vars, val(19), no_values, val(19), bx, mb, mb],
    [x_get, write_x, bind_nil(env, mb)])
  let distinct_locals = prove("list_norepet(APPEND(csyntax_var_names(\{x_vars}), csyntax_var_names(\{y_vars})))",
    rw([th("csyntax_var_names"), @lists.thm("MAP"), @lists.thm("APPEND"), @lists.thm("MEM"),
      @pair.thm("FST"), th("list_norepet_nil_iff"), th("list_norepet_cons_iff"),
      @ind_types.distinctness("positive")]))
  let fix_rule_premise = (rule : @kernel.Thm, equations : Array[@kernel.Thm], premises : Array[@kernel.Thm]) => {
    let (lhs, _) = @basics.dest_imp(@kernel.concl(rule))
    @bool.mp(rule, @tactics.tac_proof((@list.List([]), lhs), rw(equations + premises)))
  }
  let entry = (f : String, k : String, e : String, alloc_mem : String, entry_mem : String,
    args : String, allocated : @kernel.Thm, binding : @kernel.Thm) => {
    let rule = spec(clause("csem_sstep", 35), [ge, f, args, k, mem0, e, alloc_mem, entry_mem])
    fix_rule_premise(rule, [distinct_locals, th("csyntax_fn_params"), th("csyntax_fn_vars"),
      @lists.thm("APPEND"), th("csyntax_var_names"), @lists.thm("MAP"), @pair.thm("FST"),
      th("list_norepet_nil_iff"), th("list_norepet_cons_iff"), @lists.thm("MEM"),
      @ind_types.distinctness("positive")], [allocated, binding])
  }
  let int_cast = (value : String, memory : String) =>
    prove("cop_sem_cast(\{value}, \{ty}, \{ty}, \{memory}) == SOME(\{value})",
      @tactics.conv_tac(cop_eval()))
  let binop_42 = prove(
    "cop_sem_binary_operation(csem_genv_cenv(\{ge}), Cop_Oadd, \{val(19)}, \{ty}, \{val(23)}, \{ty}, \{mb}) == SOME(\{val(42)})",
    @tactics.conv_tac(cop_eval()),
  )
  let evaluates_true = prove("cop_bool_val(\{val(42)}, \{ty}, \{ms}) == SOME(T)", @tactics.conv_tac(cop_eval()))

  // Compose each evaluation context out of its introduction rules.
  // The current context is the last argument of the proved judgment.
  let context = (kind : String, layers : Array[(Int, Array[String])]) => {
    let mut proof = spec(clause("csem_context", 0), [kind])
    for (rule, args) in layers {
      let (_, current) = @kernel.dest_comb(@kernel.concl(proof))
      let next = @bool.specl(@list.List([term(kind), current] + args.map(s => term(s))),
        clause("csem_context", rule))
      proof = @bool.mp(@equal.beta_rule(next), proof)
    }
    proof
  }
  let lv = "Csem_LV"
  let rv = "Csem_RV"
  let estep = (rule : Int, f : String, a : String, k : String, e : String, m : String,
    reduction : @kernel.Thm, ctx : @kernel.Thm, extra : Array[String]) => {
    let (_, c) = @kernel.dest_comb(@kernel.concl(ctx))
    let args = [term(ge), c] + ([f, a, k, e, m] + extra).map(s => term(s))
    let r = @bool.specl(@list.List(args), clause("csem_estep", rule))
    @bool.mp(@equal.beta_rule(r), @bool.conj(reduction, ctx))
  }
  let z = "(integers_zero : Word[64])"
  let main_return = "Csem_Kreturn(\{stop})"
  let id_context = "((x : Csyntax_expr) => x)"
  let caller = "Csem_Kcall(\{main}, \{empty}, \{id_context}, \{ty}, \{main_return})"
  let next = "Csem_Kseq(\{conditional}, \{caller})"
  let during_assign = "Csem_Kdo(\{next})"
  let during_if = "Csem_Kifthenelse(\{on_true}, \{on_false}, \{caller})"
  let helper_return = "Csem_Kreturn(\{caller})"
  let lx = loc(bx, ty)
  let ly = loc(by, ty)
  let lhelper = loc(bhelper, function_type)
  let vhelper = eval(ptr(bhelper), function_type)
  let nil = "(NIL : List[Event])"

  let global_lookup = prove("genv_find_symbol(\{projected_ge}, \{helper_id}) == SOME(\{bhelper})",
    rw(projection_rules + [helper_symbol]))
  let local_missing = prove("ptree_get(\{helper_id}, \{empty}) == NONE", rw([th("csem_empty_env"), th("ptree_gempty")]))
  let global_red = apply("csem_lred", 1, [ge, empty, helper_id, function_type, mem0, bhelper],
    [local_missing, global_lookup])
  let by_reference = simplify_goal("ctypes_access_mode(\{function_type}) == Ctypes_By_reference", access)
  let function_loc = apply("csem_deref_loc", 2, [ge, function_type, mem0, bhelper, z], [by_reference])
  let read_fn = apply("csem_rred", 0, [ge, bhelper, z, "Ctypes_Full", function_type, mem0, nil, ptr(bhelper)],
    [function_loc])
  let helper_found = prove("genv_find_funct(\{projected_ge}, \{ptr(bhelper)}) == SOME(Ctypes_Internal(\{helper}))",
    rw(projection_rules + [th("genv_find_funct_find_funct_ptr"), th("genv_find_funct_ptr"), helper_def]))
  let typed_helper = prove("csyntax_type_of_fundef(Ctypes_Internal(\{helper})) == \{function_type}", rw(type_rules))
  let classified = simplify_goal("cop_classify_fun(\{function_type}) == Cop_fun_case_f([\{ty}], \{ty}, cc_default)",
    [th("cop_classify_fun")])
  let cast_arg = apply("csem_cast_arguments", 1,
    [mem0, val(19), ty, "Csyntax_Enil", ty, "(NIL : List[Ctypes_type])", val(19), no_values],
    [int_cast(val(19), mem0), apply("csem_cast_arguments", 0, [mem0], [])])
  let called = apply("csem_callred", 0,
    [ge, ptr(bhelper), function_type, mem0, "[\{ty}]", ty, "cc_default", argument, ty,
      "Ctypes_Internal(\{helper})", "[\{val(19)}]"],
    [helper_found, cast_arg, typed_helper, classified])
  let local_red = (id : String, block : String, m : String, found : @kernel.Thm) =>
    apply("csem_lred", 0, [ge, env, id, ty, m, block], [found])
  let read_red = (block : String, m : String, v : String, reading : @kernel.Thm) =>
    apply("csem_rred", 0, [ge, block, z, "Ctypes_Full", ty, m, nil, v], [reading])
  let sum = apply("csem_rred", 3, [ge, "Cop_Oadd", val(19), ty, val(23), ty, ty, mb, val(42)], [binop_42])
  let put_y = apply("csem_rred", 12, [ge, by, z, ty, "Ctypes_Full", val(42), ty, mb, val(42), nil, ms, val(42)],
    [int_cast(val(42), mb), write_y])
  let read_local_at_top = (k : String) => [
    estep(0, helper, y, k, env, ms, local_red(y_id, by, ms, y_get), context(lv, [(3, [ty])]), [ly, ms]),
    estep(1, helper, read(ly, ty), k, env, ms, read_red(by, ms, val(42), read_y), context(rv, []),
      [nil, eval(val(42), ty), ms]),
  ]

  let stmt_step = (rule : Int, f : String, k : String, e : String, m : String, args : Array[String]) =>
    apply("csem_sstep", rule, [ge, f] + args + [k, e, m], [])
  let returned = (f : String, k : String, e : String, m : String, out : String, free : @kernel.Thm) => {
    let rule = spec(clause("csem_sstep", 27), [ge, f, val(42), ty, k, e, m, val(42), out])
    fix_rule_premise(rule, [th("csyntax_fn_return")], [int_cast(val(42), m), free])
  }
  let path = [
    // step_internal_function, step_return_1, step_lred, step_rred, step_call
    entry(main, stop, empty, mem0, mem0, no_values, alloc_nil(empty, mem0), bind_nil(empty, mem0)),
    stmt_step(26, main, stop, empty, mem0, [call(read(helper_var, function_type))]),
    estep(0, main, helper_var, main_return, empty, mem0, global_red,
      context(lv, [(3, [function_type]), (17, [argument, ty])]), [lhelper, mem0]),
    estep(1, main, read(lhelper, function_type), main_return, empty, mem0, read_fn,
      context(rv, [(17, [argument, ty])]), [nil, vhelper, mem0]),
    estep(2, main, call(vhelper), main_return, empty, mem0, called, context(rv, []),
      ["Ctypes_Internal(\{helper})", "[\{val(19)}]", ty]),
    // step_internal_function, step_seq, step_do_1
    entry(helper, caller, env, mxy, mb, "[\{val(19)}]", alloc_both, bind_x),
    stmt_step(2, helper, caller, env, mb, [assignment, conditional]),
    stmt_step(0, helper, next, env, mb, [assign(y, binop(read(x, ty)))]),
    // Evaluate the assignment's left operand, then the addition on its right.
    estep(0, helper, y, during_assign, env, mb, local_red(y_id, by, mb, y_get),
      context(lv, [(12, [binop(read(x, ty)), ty])]), [ly, mb]),
    estep(0, helper, x, during_assign, env, mb, local_red(x_id, bx, mb, x_get),
      context(lv, [(3, [ty]), (6, ["Cop_Oadd", eval(val(23), ty), ty]), (13, [ly, ty])]), [lx, mb]),
    estep(1, helper, read(lx, ty), during_assign, env, mb, read_red(bx, mb, val(19), read_x),
      context(rv, [(6, ["Cop_Oadd", eval(val(23), ty), ty]), (13, [ly, ty])]),
      [nil, eval(val(19), ty), mb]),
    estep(1, helper, binop(eval(val(19), ty)), during_assign, env, mb, sum,
      context(rv, [(13, [ly, ty])]), [nil, eval(val(42), ty), mb]),
    estep(1, helper, assign(ly, eval(val(42), ty)), during_assign, env, mb, put_y,
      context(rv, []), [nil, eval(val(42), ty), ms]),
    // step_do_2, step_skip_seq, step_ifthenelse_1
    stmt_step(1, helper, next, env, ms, [val(42), ty]),
    stmt_step(3, helper, caller, env, ms, [conditional]),
    stmt_step(6, helper, caller, env, ms, [read(y, ty), on_true, on_false]),
  ] + read_local_at_top(during_if) + [
    // step_ifthenelse_2 and step_return_1
    apply("csem_sstep", 7, [ge, helper, val(42), ty, on_true, on_false, caller, env, ms, "T"], [evaluates_true]),
    stmt_step(26, helper, caller, env, ms, [read(y, ty)]),
  ] + read_local_at_top(helper_return) + [
    // step_return_2, step_returnstate, step_return_2
    returned(helper, caller, env, ms, mf, free_locals),
    apply("csem_sstep", 37, [ge, val(42), main, empty, id_context, ty, main_return, mf], []),
    returned(main, stop, empty, mf, mf, free_main),
  ]

  let finish = "Csem_Returnstate(\{val(42)}, \{stop}, \{mf})"
  let relation = term("csem_step")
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
    let disjunction = if @kernel.dest_const(head).0 == "csem_estep" {
      @bool.disj1(selected, relation_goal("csem_sstep"))
    } else {
      @bool.disj2(relation_goal("csem_estep"), selected)
    }
    let combined = @kernel.eq_mp(@equal.sym(
      @simp.rewrite_conv(@list.List([th("csem_step")]))(relation_goal("csem_step")),
    ), disjunction)
    let prepend = @bool.ispecl(
      @list.List([relation, g, source, term(nil), target, term(nil), last, term(nil)]), th("smallstep_star_left"))
    run = @bool.mp(@bool.mp(@bool.mp(prepend, combined), run), concat)
  }
  let result = term(
    "∃ start : Csem_state, ∃ finish : Csem_state, csem_initial_state(\{program}, start) && smallstep_star(csem_step, \{ge}, start, NIL, finish) && csem_final_state(finish, (word(42) : Word[32]))",
  )
  let finished = spec(th("csem_final_state_rules"), ["(word(42) : Word[32])", mf])
  let (first, tail) = @basics.dest_exists(result)
  let mut proof = @bool.exists_rule(result, term(start), @bool.exists_rule(
    @kernel.vsubst(@list.List([(term(start), first)]), tail),
    last, @bool.conj(initially, @bool.conj(run, finished)),
  ))
  for i = witnesses.length() - 1; i >= 0; i = i - 1 {
    let (witness, exists) = witnesses[i]
    proof = @bool.choose_rule(witness, exists, proof)
  }
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}

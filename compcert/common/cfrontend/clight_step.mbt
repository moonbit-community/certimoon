// CompCert's cfrontend/Clight.v (v3.18), continuations, states and
// transitions. See clight.mbt for the license and porting notes.

///|
fn define_clight_states() -> Unit raise {
  datatype(
    "clight_cont",
    (
      #|enum Clight_cont {
      #|  Clight_Kstop; Clight_Kseq(Clight_statement, Clight_cont);
      #|  Clight_Kloop1(Clight_statement, Clight_statement, Clight_cont);
      #|  Clight_Kloop2(Clight_statement, Clight_statement, Clight_cont);
      #|  Clight_Kswitch(Clight_cont);
      #|  Clight_Kcall(Option[Positive], Clight_function, Clight_env, Clight_temp_env, Clight_cont)
      #|}
    ),
  )
  rec_def(
    "clight_call_cont", thm("clight_cont_recursion"),
    (
      #|clight_call_cont(Clight_Kstop) == Clight_Kstop &&
      #|clight_call_cont(Clight_Kseq(s, k)) == clight_call_cont(k) &&
      #|clight_call_cont(Clight_Kloop1(s1, s2, k)) == clight_call_cont(k) &&
      #|clight_call_cont(Clight_Kloop2(s1, s2, k)) == clight_call_cont(k) &&
      #|clight_call_cont(Clight_Kswitch(k)) == clight_call_cont(k) &&
      #|clight_call_cont(Clight_Kcall(optid, f, e, le, k)) == Clight_Kcall(optid, f, e, le, k)
    ),
  )
  def(
    "clight_is_call_cont",
    (
      #|∀ k : Clight_cont, clight_is_call_cont(k) == (match k {
      #|  Clight_Kstop => T; Clight_Kcall(optid, f, e, le, k') => T; other => F
      #|})
    ),
  )
  datatype(
    "clight_state",
    (
      #|enum Clight_state {
      #|  Clight_State(Clight_function, Clight_statement, Clight_cont, Clight_env, Clight_temp_env, Mem);
      #|  Clight_Callstate(Clight_fundef, List[Val], Clight_cont, Mem);
      #|  Clight_Returnstate(Val, Clight_cont, Mem)
      #|}
    ),
  )
}

///|
fn define_clight_labels() -> Unit raise {
  let stmt = (
    #|(clight_find_label : (Clight_label, Clight_statement, Clight_cont) -> Option[(Clight_statement, Clight_cont)])
    #|  (lbl, Clight_Ssequence(s1, s2), k) ==
    #|  (match clight_find_label(lbl, s1, Clight_Kseq(s2, k)) {
    #|    SOME(sk) => SOME(sk); NONE => clight_find_label(lbl, s2, k)
    #|  }) &&
    #|clight_find_label(lbl, Clight_Sifthenelse(a, s1, s2), k) ==
    #|  (match clight_find_label(lbl, s1, k) {
    #|    SOME(sk) => SOME(sk); NONE => clight_find_label(lbl, s2, k)
    #|  }) &&
    #|clight_find_label(lbl, Clight_Sloop(s1, s2), k) ==
    #|  (match clight_find_label(lbl, s1, Clight_Kloop1(s1, s2, k)) {
    #|    SOME(sk) => SOME(sk); NONE => clight_find_label(lbl, s2, Clight_Kloop2(s1, s2, k))
    #|  }) &&
    #|clight_find_label(lbl, Clight_Sswitch(a, sl), k) == clight_find_label_ls(lbl, sl, Clight_Kswitch(k)) &&
    #|clight_find_label(lbl, Clight_Slabel(lbl', s), k) ==
    #|  (if lbl == lbl' { SOME((s, k)) } else { clight_find_label(lbl, s, k) }) &&
    #|clight_find_label(lbl, Clight_Sskip, k) == NONE &&
    #|clight_find_label(lbl, Clight_Sassign(a1, a2), k) == NONE &&
    #|clight_find_label(lbl, Clight_Sset(id, a), k) == NONE &&
    #|clight_find_label(lbl, Clight_Scall(optid, a, args), k) == NONE &&
    #|clight_find_label(lbl, Clight_Sbuiltin(optid, ef, tys, args), k) == NONE &&
    #|clight_find_label(lbl, Clight_Sbreak, k) == NONE &&
    #|clight_find_label(lbl, Clight_Scontinue, k) == NONE &&
    #|clight_find_label(lbl, Clight_Sreturn(opt), k) == NONE &&
    #|clight_find_label(lbl, Clight_Sgoto(id), k) == NONE
  )
  let labels = (
    #|(clight_find_label_ls : (Clight_label, Clight_labeled_statements, Clight_cont) -> Option[(Clight_statement, Clight_cont)])
    #|  (lbl, Clight_LSnil, k) == NONE &&
    #|clight_find_label_ls(lbl, Clight_LScons(c, s, sl), k) ==
    #|  (match clight_find_label(lbl, s, Clight_Kseq(clight_seq_of_labeled_statement(sl), k)) {
    #|    SOME(sk) => SOME(sk); NONE => clight_find_label_ls(lbl, sl, k)
    #|  })
  )
  let recursion = thm("clight_statement_recursion")
  let equations = @recursion.new_recursive_definition(recursion)(tm(stmt + " && " + labels)) catch {
    e => raise Failure("compcert/cfrontend: defining Clight label lookup: " + e.to_string())
  }
  let clauses = @bool.conjuncts_rule(equations).to_array()
  record("clight_find_label", csem_conjoin(clauses[:14]), "definition")
  record("clight_find_label_ls", csem_conjoin(clauses[14:]), "definition")
}

///|
fn define_clight_step() -> Unit raise {
  let entry = "(Clight_function, List[Val], Mem, Clight_env, Clight_temp_env, Mem) -> Bool"
  let section_args = "∀ ge : Clight_genv, ∀ function_entry : \{entry}"
  let args = "\{section_args}, ∀ f : Clight_function"
  let locals = "∀ k : Clight_cont, ∀ e : Clight_env, ∀ le : Clight_temp_env, ∀ m : Mem"
  let statements = "∀ s1 : Clight_statement, ∀ s2 : Clight_statement"
  let cenv = "clight_genv_cenv(ge)"
  let genv = "clight_genv_genv(ge)"
  let senv = "genv_to_senv(\{genv})"
  let free = "mem_free_list(m, clight_blocks_of_env(ge, e)) == SOME(m')"
  let skip = "Clight_Sskip"
  let continue_stmt = "Clight_Scontinue"
  let break_stmt = "Clight_Sbreak"
  let state = (s : String, k : String) => "Clight_State(f, \{s}, \{k}, e, le, m)"
  let silent = (from : String, to : String) => "clight_step(ge, function_entry, \{from}, NIL, \{to})"
  csem_relation("clight_step", "(Clight_genv, \{entry}, Clight_state, List[Event], Clight_state) -> Bool", [
    // step_assign
    (
      $|\{args}, ∀ a1 : Clight_expr, ∀ a2 : Clight_expr, \{locals},
      $|∀ loc : Positive, ∀ ofs : Word[64], ∀ bf : Ctypes_bitfield, ∀ v2 : Val, ∀ v : Val, ∀ m' : Mem,
      $|clight_eval_lvalue(ge, e, le, m, a1, loc, ofs, bf) && clight_eval_expr(ge, e, le, m, a2, v2) &&
      $|cop_sem_cast(v2, clight_typeof(a2), clight_typeof(a1), m) == SOME(v) &&
      $|clight_assign_loc(\{cenv}, clight_typeof(a1), m, loc, ofs, bf, v, m') →
      $|\{silent(state("Clight_Sassign(a1, a2)", "k"), "Clight_State(f, Clight_Sskip, k, e, le, m')")}
    ),
    // step_set
    (
      $|\{args}, ∀ id : Positive, ∀ a : Clight_expr, \{locals}, ∀ v : Val,
      $|clight_eval_expr(ge, e, le, m, a, v) →
      $|\{silent(state("Clight_Sset(id, a)", "k"), "Clight_State(f, Clight_Sskip, k, e, ptree_set(id, v, le), m)")}
    ),
    // step_call
    (
      $|\{args}, ∀ optid : Option[Positive], ∀ a : Clight_expr, ∀ al : List[Clight_expr], \{locals},
      $|∀ tyargs : List[Ctypes_type], ∀ tyres : Ctypes_type, ∀ cconv : Calling_convention,
      $|∀ vf : Val, ∀ vargs : List[Val], ∀ fd : Clight_fundef,
      $|cop_classify_fun(clight_typeof(a)) == Cop_fun_case_f(tyargs, tyres, cconv) &&
      $|clight_eval_expr(ge, e, le, m, a, vf) && clight_eval_exprlist(ge, e, le, m, al, tyargs, vargs) &&
      $|genv_find_funct(\{genv}, vf) == SOME(fd) && clight_type_of_fundef(fd) == Ctypes_Tfunction(tyargs, tyres, cconv) →
      $|\{silent(state("Clight_Scall(optid, a, al)", "k"), "Clight_Callstate(fd, vargs, Clight_Kcall(optid, f, e, le, k), m)")}
    ),
    // step_builtin
    (
      $|\{args}, ∀ optid : Option[Positive], ∀ ef : External_function,
      $|∀ tyargs : List[Ctypes_type], ∀ al : List[Clight_expr], \{locals},
      $|∀ vargs : List[Val], ∀ t : List[Event], ∀ vres : Val, ∀ m' : Mem,
      $|clight_eval_exprlist(ge, e, le, m, al, tyargs, vargs) && external_call(ef, \{senv}, vargs, m, t, vres, m') →
      $|clight_step(ge, function_entry, \{state("Clight_Sbuiltin(optid, ef, tyargs, al)", "k")}, t,
      $|  Clight_State(f, Clight_Sskip, k, e, clight_set_opttemp(optid, vres, le), m'))
    ),
    // step_seq
    "\{args}, \{statements}, \{locals}, \{silent(state("Clight_Ssequence(s1, s2)", "k"), state("s1", "Clight_Kseq(s2, k)"))}",
    // step_skip_seq, step_continue_seq, step_break_seq
  ] + [(skip, "s"), (continue_stmt, continue_stmt), (break_stmt, break_stmt)].map(rule =>
    "\{args}, ∀ s : Clight_statement, \{locals}, \{silent(state(rule.0, "Clight_Kseq(s, k)"), state(rule.1, "k"))}"
  ) + [
    // step_ifthenelse
    (
      $|\{args}, ∀ a : Clight_expr, \{statements}, \{locals}, ∀ v1 : Val, ∀ b : Bool,
      $|clight_eval_expr(ge, e, le, m, a, v1) && cop_bool_val(v1, clight_typeof(a), m) == SOME(b) →
      $|\{silent(state("Clight_Sifthenelse(a, s1, s2)", "k"), state("if b { s1 } else { s2 }", "k"))}
    ),
    // step_loop
    "\{args}, \{statements}, \{locals}, \{silent(state("Clight_Sloop(s1, s2)", "k"), state("s1", "Clight_Kloop1(s1, s2, k)"))}",
    // step_skip_or_continue_loop1
    (
      $|\{args}, \{statements}, \{locals}, ∀ x : Clight_statement, (x == \{skip} || x == \{continue_stmt}) →
      $|\{silent(state("x", "Clight_Kloop1(s1, s2, k)"), state("s2", "Clight_Kloop2(s1, s2, k)"))}
    ),
    // step_break_loop1
    "\{args}, \{statements}, \{locals}, \{silent(state(break_stmt, "Clight_Kloop1(s1, s2, k)"), state(skip, "k"))}",
    // step_skip_loop2
    "\{args}, \{statements}, \{locals}, \{silent(state(skip, "Clight_Kloop2(s1, s2, k)"), state("Clight_Sloop(s1, s2)", "k"))}",
    // step_break_loop2
    "\{args}, \{statements}, \{locals}, \{silent(state(break_stmt, "Clight_Kloop2(s1, s2, k)"), state(skip, "k"))}",
    // step_return_0
    (
      $|\{args}, \{locals}, ∀ m' : Mem, \{free} →
      $|\{silent(state("Clight_Sreturn(NONE)", "k"), "Clight_Returnstate(Vundef, clight_call_cont(k), m')")}
    ),
    // step_return_1
    (
      $|\{args}, ∀ a : Clight_expr, \{locals}, ∀ v : Val, ∀ v' : Val, ∀ m' : Mem,
      $|clight_eval_expr(ge, e, le, m, a, v) && cop_sem_cast(v, clight_typeof(a), clight_fn_return(f), m) == SOME(v') &&
      $|\{free} →
      $|\{silent(state("Clight_Sreturn(SOME(a))", "k"), "Clight_Returnstate(v', clight_call_cont(k), m')")}
    ),
    // step_skip_call
    (
      $|\{args}, \{locals}, ∀ m' : Mem, clight_is_call_cont(k) && \{free} →
      $|\{silent(state(skip, "k"), "Clight_Returnstate(Vundef, k, m')")}
    ),
    // step_switch
    (
      $|\{args}, ∀ a : Clight_expr, ∀ sl : Clight_labeled_statements, \{locals}, ∀ v : Val, ∀ n : Int,
      $|clight_eval_expr(ge, e, le, m, a, v) && cop_sem_switch_arg(v, clight_typeof(a)) == SOME(n) →
      $|\{silent(state("Clight_Sswitch(a, sl)", "k"), state("clight_seq_of_labeled_statement(clight_select_switch(n, sl))", "Clight_Kswitch(k)"))}
    ),
    // step_skip_break_switch
    (
      $|\{args}, ∀ x : Clight_statement, \{locals}, (x == \{skip} || x == \{break_stmt}) →
      $|\{silent(state("x", "Clight_Kswitch(k)"), state(skip, "k"))}
    ),
    // step_continue_switch
    "\{args}, \{locals}, \{silent(state(continue_stmt, "Clight_Kswitch(k)"), state(continue_stmt, "k"))}",
    // step_label
    "\{args}, ∀ lbl : Clight_label, ∀ s : Clight_statement, \{locals}, \{silent(state("Clight_Slabel(lbl, s)", "k"), state("s", "k"))}",
    // step_goto
    (
      $|\{args}, ∀ lbl : Clight_label, \{locals}, ∀ s' : Clight_statement, ∀ k' : Clight_cont,
      $|clight_find_label(lbl, clight_fn_body(f), clight_call_cont(k)) == SOME((s', k')) →
      $|\{silent(state("Clight_Sgoto(lbl)", "k"), state("s'", "k'"))}
    ),
    // step_internal_function
    (
      $|\{args}, ∀ vargs : List[Val], ∀ k : Clight_cont, ∀ m : Mem,
      $|∀ e : Clight_env, ∀ le : Clight_temp_env, ∀ m1 : Mem,
      $|function_entry(f, vargs, m, e, le, m1) →
      $|\{silent("Clight_Callstate(Ctypes_Internal(f), vargs, k, m)", "Clight_State(f, clight_fn_body(f), k, e, le, m1)")}
    ),
    // step_external_function
    (
      $|\{section_args}, ∀ ef : External_function, ∀ targs : List[Ctypes_type], ∀ tres : Ctypes_type,
      $|∀ cconv : Calling_convention, ∀ vargs : List[Val], ∀ k : Clight_cont, ∀ m : Mem,
      $|∀ vres : Val, ∀ t : List[Event], ∀ m' : Mem,
      $|external_call(ef, \{senv}, vargs, m, t, vres, m') →
      $|clight_step(ge, function_entry, Clight_Callstate(Ctypes_External(ef, targs, tres, cconv), vargs, k, m), t,
      $|  Clight_Returnstate(vres, k, m'))
    ),
    // step_returnstate
    (
      $|\{section_args}, ∀ v : Val, ∀ optid : Option[Positive], ∀ f : Clight_function,
      $|∀ e : Clight_env, ∀ le : Clight_temp_env, ∀ k : Clight_cont, ∀ m : Mem,
      $|\{silent("Clight_Returnstate(v, Clight_Kcall(optid, f, e, le, k), m)", "Clight_State(f, Clight_Sskip, k, e, clight_set_opttemp(optid, v, le), m)")}
    ),
  ])
}

///|
fn define_clight_semantics() -> Unit raise {
  csem_relation("clight_initial_state", "(Clight_program, Clight_state) -> Bool", [
    // initial_state_intro
    (
      #|∀ p : Clight_program, ∀ b : Positive, ∀ f : Clight_fundef, ∀ m0 : Mem,
      #|genv_init_mem(ctypes_program_of_program(p)) == SOME(m0) &&
      #|genv_find_symbol(clight_genv_genv(clight_globalenv(p)), ctypes_prog_main(p)) == SOME(b) &&
      #|genv_find_funct_ptr(clight_genv_genv(clight_globalenv(p)), b) == SOME(f) &&
      #|clight_type_of_fundef(f) == Ctypes_Tfunction(NIL, ctypes_type_int32s, cc_default) →
      #|clight_initial_state(p, Clight_Callstate(f, NIL, Clight_Kstop, m0))
    ),
  ])
  csem_relation("clight_final_state", "(Clight_state, Word[32]) -> Bool", [
    // final_state_intro
    "∀ r : Word[32], ∀ m : Mem, clight_final_state(Clight_Returnstate(Vint(r), Clight_Kstop, m), r)",
  ])
  let entry_type = "(Clight_genv, Clight_function, List[Val], Mem, Clight_env, Clight_temp_env, Mem) -> Bool"
  let args = "∀ ge : Clight_genv, ∀ f : Clight_function, ∀ vargs : List[Val], ∀ m : Mem, ∀ e : Clight_env, ∀ le : Clight_temp_env, ∀ m' : Mem"
  let vars = "clight_fn_vars(f)"
  let params = "clight_fn_params(f)"
  let temps = "clight_fn_temps(f)"
  csem_relation("clight_function_entry1", entry_type, [
    // function_entry1_intro
    (
      $|\{args}, ∀ m1 : Mem,
      $|list_norepet(APPEND(clight_var_names(\{params}), clight_var_names(\{vars}))) &&
      $|clight_alloc_variables(ge, clight_empty_env, m, APPEND(\{params}, \{vars}), e, m1) &&
      $|clight_bind_parameters(ge, e, m1, \{params}, vargs, m') &&
      $|le == clight_create_undef_temps(\{temps}) →
      $|clight_function_entry1(ge, f, vargs, m, e, le, m')
    ),
  ])
  csem_relation("clight_function_entry2", entry_type, [
    // function_entry2_intro
    (
      $|\{args},
      $|list_norepet(clight_var_names(\{vars})) && list_norepet(clight_var_names(\{params})) &&
      $|list_disjoint(clight_var_names(\{params}), clight_var_names(\{temps})) &&
      $|clight_alloc_variables(ge, clight_empty_env, m, \{vars}, e, m') &&
      $|clight_bind_parameter_temps(\{params}, vargs, clight_create_undef_temps(\{temps})) == SOME(le) →
      $|clight_function_entry2(ge, f, vargs, m, e, le, m')
    ),
  ])
  for i in [1, 2] {
    def("clight_step\{i}", (
      $|∀ ge : Clight_genv, clight_step\{i}(ge) == clight_step(ge, clight_function_entry\{i}(ge))
    ))
  }
  for i in [1, 2] {
    def("clight_semantics\{i}", (
      $|∀ p : Clight_program, clight_semantics\{i}(p) ==
      $|  ((ge : Clight_genv) => smallstep_semantics_gen(clight_step\{i}, clight_initial_state(p),
      $|    clight_final_state, ge, genv_to_senv(clight_genv_genv(ge))))(clight_globalenv(p))
    ))
  }
}

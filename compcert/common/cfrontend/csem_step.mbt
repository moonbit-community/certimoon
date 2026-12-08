// CompCert's cfrontend/Csem.v (v3.18), continuations, states and
// transitions. See csem.mbt for the license and porting notes.

///|
fn define_csem_states() -> Unit raise {
  let continuations = [
    ("Kstop", "", "Csem_Kstop"),
    ("Kdo", "Csem_cont", "k"),
    ("Kseq", "Csyntax_statement, Csem_cont", "csem_call_cont(k)"),
    ("Kifthenelse", "Csyntax_statement, Csyntax_statement, Csem_cont", "csem_call_cont(k)"),
    ("Kwhile1", "Csyntax_expr, Csyntax_statement, Csem_cont", "csem_call_cont(k)"),
    ("Kwhile2", "Csyntax_expr, Csyntax_statement, Csem_cont", "csem_call_cont(k)"),
    ("Kdowhile1", "Csyntax_expr, Csyntax_statement, Csem_cont", "csem_call_cont(k)"),
    ("Kdowhile2", "Csyntax_expr, Csyntax_statement, Csem_cont", "csem_call_cont(k)"),
    ("Kfor2", "Csyntax_expr, Csyntax_statement, Csyntax_statement, Csem_cont", "csem_call_cont(k)"),
    ("Kfor3", "Csyntax_expr, Csyntax_statement, Csyntax_statement, Csem_cont", "csem_call_cont(k)"),
    ("Kfor4", "Csyntax_expr, Csyntax_statement, Csyntax_statement, Csem_cont", "csem_call_cont(k)"),
    ("Kswitch1", "Csyntax_labeled_statements, Csem_cont", "csem_call_cont(k)"),
    ("Kswitch2", "Csem_cont", "csem_call_cont(k)"),
    ("Kreturn", "Csem_cont", "csem_call_cont(k)"),
    ("Kcall", "Csyntax_function, Csem_env, (Csyntax_expr) -> Csyntax_expr, Ctypes_type, Csem_cont", ""),
  ]
  let name = (ctor : String, args : String) =>
    if args == "" { "Csem_" + ctor } else { "Csem_\{ctor}(\{args})" }
  let specification = continuations.map(row => name(row.0, row.1)).join("; ")
  datatype("csem_cont", "enum Csem_cont { " + specification + " }")
  let equations = continuations.map(row => {
    let (ctor, types, result) = row
    let fields = if types == "" { "" } else {
      let count = types.split(", ").count()
      (Array::makei(count - 1, i => "a_\{ctor}_\{i}") + ["k"]).join(", ")
    }
    let pattern = name(ctor, fields)
    "csem_call_cont(\{pattern}) == " + (if result == "" { pattern } else { result })
  })
  rec_def("csem_call_cont", thm("csem_cont_recursion"), equations.join(" && "))
  def(
    "csem_is_call_cont",
    (
      #|∀ k : Csem_cont, csem_is_call_cont(k) == (match k {
      #|  Csem_Kstop => T; Csem_Kcall(f, e, C, ty, k') => T; other => F
      #|})
    ),
  )
  datatype(
    "csem_state",
    (
      #|enum Csem_state {
      #|  Csem_State(Csyntax_function, Csyntax_statement, Csem_cont, Csem_env, Mem);
      #|  Csem_ExprState(Csyntax_function, Csyntax_expr, Csem_cont, Csem_env, Mem);
      #|  Csem_Callstate(Csyntax_fundef, List[Val], Csem_cont, Mem);
      #|  Csem_Returnstate(Val, Csem_cont, Mem);
      #|  Csem_Stuckstate
      #|}
    ),
  )
}

///|
fn define_csem_labels() -> Unit raise {
  let stmt = (
    #|(csem_find_label : (Csyntax_label, Csyntax_statement, Csem_cont) -> Option[(Csyntax_statement, Csem_cont)])
    #|  (lbl, Csyntax_Ssequence(s1, s2), k) ==
    #|  (match csem_find_label(lbl, s1, Csem_Kseq(s2, k)) {
    #|    SOME(sk) => SOME(sk); NONE => csem_find_label(lbl, s2, k)
    #|  }) &&
    #|csem_find_label(lbl, Csyntax_Sifthenelse(a, s1, s2), k) ==
    #|  (match csem_find_label(lbl, s1, k) {
    #|    SOME(sk) => SOME(sk); NONE => csem_find_label(lbl, s2, k)
    #|  }) &&
    #|csem_find_label(lbl, Csyntax_Swhile(a, s1), k) == csem_find_label(lbl, s1, Csem_Kwhile2(a, s1, k)) &&
    #|csem_find_label(lbl, Csyntax_Sdowhile(a, s1), k) == csem_find_label(lbl, s1, Csem_Kdowhile1(a, s1, k)) &&
    #|csem_find_label(lbl, Csyntax_Sfor(a1, a2, a3, s1), k) ==
    #|  (match csem_find_label(lbl, a1, Csem_Kseq(Csyntax_Sfor(Csyntax_Sskip, a2, a3, s1), k)) {
    #|    SOME(sk) => SOME(sk);
    #|    NONE => match csem_find_label(lbl, s1, Csem_Kfor3(a2, a3, s1, k)) {
    #|      SOME(sk) => SOME(sk); NONE => csem_find_label(lbl, a3, Csem_Kfor4(a2, a3, s1, k))
    #|    }
    #|  }) &&
    #|csem_find_label(lbl, Csyntax_Sswitch(a, sl), k) == csem_find_label_ls(lbl, sl, Csem_Kswitch2(k)) &&
    #|csem_find_label(lbl, Csyntax_Slabel(lbl', s), k) ==
    #|  (if lbl == lbl' { SOME((s, k)) } else { csem_find_label(lbl, s, k) }) &&
    #|csem_find_label(lbl, Csyntax_Sskip, k) == NONE &&
    #|csem_find_label(lbl, Csyntax_Sdo(a), k) == NONE &&
    #|csem_find_label(lbl, Csyntax_Sbreak, k) == NONE &&
    #|csem_find_label(lbl, Csyntax_Scontinue, k) == NONE &&
    #|csem_find_label(lbl, Csyntax_Sreturn(opt), k) == NONE &&
    #|csem_find_label(lbl, Csyntax_Sgoto(id), k) == NONE
  )
  let labels = (
    #|(csem_find_label_ls : (Csyntax_label, Csyntax_labeled_statements, Csem_cont) -> Option[(Csyntax_statement, Csem_cont)])
    #|  (lbl, Csyntax_LSnil, k) == NONE &&
    #|csem_find_label_ls(lbl, Csyntax_LScons(c, s, sl), k) ==
    #|  (match csem_find_label(lbl, s, Csem_Kseq(csem_seq_of_labeled_statement(sl), k)) {
    #|    SOME(sk) => SOME(sk); NONE => csem_find_label_ls(lbl, sl, k)
    #|  })
  )
  let recursion = thm("csyntax_statement_recursion")
  let equations = @recursion.new_recursive_definition(recursion)(tm(stmt + " && " + labels)) catch {
    e => raise Failure("compcert/cfrontend: defining Csem label lookup: " + e.to_string())
  }
  let clauses = @bool.conjuncts_rule(equations).to_array()
  record("csem_find_label", csem_conjoin(clauses[:13]), "definition")
  record("csem_find_label_ls", csem_conjoin(clauses[13:]), "definition")
}

///|
fn define_csem_estep() -> Unit raise {
  let args = "∀ ge : Csem_genv, ∀ C : (Csyntax_expr) -> Csyntax_expr, ∀ f : Csyntax_function, ∀ a : Csyntax_expr, ∀ k : Csem_cont, ∀ e : Csem_env, ∀ m : Mem"
  csem_relation("csem_estep", "(Csem_genv, Csem_state, List[Event], Csem_state) -> Bool", [
    // step_lred
    (
      $|\{args}, ∀ a' : Csyntax_expr, ∀ m' : Mem,
      $|csem_lred(ge, e, a, m, a', m') && csem_context(Csem_LV, Csem_RV, C) →
      $|csem_estep(ge, Csem_ExprState(f, C(a), k, e, m), NIL, Csem_ExprState(f, C(a'), k, e, m'))
    ),
    // step_rred
    (
      $|\{args}, ∀ t : List[Event], ∀ a' : Csyntax_expr, ∀ m' : Mem,
      $|csem_rred(ge, a, m, t, a', m') && csem_context(Csem_RV, Csem_RV, C) →
      $|csem_estep(ge, Csem_ExprState(f, C(a), k, e, m), t, Csem_ExprState(f, C(a'), k, e, m'))
    ),
    // step_call
    (
      $|\{args}, ∀ fd : Csyntax_fundef, ∀ vargs : List[Val], ∀ ty : Ctypes_type,
      $|csem_callred(ge, a, m, fd, vargs, ty) && csem_context(Csem_RV, Csem_RV, C) →
      $|csem_estep(ge, Csem_ExprState(f, C(a), k, e, m), NIL, Csem_Callstate(fd, vargs, Csem_Kcall(f, e, C, ty, k), m))
    ),
    // step_stuck
    (
      $|\{args}, ∀ K : Csem_kind,
      $|csem_context(K, Csem_RV, C) && !csem_imm_safe(ge, e, K, a, m) →
      $|csem_estep(ge, Csem_ExprState(f, C(a), k, e, m), NIL, Csem_Stuckstate)
    ),
  ])
}

///|
fn define_csem_sstep() -> Unit raise {
  let env = "∀ ge : Csem_genv"
  let fn_arg = "∀ f : Csyntax_function"
  let args = "\{env}, \{fn_arg}"
  let state_args = "∀ k : Csem_cont, ∀ e : Csem_env, ∀ m : Mem"
  let stmt = "∀ s : Csyntax_statement"
  let expr = "∀ x : Csyntax_expr"
  let value = "∀ v : Val, ∀ ty : Ctypes_type"
  let truth = "cop_bool_val(v, ty, m)"
  let skip = "Csyntax_Sskip"
  let continue_stmt = "Csyntax_Scontinue"
  let break_stmt = "Csyntax_Sbreak"
  let skip_or_continue = "s0 == \{skip} || s0 == \{continue_stmt}"
  let free = "mem_free_list(m, csem_blocks_of_env(ge, e)) == SOME(m')"
  let transition = (from : String, to : String) => "csem_sstep(ge, \{from}, NIL, \{to})"
  let state = (s : String, k : String) => "Csem_State(f, \{s}, \{k}, e, m)"
  let eval = (a : String, k : String) => "Csem_ExprState(f, \{a}, \{k}, e, m)"
  let eval_value = (k : String) => eval("Csyntax_Eval(v, ty)", k)
  let loops = "\{expr}, \{stmt}, \{state_args}"
  let for_args = "∀ a2 : Csyntax_expr, ∀ a3 : Csyntax_statement, \{stmt}, \{state_args}"
  let for_stmt = state("Csyntax_Sfor(Csyntax_Sskip, a2, a3, s)", "k")
  csem_relation("csem_sstep", "(Csem_genv, Csem_state, List[Event], Csem_state) -> Bool", [
    // step_do_1
    "\{args}, \{expr}, \{state_args}, \{transition(state("Csyntax_Sdo(x)", "k"), eval("x", "Csem_Kdo(k)"))}",
    // step_do_2
    "\{args}, \{value}, \{state_args}, \{transition(eval_value("Csem_Kdo(k)"), state(skip, "k"))}",
    // step_seq
    (
      $|\{args}, ∀ s1 : Csyntax_statement, ∀ s2 : Csyntax_statement, \{state_args},
      $|\{transition(state("Csyntax_Ssequence(s1, s2)", "k"), state("s1", "Csem_Kseq(s2, k)"))}
    ),
    // step_skip_seq, step_continue_seq, step_break_seq
  ] + [(skip, "s"), (continue_stmt, continue_stmt), (break_stmt, break_stmt)].map(rule =>
    "\{args}, \{stmt}, \{state_args}, \{transition(state(rule.0, "Csem_Kseq(s, k)"), state(rule.1, "k"))}"
  ) + [
    // step_ifthenelse_1
    (
      $|\{args}, ∀ a : Csyntax_expr, ∀ s1 : Csyntax_statement, ∀ s2 : Csyntax_statement, \{state_args},
      $|\{transition(state("Csyntax_Sifthenelse(a, s1, s2)", "k"), eval("a", "Csem_Kifthenelse(s1, s2, k)"))}
    ),
    // step_ifthenelse_2
    (
      $|\{args}, \{value}, ∀ s1 : Csyntax_statement, ∀ s2 : Csyntax_statement, \{state_args}, ∀ b : Bool,
      $|\{truth} == SOME(b) →
      $|\{transition(eval_value("Csem_Kifthenelse(s1, s2, k)"), state("if b { s1 } else { s2 }", "k"))}
    ),
    // step_while
    "\{args}, \{loops}, \{transition(state("Csyntax_Swhile(x, s)", "k"), eval("x", "Csem_Kwhile1(x, s, k)"))}",
    // step_while_false
    "\{args}, \{value}, \{loops}, \{truth} == SOME(F) → \{transition(eval_value("Csem_Kwhile1(x, s, k)"), state(skip, "k"))}",
    // step_while_true
    "\{args}, \{value}, \{loops}, \{truth} == SOME(T) → \{transition(eval_value("Csem_Kwhile1(x, s, k)"), state("s", "Csem_Kwhile2(x, s, k)"))}",
    // step_skip_or_continue_while
    (
      $|\{args}, ∀ s0 : Csyntax_statement, \{loops}, (\{skip_or_continue}) →
      $|\{transition(state("s0", "Csem_Kwhile2(x, s, k)"), state("Csyntax_Swhile(x, s)", "k"))}
    ),
    // step_break_while
    "\{args}, \{loops}, \{transition(state(break_stmt, "Csem_Kwhile2(x, s, k)"), state(skip, "k"))}",
    // step_dowhile
    "\{args}, \{loops}, \{transition(state("Csyntax_Sdowhile(x, s)", "k"), state("s", "Csem_Kdowhile1(x, s, k)"))}",
    // step_skip_or_continue_dowhile
    (
      $|\{args}, ∀ s0 : Csyntax_statement, \{loops}, (\{skip_or_continue}) →
      $|\{transition(state("s0", "Csem_Kdowhile1(x, s, k)"), eval("x", "Csem_Kdowhile2(x, s, k)"))}
    ),
    // step_dowhile_false
    "\{args}, \{value}, \{loops}, \{truth} == SOME(F) → \{transition(eval_value("Csem_Kdowhile2(x, s, k)"), state(skip, "k"))}",
    // step_dowhile_true
    "\{args}, \{value}, \{loops}, \{truth} == SOME(T) → \{transition(eval_value("Csem_Kdowhile2(x, s, k)"), state("Csyntax_Sdowhile(x, s)", "k"))}",
    // step_break_dowhile
    "\{args}, \{loops}, \{transition(state(break_stmt, "Csem_Kdowhile1(x, s, k)"), state(skip, "k"))}",
    // step_for_start
    (
      $|\{args}, ∀ a1 : Csyntax_statement, \{for_args}, !(a1 == Csyntax_Sskip) →
      $|\{transition(state("Csyntax_Sfor(a1, a2, a3, s)", "k"), state("a1", "Csem_Kseq(Csyntax_Sfor(Csyntax_Sskip, a2, a3, s), k)"))}
    ),
    // step_for
    "\{args}, \{for_args}, \{transition(for_stmt, eval("a2", "Csem_Kfor2(a2, a3, s, k)"))}",
    // step_for_false
    "\{args}, \{value}, \{for_args}, \{truth} == SOME(F) → \{transition(eval_value("Csem_Kfor2(a2, a3, s, k)"), state(skip, "k"))}",
    // step_for_true
    "\{args}, \{value}, \{for_args}, \{truth} == SOME(T) → \{transition(eval_value("Csem_Kfor2(a2, a3, s, k)"), state("s", "Csem_Kfor3(a2, a3, s, k)"))}",
    // step_skip_or_continue_for3
    (
      $|\{args}, ∀ s0 : Csyntax_statement, \{for_args}, (\{skip_or_continue}) →
      $|\{transition(state("s0", "Csem_Kfor3(a2, a3, s, k)"), state("a3", "Csem_Kfor4(a2, a3, s, k)"))}
    ),
    // step_break_for3
    "\{args}, \{for_args}, \{transition(state(break_stmt, "Csem_Kfor3(a2, a3, s, k)"), state(skip, "k"))}",
    // step_skip_for4
    "\{args}, \{for_args}, \{transition(state(skip, "Csem_Kfor4(a2, a3, s, k)"), for_stmt)}",
    // step_return_0
    (
      $|\{args}, \{state_args}, ∀ m' : Mem, \{free} →
      $|\{transition(state("Csyntax_Sreturn(NONE)", "k"), "Csem_Returnstate(Vundef, csem_call_cont(k), m')")}
    ),
    // step_return_1
    "\{args}, \{expr}, \{state_args}, \{transition(state("Csyntax_Sreturn(SOME(x))", "k"), eval("x", "Csem_Kreturn(k)"))}",
    // step_return_2
    (
      $|\{args}, ∀ v1 : Val, ∀ ty : Ctypes_type, \{state_args}, ∀ v2 : Val, ∀ m' : Mem,
      $|cop_sem_cast(v1, ty, csyntax_fn_return(f), m) == SOME(v2) && \{free} →
      $|\{transition(eval("Csyntax_Eval(v1, ty)", "Csem_Kreturn(k)"), "Csem_Returnstate(v2, csem_call_cont(k), m')")}
    ),
    // step_skip_call
    (
      $|\{args}, \{state_args}, ∀ m' : Mem, csem_is_call_cont(k) && \{free} →
      $|\{transition(state(skip, "k"), "Csem_Returnstate(Vundef, k, m')")}
    ),
    // step_switch
    (
      $|\{args}, \{expr}, ∀ sl : Csyntax_labeled_statements, \{state_args},
      $|\{transition(state("Csyntax_Sswitch(x, sl)", "k"), eval("x", "Csem_Kswitch1(sl, k)"))}
    ),
    // step_expr_switch
    (
      $|\{args}, ∀ ty : Ctypes_type, ∀ sl : Csyntax_labeled_statements, \{state_args}, ∀ v : Val, ∀ n : Int,
      $|cop_sem_switch_arg(v, ty) == SOME(n) →
      $|\{transition(eval_value("Csem_Kswitch1(sl, k)"), state("csem_seq_of_labeled_statement(csem_select_switch(n, sl))", "Csem_Kswitch2(k)"))}
    ),
    // step_skip_break_switch
    (
      $|\{args}, ∀ x : Csyntax_statement, \{state_args}, (x == Csyntax_Sskip || x == Csyntax_Sbreak) →
      $|\{transition(state("x", "Csem_Kswitch2(k)"), state(skip, "k"))}
    ),
    // step_continue_switch
    "\{args}, \{state_args}, \{transition(state(continue_stmt, "Csem_Kswitch2(k)"), state(continue_stmt, "k"))}",
    // step_label
    "\{args}, ∀ lbl : Csyntax_label, \{stmt}, \{state_args}, \{transition(state("Csyntax_Slabel(lbl, s)", "k"), state("s", "k"))}",
    // step_goto
    (
      $|\{args}, ∀ lbl : Csyntax_label, \{state_args}, ∀ s' : Csyntax_statement, ∀ k' : Csem_cont,
      $|csem_find_label(lbl, csyntax_fn_body(f), csem_call_cont(k)) == SOME((s', k')) →
      $|\{transition(state("Csyntax_Sgoto(lbl)", "k"), state("s'", "k'"))}
    ),
    // step_internal_function
    (
      $|\{args}, ∀ vargs : List[Val], ∀ k : Csem_cont, ∀ m : Mem, ∀ e : Csem_env, ∀ m1 : Mem, ∀ m2 : Mem,
      $|list_norepet(APPEND(csyntax_var_names(csyntax_fn_params(f)), csyntax_var_names(csyntax_fn_vars(f)))) &&
      $|csem_alloc_variables(ge, csem_empty_env, m, APPEND(csyntax_fn_params(f), csyntax_fn_vars(f)), e, m1) &&
      $|csem_bind_parameters(ge, e, m1, csyntax_fn_params(f), vargs, m2) →
      $|\{transition("Csem_Callstate(Ctypes_Internal(f), vargs, k, m)", "Csem_State(f, csyntax_fn_body(f), k, e, m2)")}
    ),
    // step_external_function
    (
      #|∀ ge : Csem_genv, ∀ ef : External_function, ∀ targs : List[Ctypes_type], ∀ tres : Ctypes_type,
      #|∀ cc : Calling_convention, ∀ vargs : List[Val], ∀ k : Csem_cont, ∀ m : Mem,
      #|∀ vres : Val, ∀ t : List[Event], ∀ m' : Mem,
      #|external_call(ef, genv_to_senv(csem_genv_genv(ge)), vargs, m, t, vres, m') →
      #|csem_sstep(ge, Csem_Callstate(Ctypes_External(ef, targs, tres, cc), vargs, k, m), t,
      #|  Csem_Returnstate(vres, k, m'))
    ),
    // step_returnstate
    (
      $|\{env}, ∀ v : Val, \{fn_arg}, ∀ e : Csem_env, ∀ C : (Csyntax_expr) -> Csyntax_expr, ∀ ty : Ctypes_type, ∀ k : Csem_cont, ∀ m : Mem,
      $|\{transition("Csem_Returnstate(v, Csem_Kcall(f, e, C, ty, k), m)", eval("C(Csyntax_Eval(v, ty))", "k"))}
    ),
  ])
}

///|
fn define_csem_semantics() -> Unit raise {
  def(
    "csem_step",
    (
      #|∀ ge : Csem_genv, ∀ s : Csem_state, ∀ t : List[Event], ∀ s' : Csem_state,
      #|csem_step(ge, s, t, s') == (csem_estep(ge, s, t, s') || csem_sstep(ge, s, t, s'))
    ),
  )
  csem_relation("csem_initial_state", "(Csyntax_program, Csem_state) -> Bool", [
    // initial_state_intro
    (
      #|∀ p : Csyntax_program, ∀ b : Positive, ∀ f : Csyntax_fundef, ∀ m0 : Mem,
      #|genv_init_mem(ctypes_program_of_program(p)) == SOME(m0) &&
      #|genv_find_symbol(csem_genv_genv(csem_globalenv(p)), ctypes_prog_main(p)) == SOME(b) &&
      #|genv_find_funct_ptr(csem_genv_genv(csem_globalenv(p)), b) == SOME(f) &&
      #|csyntax_type_of_fundef(f) == Ctypes_Tfunction(NIL, ctypes_type_int32s, cc_default) →
      #|csem_initial_state(p, Csem_Callstate(f, NIL, Csem_Kstop, m0))
    ),
  ])
  csem_relation("csem_final_state", "(Csem_state, Word[32]) -> Bool", [
    // final_state_intro
    "∀ r : Word[32], ∀ m : Mem, csem_final_state(Csem_Returnstate(Vint(r), Csem_Kstop, m), r)",
  ])
  def(
    "csem_semantics",
    (
      #|∀ p : Csyntax_program, csem_semantics(p) ==
      #|  smallstep_semantics_gen(csem_step, csem_initial_state(p), csem_final_state,
      #|    csem_globalenv(p), genv_to_senv(csem_genv_genv(csem_globalenv(p))))
    ),
  )
}

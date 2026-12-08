// CompCert's backend/Cminor.v (v3.18), small-step semantics. Each clause
// follows the corresponding Coq rule in source order.

///|
fn define_cminor_step() -> Unit raise {
  let step = "cminor_step(ge, "
  let eval = "cminor_eval_expr(ge, sp, e, m, "
  let args = "cminor_eval_exprlist(ge, sp, e, m, "
  let senv = "genv_to_senv(ge)"
  let ptr = "Vptr(sp, integers_zero)"
  let ptr_eval = "cminor_eval_expr(ge, \{ptr}, e, m, "
  let ptr_args = "cminor_eval_exprlist(ge, \{ptr}, e, m, "
  let free = "mem_free(m, sp, int_of_num(0), cminor_fn_stackspace(f)) == SOME(m')"
  relation("cminor_step", "(Cminor_genv, Cminor_state, List[Event], Cminor_state) -> Bool", [
    // step_skip_seq
    (
      $|∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ s : Cminor_stmt, ∀ k : Cminor_cont, ∀ sp : Val,
      $|∀ e : Cminor_env, ∀ m : Mem,
      $|\{step}Cminor_State(f, Cminor_Sskip, Cminor_Kseq(s, k), sp, e, m), NIL, Cminor_State(f, s, k, sp, e, m))
    ),
    // step_skip_block
    (
      $|∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ k : Cminor_cont, ∀ sp : Val, ∀ e : Cminor_env,
      $|∀ m : Mem,
      $|\{step}Cminor_State(f, Cminor_Sskip, Cminor_Kblock(k), sp, e, m), NIL, Cminor_State(f, Cminor_Sskip, k, sp, e, m))
    ),
    // step_skip_call
    (
      $|∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ k : Cminor_cont, ∀ sp : Positive, ∀ e : Cminor_env,
      $|∀ m : Mem, ∀ m' : Mem,
      $|cminor_is_call_cont(k) && \{free} →
      $|\{step}Cminor_State(f, Cminor_Sskip, k, \{ptr}, e, m), NIL, Cminor_Returnstate(Vundef, k, m'))
    ),
    // step_assign
    (
      $|∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ id : Positive, ∀ a : Cminor_expr,
      $|∀ k : Cminor_cont, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, ∀ v : Val,
      $|\{eval}a, v) →
      $|\{step}Cminor_State(f, Cminor_Sassign(id, a), k, sp, e, m), NIL,
      $|  Cminor_State(f, Cminor_Sskip, k, sp, ptree_set(id, v, e), m))
    ),
    // step_store
    (
      $|∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ chunk : Memory_chunk, ∀ addr : Cminor_expr,
      $|∀ a : Cminor_expr, ∀ k : Cminor_cont, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, ∀ vaddr : Val,
      $|∀ v : Val, ∀ m' : Mem,
      $|\{eval}addr, vaddr) && \{eval}a, v) && mem_storev(chunk, m, vaddr, v) == SOME(m') →
      $|\{step}Cminor_State(f, Cminor_Sstore(chunk, addr, a), k, sp, e, m), NIL,
      $|  Cminor_State(f, Cminor_Sskip, k, sp, e, m'))
    ),
    // step_call
    (
      $|∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ optid : Option[Positive], ∀ sig : Signature,
      $|∀ a : Cminor_expr, ∀ bl : List[Cminor_expr], ∀ k : Cminor_cont, ∀ sp : Val, ∀ e : Cminor_env,
      $|∀ m : Mem, ∀ vf : Val, ∀ vargs : List[Val], ∀ fd : Cminor_fundef,
      $|\{eval}a, vf) && \{args}bl, vargs) &&
      $|genv_find_funct(ge, vf) == SOME(fd) && cminor_funsig(fd) == sig →
      $|\{step}Cminor_State(f, Cminor_Scall(optid, sig, a, bl), k, sp, e, m), NIL,
      $|  Cminor_Callstate(fd, vargs, Cminor_Kcall(optid, f, sp, e, k), m))
    ),
    // step_tailcall
    (
      $|∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ sig : Signature, ∀ a : Cminor_expr,
      $|∀ bl : List[Cminor_expr], ∀ k : Cminor_cont, ∀ sp : Positive, ∀ e : Cminor_env, ∀ m : Mem,
      $|∀ vf : Val, ∀ vargs : List[Val], ∀ fd : Cminor_fundef, ∀ m' : Mem,
      $|\{ptr_eval}a, vf) && \{ptr_args}bl, vargs) &&
      $|genv_find_funct(ge, vf) == SOME(fd) && cminor_funsig(fd) == sig && \{free} →
      $|\{step}Cminor_State(f, Cminor_Stailcall(sig, a, bl), k, \{ptr}, e, m), NIL,
      $|  Cminor_Callstate(fd, vargs, cminor_call_cont(k), m'))
    ),
    // step_builtin
    (
      $|∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ optid : Option[Positive], ∀ ef : External_function,
      $|∀ bl : List[Cminor_expr], ∀ k : Cminor_cont, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem,
      $|∀ vargs : List[Val], ∀ t : List[Event], ∀ vres : Val, ∀ m' : Mem,
      $|\{args}bl, vargs) && external_call(ef, \{senv}, vargs, m, t, vres, m') →
      $|\{step}Cminor_State(f, Cminor_Sbuiltin(optid, ef, bl), k, sp, e, m), t,
      $|  Cminor_State(f, Cminor_Sskip, k, sp, cminor_set_optvar(optid, vres, e), m'))
    ),
    // step_seq
    (
      $|∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ s1 : Cminor_stmt, ∀ s2 : Cminor_stmt,
      $|∀ k : Cminor_cont, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem,
      $|\{step}Cminor_State(f, Cminor_Sseq(s1, s2), k, sp, e, m), NIL,
      $|  Cminor_State(f, s1, Cminor_Kseq(s2, k), sp, e, m))
    ),
    // step_ifthenelse
    (
      $|∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ a : Cminor_expr, ∀ s1 : Cminor_stmt,
      $|∀ s2 : Cminor_stmt, ∀ k : Cminor_cont, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, ∀ v : Val,
      $|∀ b : Bool,
      $|\{eval}a, v) && val_bool_of_val(v, b) →
      $|\{step}Cminor_State(f, Cminor_Sifthenelse(a, s1, s2), k, sp, e, m), NIL,
      $|  Cminor_State(f, (if b { s1 } else { s2 }), k, sp, e, m))
    ),
    // step_loop
    (
      $|∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ s : Cminor_stmt, ∀ k : Cminor_cont, ∀ sp : Val,
      $|∀ e : Cminor_env, ∀ m : Mem,
      $|\{step}Cminor_State(f, Cminor_Sloop(s), k, sp, e, m), NIL,
      $|  Cminor_State(f, s, Cminor_Kseq(Cminor_Sloop(s), k), sp, e, m))
    ),
    // step_block
    (
      $|∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ s : Cminor_stmt, ∀ k : Cminor_cont, ∀ sp : Val,
      $|∀ e : Cminor_env, ∀ m : Mem,
      $|\{step}Cminor_State(f, Cminor_Sblock(s), k, sp, e, m), NIL, Cminor_State(f, s, Cminor_Kblock(k), sp, e, m))
    ),
    // step_exit_seq
    (
      $|∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ n : Num, ∀ s : Cminor_stmt, ∀ k : Cminor_cont,
      $|∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem,
      $|\{step}Cminor_State(f, Cminor_Sexit(n), Cminor_Kseq(s, k), sp, e, m), NIL, Cminor_State(f, Cminor_Sexit(n), k, sp, e, m))
    ),
    // step_exit_block_0
    (
      $|∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ k : Cminor_cont, ∀ sp : Val, ∀ e : Cminor_env,
      $|∀ m : Mem,
      $|\{step}Cminor_State(f, Cminor_Sexit(0), Cminor_Kblock(k), sp, e, m), NIL, Cminor_State(f, Cminor_Sskip, k, sp, e, m))
    ),
    // step_exit_block_S
    (
      $|∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ n : Num, ∀ k : Cminor_cont, ∀ sp : Val,
      $|∀ e : Cminor_env, ∀ m : Mem,
      $|\{step}Cminor_State(f, Cminor_Sexit(SUC(n)), Cminor_Kblock(k), sp, e, m), NIL, Cminor_State(f, Cminor_Sexit(n), k, sp, e, m))
    ),
    // step_switch
    (
      $|∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ islong : Bool, ∀ a : Cminor_expr,
      $|∀ cases : Switch_table, ∀ default : Num, ∀ k : Cminor_cont, ∀ sp : Val, ∀ e : Cminor_env,
      $|∀ m : Mem, ∀ v : Val, ∀ n : Int,
      $|\{eval}a, v) && switch_argument(islong, v, n) →
      $|\{step}Cminor_State(f, Cminor_Sswitch(islong, a, cases, default), k, sp, e, m), NIL,
      $|  Cminor_State(f, Cminor_Sexit(switch_target(n, default, cases)), k, sp, e, m))
    ),
    // step_return_0
    (
      $|∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ k : Cminor_cont, ∀ sp : Positive, ∀ e : Cminor_env,
      $|∀ m : Mem, ∀ m' : Mem,
      $|\{free} →
      $|\{step}Cminor_State(f, Cminor_Sreturn(NONE), k, \{ptr}, e, m), NIL,
      $|  Cminor_Returnstate(Vundef, cminor_call_cont(k), m'))
    ),
    // step_return_1
    (
      $|∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ a : Cminor_expr, ∀ k : Cminor_cont,
      $|∀ sp : Positive, ∀ e : Cminor_env, ∀ m : Mem, ∀ v : Val, ∀ m' : Mem,
      $|\{ptr_eval}a, v) && \{free} →
      $|\{step}Cminor_State(f, Cminor_Sreturn(SOME(a)), k, \{ptr}, e, m), NIL,
      $|  Cminor_Returnstate(v, cminor_call_cont(k), m'))
    ),
    // step_label
    (
      $|∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ lbl : Cminor_label, ∀ s : Cminor_stmt,
      $|∀ k : Cminor_cont, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem,
      $|\{step}Cminor_State(f, Cminor_Slabel(lbl, s), k, sp, e, m), NIL, Cminor_State(f, s, k, sp, e, m))
    ),
    // step_goto
    (
      $|∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ lbl : Cminor_label, ∀ k : Cminor_cont, ∀ sp : Val,
      $|∀ e : Cminor_env, ∀ m : Mem, ∀ s' : Cminor_stmt, ∀ k' : Cminor_cont,
      $|cminor_find_label(lbl, cminor_fn_body(f), cminor_call_cont(k)) == SOME((s', k')) →
      $|\{step}Cminor_State(f, Cminor_Sgoto(lbl), k, sp, e, m), NIL, Cminor_State(f, s', k', sp, e, m))
    ),
    // step_internal_function
    (
      $|∀ ge : Cminor_genv, ∀ f : Cminor_function, ∀ vargs : List[Val], ∀ k : Cminor_cont, ∀ m : Mem,
      $|∀ m' : Mem, ∀ sp : Positive, ∀ e : Cminor_env,
      $|val_has_argtype_list(vargs, sig_args(cminor_fn_sig(f))) &&
      $|mem_alloc(m, int_of_num(0), cminor_fn_stackspace(f)) == (m', sp) &&
      $|cminor_set_locals(cminor_fn_vars(f), cminor_set_params(vargs, cminor_fn_params(f))) == e →
      $|\{step}Cminor_Callstate(Internal(f), vargs, k, m), NIL,
      $|  Cminor_State(f, cminor_fn_body(f), k, \{ptr}, e, m'))
    ),
    // step_external_function
    (
      $|∀ ge : Cminor_genv, ∀ ef : External_function, ∀ vargs : List[Val], ∀ k : Cminor_cont, ∀ m : Mem,
      $|∀ t : List[Event], ∀ vres : Val, ∀ m' : Mem,
      $|external_call(ef, \{senv}, vargs, m, t, vres, m') →
      $|\{step}Cminor_Callstate(External(ef), vargs, k, m), t, Cminor_Returnstate(vres, k, m'))
    ),
    // step_return
    (
      $|∀ ge : Cminor_genv, ∀ v : Val, ∀ optid : Option[Positive], ∀ f : Cminor_function, ∀ sp : Val,
      $|∀ e : Cminor_env, ∀ k : Cminor_cont, ∀ m : Mem,
      $|\{step}Cminor_Returnstate(v, Cminor_Kcall(optid, f, sp, e, k), m), NIL,
      $|  Cminor_State(f, Cminor_Sskip, k, sp, cminor_set_optvar(optid, v, e), m))
    ),
  ])
}

///|
fn define_cminor_semantics() -> Unit raise {
  relation("cminor_initial_state", "(Cminor_program, Cminor_state) -> Bool", [
    (
      #|∀ p : Cminor_program, ∀ b : Positive, ∀ f : Cminor_fundef, ∀ m0 : Mem,
      #|genv_init_mem(p) == SOME(m0) &&
      #|genv_find_symbol(genv_globalenv(p), prog_main(p)) == SOME(b) &&
      #|genv_find_funct_ptr(genv_globalenv(p), b) == SOME(f) &&
      #|cminor_funsig(f) == signature_main →
      #|cminor_initial_state(p, Cminor_Callstate(f, NIL, Cminor_Kstop, m0))
    ),
  ])
  relation("cminor_final_state", "(Cminor_state, Word[32]) -> Bool", [
    "∀ r : Word[32], ∀ m : Mem, cminor_final_state(Cminor_Returnstate(Vint(r), Cminor_Kstop, m), r)",
  ])
  def(
    "cminor_semantics",
    "∀ p : Cminor_program, cminor_semantics(p) == smallstep_semantics(cminor_step, cminor_initial_state(p), cminor_final_state, genv_globalenv(p))",
  )
}

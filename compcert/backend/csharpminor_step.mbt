// CompCert's cfrontend/Csharpminor.v (v3.18), small-step semantics.
// Each clause follows its Coq rule in source order. See csharpminor.mbt
// for the license.

///|
fn define_csharpminor_step() -> Unit raise {
  let step = "csharpminor_step(ge, "
  let eval = "csharpminor_eval_expr(ge, e, le, m, "
  let args = "csharpminor_eval_exprlist(ge, e, le, m, "
  let senv = "genv_to_senv(ge)"
  let free = "mem_free_list(m, csharpminor_blocks_of_env(e)) == SOME(m')"
  relation("csharpminor_step", "(Csharpminor_genv, Csharpminor_state, List[Event], Csharpminor_state) -> Bool", [
    // step_skip_seq
    (
      $|∀ ge : Csharpminor_genv, ∀ f : Csharpminor_function, ∀ s : Csharpminor_stmt, ∀ k : Csharpminor_cont, ∀ e : Csharpminor_env,
      $|∀ le : Csharpminor_temp_env, ∀ m : Mem,
      $|\{step}Csharpminor_State(f, Csharpminor_Sskip, Csharpminor_Kseq(s, k), e, le, m), NIL, Csharpminor_State(f, s, k, e, le, m))
    ),
    // step_skip_block
    (
      $|∀ ge : Csharpminor_genv, ∀ f : Csharpminor_function, ∀ k : Csharpminor_cont, ∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env,
      $|∀ m : Mem,
      $|\{step}Csharpminor_State(f, Csharpminor_Sskip, Csharpminor_Kblock(k), e, le, m), NIL, Csharpminor_State(f, Csharpminor_Sskip, k, e, le, m))
    ),
    // step_skip_call
    (
      $|∀ ge : Csharpminor_genv, ∀ f : Csharpminor_function, ∀ k : Csharpminor_cont, ∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env,
      $|∀ m : Mem, ∀ m' : Mem,
      $|csharpminor_is_call_cont(k) && \{free} →
      $|\{step}Csharpminor_State(f, Csharpminor_Sskip, k, e, le, m), NIL, Csharpminor_Returnstate(Vundef, k, m'))
    ),
    // step_set
    (
      $|∀ ge : Csharpminor_genv, ∀ f : Csharpminor_function, ∀ id : Positive, ∀ a : Csharpminor_expr,
      $|∀ k : Csharpminor_cont, ∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ m : Mem, ∀ v : Val,
      $|\{eval}a, v) →
      $|\{step}Csharpminor_State(f, Csharpminor_Sset(id, a), k, e, le, m), NIL,
      $|  Csharpminor_State(f, Csharpminor_Sskip, k, e, ptree_set(id, v, le), m))
    ),
    // step_store
    (
      $|∀ ge : Csharpminor_genv, ∀ f : Csharpminor_function, ∀ chunk : Memory_chunk, ∀ addr : Csharpminor_expr,
      $|∀ a : Csharpminor_expr, ∀ k : Csharpminor_cont, ∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ m : Mem, ∀ vaddr : Val,
      $|∀ v : Val, ∀ m' : Mem,
      $|\{eval}addr, vaddr) && \{eval}a, v) && mem_storev(chunk, m, vaddr, v) == SOME(m') →
      $|\{step}Csharpminor_State(f, Csharpminor_Sstore(chunk, addr, a), k, e, le, m), NIL,
      $|  Csharpminor_State(f, Csharpminor_Sskip, k, e, le, m'))
    ),
    // step_call
    (
      $|∀ ge : Csharpminor_genv, ∀ f : Csharpminor_function, ∀ optid : Option[Positive], ∀ sig : Signature,
      $|∀ a : Csharpminor_expr, ∀ bl : List[Csharpminor_expr], ∀ k : Csharpminor_cont, ∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env,
      $|∀ m : Mem, ∀ vf : Val, ∀ vargs : List[Val], ∀ fd : Csharpminor_fundef,
      $|\{eval}a, vf) && \{args}bl, vargs) &&
      $|genv_find_funct(ge, vf) == SOME(fd) && csharpminor_funsig(fd) == sig →
      $|\{step}Csharpminor_State(f, Csharpminor_Scall(optid, sig, a, bl), k, e, le, m), NIL,
      $|  Csharpminor_Callstate(fd, vargs, Csharpminor_Kcall(optid, f, e, le, k), m))
    ),
    // step_builtin
    (
      $|∀ ge : Csharpminor_genv, ∀ f : Csharpminor_function, ∀ optid : Option[Positive], ∀ ef : External_function,
      $|∀ bl : List[Csharpminor_expr], ∀ k : Csharpminor_cont, ∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ m : Mem,
      $|∀ vargs : List[Val], ∀ t : List[Event], ∀ vres : Val, ∀ m' : Mem,
      $|\{args}bl, vargs) && external_call(ef, \{senv}, vargs, m, t, vres, m') →
      $|\{step}Csharpminor_State(f, Csharpminor_Sbuiltin(optid, ef, bl), k, e, le, m), t,
      $|  Csharpminor_State(f, Csharpminor_Sskip, k, e, cminor_set_optvar(optid, vres, le), m'))
    ),
    // step_seq
    (
      $|∀ ge : Csharpminor_genv, ∀ f : Csharpminor_function, ∀ s1 : Csharpminor_stmt, ∀ s2 : Csharpminor_stmt,
      $|∀ k : Csharpminor_cont, ∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ m : Mem,
      $|\{step}Csharpminor_State(f, Csharpminor_Sseq(s1, s2), k, e, le, m), NIL,
      $|  Csharpminor_State(f, s1, Csharpminor_Kseq(s2, k), e, le, m))
    ),
    // step_ifthenelse
    (
      $|∀ ge : Csharpminor_genv, ∀ f : Csharpminor_function, ∀ a : Csharpminor_expr, ∀ s1 : Csharpminor_stmt,
      $|∀ s2 : Csharpminor_stmt, ∀ k : Csharpminor_cont, ∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ m : Mem, ∀ v : Val,
      $|∀ b : Bool,
      $|\{eval}a, v) && val_bool_of_val(v, b) →
      $|\{step}Csharpminor_State(f, Csharpminor_Sifthenelse(a, s1, s2), k, e, le, m), NIL,
      $|  Csharpminor_State(f, (if b { s1 } else { s2 }), k, e, le, m))
    ),
    // step_loop
    (
      $|∀ ge : Csharpminor_genv, ∀ f : Csharpminor_function, ∀ s : Csharpminor_stmt, ∀ k : Csharpminor_cont, ∀ e : Csharpminor_env,
      $|∀ le : Csharpminor_temp_env, ∀ m : Mem,
      $|\{step}Csharpminor_State(f, Csharpminor_Sloop(s), k, e, le, m), NIL,
      $|  Csharpminor_State(f, s, Csharpminor_Kseq(Csharpminor_Sloop(s), k), e, le, m))
    ),
    // step_block
    (
      $|∀ ge : Csharpminor_genv, ∀ f : Csharpminor_function, ∀ s : Csharpminor_stmt, ∀ k : Csharpminor_cont, ∀ e : Csharpminor_env,
      $|∀ le : Csharpminor_temp_env, ∀ m : Mem,
      $|\{step}Csharpminor_State(f, Csharpminor_Sblock(s), k, e, le, m), NIL, Csharpminor_State(f, s, Csharpminor_Kblock(k), e, le, m))
    ),
    // step_exit_seq
    (
      $|∀ ge : Csharpminor_genv, ∀ f : Csharpminor_function, ∀ n : Num, ∀ s : Csharpminor_stmt, ∀ k : Csharpminor_cont,
      $|∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ m : Mem,
      $|\{step}Csharpminor_State(f, Csharpminor_Sexit(n), Csharpminor_Kseq(s, k), e, le, m), NIL, Csharpminor_State(f, Csharpminor_Sexit(n), k, e, le, m))
    ),
    // step_exit_block_0
    (
      $|∀ ge : Csharpminor_genv, ∀ f : Csharpminor_function, ∀ k : Csharpminor_cont, ∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env,
      $|∀ m : Mem,
      $|\{step}Csharpminor_State(f, Csharpminor_Sexit(0), Csharpminor_Kblock(k), e, le, m), NIL, Csharpminor_State(f, Csharpminor_Sskip, k, e, le, m))
    ),
    // step_exit_block_S
    (
      $|∀ ge : Csharpminor_genv, ∀ f : Csharpminor_function, ∀ n : Num, ∀ k : Csharpminor_cont, ∀ e : Csharpminor_env,
      $|∀ le : Csharpminor_temp_env, ∀ m : Mem,
      $|\{step}Csharpminor_State(f, Csharpminor_Sexit(SUC(n)), Csharpminor_Kblock(k), e, le, m), NIL, Csharpminor_State(f, Csharpminor_Sexit(n), k, e, le, m))
    ),
    // step_switch
    (
      $|∀ ge : Csharpminor_genv, ∀ f : Csharpminor_function, ∀ islong : Bool, ∀ a : Csharpminor_expr,
      $|∀ cases : Csharpminor_lbl_stmt, ∀ k : Csharpminor_cont, ∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env,
      $|∀ m : Mem, ∀ v : Val, ∀ n : Int,
      $|\{eval}a, v) && switch_argument(islong, v, n) →
      $|\{step}Csharpminor_State(f, Csharpminor_Sswitch(islong, a, cases), k, e, le, m), NIL,
      $|  Csharpminor_State(f, csharpminor_seq_of_lbl_stmt(csharpminor_select_switch(n, cases)), k, e, le, m))
    ),
    // step_return_0
    (
      $|∀ ge : Csharpminor_genv, ∀ f : Csharpminor_function, ∀ k : Csharpminor_cont, ∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env,
      $|∀ m : Mem, ∀ m' : Mem,
      $|\{free} →
      $|\{step}Csharpminor_State(f, Csharpminor_Sreturn(NONE), k, e, le, m), NIL,
      $|  Csharpminor_Returnstate(Vundef, csharpminor_call_cont(k), m'))
    ),
    // step_return_1
    (
      $|∀ ge : Csharpminor_genv, ∀ f : Csharpminor_function, ∀ a : Csharpminor_expr, ∀ k : Csharpminor_cont,
      $|∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ m : Mem, ∀ v : Val, ∀ m' : Mem,
      $|\{eval}a, v) && \{free} →
      $|\{step}Csharpminor_State(f, Csharpminor_Sreturn(SOME(a)), k, e, le, m), NIL,
      $|  Csharpminor_Returnstate(v, csharpminor_call_cont(k), m'))
    ),
    // step_label
    (
      $|∀ ge : Csharpminor_genv, ∀ f : Csharpminor_function, ∀ lbl : Csharpminor_label, ∀ s : Csharpminor_stmt,
      $|∀ k : Csharpminor_cont, ∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ m : Mem,
      $|\{step}Csharpminor_State(f, Csharpminor_Slabel(lbl, s), k, e, le, m), NIL, Csharpminor_State(f, s, k, e, le, m))
    ),
    // step_goto
    (
      $|∀ ge : Csharpminor_genv, ∀ f : Csharpminor_function, ∀ lbl : Csharpminor_label, ∀ k : Csharpminor_cont, ∀ e : Csharpminor_env,
      $|∀ le : Csharpminor_temp_env, ∀ m : Mem, ∀ s' : Csharpminor_stmt, ∀ k' : Csharpminor_cont,
      $|csharpminor_find_label(lbl, csharpminor_fn_body(f), csharpminor_call_cont(k)) == SOME((s', k')) →
      $|\{step}Csharpminor_State(f, Csharpminor_Sgoto(lbl), k, e, le, m), NIL, Csharpminor_State(f, s', k', e, le, m))
    ),
    // step_internal_function
    (
      $|∀ ge : Csharpminor_genv, ∀ f : Csharpminor_function, ∀ vargs : List[Val], ∀ k : Csharpminor_cont, ∀ m : Mem,
      $|∀ m1 : Mem, ∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env,
      $|val_has_argtype_list(vargs, sig_args(csharpminor_fn_sig(f))) &&
      $|list_norepet(MAP(FST, csharpminor_fn_vars(f))) &&
      $|list_norepet(csharpminor_fn_params(f)) &&
      $|list_disjoint(csharpminor_fn_params(f), csharpminor_fn_temps(f)) &&
      $|csharpminor_alloc_variables(csharpminor_empty_env, m, csharpminor_fn_vars(f), e, m1) &&
      $|csharpminor_bind_parameters(csharpminor_fn_params(f), vargs, csharpminor_create_undef_temps(csharpminor_fn_temps(f))) == SOME(le) →
      $|\{step}Csharpminor_Callstate(Internal(f), vargs, k, m), NIL,
      $|  Csharpminor_State(f, csharpminor_fn_body(f), k, e, le, m1))
    ),
    // step_external_function
    (
      $|∀ ge : Csharpminor_genv, ∀ ef : External_function, ∀ vargs : List[Val], ∀ k : Csharpminor_cont, ∀ m : Mem,
      $|∀ t : List[Event], ∀ vres : Val, ∀ m' : Mem,
      $|external_call(ef, \{senv}, vargs, m, t, vres, m') →
      $|\{step}Csharpminor_Callstate(External(ef), vargs, k, m), t, Csharpminor_Returnstate(vres, k, m'))
    ),
    // step_return
    (
      $|∀ ge : Csharpminor_genv, ∀ v : Val, ∀ optid : Option[Positive], ∀ f : Csharpminor_function, ∀ e : Csharpminor_env,
      $|∀ le : Csharpminor_temp_env, ∀ k : Csharpminor_cont, ∀ m : Mem,
      $|\{step}Csharpminor_Returnstate(v, Csharpminor_Kcall(optid, f, e, le, k), m), NIL,
      $|  Csharpminor_State(f, Csharpminor_Sskip, k, e, cminor_set_optvar(optid, v, le), m))
    ),
  ])
}

///|
fn define_csharpminor_semantics() -> Unit raise {
  relation("csharpminor_initial_state", "(Csharpminor_program, Csharpminor_state) -> Bool", [
    (
      #|∀ p : Csharpminor_program, ∀ b : Positive, ∀ f : Csharpminor_fundef, ∀ m0 : Mem,
      #|genv_init_mem(p) == SOME(m0) &&
      #|genv_find_symbol(genv_globalenv(p), prog_main(p)) == SOME(b) &&
      #|genv_find_funct_ptr(genv_globalenv(p), b) == SOME(f) &&
      #|csharpminor_funsig(f) == signature_main →
      #|csharpminor_initial_state(p, Csharpminor_Callstate(f, NIL, Csharpminor_Kstop, m0))
    ),
  ])
  relation("csharpminor_final_state", "(Csharpminor_state, Word[32]) -> Bool", [
    "∀ r : Word[32], ∀ m : Mem, csharpminor_final_state(Csharpminor_Returnstate(Vint(r), Csharpminor_Kstop, m), r)",
  ])
  def(
    "csharpminor_semantics",
    "∀ p : Csharpminor_program, csharpminor_semantics(p) == smallstep_semantics(csharpminor_step, csharpminor_initial_state(p), csharpminor_final_state, genv_globalenv(p))",
  )
}

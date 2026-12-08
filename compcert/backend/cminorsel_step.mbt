// CompCert's backend/CminorSel.v (v3.18), small-step semantics. Each clause
// follows the corresponding Coq rule in source order. See cminorsel.mbt
// for the license.

///|
fn define_cminorsel_step() -> Unit raise {
  let step = "cminorsel_step(ge, "
  let eval = "cminorsel_eval_expr(ge, sp, e, m, NIL, "
  let args = "cminorsel_eval_exprlist(ge, sp, e, m, NIL, "
  let eos = "cminorsel_eval_expr_or_symbol(ge, sp, e, m, NIL, "
  let senv = "genv_to_senv(ge)"
  let ptr = "Vptr(sp, integers_zero)"
  let ptr_eval = "cminorsel_eval_expr(ge, \{ptr}, e, m, NIL, "
  let ptr_args = "cminorsel_eval_exprlist(ge, \{ptr}, e, m, NIL, "
  let ptr_eos = "cminorsel_eval_expr_or_symbol(ge, \{ptr}, e, m, NIL, "
  let free = "mem_free(m, sp, int_of_num(0), cminorsel_fn_stackspace(f)) == SOME(m')"
  relation("cminorsel_step", "(Cminorsel_genv, Cminorsel_state, List[Event], Cminorsel_state) -> Bool", [
    // step_skip_seq
    (
      $|∀ ge : Cminorsel_genv, ∀ f : Cminorsel_function, ∀ s : Cminorsel_stmt, ∀ k : Cminorsel_cont, ∀ sp : Val,
      $|∀ e : Cminor_env, ∀ m : Mem,
      $|\{step}CminorSel_State(f, CminorSel_Sskip, CminorSel_Kseq(s, k), sp, e, m), NIL, CminorSel_State(f, s, k, sp, e, m))
    ),
    // step_skip_block
    (
      $|∀ ge : Cminorsel_genv, ∀ f : Cminorsel_function, ∀ k : Cminorsel_cont, ∀ sp : Val, ∀ e : Cminor_env,
      $|∀ m : Mem,
      $|\{step}CminorSel_State(f, CminorSel_Sskip, CminorSel_Kblock(k), sp, e, m), NIL, CminorSel_State(f, CminorSel_Sskip, k, sp, e, m))
    ),
    // step_skip_call
    (
      $|∀ ge : Cminorsel_genv, ∀ f : Cminorsel_function, ∀ k : Cminorsel_cont, ∀ sp : Positive, ∀ e : Cminor_env,
      $|∀ m : Mem, ∀ m' : Mem,
      $|cminorsel_is_call_cont(k) && \{free} →
      $|\{step}CminorSel_State(f, CminorSel_Sskip, k, \{ptr}, e, m), NIL, CminorSel_Returnstate(Vundef, k, m'))
    ),
    // step_assign
    (
      $|∀ ge : Cminorsel_genv, ∀ f : Cminorsel_function, ∀ id : Positive, ∀ a : Cminorsel_expr,
      $|∀ k : Cminorsel_cont, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, ∀ v : Val,
      $|\{eval}a, v) →
      $|\{step}CminorSel_State(f, CminorSel_Sassign(id, a), k, sp, e, m), NIL,
      $|  CminorSel_State(f, CminorSel_Sskip, k, sp, ptree_set(id, v, e), m))
    ),
    // step_store
    (
      $|∀ ge : Cminorsel_genv, ∀ f : Cminorsel_function, ∀ chunk : Memory_chunk, ∀ addr : Addressing,
      $|∀ al : Cminorsel_exprlist, ∀ b : Cminorsel_expr, ∀ k : Cminorsel_cont, ∀ sp : Val, ∀ e : Cminor_env,
      $|∀ m : Mem, ∀ vl : List[Val], ∀ v : Val, ∀ vaddr : Val, ∀ m' : Mem,
      $|\{args}al, vl) && \{eval}b, v) && eval_addressing(ge, sp, addr, vl) == SOME(vaddr) &&
      $|mem_storev(chunk, m, vaddr, v) == SOME(m') →
      $|\{step}CminorSel_State(f, CminorSel_Sstore(chunk, addr, al, b), k, sp, e, m), NIL,
      $|  CminorSel_State(f, CminorSel_Sskip, k, sp, e, m'))
    ),
    // step_call
    (
      $|∀ ge : Cminorsel_genv, ∀ f : Cminorsel_function, ∀ optid : Option[Positive], ∀ sig : Signature,
      $|∀ a : Sum[Cminorsel_expr, Positive], ∀ bl : Cminorsel_exprlist, ∀ k : Cminorsel_cont, ∀ sp : Val, ∀ e : Cminor_env,
      $|∀ m : Mem, ∀ vf : Val, ∀ vargs : List[Val], ∀ fd : Cminorsel_fundef,
      $|\{eos}a, vf) && \{args}bl, vargs) &&
      $|genv_find_funct(ge, vf) == SOME(fd) && cminorsel_funsig(fd) == sig →
      $|\{step}CminorSel_State(f, CminorSel_Scall(optid, sig, a, bl), k, sp, e, m), NIL,
      $|  CminorSel_Callstate(fd, vargs, CminorSel_Kcall(optid, f, sp, e, k), m))
    ),
    // step_tailcall
    (
      $|∀ ge : Cminorsel_genv, ∀ f : Cminorsel_function, ∀ sig : Signature, ∀ a : Sum[Cminorsel_expr, Positive],
      $|∀ bl : Cminorsel_exprlist, ∀ k : Cminorsel_cont, ∀ sp : Positive, ∀ e : Cminor_env, ∀ m : Mem,
      $|∀ vf : Val, ∀ vargs : List[Val], ∀ fd : Cminorsel_fundef, ∀ m' : Mem,
      $|\{ptr_eos}a, vf) && \{ptr_args}bl, vargs) &&
      $|genv_find_funct(ge, vf) == SOME(fd) && cminorsel_funsig(fd) == sig && \{free} →
      $|\{step}CminorSel_State(f, CminorSel_Stailcall(sig, a, bl), k, \{ptr}, e, m), NIL,
      $|  CminorSel_Callstate(fd, vargs, cminorsel_call_cont(k), m'))
    ),
    // step_builtin
    (
      $|∀ ge : Cminorsel_genv, ∀ f : Cminorsel_function, ∀ res : Builtin_res[Positive], ∀ ef : External_function,
      $|∀ al : List[Builtin_arg[Cminorsel_expr]], ∀ k : Cminorsel_cont, ∀ sp : Val, ∀ e : Cminor_env,
      $|∀ m : Mem, ∀ vl : List[Val], ∀ t : List[Event], ∀ v : Val, ∀ m' : Mem,
      $|list_forall2(cminorsel_eval_builtin_arg(ge, sp, e, m), al, vl) &&
      $|external_call(ef, \{senv}, vl, m, t, v, m') →
      $|\{step}CminorSel_State(f, CminorSel_Sbuiltin(res, ef, al), k, sp, e, m), t,
      $|  CminorSel_State(f, CminorSel_Sskip, k, sp, cminorsel_set_builtin_res(res, v, e), m'))
    ),
    // step_seq
    (
      $|∀ ge : Cminorsel_genv, ∀ f : Cminorsel_function, ∀ s1 : Cminorsel_stmt, ∀ s2 : Cminorsel_stmt,
      $|∀ k : Cminorsel_cont, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem,
      $|\{step}CminorSel_State(f, CminorSel_Sseq(s1, s2), k, sp, e, m), NIL,
      $|  CminorSel_State(f, s1, CminorSel_Kseq(s2, k), sp, e, m))
    ),
    // step_ifthenelse
    (
      $|∀ ge : Cminorsel_genv, ∀ f : Cminorsel_function, ∀ c : Cminorsel_condexpr, ∀ s1 : Cminorsel_stmt,
      $|∀ s2 : Cminorsel_stmt, ∀ k : Cminorsel_cont, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, ∀ b : Bool,
      $|cminorsel_eval_condexpr(ge, sp, e, m, NIL, c, b) →
      $|\{step}CminorSel_State(f, CminorSel_Sifthenelse(c, s1, s2), k, sp, e, m), NIL,
      $|  CminorSel_State(f, (if b { s1 } else { s2 }), k, sp, e, m))
    ),
    // step_loop
    (
      $|∀ ge : Cminorsel_genv, ∀ f : Cminorsel_function, ∀ s : Cminorsel_stmt, ∀ k : Cminorsel_cont, ∀ sp : Val,
      $|∀ e : Cminor_env, ∀ m : Mem,
      $|\{step}CminorSel_State(f, CminorSel_Sloop(s), k, sp, e, m), NIL,
      $|  CminorSel_State(f, s, CminorSel_Kseq(CminorSel_Sloop(s), k), sp, e, m))
    ),
    // step_block
    (
      $|∀ ge : Cminorsel_genv, ∀ f : Cminorsel_function, ∀ s : Cminorsel_stmt, ∀ k : Cminorsel_cont, ∀ sp : Val,
      $|∀ e : Cminor_env, ∀ m : Mem,
      $|\{step}CminorSel_State(f, CminorSel_Sblock(s), k, sp, e, m), NIL, CminorSel_State(f, s, CminorSel_Kblock(k), sp, e, m))
    ),
    // step_exit_seq
    (
      $|∀ ge : Cminorsel_genv, ∀ f : Cminorsel_function, ∀ n : Num, ∀ s : Cminorsel_stmt, ∀ k : Cminorsel_cont,
      $|∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem,
      $|\{step}CminorSel_State(f, CminorSel_Sexit(n), CminorSel_Kseq(s, k), sp, e, m), NIL, CminorSel_State(f, CminorSel_Sexit(n), k, sp, e, m))
    ),
    // step_exit_block_0
    (
      $|∀ ge : Cminorsel_genv, ∀ f : Cminorsel_function, ∀ k : Cminorsel_cont, ∀ sp : Val, ∀ e : Cminor_env,
      $|∀ m : Mem,
      $|\{step}CminorSel_State(f, CminorSel_Sexit(0), CminorSel_Kblock(k), sp, e, m), NIL, CminorSel_State(f, CminorSel_Sskip, k, sp, e, m))
    ),
    // step_exit_block_S
    (
      $|∀ ge : Cminorsel_genv, ∀ f : Cminorsel_function, ∀ n : Num, ∀ k : Cminorsel_cont, ∀ sp : Val,
      $|∀ e : Cminor_env, ∀ m : Mem,
      $|\{step}CminorSel_State(f, CminorSel_Sexit(SUC(n)), CminorSel_Kblock(k), sp, e, m), NIL, CminorSel_State(f, CminorSel_Sexit(n), k, sp, e, m))
    ),
    // step_switch
    (
      $|∀ ge : Cminorsel_genv, ∀ f : Cminorsel_function, ∀ a : Cminorsel_exitexpr, ∀ k : Cminorsel_cont,
      $|∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, ∀ n : Num,
      $|cminorsel_eval_exitexpr(ge, sp, e, m, NIL, a, n) →
      $|\{step}CminorSel_State(f, CminorSel_Sswitch(a), k, sp, e, m), NIL,
      $|  CminorSel_State(f, CminorSel_Sexit(n), k, sp, e, m))
    ),
    // step_return_0
    (
      $|∀ ge : Cminorsel_genv, ∀ f : Cminorsel_function, ∀ k : Cminorsel_cont, ∀ sp : Positive, ∀ e : Cminor_env,
      $|∀ m : Mem, ∀ m' : Mem,
      $|\{free} →
      $|\{step}CminorSel_State(f, CminorSel_Sreturn(NONE), k, \{ptr}, e, m), NIL,
      $|  CminorSel_Returnstate(Vundef, cminorsel_call_cont(k), m'))
    ),
    // step_return_1
    (
      $|∀ ge : Cminorsel_genv, ∀ f : Cminorsel_function, ∀ a : Cminorsel_expr, ∀ k : Cminorsel_cont,
      $|∀ sp : Positive, ∀ e : Cminor_env, ∀ m : Mem, ∀ v : Val, ∀ m' : Mem,
      $|\{ptr_eval}a, v) && \{free} →
      $|\{step}CminorSel_State(f, CminorSel_Sreturn(SOME(a)), k, \{ptr}, e, m), NIL,
      $|  CminorSel_Returnstate(v, cminorsel_call_cont(k), m'))
    ),
    // step_label
    (
      $|∀ ge : Cminorsel_genv, ∀ f : Cminorsel_function, ∀ lbl : Cminor_label, ∀ s : Cminorsel_stmt,
      $|∀ k : Cminorsel_cont, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem,
      $|\{step}CminorSel_State(f, CminorSel_Slabel(lbl, s), k, sp, e, m), NIL, CminorSel_State(f, s, k, sp, e, m))
    ),
    // step_goto
    (
      $|∀ ge : Cminorsel_genv, ∀ f : Cminorsel_function, ∀ lbl : Cminor_label, ∀ k : Cminorsel_cont, ∀ sp : Val,
      $|∀ e : Cminor_env, ∀ m : Mem, ∀ s' : Cminorsel_stmt, ∀ k' : Cminorsel_cont,
      $|cminorsel_find_label(lbl, cminorsel_fn_body(f), cminorsel_call_cont(k)) == SOME((s', k')) →
      $|\{step}CminorSel_State(f, CminorSel_Sgoto(lbl), k, sp, e, m), NIL, CminorSel_State(f, s', k', sp, e, m))
    ),
    // step_internal_function
    (
      $|∀ ge : Cminorsel_genv, ∀ f : Cminorsel_function, ∀ vargs : List[Val], ∀ k : Cminorsel_cont, ∀ m : Mem,
      $|∀ m' : Mem, ∀ sp : Positive, ∀ e : Cminor_env,
      $|val_has_argtype_list(vargs, sig_args(cminorsel_fn_sig(f))) &&
      $|mem_alloc(m, int_of_num(0), cminorsel_fn_stackspace(f)) == (m', sp) &&
      $|cminor_set_locals(cminorsel_fn_vars(f), cminor_set_params(vargs, cminorsel_fn_params(f))) == e →
      $|\{step}CminorSel_Callstate(Internal(f), vargs, k, m), NIL,
      $|  CminorSel_State(f, cminorsel_fn_body(f), k, \{ptr}, e, m'))
    ),
    // step_external_function
    (
      $|∀ ge : Cminorsel_genv, ∀ ef : External_function, ∀ vargs : List[Val], ∀ k : Cminorsel_cont, ∀ m : Mem,
      $|∀ t : List[Event], ∀ vres : Val, ∀ m' : Mem,
      $|external_call(ef, \{senv}, vargs, m, t, vres, m') →
      $|\{step}CminorSel_Callstate(External(ef), vargs, k, m), t, CminorSel_Returnstate(vres, k, m'))
    ),
    // step_return
    (
      $|∀ ge : Cminorsel_genv, ∀ v : Val, ∀ optid : Option[Positive], ∀ f : Cminorsel_function, ∀ sp : Val,
      $|∀ e : Cminor_env, ∀ k : Cminorsel_cont, ∀ m : Mem,
      $|\{step}CminorSel_Returnstate(v, CminorSel_Kcall(optid, f, sp, e, k), m), NIL,
      $|  CminorSel_State(f, CminorSel_Sskip, k, sp, cminor_set_optvar(optid, v, e), m))
    ),
  ])
}

///|
fn define_cminorsel_semantics() -> Unit raise {
  relation("cminorsel_initial_state", "(Cminorsel_program, Cminorsel_state) -> Bool", [
    (
      #|∀ p : Cminorsel_program, ∀ b : Positive, ∀ f : Cminorsel_fundef, ∀ m0 : Mem,
      #|genv_init_mem(p) == SOME(m0) &&
      #|genv_find_symbol(genv_globalenv(p), prog_main(p)) == SOME(b) &&
      #|genv_find_funct_ptr(genv_globalenv(p), b) == SOME(f) &&
      #|cminorsel_funsig(f) == signature_main →
      #|cminorsel_initial_state(p, CminorSel_Callstate(f, NIL, CminorSel_Kstop, m0))
    ),
  ])
  relation("cminorsel_final_state", "(Cminorsel_state, Word[32]) -> Bool", [
    "∀ r : Word[32], ∀ m : Mem, cminorsel_final_state(CminorSel_Returnstate(Vint(r), CminorSel_Kstop, m), r)",
  ])
  def(
    "cminorsel_semantics",
    "∀ p : Cminorsel_program, cminorsel_semantics(p) == smallstep_semantics(cminorsel_step, cminorsel_initial_state(p), cminorsel_final_state, genv_globalenv(p))",
  )
}

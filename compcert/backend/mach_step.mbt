// CompCert's backend/Mach.v (v3.18), operational semantics. The clauses
// follow the order of Coq's 18 rules.

///|
fn define_mach_step() -> Unit raise {
  let rao = "(Mach_function, Mach_code, Word[64]) -> Bool"
  let section = "∀ rao : \{rao}, ∀ ge : Mach_genv"
  let senv = "genv_to_senv(ge)"
  let internal = "genv_find_funct_ptr(ge, fb) == SOME(Internal(f))"
  let free = "mem_free(m, stk, int_of_num(0), mach_fn_stacksize(f)) == SOME(m')"
  relation(
    "mach_step",
    "(\{rao}, Mach_genv, Mach_state, List[Event], Mach_state) -> Bool",
    [
      // exec_Mlabel
      (
        $|\{section}, ∀ s : List[Mach_stackframe], ∀ f : Positive, ∀ sp : Val,
        $|∀ lbl : Mach_label, ∀ c : Mach_code, ∀ rs : Mach_regset, ∀ m : Mem,
        $|mach_step(rao, ge, Mach_State(s, f, sp, CONS(Mach_Mlabel(lbl), c), rs, m), NIL,
        $|  Mach_State(s, f, sp, c, rs, m))
      ),
      // exec_Mgetstack
      (
        $|\{section}, ∀ s : List[Mach_stackframe], ∀ f : Positive, ∀ sp : Val,
        $|∀ ofs : Word[64], ∀ ty : Typ, ∀ dst : Mreg, ∀ c : Mach_code, ∀ rs : Mach_regset,
        $|∀ m : Mem, ∀ v : Val,
        $|mach_load_stack(m, sp, ty, ofs) == SOME(v) →
        $|mach_step(rao, ge, Mach_State(s, f, sp, CONS(Mach_Mgetstack(ofs, ty, dst), c), rs, m), NIL,
        $|  Mach_State(s, f, sp, c, emap_set(dst, v, rs), m))
      ),
      // exec_Msetstack
      (
        $|\{section}, ∀ s : List[Mach_stackframe], ∀ f : Positive, ∀ sp : Val,
        $|∀ src : Mreg, ∀ ofs : Word[64], ∀ ty : Typ, ∀ c : Mach_code, ∀ rs : Mach_regset,
        $|∀ m : Mem, ∀ m' : Mem, ∀ rs' : Mach_regset,
        $|mach_store_stack(m, sp, ty, ofs, rs(src)) == SOME(m') &&
        $|rs' == mach_undef_regs(destroyed_by_setstack(ty), rs) →
        $|mach_step(rao, ge, Mach_State(s, f, sp, CONS(Mach_Msetstack(src, ofs, ty), c), rs, m), NIL,
        $|  Mach_State(s, f, sp, c, rs', m'))
      ),
      // exec_Mgetparam
      (
        $|\{section}, ∀ s : List[Mach_stackframe], ∀ fb : Positive, ∀ f : Mach_function,
        $|∀ sp : Val, ∀ ofs : Word[64], ∀ ty : Typ, ∀ dst : Mreg, ∀ c : Mach_code,
        $|∀ rs : Mach_regset, ∀ m : Mem, ∀ v : Val, ∀ rs' : Mach_regset,
        $|\{internal} &&
        $|mach_load_stack(m, sp, tptr, mach_fn_link_ofs(f)) == SOME(mach_parent_sp(s)) &&
        $|mach_load_stack(m, mach_parent_sp(s), ty, ofs) == SOME(v) &&
        $|rs' == emap_set(dst, v, emap_set(temp_for_parent_frame, Vundef, rs)) →
        $|mach_step(rao, ge, Mach_State(s, fb, sp, CONS(Mach_Mgetparam(ofs, ty, dst), c), rs, m), NIL,
        $|  Mach_State(s, fb, sp, c, rs', m))
      ),
      // exec_Mop
      (
        $|\{section}, ∀ s : List[Mach_stackframe], ∀ f : Positive, ∀ sp : Val,
        $|∀ op : Operation, ∀ args : List[Mreg], ∀ res : Mreg, ∀ c : Mach_code,
        $|∀ rs : Mach_regset, ∀ m : Mem, ∀ v : Val, ∀ rs' : Mach_regset,
        $|eval_operation(ge, sp, op, MAP(rs, args), m) == SOME(v) &&
        $|rs' == emap_set(res, v, mach_undef_regs(destroyed_by_op(op), rs)) →
        $|mach_step(rao, ge, Mach_State(s, f, sp, CONS(Mach_Mop(op, args, res), c), rs, m), NIL,
        $|  Mach_State(s, f, sp, c, rs', m))
      ),
      // exec_Mload
      (
        $|\{section}, ∀ s : List[Mach_stackframe], ∀ f : Positive, ∀ sp : Val,
        $|∀ chunk : Memory_chunk, ∀ addr : Addressing, ∀ args : List[Mreg], ∀ dst : Mreg,
        $|∀ c : Mach_code, ∀ rs : Mach_regset, ∀ m : Mem, ∀ a : Val, ∀ v : Val, ∀ rs' : Mach_regset,
        $|eval_addressing(ge, sp, addr, MAP(rs, args)) == SOME(a) &&
        $|mem_loadv(chunk, m, a) == SOME(v) &&
        $|rs' == emap_set(dst, v, mach_undef_regs(destroyed_by_load(chunk, addr), rs)) →
        $|mach_step(rao, ge, Mach_State(s, f, sp, CONS(Mach_Mload(chunk, addr, args, dst), c), rs, m), NIL,
        $|  Mach_State(s, f, sp, c, rs', m))
      ),
      // exec_Mstore
      (
        $|\{section}, ∀ s : List[Mach_stackframe], ∀ f : Positive, ∀ sp : Val,
        $|∀ chunk : Memory_chunk, ∀ addr : Addressing, ∀ args : List[Mreg], ∀ src : Mreg,
        $|∀ c : Mach_code, ∀ rs : Mach_regset, ∀ m : Mem, ∀ m' : Mem, ∀ a : Val, ∀ rs' : Mach_regset,
        $|eval_addressing(ge, sp, addr, MAP(rs, args)) == SOME(a) &&
        $|mem_storev(chunk, m, a, rs(src)) == SOME(m') &&
        $|rs' == mach_undef_regs(destroyed_by_store(chunk, addr), rs) →
        $|mach_step(rao, ge, Mach_State(s, f, sp, CONS(Mach_Mstore(chunk, addr, args, src), c), rs, m), NIL,
        $|  Mach_State(s, f, sp, c, rs', m'))
      ),
      // exec_Mcall
      (
        $|\{section}, ∀ s : List[Mach_stackframe], ∀ fb : Positive, ∀ sp : Val,
        $|∀ sg : Signature, ∀ ros : Sum[Mreg, Positive], ∀ c : Mach_code, ∀ rs : Mach_regset,
        $|∀ m : Mem, ∀ f : Mach_function, ∀ f' : Positive, ∀ ra : Word[64],
        $|mach_find_function_ptr(ge, ros, rs) == SOME(f') &&
        $|\{internal} && rao(f, c, ra) →
        $|mach_step(rao, ge, Mach_State(s, fb, sp, CONS(Mach_Mcall(sg, ros), c), rs, m), NIL,
        $|  Mach_Callstate(CONS(Mach_Stackframe(fb, sp, Vptr(fb, ra), c), s), f', rs, m))
      ),
      // exec_Mtailcall
      (
        $|\{section}, ∀ s : List[Mach_stackframe], ∀ fb : Positive, ∀ stk : Positive, ∀ soff : Word[64],
        $|∀ sg : Signature, ∀ ros : Sum[Mreg, Positive], ∀ c : Mach_code, ∀ rs : Mach_regset, ∀ m : Mem,
        $|∀ f : Mach_function, ∀ f' : Positive, ∀ m' : Mem,
        $|mach_find_function_ptr(ge, ros, rs) == SOME(f') &&
        $|\{internal} &&
        $|mach_load_stack(m, Vptr(stk, soff), tptr, mach_fn_link_ofs(f)) == SOME(mach_parent_sp(s)) &&
        $|mach_load_stack(m, Vptr(stk, soff), tptr, mach_fn_retaddr_ofs(f)) == SOME(mach_parent_ra(s)) &&
        $|\{free} →
        $|mach_step(rao, ge, Mach_State(s, fb, Vptr(stk, soff), CONS(Mach_Mtailcall(sg, ros), c), rs, m), NIL,
        $|  Mach_Callstate(s, f', rs, m'))
      ),
      // exec_Mbuiltin
      (
        $|\{section}, ∀ s : List[Mach_stackframe], ∀ f : Positive, ∀ sp : Val, ∀ rs : Mach_regset,
        $|∀ m : Mem, ∀ ef : External_function, ∀ args : List[Builtin_arg[Mreg]], ∀ res : Builtin_res[Mreg],
        $|∀ b : Mach_code, ∀ vargs : List[Val], ∀ t : List[Event], ∀ vres : Val, ∀ rs' : Mach_regset, ∀ m' : Mem,
        $|eval_builtin_args(\{senv}, rs, sp, m, args, vargs) &&
        $|external_call(ef, \{senv}, vargs, m, t, vres, m') &&
        $|rs' == mach_set_res(res, vres, mach_undef_regs(destroyed_by_builtin(ef), rs)) →
        $|mach_step(rao, ge, Mach_State(s, f, sp, CONS(Mach_Mbuiltin(ef, args, res), b), rs, m), t,
        $|  Mach_State(s, f, sp, b, rs', m'))
      ),
      // exec_Mgoto
      (
        $|\{section}, ∀ s : List[Mach_stackframe], ∀ fb : Positive, ∀ f : Mach_function, ∀ sp : Val,
        $|∀ lbl : Mach_label, ∀ c : Mach_code, ∀ rs : Mach_regset, ∀ m : Mem, ∀ c' : Mach_code,
        $|\{internal} && mach_find_label(lbl, mach_fn_code(f)) == SOME(c') →
        $|mach_step(rao, ge, Mach_State(s, fb, sp, CONS(Mach_Mgoto(lbl), c), rs, m), NIL,
        $|  Mach_State(s, fb, sp, c', rs, m))
      ),
      // exec_Mcond_true
      (
        $|\{section}, ∀ s : List[Mach_stackframe], ∀ fb : Positive, ∀ f : Mach_function, ∀ sp : Val,
        $|∀ cond : Condition, ∀ args : List[Mreg], ∀ lbl : Mach_label, ∀ c : Mach_code,
        $|∀ rs : Mach_regset, ∀ m : Mem, ∀ c' : Mach_code, ∀ rs' : Mach_regset,
        $|eval_condition(cond, MAP(rs, args), m) == SOME(T) &&
        $|\{internal} && mach_find_label(lbl, mach_fn_code(f)) == SOME(c') &&
        $|rs' == mach_undef_regs(destroyed_by_cond(cond), rs) →
        $|mach_step(rao, ge, Mach_State(s, fb, sp, CONS(Mach_Mcond(cond, args, lbl), c), rs, m), NIL,
        $|  Mach_State(s, fb, sp, c', rs', m))
      ),
      // exec_Mcond_false
      (
        $|\{section}, ∀ s : List[Mach_stackframe], ∀ f : Positive, ∀ sp : Val,
        $|∀ cond : Condition, ∀ args : List[Mreg], ∀ lbl : Mach_label, ∀ c : Mach_code,
        $|∀ rs : Mach_regset, ∀ m : Mem, ∀ rs' : Mach_regset,
        $|eval_condition(cond, MAP(rs, args), m) == SOME(F) &&
        $|rs' == mach_undef_regs(destroyed_by_cond(cond), rs) →
        $|mach_step(rao, ge, Mach_State(s, f, sp, CONS(Mach_Mcond(cond, args, lbl), c), rs, m), NIL,
        $|  Mach_State(s, f, sp, c, rs', m))
      ),
      // exec_Mjumptable
      (
        $|\{section}, ∀ s : List[Mach_stackframe], ∀ fb : Positive, ∀ f : Mach_function, ∀ sp : Val,
        $|∀ arg : Mreg, ∀ tbl : List[Mach_label], ∀ c : Mach_code, ∀ rs : Mach_regset, ∀ m : Mem,
        $|∀ n : Word[32], ∀ lbl : Mach_label, ∀ c' : Mach_code, ∀ rs' : Mach_regset,
        $|rs(arg) == Vint(n) && list_nth_z(tbl, integers_unsigned(n)) == SOME(lbl) &&
        $|\{internal} && mach_find_label(lbl, mach_fn_code(f)) == SOME(c') &&
        $|rs' == mach_undef_regs(destroyed_by_jumptable, rs) →
        $|mach_step(rao, ge, Mach_State(s, fb, sp, CONS(Mach_Mjumptable(arg, tbl), c), rs, m), NIL,
        $|  Mach_State(s, fb, sp, c', rs', m))
      ),
      // exec_Mreturn
      (
        $|\{section}, ∀ s : List[Mach_stackframe], ∀ fb : Positive, ∀ stk : Positive, ∀ soff : Word[64],
        $|∀ c : Mach_code, ∀ rs : Mach_regset, ∀ m : Mem, ∀ f : Mach_function, ∀ m' : Mem,
        $|\{internal} &&
        $|mach_load_stack(m, Vptr(stk, soff), tptr, mach_fn_link_ofs(f)) == SOME(mach_parent_sp(s)) &&
        $|mach_load_stack(m, Vptr(stk, soff), tptr, mach_fn_retaddr_ofs(f)) == SOME(mach_parent_ra(s)) &&
        $|\{free} →
        $|mach_step(rao, ge, Mach_State(s, fb, Vptr(stk, soff), CONS(Mach_Mreturn, c), rs, m), NIL,
        $|  Mach_Returnstate(s, rs, m'))
      ),
      // exec_function_internal
      (
        $|\{section}, ∀ s : List[Mach_stackframe], ∀ fb : Positive, ∀ rs : Mach_regset, ∀ m : Mem,
        $|∀ f : Mach_function, ∀ m1 : Mem, ∀ m2 : Mem, ∀ m3 : Mem, ∀ stk : Positive, ∀ rs' : Mach_regset,
        $|\{internal} && mem_alloc(m, int_of_num(0), mach_fn_stacksize(f)) == (m1, stk) &&
        $|mach_store_stack(m1, Vptr(stk, integers_zero), tptr, mach_fn_link_ofs(f), mach_parent_sp(s)) == SOME(m2) &&
        $|mach_store_stack(m2, Vptr(stk, integers_zero), tptr, mach_fn_retaddr_ofs(f), mach_parent_ra(s)) == SOME(m3) &&
        $|rs' == mach_undef_regs(destroyed_at_function_entry, rs) →
        $|mach_step(rao, ge, Mach_Callstate(s, fb, rs, m), NIL,
        $|  Mach_State(s, fb, Vptr(stk, integers_zero), mach_fn_code(f), rs', m3))
      ),
      // exec_function_external
      (
        $|\{section}, ∀ s : List[Mach_stackframe], ∀ fb : Positive, ∀ rs : Mach_regset, ∀ m : Mem,
        $|∀ t : List[Event], ∀ rs' : Mach_regset, ∀ ef : External_function, ∀ args : List[Val], ∀ res : Val, ∀ m' : Mem,
        $|genv_find_funct_ptr(ge, fb) == SOME(External(ef)) &&
        $|mach_extcall_arguments(rs, m, mach_parent_sp(s), ef_sig(ef), args) &&
        $|external_call(ef, \{senv}, args, m, t, res, m') &&
        $|rs' == mach_set_pair(loc_result(ef_sig(ef)), res, mach_undef_caller_save_regs(rs)) →
        $|mach_step(rao, ge, Mach_Callstate(s, fb, rs, m), t, Mach_Returnstate(s, rs', m'))
      ),
      // exec_return
      (
        $|\{section}, ∀ s : List[Mach_stackframe], ∀ f : Positive, ∀ sp : Val, ∀ ra : Val,
        $|∀ c : Mach_code, ∀ rs : Mach_regset, ∀ m : Mem,
        $|mach_step(rao, ge, Mach_Returnstate(CONS(Mach_Stackframe(f, sp, ra, c), s), rs, m), NIL,
        $|  Mach_State(s, f, sp, c, rs, m))
      ),
    ],
  )
}

///|
fn define_mach_semantics() -> Unit raise {
  relation("mach_initial_state", "(Mach_program, Mach_state) -> Bool", [
    (
      #|∀ p : Mach_program, ∀ fb : Positive, ∀ m0 : Mem,
      #|genv_init_mem(p) == SOME(m0) &&
      #|genv_find_symbol(genv_globalenv(p), prog_main(p)) == SOME(fb) →
      #|mach_initial_state(p, Mach_Callstate(NIL, fb, emap_init(Vundef), m0))
    ),
  ])
  relation("mach_final_state", "(Mach_state, Word[32]) -> Bool", [
    (
      #|∀ rs : Mach_regset, ∀ m : Mem, ∀ r : Mreg, ∀ retcode : Word[32],
      #|loc_result(signature_main) == One(r) && rs(r) == Vint(retcode) →
      #|mach_final_state(Mach_Returnstate(NIL, rs, m), retcode)
    ),
  ])
  def(
    "mach_semantics",
    (
      #|∀ rao : (Mach_function, Mach_code, Word[64]) -> Bool, ∀ p : Mach_program,
      #|mach_semantics(rao, p) ==
      #|  smallstep_semantics(mach_step(rao), mach_initial_state(p), mach_final_state, genv_globalenv(p))
    ),
  )
}

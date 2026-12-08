// CompCert's backend/Linear.v (v3.18), operational semantics. The clauses
// follow the order of Coq's 17 rules.

///|
fn define_linear_step() -> Unit raise {
  let senv = "genv_to_senv(ge)"
  let stackptr = "Vptr(stk, integers_zero)"
  let free = "mem_free(m, stk, int_of_num(0), linear_fn_stacksize(f)) == SOME(m')"
  relation(
    "linear_step",
    "(Linear_genv, Linear_state, List[Event], Linear_state) -> Bool",
    [
      // exec_Lgetstack
      (
        #|∀ ge : Linear_genv, ∀ s : List[Linear_stackframe], ∀ f : Linear_function, ∀ sp : Val, ∀ sl : Slot,
        #|∀ ofs : Int, ∀ ty : Typ, ∀ dst : Mreg, ∀ b : Linear_code, ∀ rs : Linear_locset, ∀ m : Mem,
        #|∀ rs' : Linear_locset,
        #|rs' == locmap_set(R(dst), rs(S(sl, ofs, ty)), ltl_undef_regs(ltl_destroyed_by_getstack(sl), rs)) →
        #|linear_step(ge, Linear_State(s, f, sp, CONS(Linear_Lgetstack(sl, ofs, ty, dst), b), rs, m), NIL,
        #|  Linear_State(s, f, sp, b, rs', m))
      ),
      // exec_Lsetstack
      (
        #|∀ ge : Linear_genv, ∀ s : List[Linear_stackframe], ∀ f : Linear_function, ∀ sp : Val, ∀ src : Mreg,
        #|∀ sl : Slot, ∀ ofs : Int, ∀ ty : Typ, ∀ b : Linear_code, ∀ rs : Linear_locset, ∀ m : Mem,
        #|∀ rs' : Linear_locset,
        #|rs' == locmap_set(S(sl, ofs, ty), rs(R(src)), ltl_undef_regs(destroyed_by_setstack(ty), rs)) →
        #|linear_step(ge, Linear_State(s, f, sp, CONS(Linear_Lsetstack(src, sl, ofs, ty), b), rs, m), NIL,
        #|  Linear_State(s, f, sp, b, rs', m))
      ),
      // exec_Lop
      (
        #|∀ ge : Linear_genv, ∀ s : List[Linear_stackframe], ∀ f : Linear_function, ∀ sp : Val,
        #|∀ op : Operation, ∀ args : List[Mreg], ∀ res : Mreg, ∀ b : Linear_code, ∀ rs : Linear_locset,
        #|∀ m : Mem, ∀ v : Val, ∀ rs' : Linear_locset,
        #|eval_operation(ge, sp, op, ltl_reglist(rs, args), m) == SOME(v) &&
        #|rs' == locmap_set(R(res), v, ltl_undef_regs(destroyed_by_op(op), rs)) →
        #|linear_step(ge, Linear_State(s, f, sp, CONS(Linear_Lop(op, args, res), b), rs, m), NIL,
        #|  Linear_State(s, f, sp, b, rs', m))
      ),
      // exec_Lload
      (
        #|∀ ge : Linear_genv, ∀ s : List[Linear_stackframe], ∀ f : Linear_function, ∀ sp : Val,
        #|∀ chunk : Memory_chunk, ∀ addr : Addressing, ∀ args : List[Mreg], ∀ dst : Mreg,
        #|∀ b : Linear_code, ∀ rs : Linear_locset, ∀ m : Mem, ∀ a : Val, ∀ v : Val, ∀ rs' : Linear_locset,
        #|eval_addressing(ge, sp, addr, ltl_reglist(rs, args)) == SOME(a) &&
        #|mem_loadv(chunk, m, a) == SOME(v) &&
        #|rs' == locmap_set(R(dst), v, ltl_undef_regs(destroyed_by_load(chunk, addr), rs)) →
        #|linear_step(ge, Linear_State(s, f, sp, CONS(Linear_Lload(chunk, addr, args, dst), b), rs, m), NIL,
        #|  Linear_State(s, f, sp, b, rs', m))
      ),
      // exec_Lstore
      (
        #|∀ ge : Linear_genv, ∀ s : List[Linear_stackframe], ∀ f : Linear_function, ∀ sp : Val,
        #|∀ chunk : Memory_chunk, ∀ addr : Addressing, ∀ args : List[Mreg], ∀ src : Mreg,
        #|∀ b : Linear_code, ∀ rs : Linear_locset, ∀ m : Mem, ∀ m' : Mem, ∀ a : Val, ∀ rs' : Linear_locset,
        #|eval_addressing(ge, sp, addr, ltl_reglist(rs, args)) == SOME(a) &&
        #|mem_storev(chunk, m, a, rs(R(src))) == SOME(m') &&
        #|rs' == ltl_undef_regs(destroyed_by_store(chunk, addr), rs) →
        #|linear_step(ge, Linear_State(s, f, sp, CONS(Linear_Lstore(chunk, addr, args, src), b), rs, m), NIL,
        #|  Linear_State(s, f, sp, b, rs', m'))
      ),
      // exec_Lcall
      (
        #|∀ ge : Linear_genv, ∀ s : List[Linear_stackframe], ∀ f : Linear_function, ∀ sp : Val,
        #|∀ sg : Signature, ∀ ros : Sum[Mreg, Positive], ∀ b : Linear_code, ∀ rs : Linear_locset,
        #|∀ m : Mem, ∀ fd : Linear_fundef,
        #|linear_find_function(ge, ros, rs) == SOME(fd) && sg == linear_funsig(fd) →
        #|linear_step(ge, Linear_State(s, f, sp, CONS(Linear_Lcall(sg, ros), b), rs, m), NIL,
        #|  Linear_Callstate(CONS(Linear_Stackframe(f, sp, rs, b), s), fd, rs, m))
      ),
      // exec_Ltailcall
      (
        $|∀ ge : Linear_genv, ∀ s : List[Linear_stackframe], ∀ f : Linear_function, ∀ stk : Positive,
        $|∀ sg : Signature, ∀ ros : Sum[Mreg, Positive], ∀ b : Linear_code, ∀ rs : Linear_locset,
        $|∀ m : Mem, ∀ rs' : Linear_locset, ∀ fd : Linear_fundef, ∀ m' : Mem,
        $|rs' == ltl_return_regs(linear_parent_locset(s), rs) &&
        $|linear_find_function(ge, ros, rs') == SOME(fd) && sg == linear_funsig(fd) && \{free} →
        $|linear_step(ge, Linear_State(s, f, \{stackptr}, CONS(Linear_Ltailcall(sg, ros), b), rs, m), NIL,
        $|  Linear_Callstate(s, fd, rs', m'))
      ),
      // exec_Lbuiltin
      (
        $|∀ ge : Linear_genv, ∀ s : List[Linear_stackframe], ∀ f : Linear_function, ∀ sp : Val, ∀ rs : Linear_locset, ∀ m : Mem,
        $|∀ ef : External_function, ∀ args : List[Builtin_arg[Loc]], ∀ res : Builtin_res[Mreg],
        $|∀ b : Linear_code, ∀ vargs : List[Val], ∀ t : List[Event],
        $|∀ vres : Val, ∀ rs' : Linear_locset, ∀ m' : Mem,
        $|eval_builtin_args(\{senv}, rs, sp, m, args, vargs) &&
        $|external_call(ef, \{senv}, vargs, m, t, vres, m') &&
        $|rs' == locmap_setres(res, vres, ltl_undef_regs(destroyed_by_builtin(ef), rs)) →
        $|linear_step(ge, Linear_State(s, f, sp, CONS(Linear_Lbuiltin(ef, args, res), b), rs, m), t,
        $|  Linear_State(s, f, sp, b, rs', m'))
      ),
      // exec_Llabel
      (
        #|∀ ge : Linear_genv, ∀ s : List[Linear_stackframe], ∀ f : Linear_function, ∀ sp : Val,
        #|∀ lbl : Linear_label, ∀ b : Linear_code, ∀ rs : Linear_locset, ∀ m : Mem,
        #|linear_step(ge, Linear_State(s, f, sp, CONS(Linear_Llabel(lbl), b), rs, m), NIL,
        #|  Linear_State(s, f, sp, b, rs, m))
      ),
      // exec_Lgoto
      (
        #|∀ ge : Linear_genv, ∀ s : List[Linear_stackframe], ∀ f : Linear_function, ∀ sp : Val,
        #|∀ lbl : Linear_label, ∀ b : Linear_code, ∀ rs : Linear_locset, ∀ m : Mem, ∀ b' : Linear_code,
        #|linear_find_label(lbl, linear_fn_code(f)) == SOME(b') →
        #|linear_step(ge, Linear_State(s, f, sp, CONS(Linear_Lgoto(lbl), b), rs, m), NIL,
        #|  Linear_State(s, f, sp, b', rs, m))
      ),
      // exec_Lcond_true
      (
        #|∀ ge : Linear_genv, ∀ s : List[Linear_stackframe], ∀ f : Linear_function, ∀ sp : Val,
        #|∀ cond : Condition, ∀ args : List[Mreg], ∀ lbl : Linear_label, ∀ b : Linear_code,
        #|∀ rs : Linear_locset, ∀ m : Mem, ∀ rs' : Linear_locset, ∀ b' : Linear_code,
        #|eval_condition(cond, ltl_reglist(rs, args), m) == SOME(T) &&
        #|rs' == ltl_undef_regs(destroyed_by_cond(cond), rs) &&
        #|linear_find_label(lbl, linear_fn_code(f)) == SOME(b') →
        #|linear_step(ge, Linear_State(s, f, sp, CONS(Linear_Lcond(cond, args, lbl), b), rs, m), NIL,
        #|  Linear_State(s, f, sp, b', rs', m))
      ),
      // exec_Lcond_false
      (
        #|∀ ge : Linear_genv, ∀ s : List[Linear_stackframe], ∀ f : Linear_function, ∀ sp : Val,
        #|∀ cond : Condition, ∀ args : List[Mreg], ∀ lbl : Linear_label, ∀ b : Linear_code,
        #|∀ rs : Linear_locset, ∀ m : Mem, ∀ rs' : Linear_locset,
        #|eval_condition(cond, ltl_reglist(rs, args), m) == SOME(F) &&
        #|rs' == ltl_undef_regs(destroyed_by_cond(cond), rs) →
        #|linear_step(ge, Linear_State(s, f, sp, CONS(Linear_Lcond(cond, args, lbl), b), rs, m), NIL,
        #|  Linear_State(s, f, sp, b, rs', m))
      ),
      // exec_Ljumptable
      (
        #|∀ ge : Linear_genv, ∀ s : List[Linear_stackframe], ∀ f : Linear_function, ∀ sp : Val, ∀ arg : Mreg,
        #|∀ tbl : List[Linear_label], ∀ b : Linear_code, ∀ rs : Linear_locset, ∀ m : Mem, ∀ n : Word[32],
        #|∀ lbl : Linear_label, ∀ b' : Linear_code, ∀ rs' : Linear_locset,
        #|rs(R(arg)) == Vint(n) && list_nth_z(tbl, integers_unsigned(n)) == SOME(lbl) &&
        #|linear_find_label(lbl, linear_fn_code(f)) == SOME(b') &&
        #|rs' == ltl_undef_regs(destroyed_by_jumptable, rs) →
        #|linear_step(ge, Linear_State(s, f, sp, CONS(Linear_Ljumptable(arg, tbl), b), rs, m), NIL,
        #|  Linear_State(s, f, sp, b', rs', m))
      ),
      // exec_Lreturn
      (
        $|∀ ge : Linear_genv, ∀ s : List[Linear_stackframe], ∀ f : Linear_function, ∀ stk : Positive,
        $|∀ b : Linear_code, ∀ rs : Linear_locset, ∀ m : Mem, ∀ m' : Mem,
        $|\{free} →
        $|linear_step(ge, Linear_State(s, f, \{stackptr}, CONS(Linear_Lreturn, b), rs, m), NIL,
        $|  Linear_Returnstate(s, ltl_return_regs(linear_parent_locset(s), rs), m'))
      ),
      // exec_function_internal
      (
        $|∀ ge : Linear_genv, ∀ s : List[Linear_stackframe], ∀ f : Linear_function, ∀ rs : Linear_locset,
        $|∀ m : Mem, ∀ rs' : Linear_locset, ∀ m' : Mem, ∀ stk : Positive,
        $|mem_alloc(m, int_of_num(0), linear_fn_stacksize(f)) == (m', stk) &&
        $|rs' == ltl_undef_regs(destroyed_at_function_entry, ltl_call_regs(rs)) →
        $|linear_step(ge, Linear_Callstate(s, Internal(f), rs, m), NIL,
        $|  Linear_State(s, f, \{stackptr}, linear_fn_code(f), rs', m'))
      ),
      // exec_function_external
      (
        $|∀ ge : Linear_genv, ∀ s : List[Linear_stackframe], ∀ ef : External_function,
        $|∀ args : List[Val], ∀ res : Val, ∀ rs : Linear_locset, ∀ rs' : Linear_locset, ∀ m : Mem,
        $|∀ t : List[Event], ∀ m' : Mem,
        $|args == MAP((p : Rpair[Loc]) => locmap_getpair(p, rs), loc_arguments(ef_sig(ef))) &&
        $|external_call(ef, \{senv}, args, m, t, res, m') &&
        $|rs' == locmap_setpair(loc_result(ef_sig(ef)), res, ltl_undef_caller_save_regs(rs)) →
        $|linear_step(ge, Linear_Callstate(s, External(ef), rs, m), t, Linear_Returnstate(s, rs', m'))
      ),
      // exec_return
      (
        #|∀ ge : Linear_genv, ∀ s : List[Linear_stackframe], ∀ f : Linear_function, ∀ sp : Val, ∀ rs1 : Linear_locset, ∀ b : Linear_code,
        #|∀ rs : Linear_locset, ∀ m : Mem,
        #|linear_step(ge, Linear_Returnstate(CONS(Linear_Stackframe(f, sp, rs1, b), s), rs, m), NIL,
        #|  Linear_State(s, f, sp, b, rs, m))
      ),
    ],
  )
}

///|
fn define_linear_semantics() -> Unit raise {
  relation("linear_initial_state", "(Linear_program, Linear_state) -> Bool", [
    (
      #|∀ p : Linear_program, ∀ b : Positive, ∀ f : Linear_fundef, ∀ m0 : Mem,
      #|genv_init_mem(p) == SOME(m0) &&
      #|genv_find_symbol(genv_globalenv(p), prog_main(p)) == SOME(b) &&
      #|genv_find_funct_ptr(genv_globalenv(p), b) == SOME(f) &&
      #|linear_funsig(f) == signature_main →
      #|linear_initial_state(p, Linear_Callstate(NIL, f, locmap_init(Vundef), m0))
    ),
  ])
  relation("linear_final_state", "(Linear_state, Word[32]) -> Bool", [
    (
      #|∀ rs : Linear_locset, ∀ m : Mem, ∀ retcode : Word[32],
      #|locmap_getpair(map_rpair(R, loc_result(signature_main)), rs) == Vint(retcode) →
      #|linear_final_state(Linear_Returnstate(NIL, rs, m), retcode)
    ),
  ])
  def(
    "linear_semantics",
    "∀ p : Linear_program, linear_semantics(p) == smallstep_semantics(linear_step, linear_initial_state(p), linear_final_state, genv_globalenv(p))",
  )
}

// CompCert's backend/LTL.v (v3.18), operational semantics. The clauses
// follow the order of Coq's 16 rules.

///|
fn define_ltl_step() -> Unit raise {
  let senv = "genv_to_senv(ge)"
  let stackptr = "Vptr(stk, integers_zero)"
  let free = "mem_free(m, stk, int_of_num(0), ltl_fn_stacksize(f)) == SOME(m')"
  relation(
    "ltl_step",
    "(Ltl_genv, Ltl_state, List[Event], Ltl_state) -> Bool",
    [
      // exec_start_block
      (
        #|∀ ge : Ltl_genv, ∀ s : List[Ltl_stackframe], ∀ f : Ltl_function, ∀ sp : Val,
        #|∀ pc : Ltl_node, ∀ rs : Ltl_locset, ∀ m : Mem, ∀ bb : Ltl_bblock,
        #|ptree_get(pc, ltl_fn_code(f)) == SOME(bb) →
        #|ltl_step(ge, Ltl_State(s, f, sp, pc, rs, m), NIL, Ltl_Block(s, f, sp, bb, rs, m))
      ),
      // exec_Lop
      (
        #|∀ ge : Ltl_genv, ∀ s : List[Ltl_stackframe], ∀ f : Ltl_function, ∀ sp : Val,
        #|∀ op : Operation, ∀ args : List[Mreg], ∀ res : Mreg, ∀ bb : Ltl_bblock, ∀ rs : Ltl_locset,
        #|∀ m : Mem, ∀ v : Val, ∀ rs' : Ltl_locset,
        #|eval_operation(ge, sp, op, ltl_reglist(rs, args), m) == SOME(v) &&
        #|rs' == locmap_set(R(res), v, ltl_undef_regs(destroyed_by_op(op), rs)) →
        #|ltl_step(ge, Ltl_Block(s, f, sp, CONS(Lop(op, args, res), bb), rs, m), NIL,
        #|  Ltl_Block(s, f, sp, bb, rs', m))
      ),
      // exec_Lload
      (
        #|∀ ge : Ltl_genv, ∀ s : List[Ltl_stackframe], ∀ f : Ltl_function, ∀ sp : Val,
        #|∀ chunk : Memory_chunk, ∀ addr : Addressing, ∀ args : List[Mreg], ∀ dst : Mreg,
        #|∀ bb : Ltl_bblock, ∀ rs : Ltl_locset, ∀ m : Mem, ∀ a : Val, ∀ v : Val, ∀ rs' : Ltl_locset,
        #|eval_addressing(ge, sp, addr, ltl_reglist(rs, args)) == SOME(a) &&
        #|mem_loadv(chunk, m, a) == SOME(v) &&
        #|rs' == locmap_set(R(dst), v, ltl_undef_regs(destroyed_by_load(chunk, addr), rs)) →
        #|ltl_step(ge, Ltl_Block(s, f, sp, CONS(Lload(chunk, addr, args, dst), bb), rs, m), NIL,
        #|  Ltl_Block(s, f, sp, bb, rs', m))
      ),
      // exec_Lgetstack
      (
        #|∀ ge : Ltl_genv, ∀ s : List[Ltl_stackframe], ∀ f : Ltl_function, ∀ sp : Val, ∀ sl : Slot,
        #|∀ ofs : Int, ∀ ty : Typ, ∀ dst : Mreg, ∀ bb : Ltl_bblock, ∀ rs : Ltl_locset, ∀ m : Mem,
        #|∀ rs' : Ltl_locset,
        #|rs' == locmap_set(R(dst), rs(S(sl, ofs, ty)), ltl_undef_regs(ltl_destroyed_by_getstack(sl), rs)) →
        #|ltl_step(ge, Ltl_Block(s, f, sp, CONS(Lgetstack(sl, ofs, ty, dst), bb), rs, m), NIL,
        #|  Ltl_Block(s, f, sp, bb, rs', m))
      ),
      // exec_Lsetstack
      (
        #|∀ ge : Ltl_genv, ∀ s : List[Ltl_stackframe], ∀ f : Ltl_function, ∀ sp : Val, ∀ src : Mreg,
        #|∀ sl : Slot, ∀ ofs : Int, ∀ ty : Typ, ∀ bb : Ltl_bblock, ∀ rs : Ltl_locset, ∀ m : Mem,
        #|∀ rs' : Ltl_locset,
        #|rs' == locmap_set(S(sl, ofs, ty), rs(R(src)), ltl_undef_regs(destroyed_by_setstack(ty), rs)) →
        #|ltl_step(ge, Ltl_Block(s, f, sp, CONS(Lsetstack(src, sl, ofs, ty), bb), rs, m), NIL,
        #|  Ltl_Block(s, f, sp, bb, rs', m))
      ),
      // exec_Lstore
      (
        #|∀ ge : Ltl_genv, ∀ s : List[Ltl_stackframe], ∀ f : Ltl_function, ∀ sp : Val,
        #|∀ chunk : Memory_chunk, ∀ addr : Addressing, ∀ args : List[Mreg], ∀ src : Mreg,
        #|∀ bb : Ltl_bblock, ∀ rs : Ltl_locset, ∀ m : Mem, ∀ a : Val, ∀ rs' : Ltl_locset,
        #|∀ m' : Mem,
        #|eval_addressing(ge, sp, addr, ltl_reglist(rs, args)) == SOME(a) &&
        #|mem_storev(chunk, m, a, rs(R(src))) == SOME(m') &&
        #|rs' == ltl_undef_regs(destroyed_by_store(chunk, addr), rs) →
        #|ltl_step(ge, Ltl_Block(s, f, sp, CONS(Lstore(chunk, addr, args, src), bb), rs, m), NIL,
        #|  Ltl_Block(s, f, sp, bb, rs', m'))
      ),
      // exec_Lcall
      (
        #|∀ ge : Ltl_genv, ∀ s : List[Ltl_stackframe], ∀ f : Ltl_function, ∀ sp : Val,
        #|∀ sg : Signature, ∀ ros : Sum[Mreg, Positive], ∀ bb : Ltl_bblock, ∀ rs : Ltl_locset,
        #|∀ m : Mem, ∀ fd : Ltl_fundef,
        #|ltl_find_function(ge, ros, rs) == SOME(fd) && ltl_funsig(fd) == sg →
        #|ltl_step(ge, Ltl_Block(s, f, sp, CONS(Lcall(sg, ros), bb), rs, m), NIL,
        #|  Ltl_Callstate(CONS(Ltl_Stackframe(f, sp, rs, bb), s), fd, rs, m))
      ),
      // exec_Ltailcall
      (
        $|∀ ge : Ltl_genv, ∀ s : List[Ltl_stackframe], ∀ f : Ltl_function, ∀ stk : Positive,
        $|∀ sg : Signature, ∀ ros : Sum[Mreg, Positive], ∀ bb : Ltl_bblock, ∀ rs : Ltl_locset,
        $|∀ m : Mem, ∀ fd : Ltl_fundef, ∀ rs' : Ltl_locset, ∀ m' : Mem,
        $|rs' == ltl_return_regs(ltl_parent_locset(s), rs) &&
        $|ltl_find_function(ge, ros, rs') == SOME(fd) && ltl_funsig(fd) == sg && \{free} →
        $|ltl_step(ge, Ltl_Block(s, f, \{stackptr}, CONS(Ltailcall(sg, ros), bb), rs, m), NIL,
        $|  Ltl_Callstate(s, fd, rs', m'))
      ),
      // exec_Lbuiltin
      (
        $|∀ ge : Ltl_genv, ∀ s : List[Ltl_stackframe], ∀ f : Ltl_function, ∀ sp : Val,
        $|∀ ef : External_function, ∀ args : List[Builtin_arg[Loc]], ∀ res : Builtin_res[Mreg],
        $|∀ bb : Ltl_bblock, ∀ rs : Ltl_locset, ∀ m : Mem, ∀ vargs : List[Val], ∀ t : List[Event],
        $|∀ vres : Val, ∀ rs' : Ltl_locset, ∀ m' : Mem,
        $|eval_builtin_args(\{senv}, rs, sp, m, args, vargs) &&
        $|external_call(ef, \{senv}, vargs, m, t, vres, m') &&
        $|rs' == locmap_setres(res, vres, ltl_undef_regs(destroyed_by_builtin(ef), rs)) →
        $|ltl_step(ge, Ltl_Block(s, f, sp, CONS(Lbuiltin(ef, args, res), bb), rs, m), t,
        $|  Ltl_Block(s, f, sp, bb, rs', m'))
      ),
      // exec_Lbranch
      (
        #|∀ ge : Ltl_genv, ∀ s : List[Ltl_stackframe], ∀ f : Ltl_function, ∀ sp : Val,
        #|∀ pc : Ltl_node, ∀ bb : Ltl_bblock, ∀ rs : Ltl_locset, ∀ m : Mem,
        #|ltl_step(ge, Ltl_Block(s, f, sp, CONS(Lbranch(pc), bb), rs, m), NIL,
        #|  Ltl_State(s, f, sp, pc, rs, m))
      ),
      // exec_Lcond
      (
        #|∀ ge : Ltl_genv, ∀ s : List[Ltl_stackframe], ∀ f : Ltl_function, ∀ sp : Val,
        #|∀ cond : Condition, ∀ args : List[Mreg], ∀ pc1 : Ltl_node, ∀ pc2 : Ltl_node,
        #|∀ bb : Ltl_bblock, ∀ rs : Ltl_locset, ∀ b : Bool, ∀ pc : Ltl_node, ∀ rs' : Ltl_locset,
        #|∀ m : Mem,
        #|eval_condition(cond, ltl_reglist(rs, args), m) == SOME(b) &&
        #|pc == (if b { pc1 } else { pc2 }) &&
        #|rs' == ltl_undef_regs(destroyed_by_cond(cond), rs) →
        #|ltl_step(ge, Ltl_Block(s, f, sp, CONS(Lcond(cond, args, pc1, pc2), bb), rs, m), NIL,
        #|  Ltl_State(s, f, sp, pc, rs', m))
      ),
      // exec_Ljumptable
      (
        #|∀ ge : Ltl_genv, ∀ s : List[Ltl_stackframe], ∀ f : Ltl_function, ∀ sp : Val, ∀ arg : Mreg,
        #|∀ tbl : List[Ltl_node], ∀ bb : Ltl_bblock, ∀ rs : Ltl_locset, ∀ m : Mem, ∀ n : Word[32],
        #|∀ pc : Ltl_node, ∀ rs' : Ltl_locset,
        #|rs(R(arg)) == Vint(n) && list_nth_z(tbl, integers_unsigned(n)) == SOME(pc) &&
        #|rs' == ltl_undef_regs(destroyed_by_jumptable, rs) →
        #|ltl_step(ge, Ltl_Block(s, f, sp, CONS(Ljumptable(arg, tbl), bb), rs, m), NIL,
        #|  Ltl_State(s, f, sp, pc, rs', m))
      ),
      // exec_Lreturn
      (
        $|∀ ge : Ltl_genv, ∀ s : List[Ltl_stackframe], ∀ f : Ltl_function, ∀ stk : Positive,
        $|∀ bb : Ltl_bblock, ∀ rs : Ltl_locset, ∀ m : Mem, ∀ m' : Mem,
        $|\{free} →
        $|ltl_step(ge, Ltl_Block(s, f, \{stackptr}, CONS(Lreturn, bb), rs, m), NIL,
        $|  Ltl_Returnstate(s, ltl_return_regs(ltl_parent_locset(s), rs), m'))
      ),
      // exec_function_internal
      (
        $|∀ ge : Ltl_genv, ∀ s : List[Ltl_stackframe], ∀ f : Ltl_function, ∀ rs : Ltl_locset,
        $|∀ m : Mem, ∀ m' : Mem, ∀ stk : Positive, ∀ rs' : Ltl_locset,
        $|mem_alloc(m, int_of_num(0), ltl_fn_stacksize(f)) == (m', stk) &&
        $|rs' == ltl_undef_regs(destroyed_at_function_entry, ltl_call_regs(rs)) →
        $|ltl_step(ge, Ltl_Callstate(s, Internal(f), rs, m), NIL,
        $|  Ltl_State(s, f, \{stackptr}, ltl_fn_entrypoint(f), rs', m'))
      ),
      // exec_function_external
      (
        $|∀ ge : Ltl_genv, ∀ s : List[Ltl_stackframe], ∀ ef : External_function, ∀ t : List[Event],
        $|∀ args : List[Val], ∀ res : Val, ∀ rs : Ltl_locset, ∀ m : Mem, ∀ rs' : Ltl_locset,
        $|∀ m' : Mem,
        $|args == MAP((p : Rpair[Loc]) => locmap_getpair(p, rs), loc_arguments(ef_sig(ef))) &&
        $|external_call(ef, \{senv}, args, m, t, res, m') &&
        $|rs' == locmap_setpair(loc_result(ef_sig(ef)), res, ltl_undef_caller_save_regs(rs)) →
        $|ltl_step(ge, Ltl_Callstate(s, External(ef), rs, m), t, Ltl_Returnstate(s, rs', m'))
      ),
      // exec_return
      (
        #|∀ ge : Ltl_genv, ∀ f : Ltl_function, ∀ sp : Val, ∀ rs1 : Ltl_locset, ∀ bb : Ltl_bblock,
        #|∀ s : List[Ltl_stackframe], ∀ rs : Ltl_locset, ∀ m : Mem,
        #|ltl_step(ge, Ltl_Returnstate(CONS(Ltl_Stackframe(f, sp, rs1, bb), s), rs, m), NIL,
        #|  Ltl_Block(s, f, sp, bb, rs, m))
      ),
    ],
  )
}

///|
fn define_ltl_semantics() -> Unit raise {
  relation("ltl_initial_state", "(Ltl_program, Ltl_state) -> Bool", [
    (
      #|∀ p : Ltl_program, ∀ b : Positive, ∀ f : Ltl_fundef, ∀ m0 : Mem,
      #|genv_init_mem(p) == SOME(m0) &&
      #|genv_find_symbol(genv_globalenv(p), prog_main(p)) == SOME(b) &&
      #|genv_find_funct_ptr(genv_globalenv(p), b) == SOME(f) &&
      #|ltl_funsig(f) == signature_main →
      #|ltl_initial_state(p, Ltl_Callstate(NIL, f, locmap_init(Vundef), m0))
    ),
  ])
  relation("ltl_final_state", "(Ltl_state, Word[32]) -> Bool", [
    (
      #|∀ rs : Ltl_locset, ∀ m : Mem, ∀ retcode : Word[32],
      #|locmap_getpair(map_rpair(R, loc_result(signature_main)), rs) == Vint(retcode) →
      #|ltl_final_state(Ltl_Returnstate(NIL, rs, m), retcode)
    ),
  ])
  def(
    "ltl_semantics",
    "∀ p : Ltl_program, ltl_semantics(p) == smallstep_semantics(ltl_step, ltl_initial_state(p), ltl_final_state, genv_globalenv(p))",
  )
}

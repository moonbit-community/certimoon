// CompCert v3.18, backend/RTLtyping.v, by Xavier Leroy, INRIA
// Paris-Rocquencourt. Copyright INRIA. Distributed under the INRIA
// Non-Commercial License Agreement. See LICENSE.
//
// Register environments are Positive -> Typ. The judgments are equations
// on the instruction syntax. The two operation rules split on Omove and
// the two return rules split on the optional operand. The redundant type
// witness for wt_Ireturn_some is the type of the register. The helpers
// wt_ros, wt_builtin_params and type_move isolate operand checks.
// The jump-table bound is Int.max_unsigned for a 32-bit index on RV64.
// Type constraints use the existing Unityping instance with default Tint.
// The *_spec lemmas characterize every solution, combining the two
// directions of the Coq proofs. The remaining files cover register and
// stack typing, function lookup, initial states, preservation for a
// step or a finite execution, and instruction inversion.

///|
fn define_rtltyping_spec() -> Unit raise {
  let te = cmty_te
  def("rtltyping_valid_successor", (
    #|∀ f : Rtl_function, ∀ s : Positive, rtltyping_valid_successor(f, s) ==
    #|  (∃ i : Rtl_instruction, ptree_get(s, rtl_fn_code(f)) == SOME(i))
  ))
  def("rtltyping_wt_ros", (
    $|∀ te : \{te}, ∀ ros : Sum[Positive, Positive], rtltyping_wt_ros(te, ros) ==
    #|  (match ros { INL(r) => te(r) == tptr; INR(id) => T })
  ))
  let succ = "rtltyping_valid_successor(f, s)"
  let result = "sig_res(rtl_fn_sig(f))"
  rec_def("rtltyping_wt_instr", thm("rtl_instruction_recursion"), (
    $|(rtltyping_wt_instr : (Rtl_function, \{te}, Rtl_instruction) -> Bool)(f, env, Inop(s)) == \{succ} &&
    #|rtltyping_wt_instr(f, env, Iop(op, args, res, s)) ==
    #|  ((if op == Omove { ∃ r : Positive, args == CONS(r, NIL) && env(res) == env(r) }
    #|    else { MAP(env, args) == FST(type_of_operation(op)) && env(res) == SND(type_of_operation(op)) })
    $|    && \{succ}) &&
    #|rtltyping_wt_instr(f, env, Iload(chunk, addr, args, dst, s)) ==
    $|  (MAP(env, args) == type_of_addressing(addr) && env(dst) == type_of_chunk(chunk) && \{succ}) &&
    #|rtltyping_wt_instr(f, env, Istore(chunk, addr, args, src, s)) ==
    $|  (MAP(env, args) == type_of_addressing(addr) && env(src) == type_of_chunk(chunk) && \{succ}) &&
    #|rtltyping_wt_instr(f, env, Icall(sg, ros, args, res, s)) ==
    #|  (rtltyping_wt_ros(env, ros) && MAP(env, args) == proj_sig_args(sg) &&
    $|    env(res) == proj_sig_res(sg) && \{succ}) &&
    #|rtltyping_wt_instr(f, env, Itailcall(sg, ros, args)) ==
    #|  (rtltyping_wt_ros(env, ros) && MAP(env, args) == proj_sig_args(sg) &&
    $|    sig_res(sg) == \{result} && tailcall_possible(sg)) &&
    #|rtltyping_wt_instr(f, env, Ibuiltin(ef, al, br, s)) ==
    #|  (rtltyping_wt_builtin_params(env, ef, al) &&
    $|    rtltyping_type_of_builtin_res(env, br) == proj_sig_res(ef_sig(ef)) && \{succ}) &&
    #|rtltyping_wt_instr(f, env, Icond(cond, args, s1, s2)) ==
    #|  (MAP(env, args) == type_of_condition(cond) && rtltyping_valid_successor(f, s1) &&
    #|    rtltyping_valid_successor(f, s2)) &&
    #|rtltyping_wt_instr(f, env, Ijumptable(arg, tbl)) ==
    #|  (env(arg) == Tint && (∀ pc : Positive, MEM(pc, tbl) → rtltyping_valid_successor(f, pc)) &&
    #|    list_length_z(tbl) * int_of_num(4) <= int_of_num(4294967295)) &&
    #|rtltyping_wt_instr(f, env, Ireturn(optres)) ==
    $|  (match optres { NONE => \{result} == Xvoid;
    $|    SOME(r) => !(\{result} == Xvoid) && env(r) == proj_sig_res(rtl_fn_sig(f)) })
  ))
  def("rtltyping_wt_function", (
    $|∀ f : Rtl_function, ∀ te : \{te}, rtltyping_wt_function(f, te) ==
    #|  (MAP(te, rtl_fn_params(f)) == proj_sig_args(rtl_fn_sig(f)) &&
    #|    list_norepet(rtl_fn_params(f)) &&
    #|    (∀ pc : Positive, ∀ i : Rtl_instruction,
    #|      ptree_get(pc, rtl_fn_code(f)) == SOME(i) → rtltyping_wt_instr(f, te, i)) &&
    #|    rtltyping_valid_successor(f, rtl_fn_entrypoint(f)))
  ))
  def("rtltyping_wt_fundef", (
    $|(rtltyping_wt_fundef : (Fundef[Rtl_function]) -> Bool)(Internal(f)) ==
    $|  (∃ env : \{te}, rtltyping_wt_function(f, env)) &&
    #|rtltyping_wt_fundef(External(ef)) == T
  ))
  def("rtltyping_wt_program", (
    #|∀ p : Program[Fundef[Rtl_function], Unit], rtltyping_wt_program(p) ==
    #|  (∀ id : Positive, ∀ fd : Fundef[Rtl_function], MEM((id, Gfun(fd)), prog_defs(p)) → rtltyping_wt_fundef(fd))
  ))
}

///|
fn define_rtltyping_instr() -> Unit raise {
  let env = cmty_env
  let err = (msg : String) => "Error(msg(\{@lib.coq_string(msg)}))"
  def("rtltyping_check_successor", (
    #|∀ f : Rtl_function, ∀ s : Positive, rtltyping_check_successor(f, s) ==
    #|  (match ptree_get(s, rtl_fn_code(f)) {
    $|    NONE => Error(CONS(MSG(\{@lib.coq_string("bad successor ")}), CONS(POS(s), NIL)));
    #|    SOME(i) => OK(one)
    #|  })
  ))
  rec_def("rtltyping_check_successors", @ind_types.thm("list_RECURSION"), (
    #|(rtltyping_check_successors : (Rtl_function, List[Positive]) -> Res[Unit])(f, NIL) == OK(one) &&
    #|rtltyping_check_successors(f, CONS(s, sl)) ==
    #|  bind(rtltyping_check_successor(f, s), (u : Unit) => rtltyping_check_successors(f, sl))
  ))
  def("rtltyping_type_ros", (
    $|∀ e : \{env}, ∀ ros : Sum[Positive, Positive], rtltyping_type_ros(e, ros) ==
    #|  (match ros { INL(r) => unityping_set(e, r, tptr); INR(id) => OK(e) })
  ))
  def("rtltyping_is_move", "∀ op : Operation, rtltyping_is_move(op) == (op == Omove)")
  def("rtltyping_type_move", (
    $|∀ e : \{env}, ∀ args : List[Positive], ∀ res : Positive, rtltyping_type_move(e, args, res) ==
    #|  (match args {
    $|    CONS(arg, NIL) => bind2(unityping_move(e, res, arg), (changed : Bool) => (e1 : \{env}) => OK(e1));
    $|    other => \{err("ill-formed move")}
    #|  })
  ))
  let check = (s : String, body : String) =>
    "bind(rtltyping_check_successor(f, \{s}), (u : Unit) => \{body})"
  let assign = (args : String, dst : String, ty : String) =>
    "bind(unityping_set_list(e, args, \{args}), (e1 : \{env}) => unityping_set(e1, \{dst}, \{ty}))"
  let call = (body : String) => (
    $|bind(rtltyping_type_ros(e, ros), (e1 : \{env}) =>
    $|  bind(unityping_set_list(e1, args, proj_sig_args(sg)), (e2 : \{env}) => \{body}))
  )
  let tail = (
    #|if sig_res(sg) == sig_res(rtl_fn_sig(f)) {
    $|  if tailcall_is_possible(sg) { OK(e2) } else { \{err("tailcall not possible")} }
    $|} else { \{err("bad return type in tailcall")} }
  )
  let types = "type_of_operation(op)"
  let access = (reg : String) => assign("type_of_addressing(addr)", reg, "type_of_chunk(chunk)")
  let bad_return = err("bad return")
  rec_def("rtltyping_type_instr", thm("rtl_instruction_recursion"), (
    $|(rtltyping_type_instr : (Rtl_function, \{env}, Rtl_instruction) -> Res[\{env}])(f, e, Inop(s)) ==
    $|  \{check("s", "OK(e)")} &&
    #|rtltyping_type_instr(f, e, Iop(op, args, res, s)) ==
    #|  bind(rtltyping_check_successor(f, s), (u : Unit) =>
    #|    if rtltyping_is_move(op) { rtltyping_type_move(e, args, res) }
    $|    else { \{assign("FST(" + types + ")", "res", "SND(" + types + ")")} }) &&
    $|rtltyping_type_instr(f, e, Iload(chunk, addr, args, dst, s)) == \{check("s", access("dst"))} &&
    $|rtltyping_type_instr(f, e, Istore(chunk, addr, args, src, s)) == \{check("s", access("src"))} &&
    $|rtltyping_type_instr(f, e, Icall(sg, ros, args, res, s)) ==
    $|  \{check("s", call("unityping_set(e2, res, proj_sig_res(sg))"))} &&
    $|rtltyping_type_instr(f, e, Itailcall(sg, ros, args)) == \{call(tail)} &&
    #|rtltyping_type_instr(f, e, Ibuiltin(ef, al, br, s)) ==
    #|  bind(rtltyping_check_successor(f, s), (u : Unit) =>
    $|    bind(rtltyping_type_builtin_params(e, ef, al), (e1 : \{env}) =>
    #|      rtltyping_type_builtin_res(e1, br, proj_sig_res(ef_sig(ef))))) &&
    #|rtltyping_type_instr(f, e, Icond(cond, args, s1, s2)) ==
    #|  bind(rtltyping_check_successor(f, s1), (u1 : Unit) =>
    #|    bind(rtltyping_check_successor(f, s2), (u2 : Unit) =>
    #|      unityping_set_list(e, args, type_of_condition(cond)))) &&
    #|rtltyping_type_instr(f, e, Ijumptable(arg, tbl)) ==
    #|  bind(rtltyping_check_successors(f, tbl), (u : Unit) =>
    $|    bind(unityping_set(e, arg, Tint), (e1 : \{env}) =>
    $|      if list_length_z(tbl) * int_of_num(4) <= int_of_num(4294967295) { OK(e1) } else { \{err("jumptable too big")} })) &&
    #|rtltyping_type_instr(f, e, Ireturn(optres)) ==
    #|  (match optres {
    $|    NONE => if sig_res(rtl_fn_sig(f)) == Xvoid { OK(e) } else { \{bad_return} };
    #|    SOME(r) => if sig_res(rtl_fn_sig(f)) == Xvoid {
    $|      \{bad_return}
    #|    } else { unityping_set(e, r, proj_sig_res(rtl_fn_sig(f))) }
    #|  })
  ))
}

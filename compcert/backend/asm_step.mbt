// CompCert's riscV/Asm.v (v3.18), calling convention and the three
// transition rules. Asm's program counter is a pointer into the code list.

///|
fn define_asm_calling_convention() -> Unit raise {
  let registers = Array::makei(26, i => "R\{i + 5} => Asm_IR(Asm_X\{i + 5})") +
    Array::makei(32, i => "F\{i} => Asm_FR(Asm_F\{i})")
  def("asm_preg_of", "∀ r : Mreg, asm_preg_of(r) == (match r { " + registers.join("; ") + " })")
  def(
    "asm_undef_caller_save_regs",
    (
      #|∀ rs : Asm_regset, asm_undef_caller_save_regs(rs) ==
      #|  ((r : Asm_preg) =>
      #|    if r == Asm_IR(Asm_X2) || MEM(r, MAP(asm_preg_of, FILTER(is_callee_save, all_mregs)))
      #|    { rs(r) } else { Vundef })
    ),
  )
  relation("asm_extcall_arg", "(Asm_regset, Mem, Loc, Val) -> Bool", [
    // extcall_arg_reg
    (
      #|∀ rs : Asm_regset, ∀ m : Mem, ∀ r : Mreg,
      #|asm_extcall_arg(rs, m, R(r), rs(asm_preg_of(r)))
    ),
    // extcall_arg_stack
    (
      #|∀ rs : Asm_regset, ∀ m : Mem, ∀ ofs : Int, ∀ ty : Typ, ∀ bofs : Int, ∀ v : Val,
      #|bofs == fe_ofs_arg + int_of_num(4) * ofs &&
      #|mem_loadv(chunk_of_type(ty), m, val_offset_ptr(rs(Asm_IR(Asm_X2)), integers_repr(bofs))) == SOME(v) →
      #|asm_extcall_arg(rs, m, S(Outgoing, ofs, ty), v)
    ),
  ])
  relation("asm_extcall_arg_pair", "(Asm_regset, Mem, Rpair[Loc], Val) -> Bool", [
    // extcall_arg_one
    (
      #|∀ rs : Asm_regset, ∀ m : Mem, ∀ l : Loc, ∀ v : Val,
      #|asm_extcall_arg(rs, m, l, v) → asm_extcall_arg_pair(rs, m, One(l), v)
    ),
    // extcall_arg_twolong
    (
      #|∀ rs : Asm_regset, ∀ m : Mem, ∀ hi : Loc, ∀ lo : Loc, ∀ vhi : Val, ∀ vlo : Val,
      #|asm_extcall_arg(rs, m, hi, vhi) && asm_extcall_arg(rs, m, lo, vlo) →
      #|asm_extcall_arg_pair(rs, m, Twolong(hi, lo), val_longofwords(vhi, vlo))
    ),
  ])
  def(
    "asm_extcall_arguments",
    (
      #|∀ rs : Asm_regset, ∀ m : Mem, ∀ sg : Signature, ∀ args : List[Val],
      #|asm_extcall_arguments(rs, m, sg, args) ==
      #|  list_forall2(asm_extcall_arg_pair(rs, m), loc_arguments(sg), args)
    ),
  )
  def(
    "asm_loc_external_result",
    "∀ sg : Signature, asm_loc_external_result(sg) == map_rpair(asm_preg_of, loc_result(sg))",
  )
}

///|
fn define_asm_step() -> Unit raise {
  datatype("asm_state", "enum Asm_state { Asm_State(Asm_regset, Mem) }")
  relation("asm_step", "(Asm_genv, Asm_state, List[Event], Asm_state) -> Bool", [
    // exec_step_internal
    (
      #|∀ ge : Asm_genv, ∀ b : Positive, ∀ ofs : Word[64], ∀ f : Asm_function,
      #|∀ i : Asm_instruction, ∀ rs : Asm_regset, ∀ m : Mem, ∀ rs' : Asm_regset, ∀ m' : Mem,
      #|rs(Asm_PC) == Vptr(b, ofs) &&
      #|genv_find_funct_ptr(ge, b) == SOME(Internal(f)) &&
      #|asm_find_instr(integers_unsigned(ofs), asm_fn_code(f)) == SOME(i) &&
      #|asm_exec_instr(ge, f, i, rs, m) == Asm_Next(rs', m') →
      #|asm_step(ge, Asm_State(rs, m), NIL, Asm_State(rs', m'))
    ),
    // exec_step_builtin
    (
      #|∀ ge : Asm_genv, ∀ b : Positive, ∀ ofs : Word[64], ∀ f : Asm_function,
      #|∀ ef : External_function, ∀ args : List[Builtin_arg[Asm_preg]], ∀ res : Builtin_res[Asm_preg],
      #|∀ rs : Asm_regset, ∀ m : Mem, ∀ vargs : List[Val], ∀ t : List[Event],
      #|∀ vres : Val, ∀ rs' : Asm_regset, ∀ m' : Mem,
      #|rs(Asm_PC) == Vptr(b, ofs) &&
      #|genv_find_funct_ptr(ge, b) == SOME(Internal(f)) &&
      #|asm_find_instr(integers_unsigned(ofs), asm_fn_code(f)) == SOME(Asm_Pbuiltin(ef, args, res)) &&
      #|eval_builtin_args(genv_to_senv(ge), rs, rs(Asm_IR(Asm_X2)), m, args, vargs) &&
      #|external_call(ef, genv_to_senv(ge), vargs, m, t, vres, m') &&
      #|rs' == asm_nextinstr(asm_set_res(res, vres,
      #|  asm_undef_regs(MAP(asm_preg_of, destroyed_by_builtin(ef)),
      #|    emap_set(Asm_IR(Asm_X31), Vundef, emap_set(Asm_IR(Asm_X1), Vundef, rs))))) →
      #|asm_step(ge, Asm_State(rs, m), t, Asm_State(rs', m'))
    ),
    // exec_step_external
    (
      #|∀ ge : Asm_genv, ∀ b : Positive, ∀ ef : External_function, ∀ args : List[Val],
      #|∀ res : Val, ∀ rs : Asm_regset, ∀ m : Mem, ∀ t : List[Event], ∀ rs' : Asm_regset, ∀ m' : Mem,
      #|rs(Asm_PC) == Vptr(b, integers_zero) &&
      #|genv_find_funct_ptr(ge, b) == SOME(External(ef)) &&
      #|external_call(ef, genv_to_senv(ge), args, m, t, res, m') &&
      #|asm_extcall_arguments(rs, m, ef_sig(ef), args) &&
      #|rs' == emap_set(Asm_PC, rs(Asm_IR(Asm_X1)),
      #|  asm_set_pair(asm_loc_external_result(ef_sig(ef)), res, asm_undef_caller_save_regs(rs))) →
      #|asm_step(ge, Asm_State(rs, m), t, Asm_State(rs', m'))
    ),
  ])
}

///|
fn define_asm_semantics() -> Unit raise {
  relation("asm_initial_state", "(Asm_program, Asm_state) -> Bool", [
    (
      #|∀ p : Asm_program, ∀ m0 : Mem, genv_init_mem(p) == SOME(m0) →
      #|asm_initial_state(p, Asm_State(
      #|  emap_set(Asm_IR(Asm_X1), vnullptr, emap_set(Asm_IR(Asm_X2), vnullptr,
      #|    emap_set(Asm_PC, genv_symbol_address(genv_globalenv(p), prog_main(p), integers_zero),
      #|      emap_init(Vundef)))), m0))
    ),
  ])
  relation("asm_final_state", "(Asm_state, Word[32]) -> Bool", [
    (
      #|∀ rs : Asm_regset, ∀ m : Mem, ∀ r : Word[32],
      #|rs(Asm_PC) == vnullptr && rs(Asm_IR(Asm_X10)) == Vint(r) →
      #|asm_final_state(Asm_State(rs, m), r)
    ),
  ])
  def(
    "asm_semantics",
    (
      #|∀ p : Asm_program, asm_semantics(p) ==
      #|  smallstep_semantics(asm_step, asm_initial_state(p), asm_final_state, genv_globalenv(p))
    ),
  )
}

///|
fn define_asm_data_preg() -> Unit raise {
  def(
    "asm_data_preg",
    (
      #|∀ r : Asm_preg, asm_data_preg(r) == (match r {
      #|  Asm_IR(x) => !(x == Asm_X1 || x == Asm_X31);
      #|  Asm_FR(x) => T;
      #|  Asm_PC => F
      #|})
    ),
  )
}

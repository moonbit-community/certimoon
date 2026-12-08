// CompCert's backend/Mach.v (v3.18), by Xavier Leroy, INRIA. Copyright
// INRIA. Distributed under the INRIA Non-Commercial License Agreement.
//
// Labels and blocks are Positive, and Ptrofs is Word[64]. Type aliases
// expand to existing HOL types. The function record is a datatype with
// projections. All Mach datatype constructors use the Mach_ prefix
// because HOL constructors share a global namespace.
// Register-or-symbol operands use HOL's sum. RegEq and Regmap use Mreg
// equality, Mach_regset and EMap's emap_init and emap_set. The notation
// rs##args is MAP(rs, args), and is_label uses HOL equality.
// In mach_step.mbt the section variables return_address_offset and ge
// lead mach_step(rao, ge, s, t, s'); mach_semantics(rao, p) takes rao
// and supplies ge from p. Empty traces use NIL. Builtins and external
// calls use Genv's explicit coercion to Senv.
// undef_regs_other and undef_regs_same wait for Stacking and Asmgen's
// register agreement proofs. is_label_correct, find_label_tail and
// find_label_incl wait for the label and code-suffix proofs in the
// backend passes, including Asmgen. The WF_STATES relations wf_frame
// and wf_state, preservation lemma wf_step and initialization lemma
// wf_initial wait for the passes that use the call-stack invariant.
// Coq proves no receptiveness or determinacy for Mach. There are no
// additional HOL lemmas.

///|
fn define_mach() -> Unit raise {
  @preterm.new_type_abbrev("mach_label", @term_syntax.parse_type("Positive"))
  datatype(
    "mach_instruction",
    (
      #|enum Mach_instruction {
      #|  Mach_Mgetstack(Word[64], Typ, Mreg);
      #|  Mach_Msetstack(Mreg, Word[64], Typ);
      #|  Mach_Mgetparam(Word[64], Typ, Mreg);
      #|  Mach_Mop(Operation, List[Mreg], Mreg);
      #|  Mach_Mload(Memory_chunk, Addressing, List[Mreg], Mreg);
      #|  Mach_Mstore(Memory_chunk, Addressing, List[Mreg], Mreg);
      #|  Mach_Mcall(Signature, Sum[Mreg, Positive]);
      #|  Mach_Mtailcall(Signature, Sum[Mreg, Positive]);
      #|  Mach_Mbuiltin(External_function, List[Builtin_arg[Mreg]], Builtin_res[Mreg]);
      #|  Mach_Mlabel(Mach_label);
      #|  Mach_Mgoto(Mach_label);
      #|  Mach_Mcond(Condition, List[Mreg], Mach_label);
      #|  Mach_Mjumptable(Mreg, List[Mach_label]);
      #|  Mach_Mreturn
      #|}
    ),
  )
  @preterm.new_type_abbrev("mach_code", @term_syntax.parse_type("List[Mach_instruction]"))
  datatype(
    "mach_function",
    "enum Mach_function { Mach_Mkfunction(Signature, Mach_code, Int, Word[64], Word[64]) }",
  )
  for (name, value) in [
    ("mach_fn_sig", "sg"),
    ("mach_fn_code", "code"),
    ("mach_fn_stacksize", "sz"),
    ("mach_fn_link_ofs", "linkofs"),
    ("mach_fn_retaddr_ofs", "retaddr"),
  ] {
    def(name, "\{name}(Mach_Mkfunction(sg, code, sz, linkofs, retaddr)) == \{value}")
  }
  @preterm.new_type_abbrev("mach_fundef", @term_syntax.parse_type("Fundef[Mach_function]"))
  @preterm.new_type_abbrev("mach_program", @term_syntax.parse_type("Program[Mach_fundef, Unit]"))
  def(
    "mach_funsig",
    "(mach_funsig : (Mach_fundef) -> Signature)(Internal(f)) == mach_fn_sig(f) && mach_funsig(External(ef)) == ef_sig(ef)",
  )
}

///|
fn define_mach_states() -> Unit raise {
  @preterm.new_type_abbrev("mach_genv", @term_syntax.parse_type("Genv[Mach_fundef, Unit]"))
  def(
    "mach_load_stack",
    (
      #|∀ m : Mem, ∀ sp : Val, ∀ ty : Typ, ∀ ofs : Word[64],
      #|mach_load_stack(m, sp, ty, ofs) == mem_loadv(chunk_of_type(ty), m, val_offset_ptr(sp, ofs))
    ),
  )
  def(
    "mach_store_stack",
    (
      #|∀ m : Mem, ∀ sp : Val, ∀ ty : Typ, ∀ ofs : Word[64], ∀ v : Val,
      #|mach_store_stack(m, sp, ty, ofs, v) == mem_storev(chunk_of_type(ty), m, val_offset_ptr(sp, ofs), v)
    ),
  )
  def(
    "mach_undef_regs",
    (
      #|(mach_undef_regs : (List[Mreg], Mach_regset) -> Mach_regset)(NIL, rs) == rs &&
      #|mach_undef_regs(CONS(r, rl), rs) == emap_set(r, Vundef, mach_undef_regs(rl, rs))
    ),
  )
  def(
    "mach_undef_caller_save_regs",
    "∀ rs : Mach_regset, mach_undef_caller_save_regs(rs) == ((r : Mreg) => if is_callee_save(r) { rs(r) } else { Vundef })",
  )
  def(
    "mach_set_pair",
    (
      #|(mach_set_pair : (Rpair[Mreg], Val, Mach_regset) -> Mach_regset)(One(r), v, rs) ==
      #|  emap_set(r, v, rs) &&
      #|mach_set_pair(Twolong(hi, lo), v, rs) ==
      #|  emap_set(lo, val_loword(v), emap_set(hi, val_hiword(v), rs))
    ),
  )
  def(
    "mach_set_res",
    (
      #|(mach_set_res : (Builtin_res[Mreg], Val, Mach_regset) -> Mach_regset)(BR(r), v, rs) ==
      #|  emap_set(r, v, rs) &&
      #|mach_set_res(BR_none, v, rs) == rs &&
      #|mach_set_res(BR_splitlong(hi, lo), v, rs) ==
      #|  mach_set_res(lo, val_loword(v), mach_set_res(hi, val_hiword(v), rs))
    ),
  )
  def(
    "mach_is_label",
    (
      #|∀ lbl : Mach_label, ∀ instr : Mach_instruction,
      #|mach_is_label(lbl, instr) == (match instr {
      #|  Mach_Mlabel(lbl') => lbl == lbl';
      #|  other => F
      #|})
    ),
  )
  def(
    "mach_find_label",
    (
      #|(mach_find_label : (Mach_label, Mach_code) -> Option[Mach_code])(lbl, NIL) == NONE &&
      #|mach_find_label(lbl, CONS(instr, code)) ==
      #|  (if mach_is_label(lbl, instr) { SOME(code) } else { mach_find_label(lbl, code) })
    ),
  )
  def(
    "mach_find_function_ptr",
    (
      #|∀ ge : Mach_genv, ∀ ros : Sum[Mreg, Positive], ∀ rs : Mach_regset,
      #|mach_find_function_ptr(ge, ros, rs) == (match ros {
      #|  INL(r) => (match rs(r) {
      #|    Vptr(b, ofs) => if ofs == integers_zero { SOME(b) } else { NONE };
      #|    other => NONE
      #|  });
      #|  INR(symb) => genv_find_symbol(ge, symb)
      #|})
    ),
  )
  relation("mach_extcall_arg", "(Mach_regset, Mem, Val, Loc, Val) -> Bool", [
    // extcall_arg_reg
    (
      #|∀ rs : Mach_regset, ∀ m : Mem, ∀ sp : Val, ∀ r : Mreg,
      #|mach_extcall_arg(rs, m, sp, R(r), rs(r))
    ),
    // extcall_arg_stack
    (
      #|∀ rs : Mach_regset, ∀ m : Mem, ∀ sp : Val, ∀ ofs : Int, ∀ ty : Typ, ∀ v : Val,
      #|mach_load_stack(m, sp, ty, integers_repr(fe_ofs_arg + int_of_num(4) * ofs)) == SOME(v) →
      #|mach_extcall_arg(rs, m, sp, S(Outgoing, ofs, ty), v)
    ),
  ])
  relation("mach_extcall_arg_pair", "(Mach_regset, Mem, Val, Rpair[Loc], Val) -> Bool", [
    // extcall_arg_one
    (
      #|∀ rs : Mach_regset, ∀ m : Mem, ∀ sp : Val, ∀ l : Loc, ∀ v : Val,
      #|mach_extcall_arg(rs, m, sp, l, v) →
      #|mach_extcall_arg_pair(rs, m, sp, One(l), v)
    ),
    // extcall_arg_twolong
    (
      #|∀ rs : Mach_regset, ∀ m : Mem, ∀ sp : Val, ∀ hi : Loc, ∀ lo : Loc, ∀ vhi : Val, ∀ vlo : Val,
      #|mach_extcall_arg(rs, m, sp, hi, vhi) && mach_extcall_arg(rs, m, sp, lo, vlo) →
      #|mach_extcall_arg_pair(rs, m, sp, Twolong(hi, lo), val_longofwords(vhi, vlo))
    ),
  ])
  def(
    "mach_extcall_arguments",
    (
      #|∀ rs : Mach_regset, ∀ m : Mem, ∀ sp : Val, ∀ sg : Signature, ∀ args : List[Val],
      #|mach_extcall_arguments(rs, m, sp, sg, args) ==
      #|  list_forall2(mach_extcall_arg_pair(rs, m, sp), loc_arguments(sg), args)
    ),
  )
  datatype(
    "mach_stackframe",
    "enum Mach_stackframe { Mach_Stackframe(Positive, Val, Val, Mach_code) }",
  )
  datatype(
    "mach_state",
    (
      #|enum Mach_state {
      #|  Mach_State(List[Mach_stackframe], Positive, Val, Mach_code, Mach_regset, Mem);
      #|  Mach_Callstate(List[Mach_stackframe], Positive, Mach_regset, Mem);
      #|  Mach_Returnstate(List[Mach_stackframe], Mach_regset, Mem)
      #|}
    ),
  )
  for (name, value) in [("mach_parent_sp", "sp"), ("mach_parent_ra", "ra")] {
    def(
      name,
      (
        $|∀ s : List[Mach_stackframe], \{name}(s) == (match s {
        $|  NIL => vnullptr;
        $|  CONS(Mach_Stackframe(f, sp, ra, c), rest) => \{value}
        $|})
      ),
    )
  }
}

///|
fn define_mach_leaf() -> Unit raise {
  def(
    "mach_is_leaf_function",
    (
      #|∀ f : Mach_function, mach_is_leaf_function(f) ==
      #|  ALL((i : Mach_instruction) => match i { Mach_Mcall(sg, ros) => F; other => T }, mach_fn_code(f))
    ),
  )
}

// CompCert's backend/LTL.v (v3.18), by Xavier Leroy, INRIA. Copyright
// INRIA. Distributed under the INRIA Non-Commercial License Agreement.
//
// Nodes are Positive, and the type aliases expand to existing HOL types.
// The function record is a datatype with projections, as in RTL. Its
// constructor and all stack-frame and state constructors have an Ltl_
// prefix because HOL constructors share a global namespace. Instruction
// constructors keep their Coq names. The register-or-symbol operand uses
// HOL's sum, and location sets are Locmap_t functions.
// The step relation (ltl_step.mbt) takes the section's global environment
// explicitly and uses NIL for the empty trace. Builtins and external calls
// use Genv's explicit coercion to Senv.
// LTL.v has no lemmas or proofs of receptiveness or determinacy. All its
// definitions and rules are ported, with no additional HOL lemmas.

///|
fn define_ltl() -> Unit raise {
  @preterm.new_type_abbrev("ltl_node", @term_syntax.parse_type("Positive"))
  datatype(
    "ltl_instruction",
    (
      #|enum Ltl_instruction {
      #|  Lop(Operation, List[Mreg], Mreg);
      #|  Lload(Memory_chunk, Addressing, List[Mreg], Mreg);
      #|  Lgetstack(Slot, Int, Typ, Mreg);
      #|  Lsetstack(Mreg, Slot, Int, Typ);
      #|  Lstore(Memory_chunk, Addressing, List[Mreg], Mreg);
      #|  Lcall(Signature, Sum[Mreg, Positive]);
      #|  Ltailcall(Signature, Sum[Mreg, Positive]);
      #|  Lbuiltin(External_function, List[Builtin_arg[Loc]], Builtin_res[Mreg]);
      #|  Lbranch(Ltl_node);
      #|  Lcond(Condition, List[Mreg], Ltl_node, Ltl_node);
      #|  Ljumptable(Mreg, List[Ltl_node]);
      #|  Lreturn
      #|}
    ),
  )
  @preterm.new_type_abbrev("ltl_bblock", @term_syntax.parse_type("List[Ltl_instruction]"))
  @preterm.new_type_abbrev("ltl_code", @term_syntax.parse_type("Ptree_tree[Ltl_bblock]"))
  datatype(
    "ltl_function",
    "enum Ltl_function { Ltl_Mkfunction(Signature, Int, Ltl_code, Ltl_node) }",
  )
  for (name, value) in [
    ("ltl_fn_sig", "sg"),
    ("ltl_fn_stacksize", "sz"),
    ("ltl_fn_code", "code"),
    ("ltl_fn_entrypoint", "entry"),
  ] {
    def(name, "\{name}(Ltl_Mkfunction(sg, sz, code, entry)) == \{value}")
  }
  @preterm.new_type_abbrev("ltl_fundef", @term_syntax.parse_type("Fundef[Ltl_function]"))
  @preterm.new_type_abbrev("ltl_program", @term_syntax.parse_type("Program[Ltl_fundef, Unit]"))
  def(
    "ltl_funsig",
    "(ltl_funsig : (Ltl_fundef) -> Signature)(Internal(f)) == ltl_fn_sig(f) && ltl_funsig(External(ef)) == ef_sig(ef)",
  )
}

///|
fn define_ltl_states() -> Unit raise {
  @preterm.new_type_abbrev("ltl_genv", @term_syntax.parse_type("Genv[Ltl_fundef, Unit]"))
  @preterm.new_type_abbrev("ltl_locset", @term_syntax.parse_type("Locmap_t"))
  def(
    "ltl_call_regs",
    (
      #|∀ caller : Ltl_locset, ltl_call_regs(caller) == ((l : Loc) => match l {
      #|  R(r) => caller(R(r));
      #|  S(Local, ofs, ty) => Vundef;
      #|  S(Incoming, ofs, ty) => caller(S(Outgoing, ofs, ty));
      #|  S(Outgoing, ofs, ty) => Vundef
      #|})
    ),
  )
  def(
    "ltl_return_regs",
    (
      #|∀ caller : Ltl_locset, ∀ callee : Ltl_locset,
      #|ltl_return_regs(caller, callee) == ((l : Loc) => match l {
      #|  R(r) => if is_callee_save(r) { caller(R(r)) } else { callee(R(r)) };
      #|  S(Outgoing, ofs, ty) => Vundef;
      #|  S(sl, ofs, ty) => caller(S(sl, ofs, ty))
      #|})
    ),
  )
  def(
    "ltl_undef_caller_save_regs",
    (
      #|∀ ls : Ltl_locset, ltl_undef_caller_save_regs(ls) == ((l : Loc) => match l {
      #|  R(r) => if is_callee_save(r) { ls(R(r)) } else { Vundef };
      #|  S(Outgoing, ofs, ty) => Vundef;
      #|  S(sl, ofs, ty) => ls(S(sl, ofs, ty))
      #|})
    ),
  )
  datatype(
    "ltl_stackframe",
    "enum Ltl_stackframe { Ltl_Stackframe(Ltl_function, Val, Ltl_locset, Ltl_bblock) }",
  )
  datatype(
    "ltl_state",
    (
      #|enum Ltl_state {
      #|  Ltl_State(List[Ltl_stackframe], Ltl_function, Val, Ltl_node, Ltl_locset, Mem);
      #|  Ltl_Block(List[Ltl_stackframe], Ltl_function, Val, Ltl_bblock, Ltl_locset, Mem);
      #|  Ltl_Callstate(List[Ltl_stackframe], Ltl_fundef, Ltl_locset, Mem);
      #|  Ltl_Returnstate(List[Ltl_stackframe], Ltl_locset, Mem)
      #|}
    ),
  )
  def(
    "ltl_reglist",
    "∀ rs : Ltl_locset, ∀ rl : List[Mreg], ltl_reglist(rs, rl) == MAP((r : Mreg) => rs(R(r)), rl)",
  )
  def(
    "ltl_undef_regs",
    (
      #|(ltl_undef_regs : (List[Mreg], Ltl_locset) -> Ltl_locset)(NIL, rs) == rs &&
      #|ltl_undef_regs(CONS(r, rl), rs) == locmap_set(R(r), Vundef, ltl_undef_regs(rl, rs))
    ),
  )
  def(
    "ltl_destroyed_by_getstack",
    "∀ s : Slot, ltl_destroyed_by_getstack(s) == (match s { Incoming => [temp_for_parent_frame]; other => NIL })",
  )
  def(
    "ltl_find_function",
    (
      #|∀ ge : Ltl_genv, ∀ ros : Sum[Mreg, Positive], ∀ rs : Ltl_locset,
      #|ltl_find_function(ge, ros, rs) == (match ros {
      #|  INL(r) => genv_find_funct(ge, rs(R(r)));
      #|  INR(symb) => (match genv_find_symbol(ge, symb) {
      #|    NONE => NONE; SOME(b) => genv_find_funct_ptr(ge, b)
      #|  })
      #|})
    ),
  )
  def(
    "ltl_parent_locset",
    (
      #|∀ stack : List[Ltl_stackframe], ltl_parent_locset(stack) == (match stack {
      #|  NIL => locmap_init(Vundef);
      #|  CONS(Ltl_Stackframe(f, sp, ls, bb), rest) => ls
      #|})
    ),
  )
}

///|
fn define_ltl_successors() -> Unit raise {
  def(
    "ltl_successors_block",
    (
      #|(ltl_successors_block : (Ltl_bblock) -> List[Ltl_node])(NIL) == NIL &&
      #|ltl_successors_block(CONS(instr, bb)) == (match instr {
      #|  Ltailcall(sg, ros) => NIL;
      #|  Lbranch(s) => [s];
      #|  Lcond(cond, args, s1, s2) => [s1, s2];
      #|  Ljumptable(arg, tbl) => tbl;
      #|  Lreturn => NIL;
      #|  other => ltl_successors_block(bb)
      #|})
    ),
  )
}

// CompCert's backend/Linear.v (v3.18), by Xavier Leroy, INRIA. Copyright
// INRIA. Distributed under the INRIA Non-Commercial License Agreement.
//
// Labels are Positive, and the type aliases expand to existing HOL types.
// The function record is a datatype with projections, as in LTL. All
// Linear constructors have a Linear_ prefix because HOL constructors
// share a global namespace, including Linear_Llabel and Linear_Lgoto.
// The register-or-symbol operand uses HOL's sum, location sets are
// Locmap_t functions, and is_label compares labels with HOL equality.
// The step relation (linear_step.mbt) takes the section's global
// environment explicitly and uses NIL for the empty trace. Builtins and
// external calls use Genv's explicit coercion to Senv. Register and
// location-set operations shared with LTL use the existing ltl_ definitions.
// is_label_correct supports the passes that produce or consume Linear code.
// Coq proves no receptiveness or determinacy for Linear.

///|
fn define_linear() -> Unit raise {
  @preterm.new_type_abbrev("linear_label", @term_syntax.parse_type("Positive"))
  datatype(
    "linear_instruction",
    (
      #|enum Linear_instruction {
      #|  Linear_Lgetstack(Slot, Int, Typ, Mreg);
      #|  Linear_Lsetstack(Mreg, Slot, Int, Typ);
      #|  Linear_Lop(Operation, List[Mreg], Mreg);
      #|  Linear_Lload(Memory_chunk, Addressing, List[Mreg], Mreg);
      #|  Linear_Lstore(Memory_chunk, Addressing, List[Mreg], Mreg);
      #|  Linear_Lcall(Signature, Sum[Mreg, Positive]);
      #|  Linear_Ltailcall(Signature, Sum[Mreg, Positive]);
      #|  Linear_Lbuiltin(External_function, List[Builtin_arg[Loc]], Builtin_res[Mreg]);
      #|  Linear_Llabel(Linear_label);
      #|  Linear_Lgoto(Linear_label);
      #|  Linear_Lcond(Condition, List[Mreg], Linear_label);
      #|  Linear_Ljumptable(Mreg, List[Linear_label]);
      #|  Linear_Lreturn
      #|}
    ),
  )
  @preterm.new_type_abbrev("linear_code", @term_syntax.parse_type("List[Linear_instruction]"))
  datatype(
    "linear_function",
    "enum Linear_function { Linear_Mkfunction(Signature, Int, Linear_code) }",
  )
  for (name, value) in [
    ("linear_fn_sig", "sg"),
    ("linear_fn_stacksize", "sz"),
    ("linear_fn_code", "code"),
  ] {
    def(name, "\{name}(Linear_Mkfunction(sg, sz, code)) == \{value}")
  }
  @preterm.new_type_abbrev("linear_fundef", @term_syntax.parse_type("Fundef[Linear_function]"))
  @preterm.new_type_abbrev("linear_program", @term_syntax.parse_type("Program[Linear_fundef, Unit]"))
  def(
    "linear_funsig",
    "(linear_funsig : (Linear_fundef) -> Signature)(Internal(f)) == linear_fn_sig(f) && linear_funsig(External(ef)) == ef_sig(ef)",
  )
}

///|
fn define_linear_states() -> Unit raise {
  @preterm.new_type_abbrev("linear_genv", @term_syntax.parse_type("Genv[Linear_fundef, Unit]"))
  @preterm.new_type_abbrev("linear_locset", @term_syntax.parse_type("Locmap_t"))
  def(
    "linear_is_label",
    (
      #|∀ lbl : Linear_label, ∀ instr : Linear_instruction,
      #|linear_is_label(lbl, instr) == (match instr {
      #|  Linear_Llabel(lbl') => lbl == lbl';
      #|  other => F
      #|})
    ),
  )
  def(
    "linear_find_label",
    (
      #|(linear_find_label : (Linear_label, Linear_code) -> Option[Linear_code])(lbl, NIL) == NONE &&
      #|linear_find_label(lbl, CONS(instr, code)) ==
      #|  (if linear_is_label(lbl, instr) { SOME(code) } else { linear_find_label(lbl, code) })
    ),
  )
  def(
    "linear_find_function",
    (
      #|∀ ge : Linear_genv, ∀ ros : Sum[Mreg, Positive], ∀ rs : Linear_locset,
      #|linear_find_function(ge, ros, rs) == (match ros {
      #|  INL(r) => genv_find_funct(ge, rs(R(r)));
      #|  INR(symb) => (match genv_find_symbol(ge, symb) {
      #|    NONE => NONE; SOME(b) => genv_find_funct_ptr(ge, b)
      #|  })
      #|})
    ),
  )
  datatype(
    "linear_stackframe",
    "enum Linear_stackframe { Linear_Stackframe(Linear_function, Val, Linear_locset, Linear_code) }",
  )
  datatype(
    "linear_state",
    (
      #|enum Linear_state {
      #|  Linear_State(List[Linear_stackframe], Linear_function, Val, Linear_code, Linear_locset, Mem);
      #|  Linear_Callstate(List[Linear_stackframe], Linear_fundef, Linear_locset, Mem);
      #|  Linear_Returnstate(List[Linear_stackframe], Linear_locset, Mem)
      #|}
    ),
  )
  def(
    "linear_parent_locset",
    (
      #|∀ stack : List[Linear_stackframe], linear_parent_locset(stack) == (match stack {
      #|  NIL => locmap_init(Vundef);
      #|  CONS(Linear_Stackframe(f, sp, ls, code), rest) => ls
      #|})
    ),
  )
}

///|
fn prove_linear_is_label() -> Unit raise {
  let eqs = [thm("linear_is_label")] + tailcall_constructor_rules(["linear_instruction"])
  lemma("linear_is_label_correct",
    "∀ lbl : Positive, ∀ instr : Linear_instruction, (if linear_is_label(lbl, instr) { instr == Linear_Llabel(lbl) } else { !(instr == Linear_Llabel(lbl)) })",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      cases_on("instr", "Linear_instruction", "linear_instruction"),
      rw(eqs + [@equal.gsym(@ind_types.distinctness("linear_instruction"))]),
      @class.cond_cases_tac, op_meson([]),
    ]))
}

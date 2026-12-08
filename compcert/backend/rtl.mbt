// CompCert's backend/RTL.v (v3.18), by Xavier Leroy, INRIA. Copyright
// INRIA. Distributed under the INRIA Non-Commercial License Agreement.
//
// Nodes and registers are Positive. Code and register sets use PTree and
// PMap respectively. Fundef and program instantiate AST at Rtl_function
// and Unit. The register-or-symbol operand is HOL's sum. Function
// fields are projections of the single-constructor Rtl_function.
// Initial states use Genv.init_mem and the global main signature.
// The register-use and maximum-index utilities after
// successors_map have no callers in Renumber or its correctness proof.
//
// Not ported (this list covers all of RTL.v, whose port spans the rtl*.mbt
// files), since Renumber and its proof do not use them: max_pc_function_sound,
// max_reg_instr_ge, max_reg_instr_def, max_reg_instr_uses,
// max_reg_function_def, max_reg_function_use, max_reg_function_params and
// is_known_runtime_function_sound.

///|
fn define_rtl() -> Unit raise {
  datatype(
    "rtl_instruction",
    (
      #|enum Rtl_instruction {
      #|  Inop(Positive);
      #|  Iop(Operation, List[Positive], Positive, Positive);
      #|  Iload(Memory_chunk, Addressing, List[Positive], Positive, Positive);
      #|  Istore(Memory_chunk, Addressing, List[Positive], Positive, Positive);
      #|  Icall(Signature, Sum[Positive, Positive], List[Positive], Positive, Positive);
      #|  Itailcall(Signature, Sum[Positive, Positive], List[Positive]);
      #|  Ibuiltin(External_function, List[Builtin_arg[Positive]], Builtin_res[Positive], Positive);
      #|  Icond(Condition, List[Positive], Positive, Positive);
      #|  Ijumptable(Positive, List[Positive]);
      #|  Ireturn(Option[Positive])
      #|}
    ),
  )
  datatype(
    "rtl_function", "enum Rtl_function { Mkfunction(Signature, List[Positive], Int, Ptree_tree[Rtl_instruction], Positive) }",
  )
  let fields = [
    ("rtl_fn_sig", "Signature", "sg"),
    ("rtl_fn_params", "List[Positive]", "params"),
    ("rtl_fn_stacksize", "Int", "sz"),
    ("rtl_fn_code", "Ptree_tree[Rtl_instruction]", "code"),
    ("rtl_fn_entrypoint", "Positive", "entry"),
  ]
  for field in fields {
    let (name, ty, value) = field
    def(
      name,
      "(\{name} : (Rtl_function) -> \{ty})(Mkfunction(sg, params, sz, code, entry)) == \{value}",
    )
  }
  def(
    "rtl_funsig", "(rtl_funsig : (Fundef[Rtl_function]) -> Signature)(Internal(f)) == rtl_fn_sig(f) && rtl_funsig(External(ef)) == ef_sig(ef)",
  )
  let rs = "(Val, Ptree_tree[Val])"
  def(
    "rtl_init_regs",
    "(rtl_init_regs : (List[Val], List[Positive]) -> \{rs})(vl, NIL) == pmap_init(Vundef) && rtl_init_regs(vl, CONS(r, regs)) == (match vl { CONS(v, vs) => pmap_set(r, v, rtl_init_regs(vs, regs)); rest => pmap_init(Vundef) })",
  )
  datatype(
    "rtl_stackframe",
    "enum Rtl_stackframe { Stackframe(Positive, Rtl_function, Val, Positive, \{rs}) }",
  )
  datatype(
    "rtl_state",
    "enum Rtl_state { State(List[Rtl_stackframe], Rtl_function, Val, Positive, \{rs}, Mem); Callstate(List[Rtl_stackframe], Fundef[Rtl_function], List[Val], Mem); Returnstate(List[Rtl_stackframe], Val, Mem) }",
  )
  def(
    "rtl_find_function",
    "∀ ge : Genv[Fundef[Rtl_function], Unit], ∀ ros : Sum[Positive, Positive], ∀ rs : \{rs}, rtl_find_function(ge, ros, rs) == (match ros { INL(r) => genv_find_funct(ge, pmap_get(r, rs)); INR(symb) => (match genv_find_symbol(ge, symb) { NONE => NONE; SOME(b) => genv_find_funct_ptr(ge, b) }) })",
  )
  def(
    "rtl_transf_function",
    "∀ transf : (Positive, Rtl_instruction) -> Rtl_instruction, ∀ f : Rtl_function, rtl_transf_function(transf, f) == Mkfunction(rtl_fn_sig(f), rtl_fn_params(f), rtl_fn_stacksize(f), ptree_map(transf, rtl_fn_code(f)), rtl_fn_entrypoint(f))",
  )
  def(
    "rtl_successors_instr",
    (
      #|∀ i : Rtl_instruction, rtl_successors_instr(i) == (match i {
      #|  Inop(s) => CONS(s, NIL); Iop(op, args, res, s) => CONS(s, NIL);
      #|  Iload(chunk, addr, args, dst, s) => CONS(s, NIL);
      #|  Istore(chunk, addr, args, src, s) => CONS(s, NIL);
      #|  Icall(sg, ros, args, res, s) => CONS(s, NIL); Itailcall(sg, ros, args) => NIL;
      #|  Ibuiltin(ef, args, res, s) => CONS(s, NIL);
      #|  Icond(cond, args, ifso, ifnot) => CONS(ifso, CONS(ifnot, NIL));
      #|  Ijumptable(arg, tbl) => tbl; Ireturn(optarg) => NIL
      #|})
    ),
  )
  def(
    "rtl_successors_map", "∀ f : Rtl_function, rtl_successors_map(f) == ptree_map1(rtl_successors_instr, rtl_fn_code(f))",
  )
}

///|
fn define_rtl_final() -> Unit raise {
  relation("rtl_final_state", "(Rtl_state, Word[32]) -> Bool", [
    "rtl_final_state(Returnstate(NIL, Vint(r), m), r)",
  ])
}

///|
fn define_rtl_initial() -> Unit raise {
  relation(
    "rtl_initial_state",
    "(Program[Fundef[Rtl_function], Unit], Rtl_state) -> Bool",
    [
      "genv_init_mem(p) == SOME(m0) && genv_find_symbol(genv_globalenv(p), prog_main(p)) == SOME(b) && genv_find_funct_ptr(genv_globalenv(p), b) == SOME(f) && rtl_funsig(f) == signature_main → rtl_initial_state(p, Callstate(NIL, f, NIL, m0))",
    ],
  )
}

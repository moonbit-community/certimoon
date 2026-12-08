// CompCert's backend/Cminor.v (v3.18), through outcome_free_mem (line 709).
//
// Original: Xavier Leroy, INRIA Paris-Rocquencourt. Copyright Institut
// National de Recherche en Informatique et en Automatique. Distributed
// under the GNU Lesser General Public License, version 2.1 or later (and,
// by CompCert, under the INRIA Non-Commercial License Agreement).
//
// Every Cminor constructor has the Cminor_ prefix because HOL constructors
// are global. The function record is a datatype with projections, and
// label, fundef, program, genv and env are type abbreviations. Maps,
// signatures, values, and Internal/External use the common theory.
// Section parameters ge, sp, e and m are explicit leading arguments.
// The RV64 port shares the word types and value operations with common.
// Control flow uses HOL equality for ident_eq, NIL for E0, and an explicit
// genv_to_senv for external calls. The HOL proof helpers are noted in
// cminor_determ.mbt.
// Section NATURALSEM (line 710) onward waits for the coinductive
// semantics and big-step soundness (see PLAN.md). This includes
// eval_funcall, exec_stmt and their induction schemes, evalinf_funcall,
// execinf_stmt, bigstep_program_terminates, bigstep_program_diverges and
// bigstep_semantics. It also includes outcome_state_match and the proofs
// is_call_cont_call_cont, call_cont_is_call_cont, eval_funcall_exec_stmt_steps,
// eval_funcall_steps, exec_stmt_steps, evalinf_funcall_forever and
// bigstep_semantics_sound.

///|
fn define_cminor_syntax() -> Unit raise {
  datatype(
    "cminor_constant",
    (
      #|enum Cminor_constant {
      #|  Cminor_Ointconst(Word[32]);
      #|  Cminor_Ofloatconst(Word[64]);
      #|  Cminor_Osingleconst(Word[32]);
      #|  Cminor_Olongconst(Word[64]);
      #|  Cminor_Oaddrsymbol(Positive, Word[64]);
      #|  Cminor_Oaddrstack(Word[64])
      #|}
    ),
  )
  datatype(
    "cminor_unary_operation",
    (
      #|enum Cminor_unary_operation {
      #|  Cminor_Ocast8unsigned;
      #|  Cminor_Ocast8signed;
      #|  Cminor_Ocast16unsigned;
      #|  Cminor_Ocast16signed;
      #|  Cminor_Onegint;
      #|  Cminor_Onotint;
      #|  Cminor_Onegf;
      #|  Cminor_Oabsf;
      #|  Cminor_Onegfs;
      #|  Cminor_Oabsfs;
      #|  Cminor_Osingleoffloat;
      #|  Cminor_Ofloatofsingle;
      #|  Cminor_Ointoffloat;
      #|  Cminor_Ointuoffloat;
      #|  Cminor_Ofloatofint;
      #|  Cminor_Ofloatofintu;
      #|  Cminor_Ointofsingle;
      #|  Cminor_Ointuofsingle;
      #|  Cminor_Osingleofint;
      #|  Cminor_Osingleofintu;
      #|  Cminor_Onegl;
      #|  Cminor_Onotl;
      #|  Cminor_Ointoflong;
      #|  Cminor_Olongofint;
      #|  Cminor_Olongofintu;
      #|  Cminor_Olongoffloat;
      #|  Cminor_Olonguoffloat;
      #|  Cminor_Ofloatoflong;
      #|  Cminor_Ofloatoflongu;
      #|  Cminor_Olongofsingle;
      #|  Cminor_Olonguofsingle;
      #|  Cminor_Osingleoflong;
      #|  Cminor_Osingleoflongu
      #|}
    ),
  )
  datatype(
    "cminor_binary_operation",
    (
      #|enum Cminor_binary_operation {
      #|  Cminor_Oadd;
      #|  Cminor_Osub;
      #|  Cminor_Omul;
      #|  Cminor_Odiv;
      #|  Cminor_Odivu;
      #|  Cminor_Omod;
      #|  Cminor_Omodu;
      #|  Cminor_Oand;
      #|  Cminor_Oor;
      #|  Cminor_Oxor;
      #|  Cminor_Oshl;
      #|  Cminor_Oshr;
      #|  Cminor_Oshru;
      #|  Cminor_Oaddf;
      #|  Cminor_Osubf;
      #|  Cminor_Omulf;
      #|  Cminor_Odivf;
      #|  Cminor_Oaddfs;
      #|  Cminor_Osubfs;
      #|  Cminor_Omulfs;
      #|  Cminor_Odivfs;
      #|  Cminor_Oaddl;
      #|  Cminor_Osubl;
      #|  Cminor_Omull;
      #|  Cminor_Odivl;
      #|  Cminor_Odivlu;
      #|  Cminor_Omodl;
      #|  Cminor_Omodlu;
      #|  Cminor_Oandl;
      #|  Cminor_Oorl;
      #|  Cminor_Oxorl;
      #|  Cminor_Oshll;
      #|  Cminor_Oshrl;
      #|  Cminor_Oshrlu;
      #|  Cminor_Ocmp(Comparison);
      #|  Cminor_Ocmpu(Comparison);
      #|  Cminor_Ocmpf(Comparison);
      #|  Cminor_Ocmpfs(Comparison);
      #|  Cminor_Ocmpl(Comparison);
      #|  Cminor_Ocmplu(Comparison)
      #|}
    ),
  )
  datatype(
    "cminor_expr",
    (
      #|enum Cminor_expr {
      #|  Cminor_Evar(Positive);
      #|  Cminor_Econst(Cminor_constant);
      #|  Cminor_Eunop(Cminor_unary_operation, Cminor_expr);
      #|  Cminor_Ebinop(Cminor_binary_operation, Cminor_expr, Cminor_expr);
      #|  Cminor_Eload(Memory_chunk, Cminor_expr)
      #|}
    ),
  )
  type_alias("cminor_label", "Positive")
  datatype(
    "cminor_stmt",
    (
      #|enum Cminor_stmt {
      #|  Cminor_Sskip;
      #|  Cminor_Sassign(Positive, Cminor_expr);
      #|  Cminor_Sstore(Memory_chunk, Cminor_expr, Cminor_expr);
      #|  Cminor_Scall(Option[Positive], Signature, Cminor_expr, List[Cminor_expr]);
      #|  Cminor_Stailcall(Signature, Cminor_expr, List[Cminor_expr]);
      #|  Cminor_Sbuiltin(Option[Positive], External_function, List[Cminor_expr]);
      #|  Cminor_Sseq(Cminor_stmt, Cminor_stmt);
      #|  Cminor_Sifthenelse(Cminor_expr, Cminor_stmt, Cminor_stmt);
      #|  Cminor_Sloop(Cminor_stmt);
      #|  Cminor_Sblock(Cminor_stmt);
      #|  Cminor_Sexit(Num);
      #|  Cminor_Sswitch(Bool, Cminor_expr, Switch_table, Num);
      #|  Cminor_Sreturn(Option[Cminor_expr]);
      #|  Cminor_Slabel(Cminor_label, Cminor_stmt);
      #|  Cminor_Sgoto(Cminor_label)
      #|}
    ),
  )
  datatype(
    "cminor_function",
    "enum Cminor_function { Cminor_Mkfunction(Signature, List[Positive], List[Positive], Int, Cminor_stmt) }",
  )
  for (name, value) in [
    ("cminor_fn_sig", "sg"),
    ("cminor_fn_params", "params"),
    ("cminor_fn_vars", "vars"),
    ("cminor_fn_stackspace", "sz"),
    ("cminor_fn_body", "body"),
  ] {
    def(name, "\{name}(Cminor_Mkfunction(sg, params, vars, sz, body)) == \{value}")
  }
  type_alias("cminor_fundef", "Fundef[Cminor_function]")
  type_alias("cminor_program", "Program[Cminor_fundef, Unit]")
  def(
    "cminor_funsig",
    "(cminor_funsig : (Cminor_fundef) -> Signature)(Internal(f)) == cminor_fn_sig(f) && cminor_funsig(External(ef)) == ef_sig(ef)",
  )
}

///|
fn define_cminor_states() -> Unit raise {
  type_alias("cminor_genv", "Genv[Cminor_fundef, Unit]")
  type_alias("cminor_env", "Ptree_tree[Val]")
  def(
    "cminor_set_params",
    (
      #|(cminor_set_params : (List[Val], List[Positive]) -> Cminor_env)(vl, NIL) == ptree_empty &&
      #|cminor_set_params(vl, CONS(i, il)) == (match vl {
      #|  NIL => ptree_set(i, Vundef, cminor_set_params(NIL, il));
      #|  CONS(v, rest) => ptree_set(i, v, cminor_set_params(rest, il))
      #|})
    ),
  )
  def(
    "cminor_set_locals",
    (
      #|(cminor_set_locals : (List[Positive], Cminor_env) -> Cminor_env)(NIL, e) == e &&
      #|cminor_set_locals(CONS(i, il), e) == ptree_set(i, Vundef, cminor_set_locals(il, e))
    ),
  )
  def(
    "cminor_set_optvar",
    (
      #|(cminor_set_optvar : (Option[Positive], Val, Cminor_env) -> Cminor_env)(NONE, v, e) == e &&
      #|cminor_set_optvar(SOME(id), v, e) == ptree_set(id, v, e)
    ),
  )
  datatype(
    "cminor_cont",
    (
      #|enum Cminor_cont {
      #|  Cminor_Kstop;
      #|  Cminor_Kseq(Cminor_stmt, Cminor_cont);
      #|  Cminor_Kblock(Cminor_cont);
      #|  Cminor_Kcall(Option[Positive], Cminor_function, Val, Cminor_env, Cminor_cont)
      #|}
    ),
  )
  datatype(
    "cminor_state",
    (
      #|enum Cminor_state {
      #|  Cminor_State(Cminor_function, Cminor_stmt, Cminor_cont, Val, Cminor_env, Mem);
      #|  Cminor_Callstate(Cminor_fundef, List[Val], Cminor_cont, Mem);
      #|  Cminor_Returnstate(Val, Cminor_cont, Mem)
      #|}
    ),
  )
}

///|
fn define_cminor_evaluation() -> Unit raise {
  def(
    "cminor_eval_constant",
    (
      #|∀ ge : Cminor_genv, ∀ sp : Val, ∀ cst : Cminor_constant,
      #|cminor_eval_constant(ge, sp, cst) == (match cst {
      #|  Cminor_Ointconst(n) => SOME(Vint(n));
      #|  Cminor_Ofloatconst(n) => SOME(Vfloat(n));
      #|  Cminor_Osingleconst(n) => SOME(Vsingle(n));
      #|  Cminor_Olongconst(n) => SOME(Vlong(n));
      #|  Cminor_Oaddrsymbol(s, ofs) => SOME(genv_symbol_address(ge, s, ofs));
      #|  Cminor_Oaddrstack(ofs) => SOME(val_offset_ptr(sp, ofs))
      #|})
    ),
  )
  def(
    "cminor_eval_unop",
    (
      #|∀ op : Cminor_unary_operation, ∀ arg : Val,
      #|cminor_eval_unop(op, arg) == (match op {
      #|  Cminor_Ocast8unsigned => SOME(val_zero_ext(int_of_num(8), arg));
      #|  Cminor_Ocast8signed => SOME(val_sign_ext(int_of_num(8), arg));
      #|  Cminor_Ocast16unsigned => SOME(val_zero_ext(int_of_num(16), arg));
      #|  Cminor_Ocast16signed => SOME(val_sign_ext(int_of_num(16), arg));
      #|  Cminor_Onegint => SOME(val_negint(arg));
      #|  Cminor_Onotint => SOME(val_notint(arg));
      #|  Cminor_Onegf => SOME(val_negf(arg));
      #|  Cminor_Oabsf => SOME(val_absf(arg));
      #|  Cminor_Onegfs => SOME(val_negfs(arg));
      #|  Cminor_Oabsfs => SOME(val_absfs(arg));
      #|  Cminor_Osingleoffloat => SOME(val_singleoffloat(arg));
      #|  Cminor_Ofloatofsingle => SOME(val_floatofsingle(arg));
      #|  Cminor_Ointoffloat => val_intoffloat(arg);
      #|  Cminor_Ointuoffloat => val_intuoffloat(arg);
      #|  Cminor_Ofloatofint => val_floatofint(arg);
      #|  Cminor_Ofloatofintu => val_floatofintu(arg);
      #|  Cminor_Ointofsingle => val_intofsingle(arg);
      #|  Cminor_Ointuofsingle => val_intuofsingle(arg);
      #|  Cminor_Osingleofint => val_singleofint(arg);
      #|  Cminor_Osingleofintu => val_singleofintu(arg);
      #|  Cminor_Onegl => SOME(val_negl(arg));
      #|  Cminor_Onotl => SOME(val_notl(arg));
      #|  Cminor_Ointoflong => SOME(val_loword(arg));
      #|  Cminor_Olongofint => SOME(val_longofint(arg));
      #|  Cminor_Olongofintu => SOME(val_longofintu(arg));
      #|  Cminor_Olongoffloat => val_longoffloat(arg);
      #|  Cminor_Olonguoffloat => val_longuoffloat(arg);
      #|  Cminor_Ofloatoflong => val_floatoflong(arg);
      #|  Cminor_Ofloatoflongu => val_floatoflongu(arg);
      #|  Cminor_Olongofsingle => val_longofsingle(arg);
      #|  Cminor_Olonguofsingle => val_longuofsingle(arg);
      #|  Cminor_Osingleoflong => val_singleoflong(arg);
      #|  Cminor_Osingleoflongu => val_singleoflongu(arg)
      #|})
    ),
  )
  def(
    "cminor_eval_binop",
    (
      #|∀ op : Cminor_binary_operation, ∀ arg1 : Val, ∀ arg2 : Val, ∀ m : Mem,
      #|cminor_eval_binop(op, arg1, arg2, m) == (match op {
      #|  Cminor_Oadd => SOME(val_add(arg1, arg2));
      #|  Cminor_Osub => SOME(val_sub(arg1, arg2));
      #|  Cminor_Omul => SOME(val_mul(arg1, arg2));
      #|  Cminor_Odiv => val_divs(arg1, arg2);
      #|  Cminor_Odivu => val_divu(arg1, arg2);
      #|  Cminor_Omod => val_mods(arg1, arg2);
      #|  Cminor_Omodu => val_modu(arg1, arg2);
      #|  Cminor_Oand => SOME(val_and(arg1, arg2));
      #|  Cminor_Oor => SOME(val_or(arg1, arg2));
      #|  Cminor_Oxor => SOME(val_xor(arg1, arg2));
      #|  Cminor_Oshl => SOME(val_shl(arg1, arg2));
      #|  Cminor_Oshr => SOME(val_shr(arg1, arg2));
      #|  Cminor_Oshru => SOME(val_shru(arg1, arg2));
      #|  Cminor_Oaddf => SOME(val_addf(arg1, arg2));
      #|  Cminor_Osubf => SOME(val_subf(arg1, arg2));
      #|  Cminor_Omulf => SOME(val_mulf(arg1, arg2));
      #|  Cminor_Odivf => SOME(val_divf(arg1, arg2));
      #|  Cminor_Oaddfs => SOME(val_addfs(arg1, arg2));
      #|  Cminor_Osubfs => SOME(val_subfs(arg1, arg2));
      #|  Cminor_Omulfs => SOME(val_mulfs(arg1, arg2));
      #|  Cminor_Odivfs => SOME(val_divfs(arg1, arg2));
      #|  Cminor_Oaddl => SOME(val_addl(arg1, arg2));
      #|  Cminor_Osubl => SOME(val_subl(arg1, arg2));
      #|  Cminor_Omull => SOME(val_mull(arg1, arg2));
      #|  Cminor_Odivl => val_divls(arg1, arg2);
      #|  Cminor_Odivlu => val_divlu(arg1, arg2);
      #|  Cminor_Omodl => val_modls(arg1, arg2);
      #|  Cminor_Omodlu => val_modlu(arg1, arg2);
      #|  Cminor_Oandl => SOME(val_andl(arg1, arg2));
      #|  Cminor_Oorl => SOME(val_orl(arg1, arg2));
      #|  Cminor_Oxorl => SOME(val_xorl(arg1, arg2));
      #|  Cminor_Oshll => SOME(val_shll(arg1, arg2));
      #|  Cminor_Oshrl => SOME(val_shrl(arg1, arg2));
      #|  Cminor_Oshrlu => SOME(val_shrlu(arg1, arg2));
      #|  Cminor_Ocmp(c) => SOME(val_cmp(c, arg1, arg2));
      #|  Cminor_Ocmpu(c) => SOME(val_cmpu(mem_valid_pointer(m), c, arg1, arg2));
      #|  Cminor_Ocmpf(c) => SOME(val_cmpf(c, arg1, arg2));
      #|  Cminor_Ocmpfs(c) => SOME(val_cmpfs(c, arg1, arg2));
      #|  Cminor_Ocmpl(c) => val_cmpl(c, arg1, arg2);
      #|  Cminor_Ocmplu(c) => val_cmplu(mem_valid_pointer(m), c, arg1, arg2)
      #|})
    ),
  )
  let env = "∀ ge : Cminor_genv, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, "
  let eval = "cminor_eval_expr(ge, sp, e, m, "
  let list = "cminor_eval_exprlist(ge, sp, e, m, "
  relation("cminor_eval_expr", "(Cminor_genv, Val, Cminor_env, Mem, Cminor_expr, Val) -> Bool", [
    // eval_Evar
    "\{env}∀ id : Positive, ∀ v : Val, ptree_get(id, e) == SOME(v) → \{eval}Cminor_Evar(id), v)",
    // eval_Econst
    "\{env}∀ cst : Cminor_constant, ∀ v : Val, cminor_eval_constant(ge, sp, cst) == SOME(v) → \{eval}Cminor_Econst(cst), v)",
    // eval_Eunop
    "\{env}∀ op : Cminor_unary_operation, ∀ a : Cminor_expr, ∀ v1 : Val, ∀ v : Val, \{eval}a, v1) && cminor_eval_unop(op, v1) == SOME(v) → \{eval}Cminor_Eunop(op, a), v)",
    // eval_Ebinop
    "\{env}∀ op : Cminor_binary_operation, ∀ a1 : Cminor_expr, ∀ a2 : Cminor_expr, ∀ v1 : Val, ∀ v2 : Val, ∀ v : Val, \{eval}a1, v1) && \{eval}a2, v2) && cminor_eval_binop(op, v1, v2, m) == SOME(v) → \{eval}Cminor_Ebinop(op, a1, a2), v)",
    // eval_Eload
    "\{env}∀ chunk : Memory_chunk, ∀ addr : Cminor_expr, ∀ vaddr : Val, ∀ v : Val, \{eval}addr, vaddr) && mem_loadv(chunk, m, vaddr) == SOME(v) → \{eval}Cminor_Eload(chunk, addr), v)",
  ])
  relation("cminor_eval_exprlist", "(Cminor_genv, Val, Cminor_env, Mem, List[Cminor_expr], List[Val]) -> Bool", [
    // eval_Enil
    "\{env}\{list}NIL, NIL)",
    // eval_Econs
    "\{env}∀ a : Cminor_expr, ∀ al : List[Cminor_expr], ∀ v : Val, ∀ vl : List[Val], \{eval}a, v) && \{list}al, vl) → \{list}CONS(a, al), CONS(v, vl))",
  ])
}

///|
fn define_cminor_control() -> Unit raise {
  def(
    "cminor_call_cont",
    (
      #|cminor_call_cont(Cminor_Kstop) == Cminor_Kstop &&
      #|cminor_call_cont(Cminor_Kseq(s, k)) == cminor_call_cont(k) &&
      #|cminor_call_cont(Cminor_Kblock(k)) == cminor_call_cont(k) &&
      #|cminor_call_cont(Cminor_Kcall(optid, f, sp, e, k)) == Cminor_Kcall(optid, f, sp, e, k)
    ),
  )
  def(
    "cminor_is_call_cont",
    (
      #|∀ k : Cminor_cont, cminor_is_call_cont(k) == (match k {
      #|  Cminor_Kstop => true;
      #|  Cminor_Kcall(optid, f, sp, e, k') => true;
      #|  other => false
      #|})
    ),
  )
  def(
    "cminor_find_label",
    (
      #|(cminor_find_label : (Cminor_label, Cminor_stmt, Cminor_cont) -> Option[(Cminor_stmt, Cminor_cont)])
      #|  (lbl, Cminor_Sseq(s1, s2), k) ==
      #|  (match cminor_find_label(lbl, s1, Cminor_Kseq(s2, k)) {
      #|    SOME(sk) => SOME(sk); NONE => cminor_find_label(lbl, s2, k)
      #|  }) &&
      #|cminor_find_label(lbl, Cminor_Sifthenelse(a, s1, s2), k) ==
      #|  (match cminor_find_label(lbl, s1, k) {
      #|    SOME(sk) => SOME(sk); NONE => cminor_find_label(lbl, s2, k)
      #|  }) &&
      #|cminor_find_label(lbl, Cminor_Sloop(s), k) ==
      #|  cminor_find_label(lbl, s, Cminor_Kseq(Cminor_Sloop(s), k)) &&
      #|cminor_find_label(lbl, Cminor_Sblock(s), k) == cminor_find_label(lbl, s, Cminor_Kblock(k)) &&
      #|cminor_find_label(lbl, Cminor_Slabel(lbl', s), k) ==
      #|  (if lbl == lbl' { SOME((s, k)) } else { cminor_find_label(lbl, s, k) }) &&
      #|cminor_find_label(lbl, Cminor_Sskip, k) == NONE &&
      #|cminor_find_label(lbl, Cminor_Sassign(id, a), k) == NONE &&
      #|cminor_find_label(lbl, Cminor_Sstore(chunk, addr, a), k) == NONE &&
      #|cminor_find_label(lbl, Cminor_Scall(optid, sg, a, args), k) == NONE &&
      #|cminor_find_label(lbl, Cminor_Stailcall(sg, a, args), k) == NONE &&
      #|cminor_find_label(lbl, Cminor_Sbuiltin(optid, ef, args), k) == NONE &&
      #|cminor_find_label(lbl, Cminor_Sexit(n), k) == NONE &&
      #|cminor_find_label(lbl, Cminor_Sswitch(islong, a, cases, dfl), k) == NONE &&
      #|cminor_find_label(lbl, Cminor_Sreturn(opt), k) == NONE &&
      #|cminor_find_label(lbl, Cminor_Sgoto(id), k) == NONE
    ),
  )
}

///|
fn define_cminor_outcome() -> Unit raise {
  datatype(
    "cminor_outcome",
    (
      #|enum Cminor_outcome {
      #|  Cminor_Out_normal;
      #|  Cminor_Out_exit(Num);
      #|  Cminor_Out_return(Option[Val]);
      #|  Cminor_Out_tailcall_return(Val)
      #|}
    ),
  )
  def(
    "cminor_outcome_block",
    (
      #|∀ out : Cminor_outcome, cminor_outcome_block(out) == (match out {
      #|  Cminor_Out_exit(0) => Cminor_Out_normal;
      #|  Cminor_Out_exit(SUC(n)) => Cminor_Out_exit(n);
      #|  other => other
      #|})
    ),
  )
  def(
    "cminor_outcome_result_value",
    (
      #|∀ out : Cminor_outcome, ∀ vres : Val, cminor_outcome_result_value(out, vres) == (match out {
      #|  Cminor_Out_normal => vres == Vundef;
      #|  Cminor_Out_return(NONE) => vres == Vundef;
      #|  Cminor_Out_return(SOME(v)) => vres == v;
      #|  Cminor_Out_tailcall_return(v) => vres == v;
      #|  Cminor_Out_exit(n) => false
      #|})
    ),
  )
  def(
    "cminor_outcome_free_mem",
    (
      #|∀ out : Cminor_outcome, ∀ m : Mem, ∀ sp : Positive, ∀ sz : Int, ∀ m' : Mem,
      #|cminor_outcome_free_mem(out, m, sp, sz, m') == (match out {
      #|  Cminor_Out_tailcall_return(v) => m' == m;
      #|  other => mem_free(m, sp, int_of_num(0), sz) == SOME(m')
      #|})
    ),
  )
}

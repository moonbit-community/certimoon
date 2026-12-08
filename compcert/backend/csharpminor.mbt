// CompCert's cfrontend/Csharpminor.v (v3.18), by Xavier Leroy, INRIA
// Paris-Rocquencourt. Copyright INRIA. Distributed under the INRIA
// Non-Commercial License Agreement. See LICENSE.
//
// Every Csharpminor constructor has the Csharpminor_ prefix because HOL
// constructors are global. The function record is a datatype with
// projections. label, fundef, program, genv, env and temp_env are type
// abbreviations. Csharpminor reuses Cminor_unary_operation,
// Cminor_binary_operation, cminor_eval_unop and cminor_eval_binop for
// Coq's aliases, and cminor_set_optvar for builtin and call results.
// Section parameters ge, e, le and m are explicit leading arguments.
// Switch keys and labels use HOL equality. External calls use an explicit
// genv_to_senv, and NIL represents E0.
// Coq proves no lemmas, receptiveness or determinacy in this file.

///|
fn define_csharpminor_syntax() -> Unit raise {
  datatype(
    "csharpminor_constant",
    (
      #|enum Csharpminor_constant {
      #|  Csharpminor_Ointconst(Word[32]);
      #|  Csharpminor_Ofloatconst(Word[64]);
      #|  Csharpminor_Osingleconst(Word[32]);
      #|  Csharpminor_Olongconst(Word[64])
      #|}
    ),
  )
  datatype(
    "csharpminor_expr",
    (
      #|enum Csharpminor_expr {
      #|  Csharpminor_Evar(Positive);
      #|  Csharpminor_Eaddrof(Positive);
      #|  Csharpminor_Econst(Csharpminor_constant);
      #|  Csharpminor_Eunop(Cminor_unary_operation, Csharpminor_expr);
      #|  Csharpminor_Ebinop(Cminor_binary_operation, Csharpminor_expr, Csharpminor_expr);
      #|  Csharpminor_Eload(Memory_chunk, Csharpminor_expr)
      #|}
    ),
  )
  @preterm.new_type_abbrev("csharpminor_label", @term_syntax.parse_type("Positive"))
  datatype(
    "csharpminor_stmt",
    (
      #|enum Csharpminor_stmt {
      #|  Csharpminor_Sskip;
      #|  Csharpminor_Sset(Positive, Csharpminor_expr);
      #|  Csharpminor_Sstore(Memory_chunk, Csharpminor_expr, Csharpminor_expr);
      #|  Csharpminor_Scall(Option[Positive], Signature, Csharpminor_expr, List[Csharpminor_expr]);
      #|  Csharpminor_Sbuiltin(Option[Positive], External_function, List[Csharpminor_expr]);
      #|  Csharpminor_Sseq(Csharpminor_stmt, Csharpminor_stmt);
      #|  Csharpminor_Sifthenelse(Csharpminor_expr, Csharpminor_stmt, Csharpminor_stmt);
      #|  Csharpminor_Sloop(Csharpminor_stmt);
      #|  Csharpminor_Sblock(Csharpminor_stmt);
      #|  Csharpminor_Sexit(Num);
      #|  Csharpminor_Sswitch(Bool, Csharpminor_expr, Csharpminor_lbl_stmt);
      #|  Csharpminor_Sreturn(Option[Csharpminor_expr]);
      #|  Csharpminor_Slabel(Csharpminor_label, Csharpminor_stmt);
      #|  Csharpminor_Sgoto(Csharpminor_label)
      #|}
      #|enum Csharpminor_lbl_stmt {
      #|  Csharpminor_LSnil;
      #|  Csharpminor_LScons(Option[Int], Csharpminor_stmt, Csharpminor_lbl_stmt)
      #|}
    ),
  )
  datatype(
    "csharpminor_function",
    "enum Csharpminor_function { Csharpminor_Mkfunction(Signature, List[Positive], List[(Positive, Int)], List[Positive], Csharpminor_stmt) }",
  )
  for (name, field) in [
    ("csharpminor_fn_sig", "sg"),
    ("csharpminor_fn_params", "params"),
    ("csharpminor_fn_vars", "vars"),
    ("csharpminor_fn_temps", "temps"),
    ("csharpminor_fn_body", "body"),
  ] {
    def(name, "\{name}(Csharpminor_Mkfunction(sg, params, vars, temps, body)) == \{field}")
  }
  for (name, expansion) in [
    ("csharpminor_fundef", "Fundef[Csharpminor_function]"),
    ("csharpminor_program", "Program[Csharpminor_fundef, Unit]"),
    ("csharpminor_genv", "Genv[Csharpminor_fundef, Unit]"),
    ("csharpminor_env", "Ptree_tree[(Positive, Int)]"),
    ("csharpminor_temp_env", "Ptree_tree[Val]"),
  ] {
    @preterm.new_type_abbrev(name, @term_syntax.parse_type(expansion))
  }
  def(
    "csharpminor_funsig",
    "(csharpminor_funsig : (Csharpminor_fundef) -> Signature)(Internal(f)) == csharpminor_fn_sig(f) && csharpminor_funsig(External(ef)) == ef_sig(ef)",
  )
}

///|
fn define_csharpminor_states() -> Unit raise {
  def("csharpminor_empty_env", "(csharpminor_empty_env : Csharpminor_env) == ptree_empty")
  def(
    "csharpminor_empty_temp_env",
    "(csharpminor_empty_temp_env : Csharpminor_temp_env) == ptree_empty",
  )
  def(
    "csharpminor_create_undef_temps",
    (
      #|(csharpminor_create_undef_temps : (List[Positive]) -> Csharpminor_temp_env)(NIL) == ptree_empty &&
      #|csharpminor_create_undef_temps(CONS(id, temps)) ==
      #|  ptree_set(id, Vundef, csharpminor_create_undef_temps(temps))
    ),
  )
  def(
    "csharpminor_bind_parameters",
    (
      #|(csharpminor_bind_parameters : (List[Positive], List[Val], Csharpminor_temp_env) -> Option[Csharpminor_temp_env])
      #|  (NIL, args, le) == (match args { NIL => SOME(le); CONS(v, rest) => NONE }) &&
      #|csharpminor_bind_parameters(CONS(id, formals), args, le) == (match args {
      #|  NIL => NONE;
      #|  CONS(v, rest) => csharpminor_bind_parameters(formals, rest, ptree_set(id, v, le))
      #|})
    ),
  )
  datatype(
    "csharpminor_cont",
    (
      #|enum Csharpminor_cont {
      #|  Csharpminor_Kstop;
      #|  Csharpminor_Kseq(Csharpminor_stmt, Csharpminor_cont);
      #|  Csharpminor_Kblock(Csharpminor_cont);
      #|  Csharpminor_Kcall(Option[Positive], Csharpminor_function, Csharpminor_env, Csharpminor_temp_env, Csharpminor_cont)
      #|}
    ),
  )
  datatype(
    "csharpminor_state",
    (
      #|enum Csharpminor_state {
      #|  Csharpminor_State(Csharpminor_function, Csharpminor_stmt, Csharpminor_cont, Csharpminor_env, Csharpminor_temp_env, Mem);
      #|  Csharpminor_Callstate(Csharpminor_fundef, List[Val], Csharpminor_cont, Mem);
      #|  Csharpminor_Returnstate(Val, Csharpminor_cont, Mem)
      #|}
    ),
  )
}

///|
fn define_csharpminor_control() -> Unit raise {
  def(
    "csharpminor_call_cont",
    (
      #|csharpminor_call_cont(Csharpminor_Kstop) == Csharpminor_Kstop &&
      #|csharpminor_call_cont(Csharpminor_Kseq(s, k)) == csharpminor_call_cont(k) &&
      #|csharpminor_call_cont(Csharpminor_Kblock(k)) == csharpminor_call_cont(k) &&
      #|csharpminor_call_cont(Csharpminor_Kcall(optid, f, e, le, k)) == Csharpminor_Kcall(optid, f, e, le, k)
    ),
  )
  def(
    "csharpminor_is_call_cont",
    (
      #|∀ k : Csharpminor_cont, csharpminor_is_call_cont(k) == (match k {
      #|  Csharpminor_Kstop => true;
      #|  Csharpminor_Kcall(optid, f, e, le, k') => true;
      #|  other => false
      #|})
    ),
  )
  let recdef = @recursion.new_recursive_definition(thm("csharpminor_stmt_recursion"))
  for (name, statement) in [
    (
      "csharpminor_select_switch_default",
      (
        #|csharpminor_select_switch_default(Csharpminor_LSnil) == Csharpminor_LSnil &&
        #|csharpminor_select_switch_default(Csharpminor_LScons(c, s, sl)) == (match c {
        #|  NONE => Csharpminor_LScons(c, s, sl);
        #|  SOME(i) => csharpminor_select_switch_default(sl)
        #|})
      ),
    ),
    (
      "csharpminor_select_switch_case",
      (
        #|(csharpminor_select_switch_case : (Int, Csharpminor_lbl_stmt) -> Option[Csharpminor_lbl_stmt])
        #|  (n, Csharpminor_LSnil) == NONE &&
        #|csharpminor_select_switch_case(n, Csharpminor_LScons(c, s, sl)) == (match c {
        #|  NONE => csharpminor_select_switch_case(n, sl);
        #|  SOME(i) => if i == n { SOME(Csharpminor_LScons(c, s, sl)) } else { csharpminor_select_switch_case(n, sl) }
        #|})
      ),
    ),
    (
      "csharpminor_seq_of_lbl_stmt",
      (
        #|csharpminor_seq_of_lbl_stmt(Csharpminor_LSnil) == Csharpminor_Sskip &&
        #|csharpminor_seq_of_lbl_stmt(Csharpminor_LScons(c, s, sl)) == Csharpminor_Sseq(s, csharpminor_seq_of_lbl_stmt(sl))
      ),
    ),
  ] {
    let equations = recdef(@common.tm(statement)) catch {
      e => raise Failure("compcert/backend: defining " + name + ": " + e.to_string())
    }
    record(name, equations, "definition")
  }
  def(
    "csharpminor_select_switch",
    (
      #|∀ n : Int, ∀ sl : Csharpminor_lbl_stmt,
      #|csharpminor_select_switch(n, sl) == (match csharpminor_select_switch_case(n, sl) {
      #|  SOME(sl') => sl';
      #|  NONE => csharpminor_select_switch_default(sl)
      #|})
    ),
  )
  let stmt = (
    #|(csharpminor_find_label : (Csharpminor_label, Csharpminor_stmt, Csharpminor_cont) -> Option[(Csharpminor_stmt, Csharpminor_cont)])
    #|  (lbl, Csharpminor_Sseq(s1, s2), k) ==
    #|  (match csharpminor_find_label(lbl, s1, Csharpminor_Kseq(s2, k)) {
    #|    SOME(sk) => SOME(sk); NONE => csharpminor_find_label(lbl, s2, k)
    #|  }) &&
    #|csharpminor_find_label(lbl, Csharpminor_Sifthenelse(a, s1, s2), k) ==
    #|  (match csharpminor_find_label(lbl, s1, k) {
    #|    SOME(sk) => SOME(sk); NONE => csharpminor_find_label(lbl, s2, k)
    #|  }) &&
    #|csharpminor_find_label(lbl, Csharpminor_Sloop(s), k) ==
    #|  csharpminor_find_label(lbl, s, Csharpminor_Kseq(Csharpminor_Sloop(s), k)) &&
    #|csharpminor_find_label(lbl, Csharpminor_Sblock(s), k) == csharpminor_find_label(lbl, s, Csharpminor_Kblock(k)) &&
    #|csharpminor_find_label(lbl, Csharpminor_Sswitch(islong, a, sl), k) == csharpminor_find_label_ls(lbl, sl, k) &&
    #|csharpminor_find_label(lbl, Csharpminor_Slabel(lbl', s), k) ==
    #|  (if lbl == lbl' { SOME((s, k)) } else { csharpminor_find_label(lbl, s, k) }) &&
    #|csharpminor_find_label(lbl, Csharpminor_Sskip, k) == NONE &&
    #|csharpminor_find_label(lbl, Csharpminor_Sset(id, a), k) == NONE &&
    #|csharpminor_find_label(lbl, Csharpminor_Sstore(chunk, addr, a), k) == NONE &&
    #|csharpminor_find_label(lbl, Csharpminor_Scall(optid, sg, a, args), k) == NONE &&
    #|csharpminor_find_label(lbl, Csharpminor_Sbuiltin(optid, ef, args), k) == NONE &&
    #|csharpminor_find_label(lbl, Csharpminor_Sexit(n), k) == NONE &&
    #|csharpminor_find_label(lbl, Csharpminor_Sreturn(opt), k) == NONE &&
    #|csharpminor_find_label(lbl, Csharpminor_Sgoto(id), k) == NONE
  )
  let labels = (
    #|(csharpminor_find_label_ls : (Csharpminor_label, Csharpminor_lbl_stmt, Csharpminor_cont) -> Option[(Csharpminor_stmt, Csharpminor_cont)])
    #|  (lbl, Csharpminor_LSnil, k) == NONE &&
    #|csharpminor_find_label_ls(lbl, Csharpminor_LScons(c, s, sl), k) ==
    #|  (match csharpminor_find_label(lbl, s, Csharpminor_Kseq(csharpminor_seq_of_lbl_stmt(sl), k)) {
    #|    SOME(sk) => SOME(sk); NONE => csharpminor_find_label_ls(lbl, sl, k)
    #|  })
  )
  let equations = recdef(@common.tm(stmt + " && " + labels)) catch {
    e => raise Failure("compcert/backend: defining Csharpminor label lookup: " + e.to_string())
  }
  record_cminorsel_clauses(equations, [
    ("csharpminor_find_label", 14),
    ("csharpminor_find_label_ls", 2),
  ], "definition")
}

///|
fn define_csharpminor_variables() -> Unit raise {
  relation("csharpminor_alloc_variables", "(Csharpminor_env, Mem, List[(Positive, Int)], Csharpminor_env, Mem) -> Bool", [
    // alloc_variables_nil
    "∀ e : Csharpminor_env, ∀ m : Mem, csharpminor_alloc_variables(e, m, NIL, e, m)",
    // alloc_variables_cons
    (
      #|∀ e : Csharpminor_env, ∀ m : Mem, ∀ id : Positive, ∀ sz : Int, ∀ vars : List[(Positive, Int)],
      #|∀ m1 : Mem, ∀ b1 : Positive, ∀ m2 : Mem, ∀ e2 : Csharpminor_env,
      #|mem_alloc(m, int_of_num(0), sz) == (m1, b1) &&
      #|csharpminor_alloc_variables(ptree_set(id, (b1, sz), e), m1, vars, e2, m2) →
      #|csharpminor_alloc_variables(e, m, CONS((id, sz), vars), e2, m2)
    ),
  ])
  def(
    "csharpminor_block_of_binding",
    "∀ binding : (Positive, (Positive, Int)), csharpminor_block_of_binding(binding) == (match binding { (id, (b, sz)) => ((b, int_of_num(0)), sz) })",
  )
  def(
    "csharpminor_blocks_of_env",
    "∀ e : Csharpminor_env, csharpminor_blocks_of_env(e) == MAP(csharpminor_block_of_binding, ptree_elements(e))",
  )
}

///|
fn define_csharpminor_evaluation() -> Unit raise {
  def(
    "csharpminor_eval_constant",
    (
      #|∀ cst : Csharpminor_constant, csharpminor_eval_constant(cst) == (match cst {
      #|  Csharpminor_Ointconst(n) => SOME(Vint(n));
      #|  Csharpminor_Ofloatconst(n) => SOME(Vfloat(n));
      #|  Csharpminor_Osingleconst(n) => SOME(Vsingle(n));
      #|  Csharpminor_Olongconst(n) => SOME(Vlong(n))
      #|})
    ),
  )
  relation("csharpminor_eval_var_addr", "(Csharpminor_genv, Csharpminor_env, Positive, Positive) -> Bool", [
    // eval_var_addr_local
    (
      #|∀ ge : Csharpminor_genv, ∀ e : Csharpminor_env, ∀ id : Positive, ∀ b : Positive, ∀ sz : Int,
      #|ptree_get(id, e) == SOME((b, sz)) → csharpminor_eval_var_addr(ge, e, id, b)
    ),
    // eval_var_addr_global
    (
      #|∀ ge : Csharpminor_genv, ∀ e : Csharpminor_env, ∀ id : Positive, ∀ b : Positive,
      #|ptree_get(id, e) == NONE && genv_find_symbol(ge, id) == SOME(b) → csharpminor_eval_var_addr(ge, e, id, b)
    ),
  ])
  let env = "∀ ge : Csharpminor_genv, ∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ m : Mem, "
  let eval = "csharpminor_eval_expr(ge, e, le, m, "
  let list = "csharpminor_eval_exprlist(ge, e, le, m, "
  relation("csharpminor_eval_expr", "(Csharpminor_genv, Csharpminor_env, Csharpminor_temp_env, Mem, Csharpminor_expr, Val) -> Bool", [
    // eval_Evar
    "\{env}∀ id : Positive, ∀ v : Val, ptree_get(id, le) == SOME(v) → \{eval}Csharpminor_Evar(id), v)",
    // eval_Eaddrof
    "\{env}∀ id : Positive, ∀ b : Positive, csharpminor_eval_var_addr(ge, e, id, b) → \{eval}Csharpminor_Eaddrof(id), Vptr(b, integers_zero))",
    // eval_Econst
    "\{env}∀ cst : Csharpminor_constant, ∀ v : Val, csharpminor_eval_constant(cst) == SOME(v) → \{eval}Csharpminor_Econst(cst), v)",
    // eval_Eunop
    "\{env}∀ op : Cminor_unary_operation, ∀ a1 : Csharpminor_expr, ∀ v1 : Val, ∀ v : Val, \{eval}a1, v1) && cminor_eval_unop(op, v1) == SOME(v) → \{eval}Csharpminor_Eunop(op, a1), v)",
    // eval_Ebinop
    "\{env}∀ op : Cminor_binary_operation, ∀ a1 : Csharpminor_expr, ∀ a2 : Csharpminor_expr, ∀ v1 : Val, ∀ v2 : Val, ∀ v : Val, \{eval}a1, v1) && \{eval}a2, v2) && cminor_eval_binop(op, v1, v2, m) == SOME(v) → \{eval}Csharpminor_Ebinop(op, a1, a2), v)",
    // eval_Eload
    "\{env}∀ chunk : Memory_chunk, ∀ a : Csharpminor_expr, ∀ v1 : Val, ∀ v : Val, \{eval}a, v1) && mem_loadv(chunk, m, v1) == SOME(v) → \{eval}Csharpminor_Eload(chunk, a), v)",
  ])
  relation("csharpminor_eval_exprlist", "(Csharpminor_genv, Csharpminor_env, Csharpminor_temp_env, Mem, List[Csharpminor_expr], List[Val]) -> Bool", [
    // eval_Enil
    "\{env}\{list}NIL, NIL)",
    // eval_Econs
    "\{env}∀ a1 : Csharpminor_expr, ∀ al : List[Csharpminor_expr], ∀ v1 : Val, ∀ vl : List[Val], \{eval}a1, v1) && \{list}al, vl) → \{list}CONS(a1, al), CONS(v1, vl))",
  ])
}

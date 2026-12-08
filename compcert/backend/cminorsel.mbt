// CompCert's backend/CminorSel.v (v3.18), by Xavier Leroy, INRIA
// Paris-Rocquencourt. Copyright INRIA. Distributed under the INRIA
// Non-Commercial License Agreement. See LICENSE.
//
// Every CminorSel syntax, continuation and state constructor has the
// CminorSel_ prefix because HOL constructors are global. The function
// record is a datatype with projections. fundef, program, genv and
// letenv are type abbreviations. The call operand uses HOL's sum.
// Cminor supplies env, label, set_params, set_locals and set_optvar.
// Section parameters ge, sp, e and m are explicit leading arguments.
// De Bruijn lookup uses list_nth_z with the natural index embedded in Int
// for Coq's nth_error. External calls use an explicit genv_to_senv and
// NIL for E0. Label comparison uses HOL equality and find_label uses the
// statement recursor. Coq's scopes, notation
// and proof hints have no counterpart in these declarations.
//
// Waiting for Selection, the pass that uses these declarations:
// - eval_expr_ind3, eval_exprlist_ind3 and eval_condexpr_ind3 (the Scheme):
//   HOL already supplies their joint induction principle as
//   cminorsel_eval_expr_induct. The separate Coq schemes can be derived
//   from it when needed.
// - insert_lenv_lookup1, insert_lenv_lookup2, eval_lift_expr, eval_lift,
//   eval_lift_list, eval_app_exprlist, eval_bind_exprs_gen and eval_bind_exprs.
// - bind_exprs_rec (recursion by the measure length_exprlist) and bind_exprs.
//
// Coq proves no receptiveness or determinacy for CminorSel. There are no
// additional HOL lemmas.

///|
fn define_cminorsel_syntax() -> Unit raise {
  datatype(
    "cminorsel_expr",
    (
      #|enum Cminorsel_expr {
      #|  CminorSel_Evar(Positive);
      #|  CminorSel_Eop(Operation, Cminorsel_exprlist);
      #|  CminorSel_Eload(Memory_chunk, Addressing, Cminorsel_exprlist);
      #|  CminorSel_Econdition(Cminorsel_condexpr, Cminorsel_expr, Cminorsel_expr);
      #|  CminorSel_Elet(Cminorsel_expr, Cminorsel_expr);
      #|  CminorSel_Eletvar(Num);
      #|  CminorSel_Ebuiltin(External_function, Cminorsel_exprlist);
      #|  CminorSel_Eexternal(Positive, Signature, Cminorsel_exprlist)
      #|}
      #|enum Cminorsel_exprlist {
      #|  CminorSel_Enil;
      #|  CminorSel_Econs(Cminorsel_expr, Cminorsel_exprlist)
      #|}
      #|enum Cminorsel_condexpr {
      #|  CminorSel_CEcond(Condition, Cminorsel_exprlist);
      #|  CminorSel_CEcondition(Cminorsel_condexpr, Cminorsel_condexpr, Cminorsel_condexpr);
      #|  CminorSel_CElet(Cminorsel_expr, Cminorsel_condexpr)
      #|}
    ),
  )
  datatype(
    "cminorsel_exitexpr",
    (
      #|enum Cminorsel_exitexpr {
      #|  CminorSel_XEexit(Num);
      #|  CminorSel_XEjumptable(Cminorsel_expr, List[Num]);
      #|  CminorSel_XEcondition(Cminorsel_condexpr, Cminorsel_exitexpr, Cminorsel_exitexpr);
      #|  CminorSel_XElet(Cminorsel_expr, Cminorsel_exitexpr)
      #|}
    ),
  )
  datatype(
    "cminorsel_stmt",
    (
      #|enum Cminorsel_stmt {
      #|  CminorSel_Sskip;
      #|  CminorSel_Sassign(Positive, Cminorsel_expr);
      #|  CminorSel_Sstore(Memory_chunk, Addressing, Cminorsel_exprlist, Cminorsel_expr);
      #|  CminorSel_Scall(Option[Positive], Signature, Sum[Cminorsel_expr, Positive], Cminorsel_exprlist);
      #|  CminorSel_Stailcall(Signature, Sum[Cminorsel_expr, Positive], Cminorsel_exprlist);
      #|  CminorSel_Sbuiltin(Builtin_res[Positive], External_function, List[Builtin_arg[Cminorsel_expr]]);
      #|  CminorSel_Sseq(Cminorsel_stmt, Cminorsel_stmt);
      #|  CminorSel_Sifthenelse(Cminorsel_condexpr, Cminorsel_stmt, Cminorsel_stmt);
      #|  CminorSel_Sloop(Cminorsel_stmt);
      #|  CminorSel_Sblock(Cminorsel_stmt);
      #|  CminorSel_Sexit(Num);
      #|  CminorSel_Sswitch(Cminorsel_exitexpr);
      #|  CminorSel_Sreturn(Option[Cminorsel_expr]);
      #|  CminorSel_Slabel(Cminor_label, Cminorsel_stmt);
      #|  CminorSel_Sgoto(Cminor_label)
      #|}
    ),
  )
  datatype(
    "cminorsel_function",
    "enum Cminorsel_function { CminorSel_Mkfunction(Signature, List[Positive], List[Positive], Int, Cminorsel_stmt) }",
  )
  for (name, field) in [
    ("cminorsel_fn_sig", "sg"),
    ("cminorsel_fn_params", "params"),
    ("cminorsel_fn_vars", "vars"),
    ("cminorsel_fn_stackspace", "sz"),
    ("cminorsel_fn_body", "body"),
  ] {
    def(name, "\{name}(CminorSel_Mkfunction(sg, params, vars, sz, body)) == \{field}")
  }
  for (name, expansion) in [
    ("cminorsel_fundef", "Fundef[Cminorsel_function]"),
    ("cminorsel_program", "Program[Cminorsel_fundef, Unit]"),
    ("cminorsel_genv", "Genv[Cminorsel_fundef, Unit]"),
    ("cminorsel_letenv", "List[Val]"),
  ] {
    @preterm.new_type_abbrev(name, @term_syntax.parse_type(expansion))
  }
  def(
    "cminorsel_funsig",
    "(cminorsel_funsig : (Cminorsel_fundef) -> Signature)(Internal(f)) == cminorsel_fn_sig(f) && cminorsel_funsig(External(ef)) == ef_sig(ef)",
  )
}

///|
fn define_cminorsel_states() -> Unit raise {
  datatype(
    "cminorsel_cont",
    (
      #|enum Cminorsel_cont {
      #|  CminorSel_Kstop;
      #|  CminorSel_Kseq(Cminorsel_stmt, Cminorsel_cont);
      #|  CminorSel_Kblock(Cminorsel_cont);
      #|  CminorSel_Kcall(Option[Positive], Cminorsel_function, Val, Cminor_env, Cminorsel_cont)
      #|}
    ),
  )
  datatype(
    "cminorsel_state",
    (
      #|enum Cminorsel_state {
      #|  CminorSel_State(Cminorsel_function, Cminorsel_stmt, Cminorsel_cont, Val, Cminor_env, Mem);
      #|  CminorSel_Callstate(Cminorsel_fundef, List[Val], Cminorsel_cont, Mem);
      #|  CminorSel_Returnstate(Val, Cminorsel_cont, Mem)
      #|}
    ),
  )
}

///|
/// Register the clauses of a mutual definition under their individual names.
#callsite(autofill(loc))
fn record_cminorsel_clauses(
  combined : @kernel.Thm,
  groups : Array[(String, Int)],
  kind : String,
  loc~ : SourceLoc,
) -> Unit raise {
  let clauses = @bool.conjuncts_rule(combined).to_array()
  let mut offset = 0
  for (name, count) in groups {
    let end = offset + count
    let mut group = clauses[end - 1]
    for i = end - 2; i >= offset; i = i - 1 {
      group = @bool.conj(clauses[i], group)
    }
    record(name, group, kind, loc~)
    offset = end
  }
}

///|
fn define_cminorsel_mutual_evaluation() -> Unit raise {
  let context = "∀ ge : Cminorsel_genv, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, ∀ le : Cminorsel_letenv, "
  let eval = "cminorsel_eval_expr(ge, sp, e, m, "
  let args = "cminorsel_eval_exprlist(ge, sp, e, m, "
  let cond = "cminorsel_eval_condexpr(ge, sp, e, m, "
  let call = "external_call(ef, genv_to_senv(ge), vl, m, NIL, v, m)"
  let expr_rules = [
    // eval_Evar
    "\{context}∀ id : Positive, ∀ v : Val, ptree_get(id, e) == SOME(v) → \{eval}le, CminorSel_Evar(id), v)",
    // eval_Eop
    "\{context}∀ op : Operation, ∀ al : Cminorsel_exprlist, ∀ vl : List[Val], ∀ v : Val, \{args}le, al, vl) && eval_operation(ge, sp, op, vl, m) == SOME(v) → \{eval}le, CminorSel_Eop(op, al), v)",
    // eval_Eload
    (
      $|\{context}∀ chunk : Memory_chunk, ∀ addr : Addressing, ∀ al : Cminorsel_exprlist, ∀ vl : List[Val],
      $|∀ vaddr : Val, ∀ v : Val,
      $|\{args}le, al, vl) && eval_addressing(ge, sp, addr, vl) == SOME(vaddr) &&
      $|mem_loadv(chunk, m, vaddr) == SOME(v) → \{eval}le, CminorSel_Eload(chunk, addr, al), v)
    ),
    // eval_Econdition
    "\{context}∀ a : Cminorsel_condexpr, ∀ b : Cminorsel_expr, ∀ c : Cminorsel_expr, ∀ va : Bool, ∀ v : Val, \{cond}le, a, va) && \{eval}le, (if va { b } else { c }), v) → \{eval}le, CminorSel_Econdition(a, b, c), v)",
    // eval_Elet
    "\{context}∀ a : Cminorsel_expr, ∀ b : Cminorsel_expr, ∀ v1 : Val, ∀ v2 : Val, \{eval}le, a, v1) && \{eval}CONS(v1, le), b, v2) → \{eval}le, CminorSel_Elet(a, b), v2)",
    // eval_Eletvar
    "\{context}∀ n : Num, ∀ v : Val, list_nth_z(le, int_of_num(n)) == SOME(v) → \{eval}le, CminorSel_Eletvar(n), v)",
    // eval_Ebuiltin
    "\{context}∀ ef : External_function, ∀ al : Cminorsel_exprlist, ∀ vl : List[Val], ∀ v : Val, \{args}le, al, vl) && \{call} → \{eval}le, CminorSel_Ebuiltin(ef, al), v)",
    // eval_Eexternal
    (
      $|\{context}∀ id : Positive, ∀ sg : Signature, ∀ al : Cminorsel_exprlist, ∀ b : Positive,
      $|∀ ef : External_function, ∀ vl : List[Val], ∀ v : Val,
      $|genv_find_symbol(ge, id) == SOME(b) && genv_find_funct_ptr(ge, b) == SOME(External(ef)) &&
      $|ef_sig(ef) == sg && \{args}le, al, vl) && \{call} → \{eval}le, CminorSel_Eexternal(id, sg, al), v)
    ),
  ]
  let list_rules = [
    // eval_Enil
    "\{context}\{args}le, CminorSel_Enil, NIL)",
    // eval_Econs
    "\{context}∀ a1 : Cminorsel_expr, ∀ al : Cminorsel_exprlist, ∀ v1 : Val, ∀ vl : List[Val], \{eval}le, a1, v1) && \{args}le, al, vl) → \{args}le, CminorSel_Econs(a1, al), CONS(v1, vl))",
  ]
  let cond_rules = [
    // eval_CEcond
    "\{context}∀ c : Condition, ∀ al : Cminorsel_exprlist, ∀ vl : List[Val], ∀ vb : Bool, \{args}le, al, vl) && eval_condition(c, vl, m) == SOME(vb) → \{cond}le, CminorSel_CEcond(c, al), vb)",
    // eval_CEcondition
    "\{context}∀ a : Cminorsel_condexpr, ∀ b : Cminorsel_condexpr, ∀ c : Cminorsel_condexpr, ∀ va : Bool, ∀ v : Bool, \{cond}le, a, va) && \{cond}le, (if va { b } else { c }), v) → \{cond}le, CminorSel_CEcondition(a, b, c), v)",
    // eval_CElet
    "\{context}∀ a : Cminorsel_expr, ∀ b : Cminorsel_condexpr, ∀ v1 : Val, ∀ v2 : Bool, \{eval}le, a, v1) && \{cond}CONS(v1, le), b, v2) → \{cond}le, CminorSel_CElet(a, b), v2)",
  ]
  let clauses = expr_rules + list_rules + cond_rules
  let (rules, induction, cases) = @ind_defs.new_inductive_definition(
    @common.tm("(" + clauses.join(") && (") + ")"),
  ) catch {
    e => raise Failure("compcert/backend: defining CminorSel mutual evaluation: " + e.to_string())
  }
  record_cminorsel_clauses(rules, [
    ("cminorsel_eval_expr_rules", expr_rules.length()),
    ("cminorsel_eval_exprlist_rules", list_rules.length()),
    ("cminorsel_eval_condexpr_rules", cond_rules.length()),
  ], "relation")
  record("cminorsel_eval_expr_induct", induction, "relation", listed=false)
  record("cminorsel_eval_expr_cases", cases, "relation", listed=false)
}

///|
fn define_cminorsel_evaluation() -> Unit raise {
  define_cminorsel_mutual_evaluation()
  let context = "∀ ge : Cminorsel_genv, ∀ sp : Val, ∀ e : Cminor_env, ∀ m : Mem, "
  let env = "\{context}∀ le : Cminorsel_letenv, "
  let eval = "cminorsel_eval_expr(ge, sp, e, m, "
  let cond = "cminorsel_eval_condexpr(ge, sp, e, m, "
  let exit = "cminorsel_eval_exitexpr(ge, sp, e, m, "
  let eos = "cminorsel_eval_expr_or_symbol(ge, sp, e, m, "
  let ba = "cminorsel_eval_builtin_arg(ge, sp, e, m, "
  relation("cminorsel_eval_exitexpr", "(Cminorsel_genv, Val, Cminor_env, Mem, Cminorsel_letenv, Cminorsel_exitexpr, Num) -> Bool", [
    // eval_XEexit
    "\{env}∀ x : Num, \{exit}le, CminorSel_XEexit(x), x)",
    // eval_XEjumptable
    "\{env}∀ a : Cminorsel_expr, ∀ tbl : List[Num], ∀ n : Word[32], ∀ x : Num, \{eval}le, a, Vint(n)) && list_nth_z(tbl, integers_unsigned(n)) == SOME(x) → \{exit}le, CminorSel_XEjumptable(a, tbl), x)",
    // eval_XEcondition
    "\{env}∀ a : Cminorsel_condexpr, ∀ b : Cminorsel_exitexpr, ∀ c : Cminorsel_exitexpr, ∀ va : Bool, ∀ x : Num, \{cond}le, a, va) && \{exit}le, (if va { b } else { c }), x) → \{exit}le, CminorSel_XEcondition(a, b, c), x)",
    // eval_XElet
    "\{env}∀ a : Cminorsel_expr, ∀ b : Cminorsel_exitexpr, ∀ v : Val, ∀ x : Num, \{eval}le, a, v) && \{exit}CONS(v, le), b, x) → \{exit}le, CminorSel_XElet(a, b), x)",
  ])
  relation("cminorsel_eval_expr_or_symbol", "(Cminorsel_genv, Val, Cminor_env, Mem, Cminorsel_letenv, Sum[Cminorsel_expr, Positive], Val) -> Bool", [
    // eval_eos_e
    "\{env}∀ a : Cminorsel_expr, ∀ v : Val, \{eval}le, a, v) → \{eos}le, INL(a), v)",
    // eval_eos_s
    "\{env}∀ id : Positive, ∀ b : Positive, genv_find_symbol(ge, id) == SOME(b) → \{eos}le, INR(id), Vptr(b, integers_zero))",
  ])
  relation("cminorsel_eval_builtin_arg", "(Cminorsel_genv, Val, Cminor_env, Mem, Builtin_arg[Cminorsel_expr], Val) -> Bool", [
    // eval_BA
    "\{context}∀ a : Cminorsel_expr, ∀ v : Val, \{eval}NIL, a, v) → \{ba}BA(a), v)",
    // eval_BA_int, eval_BA_long, eval_BA_float, eval_BA_single
    "\{context}∀ n : Word[32], \{ba}BA_int(n), Vint(n))",
    "\{context}∀ n : Word[64], \{ba}BA_long(n), Vlong(n))",
    "\{context}∀ n : Word[64], \{ba}BA_float(n), Vfloat(n))",
    "\{context}∀ n : Word[32], \{ba}BA_single(n), Vsingle(n))",
    // eval_BA_loadstack
    "\{context}∀ chunk : Memory_chunk, ∀ ofs : Word[64], ∀ v : Val, mem_loadv(chunk, m, val_offset_ptr(sp, ofs)) == SOME(v) → \{ba}BA_loadstack(chunk, ofs), v)",
    // eval_BA_addrstack
    "\{context}∀ ofs : Word[64], \{ba}BA_addrstack(ofs), val_offset_ptr(sp, ofs))",
    // eval_BA_loadglobal
    "\{context}∀ chunk : Memory_chunk, ∀ id : Positive, ∀ ofs : Word[64], ∀ v : Val, mem_loadv(chunk, m, genv_symbol_address(ge, id, ofs)) == SOME(v) → \{ba}BA_loadglobal(chunk, id, ofs), v)",
    // eval_BA_addrglobal
    "\{context}∀ id : Positive, ∀ ofs : Word[64], \{ba}BA_addrglobal(id, ofs), genv_symbol_address(ge, id, ofs))",
    // eval_BA_splitlong
    "\{context}∀ a1 : Cminorsel_expr, ∀ a2 : Cminorsel_expr, ∀ v1 : Val, ∀ v2 : Val, \{eval}NIL, a1, v1) && \{eval}NIL, a2, v2) → \{ba}BA_splitlong(BA(a1), BA(a2)), val_longofwords(v1, v2))",
    // eval_BA_addptr
    "\{context}∀ a1 : Builtin_arg[Cminorsel_expr], ∀ v1 : Val, ∀ a2 : Builtin_arg[Cminorsel_expr], ∀ v2 : Val, \{ba}a1, v1) && \{ba}a2, v2) → \{ba}BA_addptr(a1, a2), (if archi_ptr64 { val_addl(v1, v2) } else { val_add(v1, v2) }))",
  ])
}

///|
fn define_cminorsel_control() -> Unit raise {
  def(
    "cminorsel_set_builtin_res",
    (
      #|∀ res : Builtin_res[Positive], ∀ v : Val, ∀ e : Cminor_env,
      #|cminorsel_set_builtin_res(res, v, e) == (match res {
      #|  BR(id) => ptree_set(id, v, e);
      #|  other => e
      #|})
    ),
  )
  def(
    "cminorsel_call_cont",
    (
      #|cminorsel_call_cont(CminorSel_Kstop) == CminorSel_Kstop &&
      #|cminorsel_call_cont(CminorSel_Kseq(s, k)) == cminorsel_call_cont(k) &&
      #|cminorsel_call_cont(CminorSel_Kblock(k)) == cminorsel_call_cont(k) &&
      #|cminorsel_call_cont(CminorSel_Kcall(optid, f, sp, e, k)) == CminorSel_Kcall(optid, f, sp, e, k)
    ),
  )
  def(
    "cminorsel_is_call_cont",
    (
      #|∀ k : Cminorsel_cont, cminorsel_is_call_cont(k) == (match k {
      #|  CminorSel_Kstop => true;
      #|  CminorSel_Kcall(optid, f, sp, e, k') => true;
      #|  other => false
      #|})
    ),
  )
  let find_label = @recursion.new_recursive_definition(thm("cminorsel_stmt_recursion"))(
    @common.tm(
      (
        #|(cminorsel_find_label : (Cminor_label, Cminorsel_stmt, Cminorsel_cont) -> Option[(Cminorsel_stmt, Cminorsel_cont)])
        #|  (lbl, CminorSel_Sseq(s1, s2), k) ==
        #|  (match cminorsel_find_label(lbl, s1, CminorSel_Kseq(s2, k)) {
        #|    SOME(sk) => SOME(sk); NONE => cminorsel_find_label(lbl, s2, k)
        #|  }) &&
        #|cminorsel_find_label(lbl, CminorSel_Sifthenelse(c, s1, s2), k) ==
        #|  (match cminorsel_find_label(lbl, s1, k) {
        #|    SOME(sk) => SOME(sk); NONE => cminorsel_find_label(lbl, s2, k)
        #|  }) &&
        #|cminorsel_find_label(lbl, CminorSel_Sloop(s), k) ==
        #|  cminorsel_find_label(lbl, s, CminorSel_Kseq(CminorSel_Sloop(s), k)) &&
        #|cminorsel_find_label(lbl, CminorSel_Sblock(s), k) == cminorsel_find_label(lbl, s, CminorSel_Kblock(k)) &&
        #|cminorsel_find_label(lbl, CminorSel_Slabel(lbl', s), k) ==
        #|  (if lbl == lbl' { SOME((s, k)) } else { cminorsel_find_label(lbl, s, k) }) &&
        #|cminorsel_find_label(lbl, CminorSel_Sskip, k) == NONE &&
        #|cminorsel_find_label(lbl, CminorSel_Sassign(id, a), k) == NONE &&
        #|cminorsel_find_label(lbl, CminorSel_Sstore(chunk, addr, al, a), k) == NONE &&
        #|cminorsel_find_label(lbl, CminorSel_Scall(optid, sg, target, args), k) == NONE &&
        #|cminorsel_find_label(lbl, CminorSel_Stailcall(sg, target, args), k) == NONE &&
        #|cminorsel_find_label(lbl, CminorSel_Sbuiltin(res, ef, builtin_args), k) == NONE &&
        #|cminorsel_find_label(lbl, CminorSel_Sexit(n), k) == NONE &&
        #|cminorsel_find_label(lbl, CminorSel_Sswitch(x), k) == NONE &&
        #|cminorsel_find_label(lbl, CminorSel_Sreturn(opt), k) == NONE &&
        #|cminorsel_find_label(lbl, CminorSel_Sgoto(id), k) == NONE
      ),
    ),
  ) catch {
    e => raise Failure("compcert/backend: defining cminorsel_find_label: " + e.to_string())
  }
  record("cminorsel_find_label", find_label, "definition")
}

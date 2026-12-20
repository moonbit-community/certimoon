// CompCert's cfrontend/Cminorgen.v (v3.18), by Xavier Leroy, INRIA
// Paris-Rocquencourt. Copyright INRIA. Distributed under the INRIA
// Non-Commercial License Agreement. See LICENSE.
//
// All of Cminorgen.v is ported. compilenv and exit_env are type
// abbreviations. The pass keeps Coq's
// error monad, including the overflow check against Ptrofs.max_unsigned
// on RV64. Stack allocation and the VarSort instance are in
// cminorgen_layout.mbt.

///|
fn define_cminorgen_expressions() -> Unit raise {
  @preterm.new_type_abbrev("cminorgen_compilenv", @term_syntax.parse_type("Ptree_tree[Int]"))
  def("cminorgen_var_addr",
    (
      #|∀ ce : Cminorgen_compilenv, ∀ id : Positive,
      #|cminorgen_var_addr(ce, id) == (match ptree_get(id, ce) {
      #|  SOME(ofs) => Cminor_Econst(Cminor_Oaddrstack(integers_repr(ofs)));
      #|  NONE => Cminor_Econst(Cminor_Oaddrsymbol(id, integers_zero))
      #|})
    ))
  def("cminorgen_transl_constant",
    (
      #|cminorgen_transl_constant(Csharpminor_Ointconst(i)) == Cminor_Ointconst(i) &&
      #|cminorgen_transl_constant(Csharpminor_Ofloatconst(f)) == Cminor_Ofloatconst(f) &&
      #|cminorgen_transl_constant(Csharpminor_Osingleconst(s)) == Cminor_Osingleconst(s) &&
      #|cminorgen_transl_constant(Csharpminor_Olongconst(l)) == Cminor_Olongconst(l)
    ))
  rec_def("cminorgen_transl_expr", thm("csharpminor_expr_recursion"),
    (
      #|(cminorgen_transl_expr : (Cminorgen_compilenv, Csharpminor_expr) -> Res[Cminor_expr])
      #|  (ce, Csharpminor_Evar(id)) == OK(Cminor_Evar(id)) &&
      #|cminorgen_transl_expr(ce, Csharpminor_Eaddrof(id)) == OK(cminorgen_var_addr(ce, id)) &&
      #|cminorgen_transl_expr(ce, Csharpminor_Econst(c)) == OK(Cminor_Econst(cminorgen_transl_constant(c))) &&
      #|cminorgen_transl_expr(ce, Csharpminor_Eunop(uop, a)) ==
      #|  bind(cminorgen_transl_expr(ce, a), (ta : Cminor_expr) => OK(Cminor_Eunop(uop, ta))) &&
      #|cminorgen_transl_expr(ce, Csharpminor_Ebinop(bop, a, b)) ==
      #|  bind(cminorgen_transl_expr(ce, a), (ta : Cminor_expr) =>
      #|  bind(cminorgen_transl_expr(ce, b), (tb : Cminor_expr) => OK(Cminor_Ebinop(bop, ta, tb)))) &&
      #|cminorgen_transl_expr(ce, Csharpminor_Eload(chunk, a)) ==
      #|  bind(cminorgen_transl_expr(ce, a), (ta : Cminor_expr) => OK(Cminor_Eload(chunk, ta)))
    ))
  rec_def("cminorgen_transl_exprlist", @ind_types.thm("list_RECURSION"),
    (
      #|(cminorgen_transl_exprlist : (Cminorgen_compilenv, List[Csharpminor_expr]) -> Res[List[Cminor_expr]])
      #|  (ce, NIL) == OK(NIL) &&
      #|cminorgen_transl_exprlist(ce, CONS(a, al)) ==
      #|  bind(cminorgen_transl_expr(ce, a), (ta : Cminor_expr) =>
      #|  bind(cminorgen_transl_exprlist(ce, al), (tal : List[Cminor_expr]) => OK(CONS(ta, tal))))
    ))
}

///|
/// A true entry denotes an original block. An inserted block shifts
/// the target exit without consuming a level from the source program.
fn define_cminorgen_switch() -> Unit raise {
  @preterm.new_type_abbrev("cminorgen_exit_env", @term_syntax.parse_type("List[Bool]"))
  rec_def("cminorgen_shift_exit", @ind_types.thm("list_RECURSION"),
    (
      #|(cminorgen_shift_exit : (Cminorgen_exit_env, Num) -> Num)(NIL, n) == n &&
      #|cminorgen_shift_exit(CONS(b, xe), n) ==
      #|  (if b { if n == 0 { 0 } else { SUC(cminorgen_shift_exit(xe, PRE(n))) } }
      #|   else { SUC(cminorgen_shift_exit(xe, n)) })
    ))
  let recdef = @recursion.new_recursive_definition(thm("csharpminor_stmt_recursion"))
  let table = (
    #|(cminorgen_switch_table : (Csharpminor_lbl_stmt, Num) -> (Switch_table, Num))
    #|  (Csharpminor_LSnil, k) == (NIL, k) &&
    #|cminorgen_switch_table(Csharpminor_LScons(c, s, sl), k) ==
    #|  (match c {
    #|    NONE => (FST(cminorgen_switch_table(sl, SUC(k))), k);
    #|    SOME(i) => (CONS((i, k), FST(cminorgen_switch_table(sl, SUC(k)))),
    #|                SND(cminorgen_switch_table(sl, SUC(k))))
    #|  })
  )
  let env = (
    #|(cminorgen_switch_env : (Csharpminor_lbl_stmt, Cminorgen_exit_env) -> Cminorgen_exit_env)
    #|  (Csharpminor_LSnil, xe) == xe &&
    #|cminorgen_switch_env(Csharpminor_LScons(c, s, sl), xe) == CONS(F, cminorgen_switch_env(sl, xe))
  )
  record("cminorgen_switch_table", recdef(@common.tm(table)), "definition")
  record("cminorgen_switch_env", recdef(@common.tm(env)), "definition")
}

///|
fn define_cminorgen_statements() -> Unit raise {
  let stmt = (
    #|(cminorgen_transl_stmt : (Cminorgen_compilenv, Cminorgen_exit_env, Csharpminor_stmt) -> Res[Cminor_stmt])
    #|  (ce, xe, Csharpminor_Sskip) == OK(Cminor_Sskip) &&
    #|cminorgen_transl_stmt(ce, xe, Csharpminor_Sset(id, a)) ==
    #|  bind(cminorgen_transl_expr(ce, a), (ta : Cminor_expr) => OK(Cminor_Sassign(id, ta))) &&
    #|cminorgen_transl_stmt(ce, xe, Csharpminor_Sstore(chunk, a, b)) ==
    #|  bind(cminorgen_transl_expr(ce, a), (ta : Cminor_expr) =>
    #|  bind(cminorgen_transl_expr(ce, b), (tb : Cminor_expr) => OK(Cminor_Sstore(chunk, ta, tb)))) &&
    #|cminorgen_transl_stmt(ce, xe, Csharpminor_Scall(optid, sg, a, al)) ==
    #|  bind(cminorgen_transl_expr(ce, a), (ta : Cminor_expr) =>
    #|  bind(cminorgen_transl_exprlist(ce, al), (tal : List[Cminor_expr]) => OK(Cminor_Scall(optid, sg, ta, tal)))) &&
    #|cminorgen_transl_stmt(ce, xe, Csharpminor_Sbuiltin(optid, ef, al)) ==
    #|  bind(cminorgen_transl_exprlist(ce, al), (tal : List[Cminor_expr]) => OK(Cminor_Sbuiltin(optid, ef, tal))) &&
    #|cminorgen_transl_stmt(ce, xe, Csharpminor_Sseq(s1, s2)) ==
    #|  bind(cminorgen_transl_stmt(ce, xe, s1), (ts1 : Cminor_stmt) =>
    #|  bind(cminorgen_transl_stmt(ce, xe, s2), (ts2 : Cminor_stmt) => OK(Cminor_Sseq(ts1, ts2)))) &&
    #|cminorgen_transl_stmt(ce, xe, Csharpminor_Sifthenelse(a, s1, s2)) ==
    #|  bind(cminorgen_transl_expr(ce, a), (ta : Cminor_expr) =>
    #|  bind(cminorgen_transl_stmt(ce, xe, s1), (ts1 : Cminor_stmt) =>
    #|  bind(cminorgen_transl_stmt(ce, xe, s2), (ts2 : Cminor_stmt) => OK(Cminor_Sifthenelse(ta, ts1, ts2))))) &&
    #|cminorgen_transl_stmt(ce, xe, Csharpminor_Sloop(s)) ==
    #|  bind(cminorgen_transl_stmt(ce, xe, s), (ts : Cminor_stmt) => OK(Cminor_Sloop(ts))) &&
    #|cminorgen_transl_stmt(ce, xe, Csharpminor_Sblock(s)) ==
    #|  bind(cminorgen_transl_stmt(ce, CONS(T, xe), s), (ts : Cminor_stmt) => OK(Cminor_Sblock(ts))) &&
    #|cminorgen_transl_stmt(ce, xe, Csharpminor_Sexit(n)) == OK(Cminor_Sexit(cminorgen_shift_exit(xe, n))) &&
    #|cminorgen_transl_stmt(ce, xe, Csharpminor_Sswitch(long, a, sl)) ==
    #|  bind(cminorgen_transl_expr(ce, a), (ta : Cminor_expr) =>
    #|    cminorgen_transl_lblstmt(ce, cminorgen_switch_env(sl, xe), sl,
    #|      Cminor_Sswitch(long, ta, FST(cminorgen_switch_table(sl, 0)), SND(cminorgen_switch_table(sl, 0))))) &&
    #|cminorgen_transl_stmt(ce, xe, Csharpminor_Sreturn(ret)) == (match ret {
    #|  NONE => OK(Cminor_Sreturn(NONE));
    #|  SOME(a) => bind(cminorgen_transl_expr(ce, a), (ta : Cminor_expr) => OK(Cminor_Sreturn(SOME(ta))))
    #|}) &&
    #|cminorgen_transl_stmt(ce, xe, Csharpminor_Slabel(lbl, s)) ==
    #|  bind(cminorgen_transl_stmt(ce, xe, s), (ts : Cminor_stmt) => OK(Cminor_Slabel(lbl, ts))) &&
    #|cminorgen_transl_stmt(ce, xe, Csharpminor_Sgoto(lbl)) == OK(Cminor_Sgoto(lbl))
  )
  // Coq's List.tail returns nil on nil. HOL's TL is unspecified there.
  let labels = (
    #|(cminorgen_transl_lblstmt : (Cminorgen_compilenv, Cminorgen_exit_env, Csharpminor_lbl_stmt, Cminor_stmt) -> Res[Cminor_stmt])
    #|  (ce, xe, Csharpminor_LSnil, body) == OK(Cminor_Sseq(Cminor_Sblock(body), Cminor_Sskip)) &&
    #|cminorgen_transl_lblstmt(ce, xe, Csharpminor_LScons(c, s, sl), body) ==
    #|  bind(cminorgen_transl_stmt(ce, xe, s), (ts : Cminor_stmt) =>
    #|    cminorgen_transl_lblstmt(ce, (match xe { NIL => NIL; CONS(b, rest) => rest }),
    #|      sl, Cminor_Sseq(Cminor_Sblock(body), ts)))
  )
  let equations = @recursion.new_recursive_definition(thm("csharpminor_stmt_recursion"))(
    @common.tm(stmt + " && " + labels),
  )
  record_cminorsel_clauses(equations, [
    ("cminorgen_transl_stmt", 14),
    ("cminorgen_transl_lblstmt", 2),
  ], "definition")
}

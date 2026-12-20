// CompCert v3.18, RTLgen.v, expression translation.
// See rtlgen.mbt for the license. Build a graph backwards from its
// successor. The code for the tail of an argument list is emitted
// first so that execution evaluates the arguments from left to right.

///|
fn define_rtlgen_expr() -> Unit raise {
  let instr = (op : String) => (
    #|rtlgen_bind(rtlgen_alloc_regs(m, al), (rl : List[Positive]) =>
    $|  rtlgen_bind(rtlgen_add_instr(\{op}), (n1 : Positive) =>
    #|    rtlgen_transl_exprlist(m, al, rl, n1)), s)
  )
  let letvar = (body : String) => (
    #|rtlgen_bind(rtlgen_new_reg, (r : Positive) =>
    $|  rtlgen_bind(\{body}, (n1 : Positive) => rtlgen_transl_expr(m, a, r, n1)), s)
  )
  let expr = (
    #|(rtlgen_transl_expr : (Rtlgen_mapping, Cminorsel_expr, Positive, Positive, Rtlgen_state) ->
    #|  Res[(Positive, Rtlgen_state)])(m, CminorSel_Evar(id), rd, nd, s) ==
    #|  rtlgen_bind(rtlgen_find_var(m, id), (r : Positive) => rtlgen_add_move(r, rd, nd), s) &&
    #|rtlgen_transl_expr(m, CminorSel_Eop(op, al), rd, nd, s) ==
    $|  \{instr("Iop(op, rl, rd, nd)")} &&
    #|rtlgen_transl_expr(m, CminorSel_Eload(chunk, addr, al), rd, nd, s) ==
    $|  \{instr("Iload(chunk, addr, rl, rd, nd)")} &&
    #|rtlgen_transl_expr(m, CminorSel_Econdition(c, a, b), rd, nd, s) ==
    #|  rtlgen_bind(rtlgen_transl_expr(m, b, rd, nd), (nf : Positive) =>
    #|    rtlgen_bind(rtlgen_transl_expr(m, a, rd, nd), (nt : Positive) =>
    #|      rtlgen_transl_condexpr(m, c, nt, nf)), s) &&
    #|rtlgen_transl_expr(m, CminorSel_Elet(a, b), rd, nd, s) ==
    $|  \{letvar("rtlgen_transl_expr(rtlgen_add_letvar(m, r), b, rd, nd)")} &&
    #|rtlgen_transl_expr(m, CminorSel_Eletvar(n), rd, nd, s) ==
    #|  rtlgen_bind(rtlgen_find_letvar(m, n), (r : Positive) => rtlgen_add_move(r, rd, nd), s) &&
    #|rtlgen_transl_expr(m, CminorSel_Ebuiltin(ef, al), rd, nd, s) ==
    $|  \{instr("Ibuiltin(ef, MAP(BA, rl), BR(rd), nd)")} &&
    #|rtlgen_transl_expr(m, CminorSel_Eexternal(id, sg, al), rd, nd, s) ==
    $|  \{instr("Icall(sg, INR(id), rl, rd, nd)")}
  )
  let wrong = @lib.coq_string("RTLgen.transl_exprlist")
  let args = (
    #|(rtlgen_transl_exprlist : (Rtlgen_mapping, Cminorsel_exprlist, List[Positive], Positive, Rtlgen_state) ->
    #|  Res[(Positive, Rtlgen_state)])(m, CminorSel_Enil, rl, nd, s) ==
    $|  (match rl { NIL => rtlgen_ret(nd, s); other => rtlgen_error(msg(\{wrong}), s) }) &&
    #|rtlgen_transl_exprlist(m, CminorSel_Econs(a, al), rl, nd, s) ==
    #|  (match rl {
    $|    NIL => rtlgen_error(msg(\{wrong}), s);
    #|    CONS(r, rs) => rtlgen_bind(rtlgen_transl_exprlist(m, al, rs, nd), (n1 : Positive) =>
    #|      rtlgen_transl_expr(m, a, r, n1), s)
    #|  })
  )
  let cond = (
    #|(rtlgen_transl_condexpr : (Rtlgen_mapping, Cminorsel_condexpr, Positive, Positive, Rtlgen_state) ->
    #|  Res[(Positive, Rtlgen_state)])(m, CminorSel_CEcond(testcond, al), nt, nf, s) ==
    $|  \{instr("Icond(testcond, rl, nt, nf)")} &&
    #|rtlgen_transl_condexpr(m, CminorSel_CEcondition(c, ca, cb), nt, nf, s) ==
    #|  rtlgen_bind(rtlgen_transl_condexpr(m, cb, nt, nf), (n2 : Positive) =>
    #|    rtlgen_bind(rtlgen_transl_condexpr(m, ca, nt, nf), (n1 : Positive) =>
    #|      rtlgen_transl_condexpr(m, c, n1, n2)), s) &&
    #|rtlgen_transl_condexpr(m, CminorSel_CElet(a, cb), nt, nf, s) ==
    $|  \{letvar("rtlgen_transl_condexpr(rtlgen_add_letvar(m, r), cb, nt, nf)")}
  )
  let recdef = @recursion.new_recursive_definition(thm("cminorsel_expr_recursion"))
  let eqs = recdef(@common.tm(expr + " && " + args + " && " + cond))
  record_cminorsel_clauses(eqs, [
    ("rtlgen_transl_expr", 8), ("rtlgen_transl_exprlist", 2), ("rtlgen_transl_condexpr", 3),
  ], "definition")
}

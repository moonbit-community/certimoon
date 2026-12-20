// CompCert v3.18, backend/RTLgen.v. See rtlgen.mbt for the license.
// The branch predictor chooses an emission order. Both orders produce
// the same successors for the condition. Labels are allocated before the
// backwards walk and filled when compiling the labeled statements.

///|
let rtlgen_likely : String = "(Cminorsel_condexpr, Cminorsel_stmt, Cminorsel_stmt) -> Bool"

///|
fn define_rtlgen_stmt() -> Unit raise {
  let unbound = @lib.coq_string("RTLgen: unbound label")
  let duplicate = @lib.coq_string("Multiply-defined label ")
  let missing = @lib.coq_string("Undefined defined label ")
  let mismatch = @lib.coq_string("RTLgen: type mismatch on return")
  def("rtlgen_transl_label", (
    #|∀ ngoto : Ptree_tree[Positive], ∀ lbl : Positive, ∀ ns : Positive, ∀ s : Rtlgen_state,
    #|rtlgen_transl_label(ngoto, lbl, ns, s) == (match ptree_get(lbl, ngoto) {
    $|  NONE => rtlgen_error(msg(\{unbound}), s);
    #|  SOME(n) => rtlgen_bind(rtlgen_handle_error(rtlgen_update_instr(n, Inop(ns)),
    $|    rtlgen_error([MSG(\{duplicate}), CTX(lbl)])), (xx : Unit) => rtlgen_ret(ns), s)
    #|})
  ))
  def("rtlgen_transl_goto", (
    #|∀ ngoto : Ptree_tree[Positive], ∀ lbl : Positive, ∀ s : Rtlgen_state,
    #|rtlgen_transl_goto(ngoto, lbl, s) == (match ptree_get(lbl, ngoto) {
    $|  NONE => rtlgen_error([MSG(\{missing}), CTX(lbl)], s);
    #|  SOME(n) => rtlgen_ret(n, s)
    #|})
  ))
  let stmt = (a : String, next : String) =>
    "rtlgen_transl_stmt(likely, m, \{a}, \{next}, nexits, ngoto, nret, rret)"
  let lhs = (a : String) =>
    "rtlgen_transl_stmt(likely, m, CminorSel_\{a}, nd, nexits, ngoto, nret, rret, s)"
  let al = "rtlgen_exprlist_of_expr_list(params_of_builtin_args(args))"
  rec_def("rtlgen_transl_stmt", thm("cminorsel_stmt_recursion"), (
    $|(rtlgen_transl_stmt : (\{rtlgen_likely}, Rtlgen_mapping, Cminorsel_stmt, Positive, List[Positive],
    #|  Ptree_tree[Positive], Positive, Option[Positive], Rtlgen_state) -> Res[(Positive, Rtlgen_state)])
    #|  (likely, m, CminorSel_Sskip, nd, nexits, ngoto, nret, rret, s) == rtlgen_ret(nd, s) &&
    $|\{lhs("Sassign(v, b)")} ==
    #|  rtlgen_bind(rtlgen_find_var(m, v), (r : Positive) => rtlgen_transl_expr(m, b, r, nd), s) &&
    $|\{lhs("Sstore(chunk, addr, al, b)")} ==
    #|  rtlgen_bind(rtlgen_alloc_regs(m, al), (rl : List[Positive]) =>
    #|    rtlgen_bind(rtlgen_alloc_reg(m, b), (r : Positive) =>
    #|      rtlgen_bind(rtlgen_add_instr(Istore(chunk, addr, rl, r, nd)), (no : Positive) =>
    #|        rtlgen_bind(rtlgen_transl_expr(m, b, r, no), (ns : Positive) =>
    #|          rtlgen_transl_exprlist(m, al, rl, ns)))), s) &&
    $|\{lhs("Scall(optid, sg, fnarg, cl)")} ==
    #|  (match fnarg {
    #|    INL(b) => rtlgen_bind(rtlgen_alloc_reg(m, b), (rf : Positive) =>
    #|      rtlgen_bind(rtlgen_alloc_regs(m, cl), (rargs : List[Positive]) =>
    #|        rtlgen_bind(rtlgen_alloc_optreg(m, optid), (r : Positive) =>
    #|          rtlgen_bind(rtlgen_add_instr(Icall(sg, INL(rf), rargs, r, nd)), (n1 : Positive) =>
    #|            rtlgen_bind(rtlgen_transl_exprlist(m, cl, rargs, n1), (n2 : Positive) =>
    #|              rtlgen_transl_expr(m, b, rf, n2))))), s);
    #|    INR(id) => rtlgen_bind(rtlgen_alloc_regs(m, cl), (rargs : List[Positive]) =>
    #|      rtlgen_bind(rtlgen_alloc_optreg(m, optid), (r : Positive) =>
    #|        rtlgen_bind(rtlgen_add_instr(Icall(sg, INR(id), rargs, r, nd)), (n1 : Positive) =>
    #|          rtlgen_transl_exprlist(m, cl, rargs, n1))), s)
    #|  }) &&
    $|\{lhs("Stailcall(sg, fnarg, cl)")} ==
    #|  (match fnarg {
    #|    INL(b) => rtlgen_bind(rtlgen_alloc_reg(m, b), (rf : Positive) =>
    #|      rtlgen_bind(rtlgen_alloc_regs(m, cl), (rargs : List[Positive]) =>
    #|        rtlgen_bind(rtlgen_add_instr(Itailcall(sg, INL(rf), rargs)), (n1 : Positive) =>
    #|          rtlgen_bind(rtlgen_transl_exprlist(m, cl, rargs, n1), (n2 : Positive) =>
    #|            rtlgen_transl_expr(m, b, rf, n2)))), s);
    #|    INR(id) => rtlgen_bind(rtlgen_alloc_regs(m, cl), (rargs : List[Positive]) =>
    #|      rtlgen_bind(rtlgen_add_instr(Itailcall(sg, INR(id), rargs)), (n1 : Positive) =>
    #|        rtlgen_transl_exprlist(m, cl, rargs, n1)), s)
    #|  }) &&
    $|\{lhs("Sbuiltin(res, ef, args)")} ==
    $|  rtlgen_bind(rtlgen_alloc_regs(m, \{al}), (rargs : List[Positive]) =>
    #|    rtlgen_bind(rtlgen_convert_builtin_res(m, sig_res(ef_sig(ef)), res), (res' : Builtin_res[Positive]) =>
    #|      rtlgen_bind(rtlgen_add_instr(Ibuiltin(ef, rtlgen_convert_builtin_args(args, rargs), res', nd)),
    $|        (n1 : Positive) => rtlgen_transl_exprlist(m, \{al}, rargs, n1))), s) &&
    $|\{lhs("Sseq(s1, s2)")} ==
    $|  rtlgen_bind(\{stmt("s2", "nd")}, (ns : Positive) => \{stmt("s1", "ns")}, s) &&
    $|\{lhs("Sifthenelse(c, strue, sfalse)")} ==
    #|  (if likely(c, strue, sfalse) {
    $|    rtlgen_bind(\{stmt("sfalse", "nd")}, (nfalse : Positive) =>
    $|      rtlgen_bind(\{stmt("strue", "nd")}, (ntrue : Positive) =>
    #|        rtlgen_transl_condexpr(m, c, ntrue, nfalse)), s)
    #|  } else {
    $|    rtlgen_bind(\{stmt("strue", "nd")}, (ntrue : Positive) =>
    $|      rtlgen_bind(\{stmt("sfalse", "nd")}, (nfalse : Positive) =>
    #|        rtlgen_transl_condexpr(m, c, ntrue, nfalse)), s)
    #|  }) &&
    $|\{lhs("Sloop(sbody)")} ==
    #|  rtlgen_bind(rtlgen_reserve_instr, (n1 : Positive) =>
    $|    rtlgen_bind(\{stmt("sbody", "n1")}, (n2 : Positive) =>
    #|      rtlgen_bind(rtlgen_update_instr(n1, Inop(n2)), (xx : Unit) =>
    #|        rtlgen_add_instr(Inop(n2)))), s) &&
    $|\{lhs("Sblock(sbody)")} ==
    #|  rtlgen_transl_stmt(likely, m, sbody, nd, CONS(nd, nexits), ngoto, nret, rret, s) &&
    $|\{lhs("Sexit(n)")} == rtlgen_transl_exit(nexits, n, s) &&
    $|\{lhs("Sswitch(a)")} == rtlgen_transl_exitexpr(m, a, nexits, s) &&
    $|\{lhs("Sreturn(opt_a)")} ==
    #|  (match opt_a {
    #|    NONE => rtlgen_ret(nret, s);
    #|    SOME(a) => (match rret {
    #|      SOME(r) => rtlgen_transl_expr(m, a, r, nret, s);
    $|      NONE => rtlgen_error(msg(\{mismatch}), s)
    #|    })
    #|  }) &&
    $|\{lhs("Slabel(lbl, body)")} ==
    $|  rtlgen_bind(\{stmt("body", "nd")}, (ns : Positive) => rtlgen_transl_label(ngoto, lbl, ns), s) &&
    $|\{lhs("Sgoto(lbl)")} == rtlgen_transl_goto(ngoto, lbl, s)
  ))
}

///|
fn define_rtlgen_labels() -> Unit raise {
  def("rtlgen_alloc_label", (
    #|∀ lbl : Positive, ∀ lm : Ptree_tree[Positive], ∀ s : Rtlgen_state,
    #|rtlgen_alloc_label(lbl, lm, s) ==
    #|  rtlgen_bind(rtlgen_reserve_instr, (n : Positive) => rtlgen_ret(ptree_set(lbl, n, lm)), s)
  ))
  let both = "rtlgen_bind(rtlgen_reserve_labels(s2, lm), (lm' : Ptree_tree[Positive]) => rtlgen_reserve_labels(s1, lm'), s)"
  rec_def("rtlgen_reserve_labels", thm("cminorsel_stmt_recursion"), (
    #|(rtlgen_reserve_labels : (Cminorsel_stmt, Ptree_tree[Positive], Rtlgen_state) ->
    #|  Res[(Ptree_tree[Positive], Rtlgen_state)])(CminorSel_Sskip, lm, s) == rtlgen_ret(lm, s) &&
    #|rtlgen_reserve_labels(CminorSel_Sassign(v, b), lm, s) == rtlgen_ret(lm, s) &&
    #|rtlgen_reserve_labels(CminorSel_Sstore(chunk, addr, al, b), lm, s) == rtlgen_ret(lm, s) &&
    #|rtlgen_reserve_labels(CminorSel_Scall(optid, sg, fnarg, cl), lm, s) == rtlgen_ret(lm, s) &&
    #|rtlgen_reserve_labels(CminorSel_Stailcall(sg, fnarg, cl), lm, s) == rtlgen_ret(lm, s) &&
    #|rtlgen_reserve_labels(CminorSel_Sbuiltin(res, ef, args), lm, s) == rtlgen_ret(lm, s) &&
    $|rtlgen_reserve_labels(CminorSel_Sseq(s1, s2), lm, s) == \{both} &&
    $|rtlgen_reserve_labels(CminorSel_Sifthenelse(c, s1, s2), lm, s) == \{both} &&
    #|rtlgen_reserve_labels(CminorSel_Sloop(s1), lm, s) == rtlgen_reserve_labels(s1, lm, s) &&
    #|rtlgen_reserve_labels(CminorSel_Sblock(s1), lm, s) == rtlgen_reserve_labels(s1, lm, s) &&
    #|rtlgen_reserve_labels(CminorSel_Sexit(n), lm, s) == rtlgen_ret(lm, s) &&
    #|rtlgen_reserve_labels(CminorSel_Sswitch(a), lm, s) == rtlgen_ret(lm, s) &&
    #|rtlgen_reserve_labels(CminorSel_Sreturn(opt_a), lm, s) == rtlgen_ret(lm, s) &&
    #|rtlgen_reserve_labels(CminorSel_Slabel(lbl, s1), lm, s) ==
    #|  rtlgen_bind(rtlgen_reserve_labels(s1, lm), (lm' : Ptree_tree[Positive]) =>
    #|    rtlgen_alloc_label(lbl, lm'), s) &&
    #|rtlgen_reserve_labels(CminorSel_Sgoto(lbl), lm, s) == rtlgen_ret(lm, s)
  ))
}

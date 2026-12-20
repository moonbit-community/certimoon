// Cminortyping.v, well-typed Cminor programs. See cminortyping.mbt
// for the license. The syntax-directed judgments are given by recursive
// equations. Projecting each operator's type eliminates the witnesses for
// its operands. Only wt_function mentions the algorithm, as in CompCert,
// to fix the particular environment returned by type_function.

///|
let cmty_te : String = "(Positive) -> Typ"

///|
fn define_cminortyping_spec() -> Unit raise {
  let te = cmty_te
  let un = "cminortyping_type_unop(uop)"
  let bin = "cminortyping_type_binop(bop)"
  rec_def("cminortyping_wt_expr", thm("cminor_expr_recursion"), (
    $|(cminortyping_wt_expr : (\{te}, Cminor_expr, Typ) -> Bool)(env, Cminor_Evar(id), t) == (env(id) == t) &&
    #|cminortyping_wt_expr(env, Cminor_Econst(c), t) == (cminortyping_type_constant(c) == t) &&
    #|cminortyping_wt_expr(env, Cminor_Eunop(uop, a), t) ==
    $|  (cminortyping_wt_expr(env, a, FST(\{un})) && SND(\{un}) == t) &&
    #|cminortyping_wt_expr(env, Cminor_Ebinop(bop, a, b), t) ==
    $|  (cminortyping_wt_expr(env, a, FST(FST(\{bin}))) && cminortyping_wt_expr(env, b, SND(FST(\{bin}))) &&
    $|   SND(\{bin}) == t) &&
    #|cminortyping_wt_expr(env, Cminor_Eload(chunk, addr), t) ==
    #|  (cminortyping_wt_expr(env, addr, tptr) && type_of_chunk(chunk) == t)
  ))
  def("cminortyping_wt_opt_assign", (
    $|(cminortyping_wt_opt_assign : (\{te}, Option[Positive], Xtype) -> Bool)(env, NONE, xt) == T &&
    #|cminortyping_wt_opt_assign(env, SOME(id), xt) == (proj_xtype(xt) == env(id))
  ))
  rec_def("cminortyping_wt_stmt", thm("cminor_stmt_recursion"), (
    $|(cminortyping_wt_stmt : (\{te}, Xtype, Cminor_stmt) -> Bool)(env, ret, Cminor_Sskip) == T &&
    #|cminortyping_wt_stmt(env, ret, Cminor_Sassign(id, a)) == cminortyping_wt_expr(env, a, env(id)) &&
    #|cminortyping_wt_stmt(env, ret, Cminor_Sstore(chunk, a, b)) ==
    #|  (cminortyping_wt_expr(env, a, tptr) && cminortyping_wt_expr(env, b, type_of_chunk(chunk))) &&
    #|cminortyping_wt_stmt(env, ret, Cminor_Scall(dst, sg, f, al)) ==
    #|  (cminortyping_wt_expr(env, f, tptr) && list_forall2(cminortyping_wt_expr(env), al, proj_sig_args(sg)) &&
    #|   cminortyping_wt_opt_assign(env, dst, sig_res(sg))) &&
    #|cminortyping_wt_stmt(env, ret, Cminor_Stailcall(sg, f, al)) ==
    #|  (cminortyping_wt_expr(env, f, tptr) && list_forall2(cminortyping_wt_expr(env), al, proj_sig_args(sg)) && sig_res(sg) == ret) &&
    #|cminortyping_wt_stmt(env, ret, Cminor_Sbuiltin(dst, ef, al)) ==
    #|  (list_forall2(cminortyping_wt_expr(env), al, proj_sig_args(ef_sig(ef))) &&
    #|   cminortyping_wt_opt_assign(env, dst, sig_res(ef_sig(ef)))) &&
    #|cminortyping_wt_stmt(env, ret, Cminor_Sseq(s1, s2)) ==
    #|  (cminortyping_wt_stmt(env, ret, s1) && cminortyping_wt_stmt(env, ret, s2)) &&
    #|cminortyping_wt_stmt(env, ret, Cminor_Sifthenelse(a, s1, s2)) ==
    #|  (cminortyping_wt_expr(env, a, Tint) && cminortyping_wt_stmt(env, ret, s1) && cminortyping_wt_stmt(env, ret, s2)) &&
    #|cminortyping_wt_stmt(env, ret, Cminor_Sloop(s)) == cminortyping_wt_stmt(env, ret, s) &&
    #|cminortyping_wt_stmt(env, ret, Cminor_Sblock(s)) == cminortyping_wt_stmt(env, ret, s) &&
    #|cminortyping_wt_stmt(env, ret, Cminor_Sexit(n)) == T &&
    #|cminortyping_wt_stmt(env, ret, Cminor_Sswitch(sz, a, cases, dfl)) ==
    #|  cminortyping_wt_expr(env, a, if sz { Tlong } else { Tint }) &&
    #|cminortyping_wt_stmt(env, ret, Cminor_Sreturn(oa)) ==
    #|  (match oa { NONE => T; SOME(a) => cminortyping_wt_expr(env, a, proj_xtype(ret)) }) &&
    #|cminortyping_wt_stmt(env, ret, Cminor_Slabel(lbl, s)) == cminortyping_wt_stmt(env, ret, s) &&
    #|cminortyping_wt_stmt(env, ret, Cminor_Sgoto(lbl)) == T
  ))
  def("cminortyping_wt_function", (
    $|∀ env : \{te}, ∀ f : Cminor_function, cminortyping_wt_function(env, f) ==
    #|  (cminortyping_type_function(f) == OK(env) &&
    #|   MAP(env, cminor_fn_params(f)) == proj_sig_args(cminor_fn_sig(f)) &&
    #|   cminortyping_wt_stmt(env, sig_res(cminor_fn_sig(f)), cminor_fn_body(f)))
  ))
  def("cminortyping_wt_fundef", (
    $|(cminortyping_wt_fundef : (Cminor_fundef) -> Bool)(Internal(f)) == (∃ env : \{te}, cminortyping_wt_function(env, f)) &&
    #|cminortyping_wt_fundef(External(ef)) == T
  ))
  def("cminortyping_wt_program", (
    #|∀ p : Cminor_program, cminortyping_wt_program(p) ==
    #|  (∀ id : Positive, ∀ fd : Cminor_fundef, MEM((id, Gfun(fd)), prog_defs(p)) → cminortyping_wt_fundef(fd))
  ))
}

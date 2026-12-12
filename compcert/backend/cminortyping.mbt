// CompCert v3.18, backend/Cminortyping.v, by Xavier Leroy, Collège de
// France and Inria Paris. Copyright INRIA. Distributed under the INRIA
// Non-Commercial License Agreement. See LICENSE.
//
// UniSolver is the common Unityping theory instantiated at Typ, with
// Tint as the default. The checker keeps CompCert's evaluation order,
// including the order of errors. The binary operator triple is left
// associated as in Coq, and the three tuple fields use HOL projections.
// wt_expr and wt_stmt use recursive equations, with the operand types
// obtained by projection. The extra *_spec lemmas characterize the solved
// constraints and yield both of Coq's incr and sound properties. The extra
// type_function_complete shows that any consistent typing ensures success.
//
// The continuation and state judgments are also syntax directed. The
// saved caller in wt_cont_call uses wt_cont on the strictly smaller
// continuation, so wt_cont can be defined first without mutual recursion.
// wt_find_label states the successful lookup branch as an implication.
// The operator and expression lemmas allow arbitrary global environments.
// subject_reduction_gen isolates the function lookup property. The
// wt_cont_other, wt_find_funct_ptr, wt/def_set_optvar, wt_entry and wt_goto
// helpers cover the frame changes. known_idents is Ptree_tree[Unit], with
// PSet operations, and known_id_iff proves exact membership. No Coq
// lemmas are omitted.

///|
let cmty_env : String = "Unityping_typenv[Typ]"

///|
fn define_cminortyping_operations() -> Unit raise {
  def("cminortyping_type_constant", (
    #|cminortyping_type_constant(Cminor_Ointconst(v32)) == Tint &&
    #|cminortyping_type_constant(Cminor_Ofloatconst(v64)) == Tfloat &&
    #|cminortyping_type_constant(Cminor_Osingleconst(v32)) == Tsingle &&
    #|cminortyping_type_constant(Cminor_Olongconst(v64)) == Tlong &&
    #|cminortyping_type_constant(Cminor_Oaddrsymbol(id, ofs)) == tptr &&
    #|cminortyping_type_constant(Cminor_Oaddrstack(v64)) == tptr
  ))
  def("cminortyping_type_unop", (
    #|cminortyping_type_unop(Cminor_Ocast8unsigned) == (Tint, Tint) &&
    #|cminortyping_type_unop(Cminor_Ocast8signed) == (Tint, Tint) &&
    #|cminortyping_type_unop(Cminor_Ocast16unsigned) == (Tint, Tint) &&
    #|cminortyping_type_unop(Cminor_Ocast16signed) == (Tint, Tint) &&
    #|cminortyping_type_unop(Cminor_Onegint) == (Tint, Tint) &&
    #|cminortyping_type_unop(Cminor_Onotint) == (Tint, Tint) &&
    #|cminortyping_type_unop(Cminor_Onegf) == (Tfloat, Tfloat) &&
    #|cminortyping_type_unop(Cminor_Oabsf) == (Tfloat, Tfloat) &&
    #|cminortyping_type_unop(Cminor_Onegfs) == (Tsingle, Tsingle) &&
    #|cminortyping_type_unop(Cminor_Oabsfs) == (Tsingle, Tsingle) &&
    #|cminortyping_type_unop(Cminor_Osingleoffloat) == (Tfloat, Tsingle) &&
    #|cminortyping_type_unop(Cminor_Ofloatofsingle) == (Tsingle, Tfloat) &&
    #|cminortyping_type_unop(Cminor_Ointoffloat) == (Tfloat, Tint) &&
    #|cminortyping_type_unop(Cminor_Ointuoffloat) == (Tfloat, Tint) &&
    #|cminortyping_type_unop(Cminor_Ofloatofint) == (Tint, Tfloat) &&
    #|cminortyping_type_unop(Cminor_Ofloatofintu) == (Tint, Tfloat) &&
    #|cminortyping_type_unop(Cminor_Ointofsingle) == (Tsingle, Tint) &&
    #|cminortyping_type_unop(Cminor_Ointuofsingle) == (Tsingle, Tint) &&
    #|cminortyping_type_unop(Cminor_Osingleofint) == (Tint, Tsingle) &&
    #|cminortyping_type_unop(Cminor_Osingleofintu) == (Tint, Tsingle) &&
    #|cminortyping_type_unop(Cminor_Onegl) == (Tlong, Tlong) &&
    #|cminortyping_type_unop(Cminor_Onotl) == (Tlong, Tlong) &&
    #|cminortyping_type_unop(Cminor_Ointoflong) == (Tlong, Tint) &&
    #|cminortyping_type_unop(Cminor_Olongofint) == (Tint, Tlong) &&
    #|cminortyping_type_unop(Cminor_Olongofintu) == (Tint, Tlong) &&
    #|cminortyping_type_unop(Cminor_Olongoffloat) == (Tfloat, Tlong) &&
    #|cminortyping_type_unop(Cminor_Olonguoffloat) == (Tfloat, Tlong) &&
    #|cminortyping_type_unop(Cminor_Ofloatoflong) == (Tlong, Tfloat) &&
    #|cminortyping_type_unop(Cminor_Ofloatoflongu) == (Tlong, Tfloat) &&
    #|cminortyping_type_unop(Cminor_Olongofsingle) == (Tsingle, Tlong) &&
    #|cminortyping_type_unop(Cminor_Olonguofsingle) == (Tsingle, Tlong) &&
    #|cminortyping_type_unop(Cminor_Osingleoflong) == (Tlong, Tsingle) &&
    #|cminortyping_type_unop(Cminor_Osingleoflongu) == (Tlong, Tsingle)
  ))
  def("cminortyping_type_binop", (
    #|cminortyping_type_binop(Cminor_Oadd) == ((Tint, Tint), Tint) &&
    #|cminortyping_type_binop(Cminor_Osub) == ((Tint, Tint), Tint) &&
    #|cminortyping_type_binop(Cminor_Omul) == ((Tint, Tint), Tint) &&
    #|cminortyping_type_binop(Cminor_Odiv) == ((Tint, Tint), Tint) &&
    #|cminortyping_type_binop(Cminor_Odivu) == ((Tint, Tint), Tint) &&
    #|cminortyping_type_binop(Cminor_Omod) == ((Tint, Tint), Tint) &&
    #|cminortyping_type_binop(Cminor_Omodu) == ((Tint, Tint), Tint) &&
    #|cminortyping_type_binop(Cminor_Oand) == ((Tint, Tint), Tint) &&
    #|cminortyping_type_binop(Cminor_Oor) == ((Tint, Tint), Tint) &&
    #|cminortyping_type_binop(Cminor_Oxor) == ((Tint, Tint), Tint) &&
    #|cminortyping_type_binop(Cminor_Oshl) == ((Tint, Tint), Tint) &&
    #|cminortyping_type_binop(Cminor_Oshr) == ((Tint, Tint), Tint) &&
    #|cminortyping_type_binop(Cminor_Oshru) == ((Tint, Tint), Tint) &&
    #|cminortyping_type_binop(Cminor_Oaddf) == ((Tfloat, Tfloat), Tfloat) &&
    #|cminortyping_type_binop(Cminor_Osubf) == ((Tfloat, Tfloat), Tfloat) &&
    #|cminortyping_type_binop(Cminor_Omulf) == ((Tfloat, Tfloat), Tfloat) &&
    #|cminortyping_type_binop(Cminor_Odivf) == ((Tfloat, Tfloat), Tfloat) &&
    #|cminortyping_type_binop(Cminor_Oaddfs) == ((Tsingle, Tsingle), Tsingle) &&
    #|cminortyping_type_binop(Cminor_Osubfs) == ((Tsingle, Tsingle), Tsingle) &&
    #|cminortyping_type_binop(Cminor_Omulfs) == ((Tsingle, Tsingle), Tsingle) &&
    #|cminortyping_type_binop(Cminor_Odivfs) == ((Tsingle, Tsingle), Tsingle) &&
    #|cminortyping_type_binop(Cminor_Oaddl) == ((Tlong, Tlong), Tlong) &&
    #|cminortyping_type_binop(Cminor_Osubl) == ((Tlong, Tlong), Tlong) &&
    #|cminortyping_type_binop(Cminor_Omull) == ((Tlong, Tlong), Tlong) &&
    #|cminortyping_type_binop(Cminor_Odivl) == ((Tlong, Tlong), Tlong) &&
    #|cminortyping_type_binop(Cminor_Odivlu) == ((Tlong, Tlong), Tlong) &&
    #|cminortyping_type_binop(Cminor_Omodl) == ((Tlong, Tlong), Tlong) &&
    #|cminortyping_type_binop(Cminor_Omodlu) == ((Tlong, Tlong), Tlong) &&
    #|cminortyping_type_binop(Cminor_Oandl) == ((Tlong, Tlong), Tlong) &&
    #|cminortyping_type_binop(Cminor_Oorl) == ((Tlong, Tlong), Tlong) &&
    #|cminortyping_type_binop(Cminor_Oxorl) == ((Tlong, Tlong), Tlong) &&
    #|cminortyping_type_binop(Cminor_Oshll) == ((Tlong, Tint), Tlong) &&
    #|cminortyping_type_binop(Cminor_Oshrl) == ((Tlong, Tint), Tlong) &&
    #|cminortyping_type_binop(Cminor_Oshrlu) == ((Tlong, Tint), Tlong) &&
    #|cminortyping_type_binop(Cminor_Ocmp(v)) == ((Tint, Tint), Tint) &&
    #|cminortyping_type_binop(Cminor_Ocmpu(v)) == ((Tint, Tint), Tint) &&
    #|cminortyping_type_binop(Cminor_Ocmpf(v)) == ((Tfloat, Tfloat), Tint) &&
    #|cminortyping_type_binop(Cminor_Ocmpfs(v)) == ((Tsingle, Tsingle), Tint) &&
    #|cminortyping_type_binop(Cminor_Ocmpl(v)) == ((Tlong, Tlong), Tint) &&
    #|cminortyping_type_binop(Cminor_Ocmplu(v)) == ((Tlong, Tlong), Tint)
  ))
}

///|
fn define_cminortyping_expr() -> Unit raise {
  let env = cmty_env
  let mismatch = @lib.coq_string("type mismatch")
  let arity = @lib.coq_string("arity mismatch")
  def("cminortyping_expect", (
    $|∀ e : \{env}, ∀ t1 : Typ, ∀ t2 : Typ, cminortyping_expect(e, t1, t2) ==
    $|  (if t1 == t2 { OK(e) } else { Error(msg(\{mismatch})) })
  ))
  let un = "cminortyping_type_unop(uop)"
  let bin = "cminortyping_type_binop(bop)"
  rec_def("cminortyping_type_expr", thm("cminor_expr_recursion"), (
    $|(cminortyping_type_expr : (\{env}, Cminor_expr, Typ) -> Res[\{env}])(e, Cminor_Evar(id), t) == unityping_set(e, id, t) &&
    #|cminortyping_type_expr(e, Cminor_Econst(c), t) == cminortyping_expect(e, cminortyping_type_constant(c), t) &&
    #|cminortyping_type_expr(e, Cminor_Eunop(uop, a), t) ==
    $|  bind(cminortyping_type_expr(e, a, FST(\{un})), (e1 : \{env}) =>
    $|    cminortyping_expect(e1, SND(\{un}), t)) &&
    #|cminortyping_type_expr(e, Cminor_Ebinop(bop, a, b), t) ==
    $|  bind(cminortyping_type_expr(e, a, FST(FST(\{bin}))), (e1 : \{env}) =>
    $|  bind(cminortyping_type_expr(e1, b, SND(FST(\{bin}))), (e2 : \{env}) =>
    $|    cminortyping_expect(e2, SND(\{bin}), t))) &&
    #|cminortyping_type_expr(e, Cminor_Eload(chunk, addr), t) ==
    $|  bind(cminortyping_type_expr(e, addr, tptr), (e1 : \{env}) =>
    #|    cminortyping_expect(e1, type_of_chunk(chunk), t))
  ))
  rec_def("cminortyping_type_exprlist", @ind_types.thm("list_RECURSION"), (
    $|(cminortyping_type_exprlist : (\{env}, List[Cminor_expr], List[Typ]) -> Res[\{env}])(e, NIL, ts) ==
    $|  (match ts { NIL => OK(e); CONS(t, tl) => Error(msg(\{arity})) }) &&
    #|cminortyping_type_exprlist(e, CONS(a, al), ts) ==
    $|  (match ts { NIL => Error(msg(\{arity}));
    $|    CONS(t, tl) => bind(cminortyping_type_expr(e, a, t), (e1 : \{env}) => cminortyping_type_exprlist(e1, al, tl)) })
  ))
  def("cminortyping_type_assign", (
    $|(cminortyping_type_assign : (\{env}, Positive, Cminor_expr) -> Res[\{env}])(e, id, Cminor_Evar(src)) ==
    $|  bind2(unityping_move(e, id, src), (changed : Bool) => (e1 : \{env}) => OK(e1)) &&
    #|cminortyping_type_assign(e, id, Cminor_Econst(c)) == unityping_set(e, id, cminortyping_type_constant(c)) &&
    #|cminortyping_type_assign(e, id, Cminor_Eunop(uop, a)) ==
    $|  bind(cminortyping_type_expr(e, a, FST(\{un})), (e1 : \{env}) => unityping_set(e1, id, SND(\{un}))) &&
    #|cminortyping_type_assign(e, id, Cminor_Ebinop(bop, a, b)) ==
    $|  bind(cminortyping_type_expr(e, a, FST(FST(\{bin}))), (e1 : \{env}) =>
    $|  bind(cminortyping_type_expr(e1, b, SND(FST(\{bin}))), (e2 : \{env}) =>
    $|    unityping_set(e2, id, SND(\{bin})))) &&
    #|cminortyping_type_assign(e, id, Cminor_Eload(chunk, addr)) ==
    $|  bind(cminortyping_type_expr(e, addr, tptr), (e1 : \{env}) => unityping_set(e1, id, type_of_chunk(chunk)))
  ))
  def("cminortyping_opt_set", (
    $|(cminortyping_opt_set : (\{env}, Option[Positive], Typ) -> Res[\{env}])(e, NONE, t) == OK(e) &&
    #|cminortyping_opt_set(e, SOME(id), t) == unityping_set(e, id, t)
  ))
}

///|
fn define_cminortyping_stmt() -> Unit raise {
  let env = cmty_env
  rec_def("cminortyping_type_stmt", thm("cminor_stmt_recursion"), (
    $|(cminortyping_type_stmt : (Xtype, \{env}, Cminor_stmt) -> Res[\{env}])(ret, e, Cminor_Sskip) == OK(e) &&
    #|cminortyping_type_stmt(ret, e, Cminor_Sassign(id, a)) == cminortyping_type_assign(e, id, a) &&
    #|cminortyping_type_stmt(ret, e, Cminor_Sstore(chunk, a, b)) ==
    $|  bind(cminortyping_type_expr(e, a, tptr), (e1 : \{env}) => cminortyping_type_expr(e1, b, type_of_chunk(chunk))) &&
    #|cminortyping_type_stmt(ret, e, Cminor_Scall(dst, sg, f, al)) ==
    $|  bind(cminortyping_type_expr(e, f, tptr), (e1 : \{env}) =>
    $|  bind(cminortyping_type_exprlist(e1, al, proj_sig_args(sg)), (e2 : \{env}) =>
    #|    cminortyping_opt_set(e2, dst, proj_sig_res(sg)))) &&
    #|cminortyping_type_stmt(ret, e, Cminor_Stailcall(sg, f, al)) ==
    #|  (if sig_res(sg) == ret {
    $|    bind(cminortyping_type_expr(e, f, tptr), (e1 : \{env}) => cminortyping_type_exprlist(e1, al, proj_sig_args(sg)))
    #|  } else { assertion_failed }) &&
    #|cminortyping_type_stmt(ret, e, Cminor_Sbuiltin(dst, ef, al)) ==
    $|  bind(cminortyping_type_exprlist(e, al, proj_sig_args(ef_sig(ef))), (e1 : \{env}) =>
    #|    cminortyping_opt_set(e1, dst, proj_sig_res(ef_sig(ef)))) &&
    #|cminortyping_type_stmt(ret, e, Cminor_Sseq(s1, s2)) ==
    $|  bind(cminortyping_type_stmt(ret, e, s1), (e1 : \{env}) => cminortyping_type_stmt(ret, e1, s2)) &&
    #|cminortyping_type_stmt(ret, e, Cminor_Sifthenelse(a, s1, s2)) ==
    $|  bind(cminortyping_type_expr(e, a, Tint), (e1 : \{env}) =>
    $|  bind(cminortyping_type_stmt(ret, e1, s1), (e2 : \{env}) => cminortyping_type_stmt(ret, e2, s2))) &&
    #|cminortyping_type_stmt(ret, e, Cminor_Sloop(s)) == cminortyping_type_stmt(ret, e, s) &&
    #|cminortyping_type_stmt(ret, e, Cminor_Sblock(s)) == cminortyping_type_stmt(ret, e, s) &&
    #|cminortyping_type_stmt(ret, e, Cminor_Sexit(n)) == OK(e) &&
    #|cminortyping_type_stmt(ret, e, Cminor_Sswitch(sz, a, cases, dfl)) ==
    #|  cminortyping_type_expr(e, a, if sz { Tlong } else { Tint }) &&
    #|cminortyping_type_stmt(ret, e, Cminor_Sreturn(oa)) ==
    #|  (match oa { NONE => OK(e); SOME(a) => cminortyping_type_expr(e, a, proj_xtype(ret)) }) &&
    #|cminortyping_type_stmt(ret, e, Cminor_Slabel(lbl, s)) == cminortyping_type_stmt(ret, e, s) &&
    #|cminortyping_type_stmt(ret, e, Cminor_Sgoto(lbl)) == OK(e)
  ))
  def("cminortyping_type_function", (
    #|∀ f : Cminor_function, cminortyping_type_function(f) ==
    $|  bind(unityping_set_list(unityping_initial, cminor_fn_params(f), proj_sig_args(cminor_fn_sig(f))), (e1 : \{env}) =>
    $|  bind(cminortyping_type_stmt(sig_res(cminor_fn_sig(f)), e1, cminor_fn_body(f)), (e2 : \{env}) =>
    #|    unityping_solve(Tint, e2)))
  ))
}

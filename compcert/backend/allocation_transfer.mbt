// CompCert v3.18, backend/Allocation.v, transfer over matched blocks.
// See allocation.mbt for the license.
//
// track_moves works from the last move back to the first. The extended
// move constructors retain their ptr64 guards. transfer_aux has a rule
// for every block shape, including the split loads and stores that the
// structural matcher cannot produce on RV64. The option binds use the
// same allocation_bind_equations as builtin arguments.

///|
fn define_allocation_transfer() -> Unit raise {
  def("allocation_destroyed_by_move", (
    #|∀ src : Loc, ∀ dst : Loc, allocation_destroyed_by_move(src, dst) ==
    #|  (match (src, dst) {
    #|    (S(sl, ofs, ty), other) => ltl_destroyed_by_getstack(sl);
    #|    (R(r), S(sl, ofs, ty)) => destroyed_by_setstack(ty);
    #|    (R(r), R(r')) => destroyed_by_op(Omove)
    #|  })
  ))
  let next = "allocation_bind_equations(allocation_track_moves(env, mv, e), (e1 : Allocation_eqs) =>"
  rec_def("allocation_track_moves", @ind_types.thm("list_RECURSION"), (
    $|(allocation_track_moves : (\{cmty_te}, Allocation_moves, Allocation_eqs) -> Option[Allocation_eqs])
    #|  (env, NIL, e) == SOME(e) &&
    #|allocation_track_moves(env, CONS(m, mv), e) ==
    #|  (match m {
    #|    Alloc_MV(src, dst) =>
    $|      \{next}
    #|        if allocation_can_undef_except(dst, allocation_destroyed_by_move(src, dst), e1) &&
    #|           allocation_well_typed_move(env, dst, e1) {
    #|          allocation_subst_loc(dst, src, e1)
    #|        } else { NONE });
    #|    Alloc_MVmakelong(src1, src2, dst) =>
    #|      if !archi_ptr64 {
    $|        \{next}
    #|          if allocation_long_type_compat(env, R(dst), e1) {
    #|            allocation_subst_loc_pair(R(dst), R(src1), R(src2), e1)
    #|          } else { NONE })
    #|      } else { NONE };
    #|    Alloc_MVlowlong(src, dst) =>
    $|      if !archi_ptr64 { \{next} allocation_subst_loc_part(R(dst), R(src), Alloc_Low, e1)) } else { NONE };
    #|    Alloc_MVhighlong(src, dst) =>
    $|      if !archi_ptr64 { \{next} allocation_subst_loc_part(R(dst), R(src), Alloc_High, e1)) } else { NONE }
    #|  })
  ))
  def("allocation_kind_first_word", "allocation_kind_first_word == (if archi_big_endian { Alloc_High } else { Alloc_Low })")
  def("allocation_kind_second_word", "allocation_kind_second_word == (if archi_big_endian { Alloc_Low } else { Alloc_High })")

  let aux = "allocation_transfer_aux"
  let dead = (r : String) =>
    "if allocation_reg_unconstrained(\{r}, e) { allocation_track_moves(env, mv, e) } else { NONE }"
  let half = (kind : String) => (
    $|((e1 : Allocation_eqs) =>
    #|  if allocation_reg_unconstrained(dst, e1) { allocation_track_moves(env, mv, e1) } else { NONE })
    $|  (allocation_subst_reg_kind(dst, Alloc_Full, src, Alloc_\{kind}, e))
  )
  let use_def = (res : String, und : String) => (
    #|allocation_bind_equations(allocation_track_moves(env, mv2, e), (e1 : Allocation_eqs) =>
    $|  allocation_bind_equations(allocation_transfer_use_def(args, \{res}, args', \{res}', \{und}, e1),
    #|    (e2 : Allocation_eqs) => allocation_track_moves(env, mv1, e2)))
  )
  let load_half = (kind : String, addr : String) => (
    #|allocation_bind_equations(allocation_track_moves(env, mv2, e), (e1 : Allocation_eqs) =>
    #|  ((e2 : Allocation_eqs) =>
    #|    if allocation_reg_loc_unconstrained(dst, R(dst'), e2) &&
    $|       allocation_can_undef(destroyed_by_load(Mint32, \{addr}), e2) {
    #|      allocation_bind_equations(allocation_add_equations(args, args', e2),
    #|        (e3 : Allocation_eqs) => allocation_track_moves(env, mv1, e3))
    $|    } else { NONE })(allocation_remove_equation(Alloc_Eq(allocation_kind_\{kind}_word, dst, R(dst')), e1)))
  )
  rec_def(aux, thm("allocation_block_shape_recursion"), (
    $|(\{aux} : (Rtl_function, \{cmty_te}, Allocation_block_shape, Allocation_eqs) -> Option[Allocation_eqs])
    #|  (f, env, Alloc_BSnop(mv, s), e) == allocation_track_moves(env, mv, e) &&
    #|allocation_transfer_aux(f, env, Alloc_BSmove(src, dst, mv, s), e) ==
    #|  allocation_track_moves(env, mv, allocation_subst_reg(dst, src, e)) &&
    #|allocation_transfer_aux(f, env, Alloc_BSmakelong(src1, src2, dst, mv, s), e) ==
    #|  ((e2 : Allocation_eqs) =>
    #|    if allocation_reg_unconstrained(dst, e2) { allocation_track_moves(env, mv, e2) } else { NONE })
    #|    (allocation_subst_reg_kind(dst, Alloc_Low, src2, Alloc_Full,
    #|      allocation_subst_reg_kind(dst, Alloc_High, src1, Alloc_Full, e))) &&
    $|allocation_transfer_aux(f, env, Alloc_BSlowlong(src, dst, mv, s), e) == \{half("Low")} &&
    $|allocation_transfer_aux(f, env, Alloc_BShighlong(src, dst, mv, s), e) == \{half("High")} &&
    #|allocation_transfer_aux(f, env, Alloc_BSop(op, args, res, mv1, args', res', mv2, s), e) ==
    $|  \{use_def("res", "destroyed_by_op(op)")} &&
    $|allocation_transfer_aux(f, env, Alloc_BSopdead(op, args, res, mv, s), e) == (\{dead("res")}) &&
    #|allocation_transfer_aux(f, env, Alloc_BSload(chunk, addr, args, dst, mv1, args', dst', mv2, s), e) ==
    $|  \{use_def("dst", "destroyed_by_load(chunk, addr)")} &&
    $|allocation_transfer_aux(f, env, Alloc_BSloaddead(chunk, addr, args, dst, mv, s), e) == (\{dead("dst")}) &&
    #|allocation_transfer_aux(f, env, Alloc_BSload2(addr, addr', args, dst, mv1, args1', dst1', mv2, args2', dst2', mv3, s), e) ==
    #|  allocation_bind_equations(allocation_track_moves(env, mv3, e), (e1 : Allocation_eqs) =>
    #|    ((e2 : Allocation_eqs) =>
    #|      if allocation_loc_unconstrained(R(dst2'), e2) &&
    #|         allocation_can_undef(destroyed_by_load(Mint32, addr'), e2) {
    #|        allocation_bind_equations(allocation_add_equations(args, args2', e2), (e3 : Allocation_eqs) =>
    #|          allocation_bind_equations(allocation_track_moves(env, mv2, e3), (e4 : Allocation_eqs) =>
    #|            ((e5 : Allocation_eqs) =>
    #|              if allocation_loc_unconstrained(R(dst1'), e5) &&
    #|                 allocation_can_undef(destroyed_by_load(Mint32, addr), e5) &&
    #|                 allocation_reg_unconstrained(dst, e5) {
    #|                allocation_bind_equations(allocation_add_equations(args, args1', e5),
    #|                  (e6 : Allocation_eqs) => allocation_track_moves(env, mv1, e6))
    #|              } else { NONE })(allocation_remove_equation(Alloc_Eq(allocation_kind_first_word, dst, R(dst1')), e4))))
    #|      } else { NONE })(allocation_remove_equation(Alloc_Eq(allocation_kind_second_word, dst, R(dst2')), e1))) &&
    #|allocation_transfer_aux(f, env, Alloc_BSload2_1(addr, args, dst, mv1, args', dst', mv2, s), e) ==
    $|  \{load_half("first", "addr")} &&
    #|allocation_transfer_aux(f, env, Alloc_BSload2_2(addr, addr', args, dst, mv1, args', dst', mv2, s), e) ==
    $|  \{load_half("second", "addr'")} &&
    #|allocation_transfer_aux(f, env, Alloc_BSstore(chunk, addr, args, src, mv, args', src', s), e) ==
    #|  (if allocation_can_undef(destroyed_by_store(chunk, addr), e) {
    #|    allocation_bind_equations(allocation_add_equations(CONS(src, args), CONS(src', args'), e),
    #|      (e1 : Allocation_eqs) => allocation_track_moves(env, mv, e1))
    #|  } else { NONE }) &&
    #|allocation_transfer_aux(f, env, Alloc_BSstore2(addr, addr', args, src, mv1, args1', src1', mv2, args2', src2', s), e) ==
    #|  (if allocation_can_undef(destroyed_by_store(Mint32, addr'), e) {
    #|    allocation_bind_equations(allocation_add_equations(args, args2',
    #|      allocation_add_equation(Alloc_Eq(allocation_kind_second_word, src, R(src2')), e)), (e1 : Allocation_eqs) =>
    #|      allocation_bind_equations(allocation_track_moves(env, mv2, e1), (e2 : Allocation_eqs) =>
    #|        if allocation_can_undef(destroyed_by_store(Mint32, addr), e2) {
    #|          allocation_bind_equations(allocation_add_equations(args, args1',
    #|            allocation_add_equation(Alloc_Eq(allocation_kind_first_word, src, R(src1')), e2)),
    #|            (e3 : Allocation_eqs) => allocation_track_moves(env, mv1, e3))
    #|        } else { NONE }))
    #|  } else { NONE }) &&
    #|allocation_transfer_aux(f, env, Alloc_BScall(sg, ros, args, res, mv1, ros', mv2, s), e) ==
    #|  allocation_bind_equations(allocation_track_moves(env, mv2, e), (e1 : Allocation_eqs) =>
    #|    allocation_bind_equations(allocation_remove_equations_res(res, loc_result(sg), e1), (e2 : Allocation_eqs) =>
    #|      if ALL((l : Loc) => allocation_reg_loc_unconstrained(res, l, e2), MAP(R, regs_of_rpair(loc_result(sg)))) &&
    #|         allocation_no_caller_saves(e2) {
    #|        allocation_bind_equations(allocation_add_equation_ros(ros, ros', e2), (e3 : Allocation_eqs) =>
    #|          allocation_bind_equations(allocation_add_equations_args(args, proj_sig_args(sg), loc_arguments(sg), e3),
    #|            (e4 : Allocation_eqs) => allocation_track_moves(env, mv1, e4)))
    #|      } else { NONE })) &&
    #|allocation_transfer_aux(f, env, Alloc_BStailcall(sg, ros, args, mv1, ros'), e) ==
    #|  (if tailcall_is_possible(sg) && sig_res(sg) == sig_res(rtl_fn_sig(f)) && allocation_ros_compatible_tailcall(ros') {
    #|    allocation_bind_equations(allocation_add_equation_ros(ros, ros', allocation_empty_eqs), (e1 : Allocation_eqs) =>
    #|      allocation_bind_equations(allocation_add_equations_args(args, proj_sig_args(sg), loc_arguments(sg), e1),
    #|        (e2 : Allocation_eqs) => allocation_track_moves(env, mv1, e2)))
    #|  } else { NONE }) &&
    #|allocation_transfer_aux(f, env, Alloc_BSbuiltin(ef, al, br, mv1, al', br', mv2, s), e) ==
    #|  allocation_bind_equations(allocation_track_moves(env, mv2, e), (e1 : Allocation_eqs) =>
    #|    allocation_bind_equations(allocation_remove_equations_builtin_res(env, br, br', e1), (e2 : Allocation_eqs) =>
    #|      if ALL((r : Positive) => allocation_reg_unconstrained(r, e2), params_of_builtin_res(br)) &&
    #|         ALL((mr : Mreg) => allocation_loc_unconstrained(R(mr), e2), params_of_builtin_res(br')) &&
    #|         allocation_can_undef(destroyed_by_builtin(ef), e2) {
    #|        allocation_bind_equations(allocation_add_equations_builtin(ef, env, al, al', e2),
    #|          (e3 : Allocation_eqs) => allocation_track_moves(env, mv1, e3))
    #|      } else { NONE })) &&
    #|allocation_transfer_aux(f, env, Alloc_BScond(cond, args, mv, args', s1, s2), e) ==
    #|  (if allocation_can_undef(destroyed_by_cond(cond), e) {
    #|    allocation_bind_equations(allocation_add_equations(args, args', e),
    #|      (e1 : Allocation_eqs) => allocation_track_moves(env, mv, e1))
    #|  } else { NONE }) &&
    #|allocation_transfer_aux(f, env, Alloc_BSjumptable(arg, mv, arg', tbl), e) ==
    #|  (if allocation_can_undef(destroyed_by_jumptable, e) {
    #|    allocation_track_moves(env, mv, allocation_add_equation(Alloc_Eq(Alloc_Full, arg, R(arg')), e))
    #|  } else { NONE }) &&
    #|allocation_transfer_aux(f, env, Alloc_BSreturn(optarg, mv), e) ==
    #|  (match optarg {
    #|    NONE => allocation_track_moves(env, mv, allocation_empty_eqs);
    #|    SOME(arg) => allocation_bind_equations(
    #|      allocation_add_equations_res(arg, proj_sig_res(rtl_fn_sig(f)), loc_result(rtl_fn_sig(f)), allocation_empty_eqs),
    #|      (e1 : Allocation_eqs) => allocation_track_moves(env, mv, e1))
    #|  })
  ))
  let error_at = (msg : String) => "Error([MSG(\{@lib.coq_string("At PC ")}), POS(pc), MSG(\{@lib.coq_string(msg)})])"
  def("allocation_transfer", (
    $|∀ f : Rtl_function, ∀ env : \{cmty_te}, ∀ shapes : Ptree_tree[Allocation_block_shape],
    #|∀ pc : Positive, ∀ after : Res[Allocation_eqs], allocation_transfer(f, env, shapes, pc, after) ==
    #|  (match after {
    #|    Error(err) => after;
    #|    OK(e) => match ptree_get(pc, shapes) {
    $|      NONE => \{error_at(": unmatched block")};
    #|      SOME(shape) => match allocation_transfer_aux(f, env, shape, e) {
    $|        NONE => \{error_at(": invalid register allocation")};
    #|        SOME(e') => OK(e')
    #|      }
    #|    }
    #|  })
  ))
}

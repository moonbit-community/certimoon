// CompCert v3.18, backend/Stackingproof.v, by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. See LICENSE.
//
// The section parameter f determines the bounds and frame offsets.
// The separating conjunction accounts for the live fields. The ordinary
// conjunction also remembers permission to free the two whole ranges,
// including padding but excluding the injected Linear data.

///|
let stacking_bounds : String = "bounds_function_bounds(f)"

///|
let stacking_env : String = "stacklayout_make_env(\{stacking_bounds})"

///|
let stacking_frame_args : String = (
  $|∀ j : \{op_injection_type}, ∀ sp : Positive, ∀ ls : Linear_locset, ∀ ls0 : Linear_locset,
  #|∀ parent : Val, ∀ retaddr : Val,
)

///|
let stacking_frame_pre : String =
  "m_pred(sepconj(stacking_frame_contents(f, j, sp, ls, ls0, parent, retaddr), p), m)"

///|
fn define_stacking_frame() -> Unit raise {
  let args = "∀ f : Linear_function, " + stacking_frame_args
  let b = stacking_bounds
  let fe = stacking_env
  let data = "fe_stack_data(\{fe})"
  def("stacking_frame_contents_1", args + (
    #|stacking_frame_contents_1(f, j, sp, ls, ls0, parent, retaddr) ==
    $|  sepconj(stacking_contains_locations(j, sp, fe_ofs_local(\{fe}), bounds_bound_local(\{b}), Local, ls),
    $|  sepconj(stacking_contains_locations(j, sp, fe_ofs_arg, bounds_bound_outgoing(\{b}), Outgoing, ls),
    $|  sepconj(sep_hasvalue(mptr, sp, fe_ofs_link(\{fe}), parent),
    $|  sepconj(sep_hasvalue(mptr, sp, fe_ofs_retaddr(\{fe}), retaddr),
    $|    stacking_contains_callee_saves(j, sp, fe_ofs_callee_save(\{fe}), bounds_used_callee_save(\{b}), ls0)))))
  ))
  def("stacking_frame_contents", args + (
    #|stacking_frame_contents(f, j, sp, ls, ls0, parent, retaddr) ==
    #|  mconj(stacking_frame_contents_1(f, j, sp, ls, ls0, parent, retaddr),
    $|    sepconj(sep_range(sp, int_of_num(0), \{data}),
    $|      sep_range(sp, \{data} + bounds_bound_stack_data(\{b}), fe_size(\{fe}))))
  ))
}

///|
/// Reassociate P ** Q ** ... ** R ** tail, with the tail left opaque.
fn stacking_assoc() -> @kernel.Thm raise {
  @simp.rewrite_rule(@list.List([thm("massert_eqv_eq")]))(thm("sep_assoc"))
}

///|
/// Exchange the first and nth assertions once, only in the left
/// argument of m_pred. The same exchange undoes the permutation.
fn stacking_swap(n : Int, h : @kernel.Thm) -> @kernel.Thm raise {
  if n == 1 {
    h
  } else {
    let swap = @simp.rewrite_rule(@list.List([thm("massert_eqv_eq")]))(thm("sep_swap\{n}"))
    @equal.conv_rule(@equal.land_conv(@simp.rewr_conv(swap)), h)
  }
}

///|
fn prove_stacking_frame_regs() -> Unit raise {
  let func = "∀ f : Linear_function, "
  let mem = "∀ m : Mem, ∀ p : Massert, "
  let env = stacking_frame_args + mem
  let pre = stacking_frame_pre
  let changed = (ls : String) => "m_pred(sepconj(stacking_frame_contents(f, j, sp, \{ls}, ls0, parent, retaddr), p), m)"
  let gen = @tactics.gen_tac
  let gens = @tactics.repeat_tac(gen)
  let split = (rule : String) =>
    @tactics.match_mp_tac(@simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))(thm(rule)))
  // Both proofs use the contravariant footprint part of massert_imp.
  // The raw ranges, the link, the return address and p stay unchanged.
  let lift = seq([
    rw([thm("stacking_frame_contents"), thm("stacking_frame_contents_1")]),
    @tactics.repeat_tac(@tactics.first(@list.List([
      @tactics.match_accept_tac(thm("massert_imp_refl")),
      @tactics.conj_tac, split("mconj_morph_1"), split("sepconj_morph_1"),
    ]))),
  ])
  let joint = @tactics.prove(@common.tm((
    #|∀ a : Massert, ∀ b : Massert, ∀ m : Mem, m_pred(a, m) → massert_imp(a, b) → m_pred(b, m)
  )), op_meson([thm("m_pred_morph_1")]))
  let apply_imp = (h : @kernel.Thm) => @tactics.match_mp_tac(@drule.match_mp(joint)(h))
  lemma("stacking_frame_contents_exten", func + (
    #|∀ ls : Linear_locset, ∀ ls0 : Linear_locset, ∀ ls' : Linear_locset, ∀ ls0' : Linear_locset,
    $|∀ j : \{op_injection_type}, ∀ sp : Positive, ∀ parent : Val, ∀ retaddr : Val, ∀ p : Massert, ∀ m : Mem,
    #|(∀ ofs : Int, ∀ ty : Typ, val_lessdef(ls'(S(Local, ofs, ty)), ls(S(Local, ofs, ty)))) →
    #|(∀ ofs : Int, ∀ ty : Typ, val_lessdef(ls'(S(Outgoing, ofs, ty)), ls(S(Outgoing, ofs, ty)))) →
    $|(∀ r : Mreg, MEM(r, bounds_used_callee_save(\{stacking_bounds})) → ls0'(R(r)) == ls0(R(r))) →
    $|\{pre} → m_pred(sepconj(stacking_frame_contents(f, j, sp, ls', ls0', parent, retaddr), p), m)
  ), seq([
    gens, cminorgen_intros(4, h => {
      let slots = @tactics.match_mp_tac(thm("stacking_contains_locations_exten"))
      let saves = @drule.match_mp(thm("stacking_contains_callee_saves_exten"))(h[2])
      seq([apply_imp(h[3]), @tactics.thenl(lift, @list.List([
        seq([slots, @tactics.accept_tac(h[0])]), seq([slots, @tactics.accept_tac(h[1])]),
        @tactics.match_accept_tac(@bool.conjunct1(@simp.rewrite_rule(@list.List([thm("massert_eqv")]))(
          @bool.spec_all(saves)))),
      ]))])
    }),
  ]))
  let reg = @tactics.prove(@common.tm((
    #|∀ r : Mreg, ∀ v : Val, ∀ ls : Linear_locset, ∀ sl : Slot, ∀ ofs : Int, ∀ ty : Typ,
    #|locmap_set(R(r), v, ls, S(sl, ofs, ty)) == ls(S(sl, ofs, ty))
  )), seq([gens, @tactics.match_mp_tac(thm("locmap_gso")), rw([thm("loc_diff")])]))
  lemma("stacking_frame_set_reg", func + "∀ r : Mreg, ∀ v : Val, " + env +
    pre + " → " + changed("locmap_set(R(r), v, ls)"), seq([
    gens, @tactics.disch_then(h => {
      let rule = kildall_spec_at(thm("stacking_frame_contents_exten"), [
        "(f : Linear_function)", "(ls : Linear_locset)", "(ls0 : Linear_locset)",
        "locmap_set(R((r : Mreg)), (v : Val), (ls : Linear_locset))", "(ls0 : Linear_locset)",
      ])
      seq([@tactics.mp_tac(rule), rw([reg, thm("val_lessdef_iff")]), op_meson([h])])
    }),
  ]))
  let set = thm("stacking_frame_set_reg")
  lemma("stacking_frame_undef_regs", func + env + "∀ rl : List[Mreg], " +
    pre + " → " + changed("ltl_undef_regs(rl, ls)"), seq([
    @tactics.replicate_tac(9, gen), @lists.list_induct_tac,
    rw([thm("ltl_undef_regs")]), op_meson([set]),
  ]))
  let args = func + "∀ j : \{op_injection_type}, ∀ sp : Positive, ∀ ls0 : Linear_locset, " +
    "∀ parent : Val, ∀ retaddr : Val, " + mem
  let value = ", ∀ v : Val, ∀ ls : Linear_locset, " + pre + " → "
  lemma("stacking_frame_set_regpair", args + "∀ pair : Rpair[Mreg]" + value +
    changed("locmap_setpair(pair, v, ls)"),
    seq([gens, cases_on("pair", "Rpair[Mreg]", "rpair"), rw([thm("locmap_setpair")]), op_meson([set])]))
  lemma("stacking_frame_set_res", args + "∀ res : Builtin_res[Mreg]" + value +
    changed("locmap_setres(res, v, ls)"), seq([
    @tactics.replicate_tac(8, gen), @tactics.match_mp_tac(thm("builtin_res_induct")),
    rw([thm("locmap_setres")]), @tactics.repeat_tac(@tactics.strip_tac), op_meson([set]),
  ]))
  lemma("stacking_frame_contents_incr", func + env + (
    $|∀ j' : \{op_injection_type}, \{pre} → inject_incr(j, j') →
    #|  m_pred(sepconj(stacking_frame_contents(f, j', sp, ls, ls0, parent, retaddr), p), m)
  ), seq([
    gens, cminorgen_intros(2, h => seq([
      apply_imp(h[0]), lift, @tactics.first(@list.List([
        seq([@tactics.match_mp_tac(thm("stacking_contains_locations_incr")), @tactics.accept_tac(h[1])]),
        @tactics.match_accept_tac(@drule.match_mp(thm("stacking_contains_callee_saves_incr"))(h[1])),
      ])),
    ])),
  ]))
}

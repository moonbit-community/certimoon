// CompCert v3.18, backend/Stackingproof.v, by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. See LICENSE.
//
// Save slots use the same order and alignment as the generated code.
// Each slot contains an injected value from the caller's location set.

///|
fn define_stacking_callee() -> Unit raise {
  let ty = "mreg_type(r)"
  let sz = "typesize(\{ty})"
  let start = "align(pos, \{sz})"
  rec_def("stacking_contains_callee_saves", @ind_types.thm("list_RECURSION"), (
    $|(stacking_contains_callee_saves : (\{op_injection_type}, Positive, Int, List[Mreg], Linear_locset) -> Massert)
    #|  (j, sp, pos, NIL, ls) == sep_pure_assert(T) &&
    #|stacking_contains_callee_saves(j, sp, pos, CONS(r, rl), ls) ==
    $|  sepconj(sep_contains(chunk_of_type(\{ty}), sp, \{start}, (v : Val) => val_inject(j, ls(R(r)), v)),
    $|    stacking_contains_callee_saves(j, sp, \{start} + \{sz}, rl, ls))
  ))
}

///|
fn prove_stacking_callee() -> Unit raise {
  let gen = @tactics.gen_tac
  let inj = op_injection_type
  let saved = thm("stacking_contains_callee_saves")
  let regs = "∀ rl : List[Mreg], ∀ pos : Int, "
  let base = "stacking_contains_callee_saves(j, sp, pos, rl, ls)"
  let step = @simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))(thm("sepconj_morph_1"))
  lemma("stacking_contains_callee_saves_incr", (
    $|∀ j : \{inj}, ∀ j' : \{inj}, ∀ sp : Positive, ∀ ls : Linear_locset, inject_incr(j, j') →
    $|  (\{regs} massert_imp(\{base}, stacking_contains_callee_saves(j', sp, pos, rl, ls)))
  ), seq([
    gen, gen, gen, gen, @tactics.disch_tac, @lists.list_induct_tac,
    rw([saved, thm("massert_imp_refl")]), gen, @tactics.match_mp_tac(step),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([@tactics.match_mp_tac(thm("contains_imp")), rw([]), op_meson([thm("val_inject_incr")])]),
      @tactics.first_assum(h => @tactics.match_accept_tac(h)),
    ])),
  ]))
  lemma("stacking_contains_callee_saves_exten", (
    $|∀ j : \{inj}, ∀ sp : Positive, ∀ ls : Linear_locset, ∀ ls' : Linear_locset, \{regs}
    #|(∀ r : Mreg, MEM(r, rl) → ls'(R(r)) == ls(R(r))) →
    $|  massert_eqv(\{base}, stacking_contains_callee_saves(j, sp, pos, rl, ls'))
  ), seq([
    gen, gen, gen, gen, rw([thm("massert_eqv_eq")]), @lists.list_induct_tac,
    rw([saved, @lists.thm("MEM")]), gen,
    @tactics.disch_then(h => {
      let head = @bool.spec(@common.tm("(h : Mreg)"), h)
      let here = @simp.rewrite_rule(@list.List([]))(head)
      seq([rw([here]), @tactics.ap_term_tac, op_meson([h])])
    }),
  ]))
}

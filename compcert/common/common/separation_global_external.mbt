// CompCert v3.18, common/Separation.v. Copyright INRIA.
// See separation.mbt for the license.

///|
// A location in the old frame is outside the image of the old
// injection. It stays outside the image after the call. Its block was
// already valid, and the external call cannot raise maximum permissions
// on an existing source block.
fn separation_call_frame(
  old : @kernel.Thm, before : @kernel.Thm, updated : @kernel.Thm,
  inj : @kernel.Thm, disjoint : @kernel.Thm, max_perm : @kernel.Thm, post : Array[@kernel.Thm],
) -> @tactics.Tactic raise {
  let image = inj_match(old, [post[5], post[6]])
  let valid = @drule.match_mp(thm("m_valid"))(before)
  let footprint = [
    thm("disjoint_footprint"), thm("minjection_footprint"),
    thm("sepconj_footprint"), thm("globalenv_inject_footprint"),
  ]
  let apart = @simp.rewrite_rule(ths(footprint))(disjoint)
  let invariant = seq([
    @tactics.match_mp_tac(@drule.match_mp(thm("m_invar"))(updated)),
    @tactics.match_mp_tac(@drule.match_mp(thm("mem_unchanged_on_implies"))(post[4])),
    rw([thm("loc_out_of_reach")] + footprint), meson([apart]),
  ])
  let separate = seq([
    rw(footprint), @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.disch_then(@tactics.choose_then(@tactics.choose_then(h => @tactics.disch_then(inside => {
      let (map, perm) = @bool.conj_pair(h)
      let previous = inj_match(image, [map, @drule.match_mp(valid)(inside)])
      let source = inj_match(thm("mem_valid_block_inject_1"), [previous, inj])
      let access = inj_match(max_perm, [source, perm])
      meson([apart, previous, access, inside])
    })))),
  ])
  seq([
    @simp.once_rewrite_tac(ths([thm("sepconj_pred")])), rw([thm("minjection_pred"), post[2]]),
    @tactics.thenl(@tactics.conj_tac, @list.List([invariant, separate])),
  ])
}

///|
fn prove_separation_external(old : @kernel.Thm) -> Unit raise {
  let _ = lemma("external_call_parallel_rule", (
    #|∀ ef : External_function, ∀ ge : Genv[F, V], ∀ vargs1 : List[Val], ∀ m1 : Mem,
    #|∀ t : List[Event], ∀ vres1 : Val, ∀ m1' : Mem, ∀ m2 : Mem,
    $|∀ j : \{injection_type}, ∀ p : Massert, ∀ vargs2 : List[Val],
    #|external_call(ef, genv_to_senv(ge), vargs1, m1, t, vres1, m1') →
    #|m_pred(sepconj(minjection(j, m1), sepconj(globalenv_inject(ge, j), p)), m2) →
    #|val_inject_list(j, vargs1, vargs2) →
    $| (∃ j' : \{injection_type}, ∃ vres2 : Val, ∃ m2' : Mem,
    #|  external_call(ef, genv_to_senv(ge), vargs2, m2, t, vres2, m2') &&
    #|  val_inject(j', vres1, vres2) &&
    #|  m_pred(sepconj(minjection(j', m1'), sepconj(globalenv_inject(ge, j'), p)), m2') &&
    #|  inject_incr(j, j') && inject_separated(j, j', m1, m2))
  ), seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    sep_parallel_hyps(3, inputs => {
      let (call, pre, args) = (inputs[0], inputs[1], inputs[2])
      let unpack = @simp.once_rewrite_rule(ths([thm("sepconj_pred")]))
      let (source, rest) = @bool.conj_pair(unpack(pre))
      let inj = @simp.rewrite_rule(ths([thm("minjection_pred")]))(source)
      let (frame, apart) = @bool.conj_pair(rest)
      let (global, facts) = @bool.conj_pair(unpack(frame))
      let preserved = @drule.match_mp(thm("globalenv_inject_preserves_globals"))(global)
      let max_perm = @drule.match_mp(thm("external_call_max_perm"))(call)
      let result = inj_match(thm("external_call_mem_inject"), [preserved, call, inj, args])
      sep_parallel_choose(3, result, h => {
        let post = @bool.conjuncts_rule(h).to_array()
        let updated = inj_match(thm("globalenv_inject_incr"), [post[5], post[6], frame])
        let values = @basics.strip_comb(@kernel.concl(post[1])).1.to_array()
        seq([
          @tactics.exists_tac(values[0]), @tactics.exists_tac(values[2]),
          @tactics.exists_tac(@kernel.rand(@kernel.concl(post[2]))),
          rw([post[0], post[1], post[5], post[6]]),
          separation_call_frame(old, @bool.conjunct1(facts), updated, inj, apart, max_perm, post),
        ])
      })
    }),
  ]))
}

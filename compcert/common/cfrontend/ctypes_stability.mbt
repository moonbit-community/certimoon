// Ctypes.v, the stability of layout under extensions of composite environments.
// See ctypes.mbt for the license.

///|
fn prove_ctypes_stability() -> Unit raise {
  let tm = @common.tm
  let gen = @tactics.gen_tac
  let gens = @tactics.repeat_tac(gen)
  let ext = "∀ env : Ctypes_composite_env, ∀ env' : Ctypes_composite_env, (∀ id : Positive, ∀ co : Ctypes_composite, ptree_get(id, env) == SOME(co) → ptree_get(id, env') == SOME(co)) → "
  let complete = "ctypes_complete_type"
  let opts = @ind_types.cases("option")
  let reduce = @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv))
  let gp = "ptree_get((a0 : Positive), (env : Ctypes_composite_env))"
  let bind_envs = seq([gen, gen, @tactics.disch_tac])
  let ind = specialize(thm("ctypes_type_induct"), [
    "(P : (Ctypes_type) -> Bool)", "(ts : List[Ctypes_type]) => T",
  ])
  let ind = @bool.gen_all(@simp.rewrite_rule(@list.List([]))(ind))
  let ty_ind = @tactics.match_mp_tac(ind)
  for name in ["alignof", "sizeof", "alignof_blockcopy"] {
    let rule = "ctypes_" + name
    let prop = "\{rule}(env', t) == \{rule}(env, t)"
    let base = seq([gens, rw([thm(complete), thm(rule)])])
    let composite = seq([
      gens, rw([thm(complete), thm(rule)]),
      @tactics.thenl(@tactics.strip_assume_tac(@bool.ispec(tm(gp), opts)), @list.List([
        seq([asm_rw([]), reduce, rw([])]),
        seq([
          @tactics.first_assum(h => @tactics.first_assum(g => @tactics.assume_tac(@drule.match_mp(h)(g)))),
          asm_rw([]), reduce, rw([]),
        ]),
      ])),
    ])
    lemma(rule + "_stable",
      ext + "(∀ t : Ctypes_type, \{complete}(env, t) → \{prop})",
      seq([
        bind_envs,
        @tactics.thenl(seq([ty_ind, @tactics.repeat_tac(@tactics.conj_tac)]),
          @list.List([
            base, base,
            base, base,
            base, seq([gens, @tactics.disch_tac, rw([thm(complete), thm(rule)]), asm_simp([])]),
            base, composite, composite,
          ])),
      ]))
  }
}

// CompCert's backend/Unusedglobproof.v (v3.18), match_stacks_incr.
// The source and target bounds exclude fresh mappings at global blocks.

///|
fn unusedglob_above(old : String, new : String, lo : String, tlo : String) -> String {
  "(∀ b1 : Positive, ∀ b2 : Positive, ∀ delta : Int, \{old}(b1) == NONE → \{new}(b1) == SOME((b2, delta)) → ple(\{lo}, b1) && ple(\{tlo}, b2))"
}

///|
fn prove_unusedglob_stack_incr() -> Unit raise {
  let prefix = unusedglob_programs + "∀ used : \{unusedglob_set}, "
  let inj = unusedglob_inj
  let ge = unusedglob_ge
  let tge = unusedglob_tge
  let stack = "List[Rtl_stackframe]"
  let tm = @common.tm
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let apply = unusedglob_apply
  let preserve = thm("unusedglob_meminj_preserves_globals")
  let incr = thm("inject_incr")
  let plt_ple = thm("Plt_Ple_trans")
  let ple_trans = thm("Ple_trans")
  let strict = thm("Plt_strict")
  let inj_option = @ind_types.injectivity("option")
  let rw_rule = (facts : Array[@kernel.Thm], h : @kernel.Thm) => @simp.rewrite_rule(@list.List(facts))(h)
  let above = unusedglob_above("j", "j'", "bound", "tbound")
  let old = tm("(j : \{inj})")
  let nb = tm("(b : Positive)")
  let ntb = tm("(tb : Positive)")
  let delta = tm("(delta : Int)")
  let preserved = "unusedglob_meminj_preserves_globals(p, tp, used, j)"
  let bounds = "ple(genv_next(\{ge}), bound) && ple(genv_next(\{tge}), tbound)"
  let old_mapping = "j(b) == SOME((tb, delta))"
  let new_mapping = "j'(b) == SOME((tb, delta))"
  let below = "plt(b, genv_next(\{ge})) || plt(tb, genv_next(\{tge}))"
  lemma(
    "unusedglob_incr_mapping_below",
    unusedglob_programs + "∀ j : \{inj}, ∀ j' : \{inj}, ∀ bound : Positive, ∀ tbound : Positive, inject_incr(j, j') → \{above} → \{bounds} → (∀ b : Positive, ∀ tb : Positive, ∀ delta : Int, \{new_mapping} → \{below} → \{old_mapping})",
    seq([
      gens, @tactics.disch_then(extension => @tactics.disch_then(fresh => @tactics.disch_then(bounds => seq([
        gens, @tactics.disch_then(mapped => @tactics.disch_then(low => {
          let point = @kernel.mk_comb(old, nb)
          @tactics.disj_cases_then2(
            absent => {
              let (src, dst) = @bool.conj_pair(@bool.mp(@bool.mp(@bool.specl(
                @list.List([nb, ntb, delta]), fresh,
              ), absent), mapped))
              let (left_bound, right_bound) = @bool.conj_pair(bounds)
              let contradiction = (ineq : @kernel.Thm, bound1 : @kernel.Thm, bound2 : @kernel.Thm) => {
                let lt = apply(plt_ple, [ineq, apply(ple_trans, [bound1, bound2])])
                @tactics.contr_tac(@bool.mp(@bool.not_elim(@bool.spec(@kernel.rand(@kernel.concl(lt)), strict)), lt))
              }
              @tactics.disj_cases_then2(
                h => contradiction(h, left_bound, src), h => contradiction(h, right_bound, dst),
              )(low)
            },
            @tactics.x_choose_then(tm("(pair : (Positive, Int))"))(old_entry =>
              @tactics.choose_then(shape => @tactics.choose_then(parts => {
                let entry = rw_rule([parts], old_entry)
                // Use the common target lookup to equate the options.
                let new_entry = @drule.match_mp(rw_rule([incr], extension))(entry)
                let pair_eq = rw_rule([inj_option], @kernel.trans(@equal.sym(new_entry), mapped))
                @tactics.accept_tac(rw_rule([pair_eq], entry))
              })(shape))(@bool.ispec(tm("(pair : (Positive, Int))"), @pair.thm("PAIR_SURJECTIVE")))
            ),
          )(@bool.ispec(point, @ind_types.cases("option")))
        })),
      ])))),
    ]),
  )
  let global_fields = [
    thm("unusedglob_symbols_inject_1"), thm("unusedglob_symbols_inject_2"),
    thm("unusedglob_symbols_inject_3"), thm("unusedglob_defs_inject"), thm("unusedglob_defs_rev_inject"),
  ]
  lemma(
    "unusedglob_preserves_globals_incr",
    prefix + "∀ j : \{inj}, ∀ j' : \{inj}, ∀ bound : Positive, ∀ tbound : Positive, inject_incr(j, j') → \{above} → \{bounds} → \{preserved} → unusedglob_meminj_preserves_globals(p, tp, used, j')",
    seq([
      gens, @tactics.disch_then(ext => @tactics.disch_then(fresh => @tactics.disch_then(bds =>
        @tactics.disch_then(old_globals => {
          let p = tm("(p : \{unusedglob_program})")
          let tp = tm("(tp : \{unusedglob_program})")
          let fixed = @bool.specl(@list.List([
            p, tp, old, tm("(j' : \{inj})"), tm("(bound : Positive)"), tm("(tbound : Positive)"),
          ]), thm("unusedglob_incr_mapping_below"))
          let below_mapping = @bool.mp(@bool.mp(@bool.mp(fixed, ext), fresh), bds)
          let fields = @bool.conjuncts_rule(rw_rule([preserve] + global_fields, old_globals)).to_array()
          let hold = (i : Int, range : String, lookup : String) => seq([
            gens, @tactics.disch_then(mapping => @tactics.disch_then(found => {
              let lt = @drule.match_mp(thm(range))(rw_rule([thm(lookup)], found))
              let guarded = @drule.match_mp(below_mapping)(mapping)
              let side = if i == 4 { @bool.disj2(tm("plt((b : Positive), genv_next(\{ge}))"), lt) }
                else { @bool.disj1(lt, tm("plt((b' : Positive), genv_next(\{tge}))")) }
              let remains = @bool.mp(guarded, side)
              @tactics.accept_tac(apply(fields[i], [remains, found]))
            })),
          ])
          let grows = (exists : @kernel.Thm, varname : String) =>
            @tactics.x_choose_then(tm(varname))(h => {
              let (lookup, mapping) = @bool.conj_pair(h)
              let kept = @drule.match_mp(rw_rule([incr], ext))(mapping)
              seq([@tactics.exists_tac(tm(varname)), @tactics.accept_tac(@bool.conj(lookup, kept))])
            })(exists)
          seq([
            rw([preserve] + global_fields),
            @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
              hold(0, "genv_symb_range", "genv_find_symbol"),
              seq([gens, @tactics.disch_then(kept => @tactics.disch_then(sym => {
                let exists = @bool.mp(@bool.mp(
                  @bool.specl(@list.List([tm("(id : Positive)"), tm("(b : Positive)")]), fields[1]), kept,
                ), sym)
                grows(exists, "(b' : Positive)")
              }))]),
              seq([gens, @tactics.disch_then(sym => grows(@drule.match_mp(fields[2])(sym), "(b : Positive)"))]),
              hold(3, "genv_defs_range", "genv_find_def"),
              hold(4, "genv_defs_range", "genv_find_def"),
            ])),
          ])
        })))),
    ]),
  )
  let weaken_above = @tactics.prove(tm(
    "∀ j : \{inj}, ∀ j' : \{inj}, ∀ bound : Positive, ∀ tbound : Positive, ∀ sp : Positive, ∀ tsp : Positive, plt(sp, bound) → plt(tsp, tbound) → \{above} → \{unusedglob_above("j", "j'", "sp", "tsp")}",
  ), seq([strip, meson([ple_trans, thm("Plt_Ple")])]))
  let stack_args = "∀ j : \{inj}, ∀ s : \{stack}, ∀ ts : \{stack}, ∀ bound : Positive, ∀ tbound : Positive, "
  let premise = "unusedglob_match_stacks(p, tp, used, j, s, ts, bound, tbound)"
  let conclude = "unusedglob_match_stacks(p, tp, used, j', s, ts, bound, tbound)"
  let induction = thm("unusedglob_match_stacks_induct")
  let rules = thm("unusedglob_match_stacks_rules")
  lemma(
    "unusedglob_match_stacks_incr",
    prefix + "∀ j : \{inj}, ∀ j' : \{inj}, inject_incr(j, j') → (∀ s : \{stack}, ∀ ts : \{stack}, ∀ bound : Positive, ∀ tbound : Positive, \{premise} → \{above} → \{conclude})",
    g => {
      let induction_goal = tm(prefix + stack_args + "\{premise} → (∀ j' : \{inj}, inject_incr(j, j') → \{above} → \{conclude})")
      let safe = @tactics.prove(induction_goal, seq([
        @tactics.match_mp_tac(induction),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([
            strip, @tactics.match_mp_tac(@bool.conjunct1(rules)),
            @tactics.thenl(@tactics.conj_tac, @list.List([
              tailcall_apply_facts(thm("unusedglob_preserves_globals_incr"), 2, with_bounds =>
                @tactics.first_assum(left => @tactics.first_assum(right =>
                  tailcall_apply_facts(@drule.match_mp(with_bounds)(@bool.conj(left, right)), 1,
                    h => @tactics.match_accept_tac(h)),
                )),
              ),
              meson([]),
            ])),
          ]),
          seq([
            strip, @tactics.match_mp_tac(@bool.conjunct2(rules)),
            @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
              @tactics.first_assum(ih => tailcall_apply_facts(ih, 1, extends => seq([
                @tactics.match_mp_tac(extends),
                tailcall_apply_facts(weaken_above, 3, h => @tactics.match_accept_tac(h)),
              ]))),
              meson([]),
              meson([incr]),
              tailcall_apply_facts(thm("unusedglob_regset_inject_incr"), 2, h => @tactics.match_accept_tac(h)),
              meson([]),
              meson([]),
            ])),
          ]),
        ])),
      ]))
      seq([
        gens, @tactics.disch_then(ext => seq([
          gens, @tactics.disch_then(hstack => {
            let new_inj = @kernel.rand(@kernel.concl(ext))
            let derived = @drule.match_mp(safe)(hstack)
            @tactics.match_accept_tac(@bool.mp(@bool.spec(new_inj, derived), ext))
          }),
        ])),
      ])(g)
    },
  )
}

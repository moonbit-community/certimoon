// CompCert's common/Smallstep.v (v3.18), the Forward_simulation constructor.
// Coq can existentially quantify the type of its indices. HOL instead uses
// finite histories as a common carrier. For any admissible Coq index type,
// Hilbert choice reconstructs a witness for each initial pair and each
// extension of the history. Pulling back the original order preserves
// well-foundedness, so the closed HOL predicate admits every indexed witness.

///|
let fsim_order : String = "(I, I) -> Bool"

///|
let fsim_states : String = "(I, S, T) -> Bool"

///|
let fsim_context : String = "∀ l2 : Semantics[T, H], ∀ order : \{fsim_order}, ∀ states : \{fsim_states}, "

///|
fn define_smallstep_history() -> Unit raise {
  let index = "smallstep_history_index(l2, order, states, "
  let step = "smallstep_index_advance(l2, order, states, "
  let _ = def("smallstep_index_advance",
    fsim_context + "∀ i : I, ∀ u : T, ∀ s : S, ∀ t : List[Event], ∀ v : T, ∀ j : I, \{step}i, u, s, t, v, j) == ((smallstep_plus_run(l2, u, t, v) || (smallstep_star_run(l2, u, t, v) && order(j, i))) && states(j, s, v))")
  let args = "(Semantics[T, H], \{fsim_order}, \{fsim_states}, \{ss_history}) -> I"
  let rec = @recursion.new_recursive_definition(@ind_types.thm("list_RECURSION"))(tm(
    "(smallstep_history_index : \{args})(l2, order, states, NIL) == select((i : I) => true) && \{index}CONS(a, h)) == (if h == NIL { select((i : I) => states(i, FST(a), SND(SND(a)))) } else { select((j : I) => \{step}\{index}h), SND(SND(HD(h))), FST(a), FST(SND(a)), SND(SND(a)), j)) })",
  ))
  record("smallstep_history_index", rec, kind="definition")
  let _ = def("smallstep_history_match", fsim_context + "∀ h : \{ss_history}, ∀ s : S, ∀ u : T, smallstep_history_match(l2, order, states, h, s, u) == (!(h == NIL) && FST(HD(h)) == s && SND(SND(HD(h))) == u && states(\{index}h), s, u))")
}

///|
fn prove_smallstep_history() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let idx = "smallstep_history_index(l2, order, states, "
  let hm = "smallstep_history_match(l2, order, states, "
  let adv = "smallstep_index_advance(l2, order, states, "
  let fields = [thm("smallstep_history_match"), @ind_types.distinctness("list"), @equal.gsym(@ind_types.distinctness("list")),
    @lists.thm("HD"), @pair.thm("FST"), @pair.thm("SND")]
  let init = lemma("smallstep_history_initial",
    fsim_context + "∀ s : S, ∀ u : T, (∃ j : I, states(j, s, u)) → (∃ h : \{ss_history}, \{hm}h, s, u))",
    seq([gens, @tactics.disch_then(h => seq([
      @tactics.exists_tac(tm("[((s : S), (e0, (u : T)))]")), rw(fields + [thm("smallstep_history_index")]), @tactics.accept_tac(@class.select_rule(h)),
    ]))]))
  let extended = "CONS(((s' : S), ((t : List[Event]), (v : T))), (h : \{ss_history}))"
  let bind = "∀ h : \{ss_history}, ∀ s : S, ∀ u : T, ∀ s' : S, ∀ t : List[Event], ∀ v : T, "
  let witness = "(∃ j : I, \{adv}\{idx}h), u, s', t, v, j))"
  let selected = lemma("smallstep_history_select",
    fsim_context + bind + "\{hm}h, s, u) → \{witness} → \{adv}\{idx}h), u, s', t, v, \{idx}\{extended}))",
    seq([gens, rw([thm("smallstep_history_match")]), @tactics.strip_tac, @tactics.disch_then(ex => seq([
      asm_rw([thm("smallstep_history_index"), @pair.thm("FST"), @pair.thm("SND")]), @tactics.accept_tac(@class.select_rule(ex)),
    ]))]))
  let after = "(smallstep_plus_run(l2, u, t, v) || (smallstep_star_run(l2, u, t, v) && order(\{idx}k), \{idx}h)))) && \{hm}k, s', v)"
  let advance = lemma("smallstep_history_extend",
    fsim_context + bind + "\{hm}h, s, u) → \{witness} → (∃ k : \{ss_history}, \{after})",
    seq([gens, @tactics.disch_then(old => @tactics.disch_then(w => seq([
      @tactics.exists_tac(tm(extended)), rw(fields),
      @tactics.mp_tac(inj_match(selected, [old, w])), rw([thm("smallstep_index_advance")]),
    ])))]))
  let hty = ss_history
  let _ = lemma("smallstep_forward_simulation_intro",
    ss_languages + "∀ order : \{fsim_order}, ∀ states : \{fsim_states}, smallstep_fsim_properties(l1, l2, order, states) → smallstep_forward_simulation(l1, l2)",
    seq([gens, @tactics.disch_then(prop => {
      let q = @simp.rewrite_rule(ths([thm("smallstep_fsim_properties")]))(prop)
      let fields = @bool.conjuncts_rule(q).to_array()
      let order = tm("(order : \{fsim_order})")
      let get = "(smallstep_history_index((l2 : Semantics[T, H]), (order : \{fsim_order}), (states : \{fsim_states})) : (\{hty}) -> I)"
      let index = tm(get)
      let prior = tm("(h : \{hty}) => (k : \{hty}) => (order : \{fsim_order})(\{get}(h), \{get}(k))")
      let match_hist = tm("(smallstep_history_match((l2 : Semantics[T, H]), (order : \{fsim_order}), (states : \{fsim_states})) : (\{hty}, S, T) -> Bool)")
      let old_match = @tactics.prove(
        tm(fsim_context + "∀ h : \{hty}, ∀ s : S, ∀ u : T, \{hm}h, s, u) → states(\{idx}h), s, u)"),
        seq([rw([thm("smallstep_history_match")]), meson([])]),
      )
      let context = @list.List([tm("(l2 : Semantics[T, H])"), order, tm("(states : \{fsim_states})")])
      let initial = @bool.ispecl(context, init)
      let matched = @bool.ispecl(context, old_match)
      let updated = @simp.rewrite_rule(ths([thm("smallstep_index_advance")]))(@bool.ispecl(context, advance))
      return seq([
        rw([thm("smallstep_forward_simulation")]), @tactics.exists_tac(prior), @tactics.exists_tac(match_hist),
        rw([thm("smallstep_fsim_properties")]),
        @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
          @tactics.accept_tac(@simp.rewrite_rule(ths([]))(@drule.match_mp(@bool.ispecl(@list.List([order, index]), @wf.thm("WF_MEASURE_GEN")))(fields[0]))),
          meson([fields[1], initial]), meson([fields[2], matched]),
          seq([gens, @tactics.disch_then(run => seq([gens, @tactics.disch_then(hist => {
            let simulation = inj_match(fields[3], [run, @drule.match_mp(matched)(hist)])
            return @tactics.choose_then(first => @tactics.choose_then(chosen => {
              let args = @basics.strip_comb(@kernel.concl(@bool.conjunct2(chosen))).1.to_array()
              let update = @bool.ispecl(@list.List([args[1], tm("(t : List[Event])"), args[2]]), @drule.match_mp(updated)(hist))
              let (premise, _) = @basics.dest_imp(@kernel.concl(update))
              let after = @bool.mp(update, @bool.exists_rule(premise, args[0], chosen))
              return @tactics.choose_then(result => {
                let k = @basics.strip_comb(@kernel.concl(@bool.conjunct2(result))).1.to_array()[3]
                seq([@tactics.exists_tac(k), @tactics.exists_tac(args[2]), @tactics.accept_tac(result)])
              })(after)
            })(first))(simulation)
          })]))]), @tactics.accept_tac(fields[4]),
        ])),
      ])
    })]))
}

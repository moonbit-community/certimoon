// CompCert's backend/Debugvarproof.v, properties of availability lists.
// Local lemmas expose the head and tail properties of a sorted list and
// the greater-than case of Pos.compare, which is expressed using plt.

///|
fn define_debugvar_wf_avail() -> Unit raise {
  def(
    "debugvar_avail_above",
    "∀ v : Positive, ∀ s : Debugvar_avail, debugvar_avail_above(v, s) == (∀ v' : Positive, ∀ i' : Debugvar_debuginfo, MEM((v', i'), s) → plt(v, v'))",
  )
  relation("debugvar_wf_avail", "(Debugvar_avail) -> Bool", [
    "debugvar_wf_avail(NIL)",
    "debugvar_avail_above(v, s) && debugvar_wf_avail(s) → debugvar_wf_avail(CONS((v, i), s))",
  ])
}

///|
fn prove_debugvar_availability() -> Unit raise {
  let a = "Debugvar_avail"
  let di = "Debugvar_debuginfo"
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  let split_cmp = @tactics.repeat_tac(@class.cond_cases_tac)
  let prove = (s : String, tac : @tactics.Tactic) => @tactics.prove(@common.tm(s), tac)
  let mem = @lists.thm("MEM")
  let pair_inj = @pair.thm("PAIR_EQ")
  let pairs = [@pair.thm("FST"), @pair.thm("SND")]
  let above = thm("debugvar_avail_above")
  let wf = thm("debugvar_wf_avail_rules")
  let inv = thm("debugvar_wf_avail_cases")
  let induct = @tactics.match_mp_tac(thm("debugvar_wf_avail_induct"))
  let set = thm("debugvar_set_state")
  let remove = thm("debugvar_remove_state")
  let join = thm("debugvar_join")
  let join2 = thm("debugvar_join2")
  let not_equal = thm("Plt_ne")
  let trans = thm("Plt_trans")
  let lt_other = () => prove(
    "∀ x : Positive, ∀ y : Positive, !(x == y) && !plt(x, y) → plt(y, x)",
    seq([
      gens, @tactics.disch_then(h => {
        let distinct = @bool.conjunct1(h)
        let injective = @bool.ispecl(@list.List([
          @common.tm("(x : Positive)"), @common.tm("(y : Positive)"),
        ]), thm("pos_to_num_inj"))
        let not_less = @simp.rewrite_rule(@list.List([thm("plt")]))(@bool.conjunct2(h))
        seq([
          @tactics.mp_tac(not_less), @tactics.mp_tac(distinct), @tactics.mp_tac(injective),
          rw([thm("plt")]), @tactics.disch_then(hinj => @tactics.disch_then(hne => {
            let same_number = @common.tm("pos_to_num((x : Positive)) == pos_to_num((y : Positive))")
            let same_positive = @bool.mp(hinj, @kernel.assume_rule(same_number))
            let contradiction = @bool.mp(@bool.not_elim(hne), same_positive)
            let neq = @bool.not_intro(@bool.disch(same_number, contradiction))
            seq([@tactics.mp_tac(neq), @int.arith_tac])
          })),
        ])
      }),
    ]),
  )
  let head_pair = @tactics.struct_cases_tac(@bool.ispec(
    @common.tm("(h : (Positive, Debugvar_debuginfo))"), @pair.thm("PAIR_SURJECTIVE"),
  ))
  let mem_rw = [mem, pair_inj] + pairs
  let wf_cons = () => prove(
    "∀ v : Positive, ∀ i : \{di}, ∀ s : \{a}, debugvar_wf_avail(CONS((v, i), s)) == (debugvar_avail_above(v, s) && debugvar_wf_avail(s))",
    seq([
      gens,
      @tactics.conv_tac(@equal.land_conv(@simp.once_rewrite_conv(@list.List([inv])))),
      rw(tailcall_constructor_rules(["list"]) + [pair_inj]),
      meson([]),
    ]),
  )
  let above_cons = () => prove(
    "∀ v : Positive, ∀ w : Positive, ∀ i : \{di}, ∀ s : \{a}, debugvar_avail_above(v, CONS((w, i), s)) == (plt(v, w) && debugvar_avail_above(v, s))",
    seq([rw([above] + mem_rw), meson([])]),
  )
  let head_member = (definition : @kernel.Thm) => seq([
    @lists.list_induct_tac, rw([definition] + mem_rw),
    head_pair, rw([definition] + mem_rw), split_cmp, asm_rw(mem_rw),
  ])
  lemma(
    "debugvar_set_state_1",
    "∀ v : Positive, ∀ i : \{di}, ∀ s : \{a}, MEM((v, i), debugvar_set_state(v, i, s))",
    seq([@tactics.gen_tac, @tactics.gen_tac, head_member(set)]),
  )
  for (name, definition, args) in [
    ("set", set, "∀ v : Positive, ∀ i : \{di}, "),
    ("remove", remove, "∀ v : Positive, "),
  ] {
    let update = if name == "set" { "debugvar_set_state(v, i, s)" } else { "debugvar_remove_state(v, s)" }
    lemma(
      "debugvar_" + name + "_state_2",
      args + "∀ v' : Positive, ∀ i' : \{di}, ∀ s : \{a}, !(v' == v) → MEM((v', i'), s) → MEM((v', i'), \{update})",
      seq([
        @tactics.gen_tac,
        if name == "set" { @tactics.gen_tac } else { @tactics.all_tac },
        @tactics.gen_tac, @tactics.gen_tac,
        head_member(definition), meson([]),
      ]),
    )
  }
  let membership_case = (definition : @kernel.Thm, facts : Array[@kernel.Thm]) => seq([
    induct, rw([definition] + mem_rw), gens, split_cmp,
    asm_rw(mem_rw), strip, subst_vars(),
    meson(facts + [above, trans, not_equal]),
  ])
  lemma(
    "debugvar_set_state_3",
    "∀ v : Positive, ∀ i : \{di}, ∀ v' : Positive, ∀ i' : \{di}, ∀ s : \{a}, debugvar_wf_avail(s) → MEM((v', i'), debugvar_set_state(v, i, s)) → ((v' == v && i' == i) || (!(v' == v) && MEM((v', i'), s)))",
    seq([
      @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac,
      membership_case(set, []),
    ]),
  )
  lemma(
    "debugvar_wf_set_state",
    "∀ v : Positive, ∀ i : \{di}, ∀ s : \{a}, debugvar_wf_avail(s) → debugvar_wf_avail(debugvar_set_state(v, i, s))",
    g => {
      let cons = wf_cons()
      let above_head = above_cons()
      seq([
        @tactics.gen_tac, @tactics.gen_tac,
        @tactics.thenl(@lists.list_induct_tac, @list.List([
          rw([set, cons, above, wf, mem]),
          seq([
            head_pair, rw([set, cons] + pairs), split_cmp, strip, subst_vars(),
            asm_rw([cons, above_head, wf]),
            meson([above, trans, lt_other(), thm("debugvar_set_state_3")]),
          ]),
        ])),
      ])(g)
    },
  )
  lemma(
    "debugvar_remove_state_3",
    "∀ v : Positive, ∀ v' : Positive, ∀ i' : \{di}, ∀ s : \{a}, debugvar_wf_avail(s) → MEM((v', i'), debugvar_remove_state(v, s)) → !(v' == v) && MEM((v', i'), s)",
    seq([@tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, membership_case(remove, [])]),
  )
  lemma(
    "debugvar_remove_state_1",
    "∀ v : Positive, ∀ i : \{di}, ∀ s : \{a}, debugvar_wf_avail(s) → !MEM((v, i), debugvar_remove_state(v, s))",
    meson([thm("debugvar_remove_state_3")]),
  )
  lemma(
    "debugvar_wf_remove_state",
    "∀ v : Positive, ∀ s : \{a}, debugvar_wf_avail(s) → debugvar_wf_avail(debugvar_remove_state(v, s))",
    g => {
      let cons = wf_cons()
      seq([
        @tactics.gen_tac,
        @tactics.thenl(@lists.list_induct_tac, @list.List([
          rw([remove, wf]),
          seq([
            head_pair, rw([remove, cons] + pairs), split_cmp, strip, subst_vars(),
            asm_rw([cons, wf]),
            meson([above, thm("debugvar_remove_state_3")]),
          ]),
        ])),
      ])(g)
    },
  )
  lemma(
    "debugvar_wf_filter",
    "∀ pred : ((Positive, \{di})) -> Bool, ∀ s : \{a}, debugvar_wf_avail(s) → debugvar_wf_avail(FILTER(pred, s))",
    g => {
      let cons = wf_cons()
      let filter = @lists.thm("FILTER")
      seq([
        @tactics.gen_tac,
        @tactics.thenl(@lists.list_induct_tac, @list.List([
          rw([filter, wf]),
          seq([
            head_pair, rw([filter, cons]), split_cmp,
            rw([cons, above, @lists.thm("MEM_FILTER")]),
            strip, meson([]),
          ]),
        ])),
      ])(g)
    },
  )
  let join_cases = (prefix : Int, inclusion : Bool, facts : Array[@kernel.Thm]) => g => {
    let cons = wf_cons()
    let cons_above = above_cons()
    let greater = lt_other()
    let asymmetric = prove(
      "∀ v : Positive, ∀ w : Positive, plt(v, w) → !plt(w, v)",
      seq([rw([thm("plt")]), @int.arith_tac]),
    )
    let prepare_wf = @tactics.disch_then(h => seq([
      @tactics.assume_tac(h),
      @tactics.strip_assume_tac(@simp.rewrite_rule(@list.List([cons]))(h)),
    ]))
    let expand_membership = @simp.rewrite_rule(@list.List(mem_rw))
    let use_inclusion = tailcall_assume_head("MEM", hm => {
      guard tailcall_head("debugvar_join", @kernel.rand(@kernel.concl(hm))) else {
        raise Failure("expected membership in a join")
      }
      @tactics.first_assum(ih =>
        @tactics.first_assum(hw => {
          guard tailcall_head("debugvar_wf_avail", @kernel.concl(hw)) else {
            raise Failure("expected a well-formed list")
          }
          let accessible = @drule.match_mp(ih)(hw)
          @tactics.first(@list.List([
            goal => @tactics.strip_assume_tac(expand_membership(@drule.match_mp(accessible)(hm)))(goal),
            @tactics.first_assum(hr => {
              let specialized = @drule.match_mp(accessible)(hr)
              @tactics.strip_assume_tac(expand_membership(@drule.match_mp(specialized)(hm)))
            }),
          ]))
        }),
      )
    })
    let with_fact = (statement : @kernel.Term, proof : @tactics.Tactic) =>
      @tactics.thenl(@tactics.subgoal_then(statement, h => @tactics.assume_tac(h)),
        @list.List([proof, @tactics.all_tac]))
    let member_goal = (g : @tactics.Goal) => {
      let args = (t : @kernel.Term) => @basics.strip_comb(t).1.to_array()
      guard tailcall_head("MEM", g.1) else { raise Failure("expected membership") }
      let members = args(g.1)
      guard tailcall_head("debugvar_join", members[1]) else { raise Failure("expected a join") }
      let operands = args(members[1])
      let membership = @common.tm("(MEM : ((Positive, Debugvar_debuginfo), Debugvar_avail) -> Bool)")
      let well_formed = @common.tm("debugvar_wf_avail")
      let member_in = (s : @kernel.Term) => @basics.list_mk_comb(membership, @list.List([members[0], s]))
      let wf1 = @kernel.mk_comb(well_formed, operands[0])
      let wf2 = @kernel.mk_comb(well_formed, operands[1])
      let prove_wf = @simp.asm_simp_tac(@list.List([cons]))
      let prove_membership = seq([
        asm_rw(mem_rw),
        meson([above, asymmetric, not_equal, greater, thm("Plt_strict")]),
      ])
      let specialize = @tactics.first_assum(ih =>
        @tactics.first(@list.List([
          tailcall_apply_facts(ih, 4, h => @tactics.accept_tac(h)),
          tailcall_apply_facts(ih, 3, h => @tactics.accept_tac(h)),
        ])),
      )
      seq([
        with_fact(wf1, prove_wf), with_fact(wf2, prove_wf),
        with_fact(member_in(operands[0]), prove_membership),
        with_fact(member_in(operands[1]), prove_membership),
        specialize,
      ])(g)
    }
    let prove_join_member = @tactics.first(@list.List([
      seq([@tactics.disj1_tac, asm_rw([]), @tactics.no_tac]),
      seq([@tactics.try_tac(@tactics.disj2_tac), member_goal]),
    ]))
    let first = @tactics.every(@list.List(Array::make(prefix, @tactics.gen_tac)))
    let fold_join = @equal.gsym(@bool.conjunct2(join))
    let basic = rw([join, join2, mem, wf] + pairs)
    seq([
      first, @tactics.thenl(@lists.list_induct_tac, @list.List([
        basic,
        seq([
          head_pair, prepare_wf,
          @tactics.thenl(@lists.list_induct_tac, @list.List([
            basic,
            seq([
              head_pair, rw([join, join2] + pairs), split_cmp, subst_vars(),
              @simp.once_rewrite_tac(@list.List([fold_join])),
              prepare_wf,
              asm_rw(mem_rw),
              strip, subst_vars(),
              if inclusion { @tactics.try_tac(use_inclusion) } else { @tactics.all_tac },
              @simp.asm_simp_tac(@list.List(mem_rw + [cons, cons_above])),

              @tactics.first(@list.List([
                if prefix == 2 && !inclusion { prove_join_member } else { @tactics.no_tac },
                meson(facts + [above, asymmetric, not_equal, greater, wf, cons, mem, pair_inj, thm("Plt_strict")]),
              ])),
            ]),
          ])),
        ]),
      ])),
    ])(g)
  }
  lemma(
    "debugvar_join_1",
    "∀ v : Positive, ∀ i : \{di}, ∀ s1 : \{a}, debugvar_wf_avail(s1) → (∀ s2 : \{a}, debugvar_wf_avail(s2) → MEM((v, i), s1) → MEM((v, i), s2) → MEM((v, i), debugvar_join(s1, s2)))",
    join_cases(2, false, []),
  )
  lemma(
    "debugvar_join_2",
    "∀ v : Positive, ∀ i : \{di}, ∀ s1 : \{a}, debugvar_wf_avail(s1) → (∀ s2 : \{a}, debugvar_wf_avail(s2) → MEM((v, i), debugvar_join(s1, s2)) → MEM((v, i), s1) && MEM((v, i), s2))",
    join_cases(2, true, []),
  )
  lemma(
    "debugvar_wf_join",
    "∀ s1 : \{a}, debugvar_wf_avail(s1) → (∀ s2 : \{a}, debugvar_wf_avail(s2) → debugvar_wf_avail(debugvar_join(s1, s2)))",
    join_cases(0, false, [thm("debugvar_join_2")]),
  )
}

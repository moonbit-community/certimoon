// Monotonicity, the good-state invariant and solver correctness.
// CompCert's backend/Kildall.v (v3.18), copyright INRIA.
// Distributed under the INRIA Non-Commercial License Agreement.

///|
fn kildall_have(formula : String, proof : @tactics.Tactic) -> @tactics.Tactic raise {
  @tactics.thenl(
    @tactics.subgoal_then(@common.tm(formula), h => @tactics.assume_tac(h)),
    @list.List([proof, @tactics.all_tac]),
  )
}

///|
fn kildall_spec_at(theorem : @kernel.Thm, arguments : Array[String]) -> @kernel.Thm raise {
  @bool.ispecl(@list.List(arguments.map(@common.tm)), theorem)
}

///|
fn kildall_apply_structures(theorem : String) -> @tactics.Tactic raise {
  let operations = [
    "(eq : (A, A) -> Bool)", "(beq : (A, A) -> Bool)", "(ge : (A, A) -> Bool)", "(bot : A)",
    "(lub : (A, A) -> A)", "(empty : S)", "(add : (Positive, S) -> S)",
    "(pick : (S) -> Option[(Positive, S)])", "(all_nodes : (Ptree_tree[I]) -> S)",
    "(isin : (Positive, S) -> Bool)",
  ]
  let rule = kildall_spec_at(thm(theorem), operations)
  @tactics.first_assum(lat => {
    let with_lat = @drule.match_mp(rule)(lat)
    @tactics.first_assum(ns => @tactics.mp_tac(@drule.match_mp(with_lat)(ns)))
  })
}

///|
fn kildall_graph_at(name : String, values : Array[String], take : @tactics.ThmTactic) -> @tactics.Tactic raise {
  let graph = ["(code : Ptree_tree[I])", "(successors : (I) -> List[Positive])", "(transf : (Positive, A) -> A)"]
  seq([
    kildall_apply_structures(name),
    @tactics.disch_then(rule => take(kildall_spec_at(rule, graph + values))),
  ])
}

///|
fn kildall_assume(label : String) -> @tactics.Tactic {
  @tactics.disch_then(h => @tactics.label_tac(label, h))
}

///|
fn kildall_push_fields() -> @tactics.Tactic raise {
  let fields = [thm("kildall_aval"), thm("kildall_worklist"), thm("kildall_visited")]
  seq([
    kildall_apply_structures("kildall_propagate_succ_list_charact"),
    @tactics.disch_then(char => {
      let at_list = kildall_spec_at(char, [
        "(transf : (Positive, A) -> A)((pc : Positive), kildall_abstr_value((bot : A), pc, (st : \{kildall_state})))",
        "(successors : (I) -> List[Positive])((instr : I))",
        "(\{kildall_adjusted_state} : \{kildall_state})",
      ])
      kildall_label_fields("push", @simp.rewrite_rule(@list.List(fields))(at_list))
    }),
  ])
}

///|
let kildall_good = "kildall_good_state(ge, bot, isin, code, successors, transf"

///|
let kildall_steps = "kildall_steps(\{kildall_step_term}"

///|
fn prove_kildall_state_invariants() -> Unit raise {
  let st = kildall_state
  let step = kildall_step_term
  let args = kildall_structures + "(" + kildall_graph_args
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let fields = [thm("kildall_aval"), thm("kildall_worklist"), thm("kildall_visited")]
  let good = [thm("kildall_good_state"), thm("kildall_gs_stable"), thm("kildall_gs_defined")]
  let stable = (s : String) => "\{kildall_good}, \{s})"
  let incr = (
    $|kildall_optge(ge, ptree_get(n, kildall_aval(s2)), ptree_get(n, kildall_aval(s1))) &&
    $| (kildall_visited(s1)(n) → kildall_visited(s2)(n))
  )
  let from_step = thm("kildall_step_right_cases")
  let enter_graph = seq([
    gens, kildall_assume("lat"), kildall_assume("ns"),
    @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac,
  ])
  lemma("kildall_step_incr",
    "\{args} ∀ n : Positive, ∀ s1 : \{st}, ∀ s2 : \{st}, \{step}(s1) == INR(s2) → \{incr})",
    seq([
      enter_graph, @tactics.gen_tac,
      @tactics.x_gen_tac(@common.tm("(st : \{st})")), @tactics.gen_tac,
      @tactics.disch_then(h =>
        @tactics.x_choose_then(@common.tm("(pc : Positive)"))(
          @tactics.x_choose_then(@common.tm("(remaining : S)"))(fact =>
            @tactics.mp_tac(@bool.conjunct2(fact))))(@drule.match_mp(from_step)(h))),
      @tactics.thenl(@tactics.disch_then(disj => @tactics.disj_cases_tac(disj)), @list.List([
        seq([@tactics.pop_assum(pair => @tactics.subst_all_tac(@bool.conjunct2(pair))),
          rw(fields),
          @tactics.use_then("lat", lat => @tactics.match_accept_tac(@drule.match_mp(thm("kildall_optge_refl"))(lat))),
        ]),
        @tactics.pop_assum(exists_instr =>
          @tactics.x_choose_then(@common.tm("(instr : I)"))(fact => seq([
            @tactics.subst_all_tac(@bool.conjunct2(fact)),
            kildall_push_fields(),
            kildall_only(["push3", "push7"]), op_meson([]),
          ]))(exists_instr)),
      ])),
    ]))
  lemma("kildall_steps_incr",
    "\{args} ∀ n : Positive, ∀ s1 : \{st}, ∀ s2 : \{st}, \{kildall_steps}, s1, s2) → \{incr})",
    seq([
      enter_graph, @tactics.gen_tac,
      @tactics.thenl(seq([@tactics.match_mp_tac(thm("kildall_steps_induct")), @tactics.conj_tac]), @list.List([
        op_meson([thm("kildall_optge_refl")]),
        seq([kildall_apply_structures("kildall_step_incr"), op_meson([thm("kildall_optge_trans")])]),
      ])),
    ]))
  let pick_some = "pick(kildall_worklist(st)) == SOME((pc, remaining))"
  let code_some = "ptree_get(pc, code) == SOME(instr)"
  let pushed = "(\{kildall_pushed_state} : \{st})"
  let pending = "(isin : (Positive, S) -> Bool)((n : Positive), kildall_worklist(\{pushed}))"
  let get = (key : String, state : String) => "ptree_get((\{key} : Positive), kildall_aval(\{state}))"
  let old = "(st : \{st})"
  let old_seen = "kildall_visited(\{old})((n : Positive))"
  let abstr = (state : String) => "kildall_abstr_value((bot : A), (n : Positive), \{state})"
  let av = thm("kildall_abstr_value")
  let pos = "(n : Positive)"
  let opt = @ind_types.injectivity("option")
  let select = (labels : Array[String], extras : Array[@kernel.Thm]) =>
    seq([kildall_only(labels), op_meson(extras)])
  let unchanged = "\{get("n", pushed)} == \{get("n", old)}"
  let edge_approx = (state : String) =>
    "kildall_optge((ge : (A, A) -> Bool), \{get("s", state)}, SOME((transf : (Positive, A) -> A)(\{pos}, \{abstr(old)})))"
  lemma("kildall_step_state_good",
    "\{args} ∀ st : \{st}, ∀ pc : Positive, ∀ remaining : S, ∀ instr : I, \{pick_some} → \{code_some} → \{stable("st")} → \{stable(kildall_pushed_state)})",
    seq([
      enter_graph, gens, kildall_assume("picked"), kildall_assume("instruction"),
      @tactics.disch_then(value =>
        kildall_label_fields("good", @simp.rewrite_rule(@list.List(good))(value))),
      @tactics.use_then("ns", ns => {
        let laws = @simp.rewrite_rule(@list.List([thm("kildall_node_set")]))(ns)
        let pick_law = @bool.conjuncts_rule(laws).to_array()[3]
        let at_pick = kildall_spec_at(pick_law, [
          "kildall_worklist(\{old})", "(pc : Positive)", "(remaining : S)",
        ])
        @tactics.use_then("picked", h => @tactics.label_tac("remaining", @bool.mp(at_pick, h)))
      }),
      @tactics.use_then("lat", lat =>
        @tactics.label_tac("trans", @drule.match_mp(thm("kildall_optge_trans"))(lat))),
      kildall_push_fields(), rw(good),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([
          @tactics.x_gen_tac(@common.tm(pos)), kildall_assume("seen"),
          @tactics.thenl(@class.asm_cases_tac(@common.tm(pending)), @list.List([
            kildall_asm_rw([]),
            seq([
              @tactics.pop_assum(h => @tactics.label_tac("not_pending", h)),
              @tactics.thenl(@tactics.subgoal_then(@common.tm(old_seen), h => @tactics.label_tac("old_seen", h)),
                @list.List([select(["seen", "not_pending", "push8"], []), @tactics.all_tac])),
              kildall_have(unchanged, select(["not_pending", "push4"], [])),
              kildall_have("\{abstr(pushed)} == \{abstr(old)}", seq([
                @simp.once_rewrite_tac(@list.List([av])), kildall_asm_rw([]),
              ])),
              kildall_asm_rw([]), gens, kildall_assume("edge_from"), kildall_assume("edge_to"),
              @tactics.thenl(@class.asm_cases_tac(@common.tm("(n : Positive) == pc")), @list.List([
                seq([
                  @tactics.pop_assum(h => @tactics.label_tac("current", h)),
                  select(["push1", "instruction", "edge_from", "edge_to", "current"], [opt]),
                ]),
                seq([
                  @tactics.pop_assum(h => @tactics.label_tac("other_node", h)),
                  kildall_have(edge_approx(old),
                    select(["good1", "remaining", "push5", "not_pending", "other_node", "edge_from", "edge_to", "old_seen"], [])),
                  @tactics.use_then("trans", rule => {
                    let at_edge = kildall_spec_at(rule, [
                      get("s", pushed), get("s", old),
                      "SOME((transf : (Positive, A) -> A)(\{pos}, \{abstr(old)}))",
                    ])
                    seq([@tactics.mp_tac(at_edge), select(["push3", ""], [])])
                  }),
                ]),
              ])),
            ]),
          ])),
        ]),
        seq([
          gens, kildall_assume("present"),
          kildall_split(get("n", old), "option"),
          @tactics.pop_assum(h => @tactics.label_tac("lookup", h)),
          select(["present", "lookup", "good2", "push7", "push9"], [@ind_types.distinctness("option")]),
        ]),
      ])),
    ]))
  lemma("kildall_step_state_good_2",
    "\{args} ∀ st : \{st}, ∀ pc : Positive, ∀ remaining : S, \{stable("st")} → \{pick_some} → ptree_get(pc, code) == NONE → \{stable(kildall_adjusted_state)})",
    seq([
      rw(good + fields + [thm("kildall_node_set"), thm("kildall_abstr_value")]),
      op_meson([@ind_types.distinctness("option")]),
    ]))
  lemma("kildall_steps_state_good",
    "\{args} ∀ st1 : \{st}, ∀ st2 : \{st}, \{kildall_steps}, st1, st2) → \{stable("st1")} → \{stable("st2")})",
    seq([
      enter_graph,
      @tactics.match_mp_tac(@equal.conv_rule(@equal.depth_conv(@equal.beta_conv), kildall_spec_at(thm("kildall_steps_preserve"), [
        "(\{step} : (\{st}) -> \{kildall_step_result})",
        "(s : \{st}) => \{stable("s")}",
      ]))),
      gens, @tactics.disch_then(h => @tactics.mp_tac(@drule.match_mp(from_step)(h))),
      @tactics.strip_tac, subst_vars(),
      op_meson([thm("kildall_step_state_good"), thm("kildall_step_state_good_2")]),
    ]))
  let start_specs = [
    ("start_state", "∀ enode : Positive, ∀ ev : A, ", "kildall_start_state(empty, add, enode, ev)"),
    ("start_state_nodeset", "∀ enodes : S, ", "kildall_start_state_nodeset(isin, enodes)"),
    ("start_state_allnodes", "", "kildall_start_state_allnodes(all_nodes, code)"),
  ]
  for (name, quantifiers, initial) in start_specs {
    lemma("kildall_" + name + "_good", args + quantifiers + stable(initial) + ")",
      seq([
        rw([thm("kildall_" + name), thm("kildall_node_set"), thm("ptree_gempty"), thm("ptree_gsspec")] +
          good + fields),
        op_meson([@ind_types.distinctness("option")]),
      ]))
  }
  let at_end = "\{stable("st")} → pick(kildall_worklist(st)) == NONE → "
  let reaches_edge = (
    $|ptree_get((n : Positive), (code : Ptree_tree[I])) == SOME((instr : I)) → MEM((s : Positive), (successors : (I) -> List[Positive])(instr)) → kildall_visited((st : \{st}))(n) →
  )
  let edge_result = "kildall_optge(ge, ptree_get(s, kildall_aval(st)), SOME(transf(n, kildall_abstr_value(bot, n, st))))"
  lemma("kildall_final_optge",
    "\{args} ∀ st : \{st}, ∀ n : Positive, ∀ instr : I, ∀ s : Positive, \{at_end}\{reaches_edge}\{edge_result})",
    seq([
      enter_graph, gens,
      @tactics.disch_then(value => @tactics.label_tac("stable",
        @bool.conjunct1(@simp.rewrite_rule(@list.List(good))(value)))),
      kildall_assume("empty"), kildall_assume("at"), kildall_assume("edge"), kildall_assume("old_seen"),
      @tactics.use_then("ns", ns => {
        let laws = @simp.rewrite_rule(@list.List([thm("kildall_node_set")]))(ns)
        let pick_none = @bool.conjuncts_rule(laws).to_array()[2]
        let at_worklist = kildall_spec_at(pick_none, ["kildall_worklist((st : \{st}))", "(n : Positive)"])
        @tactics.use_then("empty", stopped =>
          @tactics.label_tac("not_pending", @bool.mp(at_worklist, stopped)))
      }),
      select(["stable", "at", "edge", "old_seen", "not_pending"], []),
    ]))
  let reachable = "kildall_reachable(code, successors"
  lemma("kildall_reachable_visited",
    "\{args} ∀ st : \{st}, \{at_end}(∀ p : Positive, ∀ q : Positive, \{reachable}, p, q) → kildall_visited(st)(p) → kildall_visited(st)(q)))",
    seq([
      enter_graph, @tactics.gen_tac, kildall_assume("good"), kildall_assume("empty"),
      kildall_have(
        "∀ n : Positive, ∀ instr : I, ∀ s : Positive, \{reaches_edge} kildall_visited((st : \{st}))(s)",
        seq([
          gens, kildall_assume("at"), kildall_assume("edge"), kildall_assume("seen"),
          kildall_graph_at("kildall_final_optge",
            ["(st : \{st})", "(n : Positive)", "(instr : I)", "(s : Positive)"], law =>
              seq([
                @tactics.mp_tac(law),
                kildall_only(["good", "empty", "at", "edge", "seen"]),
                op_meson(good + [thm("kildall_optge_some_iff")]),
              ])),
        ])),
      @tactics.match_mp_tac(thm("kildall_reachable_induct")), op_meson([]),
    ]))
}

///|
fn prove_kildall_solutions() -> Unit raise {
  let st = kildall_state
  let map = kildall_map
  let args = kildall_structures + "(" + kildall_graph_args
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let av = thm("kildall_abstr_value")
  let some = thm("kildall_optge_some_iff")
  let distinct = @ind_types.distinctness("option")
  let defined = thm("kildall_gs_defined")
  let good = thm("kildall_good_state")
  let fields = [thm("kildall_aval"), thm("kildall_worklist"), thm("kildall_visited")]
  let charact = thm("kildall_fixpoint_from_charact")
  let start = "kildall_start_state(empty, add, ep, ev)"
  let starts = [thm("kildall_start_state"), thm("kildall_start_state_nodeset"), thm("kildall_start_state_allnodes")]
  let edge_args = "∀ n : Positive, ∀ instr : I, ∀ s : Positive, "
  let edge = "ptree_get(n, code) == SOME(instr) → MEM(s, successors(instr)) → "
  let answer = "ge(pmap_get(s, res), transf(n, pmap_get(n, res)))"
  let normal_answer = "ge(kildall_abstr_value(bot, s, st), transf(n, kildall_abstr_value(bot, n, st)))"
  let entry_args = "∀ ep : Positive, ∀ ev : A, ∀ res : \{map}, "
  let solution = "kildall_fixpoint(beq, bot, lub, empty, add, pick, code, successors, transf, ep, ev) == SOME(res) → "
  let matches = "ptree_get((n : Positive), kildall_aval((st : \{st})))"
  lemma("kildall_pmap_get_abstr_value",
    "∀ bot : A, ∀ n : Positive, ∀ st : \{st}, pmap_get(n, (bot, kildall_aval(st))) == kildall_abstr_value(bot, n, st)",
    seq([gens, kildall_split(matches, "option"),
      kildall_asm_rw([av, thm("pmap_get"), @pair.thm("FST"), @pair.thm("SND")])]))
  let result = thm("kildall_pmap_get_abstr_value")
  lemma("kildall_optge_abstr_some",
    "∀ ge : (A, A) -> Bool, ∀ bot : A, ∀ st : \{st}, ∀ n : Positive, ∀ x : A, kildall_optge(ge, ptree_get(n, kildall_aval(st)), SOME(x)) → ge(kildall_abstr_value(bot, n, st), x)",
    seq([gens, kildall_split(matches, "option"), kildall_asm_rw([av, some, distinct, @ind_types.injectivity("option")]), op_meson([])]))
  let lookup_ge = thm("kildall_optge_abstr_some")
  let final_state = "∀ st : \{st}, "
  let final_good = "\{kildall_good}, st) → pick(kildall_worklist(st)) == NONE → "
  lemma("kildall_final_visited_solution",
    args + final_state + edge_args + final_good + "kildall_visited(st)(n) → " + edge + normal_answer + ")",
    seq([
      gens, @tactics.disch_tac, @tactics.disch_tac, gens,
      kildall_assume("good"), kildall_assume("empty"), kildall_assume("old_seen"),
      kildall_assume("at"), kildall_assume("edge"),
      @tactics.match_mp_tac(lookup_ge),
      kildall_graph_at("kildall_final_optge",
        ["(st : \{st})", "(n : Positive)", "(instr : I)", "(s : Positive)"], law =>
          seq([@tactics.mp_tac(law), kildall_only(["good", "empty", "old_seen", "at", "edge"]), op_meson([])])),
    ]))
  lemma("kildall_final_solution",
    args + final_state + edge_args + final_good + edge +
    "(∀ n : Positive, eq(transf(n, bot), bot)) → " + normal_answer + ")",
    seq([
      gens, @tactics.disch_tac, @tactics.disch_tac, gens,
      kildall_assume("good"), kildall_assume("empty"), kildall_assume("at"),
      kildall_assume("edge"), kildall_assume("preserves_bot"),
      @tactics.thenl(kildall_split(matches, "option"), @list.List([
        seq([kildall_asm_rw([av]), op_meson([thm("semilattice")])]),
        seq([
          kildall_apply_structures("kildall_final_visited_solution"),
          op_meson([good, defined]),
        ]),
      ])),
    ]))
  // Successful iteration supplies the specific terminal state used in each
  // theorem. The start state is supplied explicitly to the stepping laws.
  let terminal = "(st : \{st})"
  let recover = (variant : String) => seq([
    gens, @tactics.disch_tac, @tactics.disch_tac, gens,
    rw([thm("kildall_fixpoint" + variant)]),
    @tactics.disch_then(h => @tactics.x_choose_then(@common.tm(terminal))(state =>
      seq([kildall_label_fields("final", state), subst_vars(), rw([result])]))(@drule.match_mp(charact)(h))),
  ])
  let initial_good = (variant : String, parameters : Array[String], initial : String) => seq([
    kildall_graph_at("kildall_start_state" + variant + "_good", parameters,
      h => @tactics.label_tac("initial_good", h)),
    kildall_graph_at("kildall_steps_state_good", [initial, terminal], law =>
      @tactics.use_then("final1", steps =>
        @tactics.use_then("initial_good", good =>
          @tactics.label_tac("good", @bool.mp(@bool.mp(law, steps), good))))),
  ])
  let entry = "(\{start} : \{st})"
  let edge_values = [terminal, "(n : Positive)", "(instr : I)", "(s : Positive)"]
  let use_solution = (name : String, labels : Array[String]) =>
    kildall_graph_at(name, edge_values, law =>
      seq([@tactics.mp_tac(law), kildall_only(labels), op_meson([])]))
  let increments = (node : String, initial : String) =>
    kildall_graph_at("kildall_steps_incr", ["(\{node} : Positive)", initial, terminal], law =>
      @tactics.use_then("final1", steps =>
        kildall_label_fields("incr", @simp.rewrite_rule(@list.List(starts + fields + [thm("ptree_gss")]))(@bool.mp(law, steps)))))
  lemma("kildall_fixpoint_solution",
    args + entry_args + edge_args + solution + edge +
    "(∀ n : Positive, eq(transf(n, bot), bot)) → " + answer + ")",
    seq([
      recover(""),
      initial_good("", ["(ep : Positive)", "(ev : A)"], entry),
      kildall_assume("at"), kildall_assume("edge"), kildall_assume("preserves_bot"),
      use_solution("kildall_final_solution", ["good", "final2", "at", "edge", "preserves_bot"]),
    ]))
  lemma("kildall_fixpoint_entry",
    args + entry_args + solution + "ge(pmap_get(ep, res), ev)" + ")",
    seq([
      recover(""),
      increments("ep", entry),
      @tactics.match_mp_tac(lookup_ge),
      kildall_only(["incr1"]), op_meson([]),
    ]))
  lemma("kildall_fixpoint_allnodes_solution",
    args + "∀ res : \{map}, " + edge_args +
    "kildall_fixpoint_allnodes(beq, bot, lub, add, pick, all_nodes, code, successors, transf) == SOME(res) → " + edge + answer + ")",
    seq([
      recover("_allnodes"),
      initial_good("_allnodes", [], "(kildall_start_state_allnodes(all_nodes, (code : Ptree_tree[I])) : \{st})"),
      increments("n", "(kildall_start_state_allnodes(all_nodes, (code : Ptree_tree[I])) : \{st})"),
      kildall_assume("at"), kildall_assume("edge"),
      use_solution("kildall_final_visited_solution", ["good", "final2", "at", "edge", "incr2"]),
    ]))
  lemma("kildall_fixpoint_nodeset_solution",
    args + "∀ enodes : S, ∀ res : \{map}, ∀ e : Positive, " + edge_args +
    "kildall_fixpoint_nodeset(beq, bot, lub, add, pick, isin, code, successors, transf, enodes) == SOME(res) → " +
    "isin(e, enodes) → kildall_reachable(code, successors, e, n) → " + edge + answer + ")",
    seq([
      recover("_nodeset"),
      initial_good("_nodeset", ["(enodes : S)"], "(kildall_start_state_nodeset(isin, enodes) : \{st})"),
      increments("e", "(kildall_start_state_nodeset(isin, enodes) : \{st})"),
      kildall_assume("starts_here"), kildall_assume("reachable"), kildall_assume("at"), kildall_assume("edge"),
      kildall_graph_at("kildall_reachable_visited", [terminal], law =>
        @tactics.use_then("good", good => @tactics.use_then("final2", empty =>
          @tactics.label_tac("reachable_visited", kildall_spec_at(@bool.mp(@bool.mp(law, good), empty),
            ["(e : Positive)", "(n : Positive)"]))))),
      use_solution("kildall_final_visited_solution",
        ["good", "final2", "at", "edge", "incr2", "starts_here", "reachable", "reachable_visited"]),
    ]))
}

///|
fn prove_kildall_fixpoint_invariant() -> Unit raise {
  let st = kildall_state
  let inv = (state : String) =>
    "(∀ index : Positive, P(kildall_abstr_value(bot, index, \{state})))"
  let p_bot = "P(bot)"
  let p_lub = "(∀ x : A, ∀ y : A, P(x) → P(y) → P(lub(x, y)))"
  let p_transf = "(∀ pc : Positive, ∀ instr : I, ∀ x : A, ptree_get(pc, code) == SOME(instr) → P(x) → P(transf(pc, x)))"
  let p = "∀ P : (A) -> Bool, "
  let args = kildall_structures + "(" + kildall_graph_args
  let op_args = "∀ beq : (A, A) -> Bool, ∀ bot : A, ∀ lub : (A, A) -> A, ∀ add : (Positive, S) -> S, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let av = thm("kildall_abstr_value")
  let aval = thm("kildall_aval")
  let start = thm("kildall_start_state")
  let prop = thm("kildall_propagate_succ")
  let prop_list = thm("kildall_propagate_succ_list")
  let start_inv = inv("s")
  let step_inv = inv("kildall_propagate_succ(beq, lub, add, s, v, n)")
  let update_inv = inv("kildall_update(add, s, v, n)")
  let rw_update = [av, aval, thm("kildall_update"), thm("ptree_gsspec")]
  lemma("kildall_update_invariant",
    "∀ bot : A, ∀ add : (Positive, S) -> S, \{p}∀ s : \{st}, ∀ v : A, ∀ n : Positive, \{start_inv} && P(v) → \{update_inv}",
    seq([
      gens, @tactics.disch_then(h => kildall_label_fields("before", h)),
      @tactics.x_gen_tac(@common.tm("(i : Positive)")),
      @class.asm_cases_tac(@common.tm("(i : Positive) == n")),
      kildall_asm_rw(rw_update),
      @tactics.use_then("before1", before => rw([@simp.rewrite_rule(@list.List([av]))(before)])),
    ]))
  let update = thm("kildall_update_invariant")
  let state = "(s : \{st})"
  let key = "(n : Positive)"
  let value = "(v : A)"
  let look = @common.tm("ptree_get(\{key}, kildall_aval(\{state}))")
  let apply_update = (written : String, property : @kernel.Thm) =>
    @tactics.use_then("before", before => {
      let at_update = kildall_spec_at(update, [
        "(bot : A)", "(add : (Positive, S) -> S)", "(P : (A) -> Bool)", state, written, key,
      ])
      @tactics.accept_tac(@bool.mp(at_update, @bool.conj(before, property)))
    })
  let absent_case : @tactics.ThmTactic = lookup => seq([
    rw([prop, lookup]),
    @tactics.use_then("value", property => apply_update(value, property)),
  ])
  let present_case : @tactics.ThmTactic =
    @tactics.x_choose_then(@common.tm("(old : A)"))(lookup => {
      let joined = "(lub : (A, A) -> A)((old : A), \{value})"
      let same_value = @common.tm("(beq : (A, A) -> Bool)((old : A), \{joined})")
      seq([
        rw([prop, lookup]), @class.asm_cases_tac(same_value), kildall_asm_rw([]),
        @tactics.try_tac(@tactics.use_then("before", h => @tactics.accept_tac(h))),
        @tactics.use_then("before", before => {
          let old_value = @simp.rewrite_rule(@list.List([av, lookup]))(@bool.spec(@common.tm(key), before))
          @tactics.use_then("join", join =>
            @tactics.use_then("value", value_prop => {
              let at_join = kildall_spec_at(join, ["(old : A)", value])
              apply_update(joined, @bool.mp(@bool.mp(at_join, old_value), value_prop))
            }))
        }),
      ])
    })
  lemma("kildall_propagate_succ_invariant",
    op_args + p + p_lub + " → " +
    "(∀ s : \{st}, ∀ v : A, ∀ n : Positive, \{start_inv} → P(v) → \{step_inv})",
    seq([
      gens, kildall_assume("join"), gens, kildall_assume("before"), kildall_assume("value"),
      @tactics.disj_cases_then2(absent_case, present_case)(@bool.ispec(look, @ind_types.cases("option"))),
    ]))
  lemma("kildall_propagate_succ_list_invariant",
    op_args + p + p_lub + " → " +
    " (∀ l : List[Positive], ∀ s : \{st}, ∀ v : A, \{inv("s")} → P(v) → \{inv("kildall_propagate_succ_list(beq, lub, add, s, v, l)")})",
    seq([
      gens, kildall_assume("join"),
      @tactics.match_mp_tac(@ind_types.thm("list_INDUCT")),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([rw([prop_list]), op_meson([])]),
        seq([
          @tactics.x_gen_tac(@common.tm("(hd : Positive)")),
          @tactics.x_gen_tac(@common.tm("(tail : List[Positive])")),
          kildall_assume("tail"),
          @tactics.x_gen_tac(@common.tm("(s : \{st})")), @tactics.x_gen_tac(@common.tm("(v : A)")),
          kildall_assume("before"), kildall_assume("value"),
          rw([prop_list]),
          @tactics.use_then("join", join => {
            let step = kildall_spec_at(thm("kildall_propagate_succ_invariant"), [
              "(beq : (A, A) -> Bool)", "(bot : A)", "(lub : (A, A) -> A)",
              "(add : (Positive, S) -> S)", "(P : (A) -> Bool)",
            ])
            let at_head = kildall_spec_at(@bool.mp(step, join),
              ["(s : \{st})", "(v : A)", "(hd : Positive)"])
            @tactics.use_then("before", before => @tactics.use_then("value", value =>
              @tactics.use_then("tail", ih => {
                let at_tail = kildall_spec_at(ih, [
                  "(kildall_propagate_succ(beq, lub, add, (s : \{st}), (v : A), (hd : Positive)) : \{st})", "(v : A)",
                ])
                let head_invariant = @bool.mp(@bool.mp(at_head, before), value)
                @tactics.accept_tac(@bool.mp(@bool.mp(at_tail, head_invariant), value))
              })))
          }),
        ]),
      ])),
    ]))
  let property = "(P : (A) -> Bool)"
  let lattice_ops = ["(beq : (A, A) -> Bool)", "(bot : A)", "(lub : (A, A) -> A)", "(add : (Positive, S) -> S)"]
  let step_ops = lattice_ops + [
    "(pick : (S) -> Option[(Positive, S)])", "(code : Ptree_tree[I])",
    "(successors : (I) -> List[Positive])", "(transf : (Positive, A) -> A)",
  ]
  let after_pick = "(\{kildall_adjusted_state} : \{st})"
  let processed = "(transf : (Positive, A) -> A)((pc : Positive), kildall_abstr_value((bot : A), pc, (st : \{st})))"
  let before_pc = "kildall_abstr_value((bot : A), (pc : Positive), (st : \{st}))"
  lemma("kildall_steps_invariant",
    kildall_step_args + p + p_lub + " → " + p_transf + " → " +
    "(∀ s1 : \{st}, ∀ s2 : \{st}, \{kildall_steps}, s1, s2) → \{inv("s1")} → \{inv("s2")})",
    seq([
      gens, kildall_assume("join"), kildall_assume("transfer"),
      @tactics.match_mp_tac(@equal.conv_rule(@equal.depth_conv(@equal.beta_conv), kildall_spec_at(thm("kildall_steps_preserve"), [
        "(\{kildall_step_term} : (\{st}) -> \{kildall_step_result})",
        "(s : \{st}) => \{inv("s")}",
      ]))),
      @tactics.x_gen_tac(@common.tm("(st : \{st})")),
      @tactics.x_gen_tac(@common.tm("(next : \{st})")),
      @tactics.disch_then(h => @tactics.mp_tac(@drule.match_mp(thm("kildall_step_right_cases"))(h))),
      @tactics.thenl(seq([@tactics.strip_tac, subst_vars(), kildall_assume("before")]), @list.List([
        @tactics.use_then("before", before => rw([av, aval, @simp.rewrite_rule(@list.List([av]))(before)])),
        seq([
          kildall_have(inv(after_pick),
            @tactics.use_then("before", before => rw([av, aval, @simp.rewrite_rule(@list.List([av]))(before)]))),
          @tactics.use_then("join", join => {
            let law = kildall_spec_at(thm("kildall_propagate_succ_list_invariant"), lattice_ops + [property])
            let pushed = kildall_spec_at(@bool.mp(law, join), [
              "(successors : (I) -> List[Positive])((instr : I))", after_pick, processed,
            ])
            @tactics.use_then("transfer", transfer => {
              let at_instruction = kildall_spec_at(transfer, ["(pc : Positive)", "(instr : I)", before_pc])
              @tactics.use_then("before", before => {
                let at_pc = @bool.spec(@common.tm("(pc : Positive)"), before)
                @tactics.first_assum(code_at => {
                  let output = @bool.mp(@bool.mp(at_instruction, code_at), at_pc)
                  @tactics.first_assum(unpopped =>
                    @tactics.accept_tac(@bool.mp(@bool.mp(pushed, unpopped), output)))
                })
              })
            })
          }),
        ]),
      ])),
    ]))
  lemma("kildall_fixpoint_invariant",
    args + "∀ ep : Positive, ∀ ev : A, " + p + p_bot + " → " + p_lub + " → " + p_transf + " → P(ev) → " +
    "(∀ res : \{kildall_map}, ∀ pc : Positive, kildall_fixpoint(beq, bot, lub, empty, add, pick, code, successors, transf, ep, ev) == SOME(res) → P(pmap_get(pc, res)))" + ")",
    seq([
      gens, @tactics.disch_tac, @tactics.disch_tac, gens,
      kildall_assume("bottom"), kildall_assume("join"), kildall_assume("transfer"), kildall_assume("entry"), gens,
      rw([thm("kildall_fixpoint")]),
      @tactics.disch_then(h => @tactics.x_choose_then(@common.tm("(st : \{st})"))(state =>
        kildall_label_fields("done", state))(@drule.match_mp(thm("kildall_fixpoint_from_charact"))(h))),
      subst_vars(), rw([thm("kildall_pmap_get_abstr_value")]),
      kildall_have(inv("(kildall_start_state(empty, add, (ep : Positive), (ev : A)) : \{st})"),
        seq([@tactics.x_gen_tac(@common.tm("(n : Positive)")), @class.asm_cases_tac(@common.tm("(n : Positive) == ep")),
          kildall_asm_rw([start, av, aval, thm("ptree_gsspec"), thm("ptree_gempty")])])),
      @tactics.use_then("join", join => @tactics.use_then("transfer", transfer => {
        let law = kildall_spec_at(thm("kildall_steps_invariant"), step_ops + [property])
        let at_states = kildall_spec_at(@bool.mp(@bool.mp(law, join), transfer), [
          "(kildall_start_state(empty, add, (ep : Positive), (ev : A)) : \{st})", "(st : \{st})",
        ])
        @tactics.use_then("done1", steps => {
          let preserve = @bool.mp(at_states, steps)
          @tactics.first_assum(initial =>
            @tactics.accept_tac(@bool.spec(@common.tm("(pc : Positive)"), @bool.mp(preserve, initial))))
        })
      })),
    ]))
  lemma("kildall_dataflow_solver_satisfied",
    kildall_structures +
    (
      $|kildall_dataflow_solver(eq, beq, ge, bot, lub,
      $|  (code : Ptree_tree[I]) => (successors : (I) -> List[Positive]) =>
      $|  (transf : (Positive, A) -> A) => (ep : Positive) => (ev : A) =>
      $|  kildall_fixpoint(beq, bot, lub, empty, add, pick, code, successors, transf, ep, ev))
    ),
    seq([
      rw([thm("kildall_dataflow_solver")]), gens, kildall_assume("lat"), kildall_assume("ns"),
      @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
        @tactics.use_then("lat", h => @tactics.accept_tac(h)),
        seq([kildall_apply_structures("kildall_fixpoint_solution"), @tactics.disch_then(h => @tactics.accept_tac(h))]),
        seq([kildall_apply_structures("kildall_fixpoint_entry"), @tactics.disch_then(h => @tactics.accept_tac(h))]),
        seq([kildall_apply_structures("kildall_fixpoint_invariant"), @tactics.disch_then(h => @tactics.accept_tac(h))]),
      ])),
    ]))
}

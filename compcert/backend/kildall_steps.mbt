// Step characterization and preservation from CompCert's backend/Kildall.v.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License Agreement.

///|
let kildall_step_term = "kildall_step(beq, bot, lub, add, pick, (code : Ptree_tree[I]), (successors : (I) -> List[Positive]), transf)"

///|
let kildall_step_result : String = "Sum[\{kildall_map}, \{kildall_state}]"

///|
let kildall_graph_step = "beq, bot, lub, add, pick, code, successors, transf"

///|
let kildall_adjusted_state : String = "Kildall_Mkstate(kildall_aval((st : \{kildall_state})), (remaining : S), kildall_visited(st))"

///|
let kildall_pushed_state : String =
  "kildall_propagate_succ_list(beq, lub, add, \{kildall_adjusted_state}, transf(pc, kildall_abstr_value(bot, pc, st)), (successors : (I) -> List[Positive])(instr))"

///|
let kildall_final : String =
  "∃ st : \{kildall_state}, kildall_steps(\{kildall_step_term}, start, st) && pick(kildall_worklist(st)) == NONE && res == (bot, kildall_aval(st))"

///|
fn prove_kildall_steps() -> Unit raise {
  let st = kildall_state
  let map = kildall_map
  let step = kildall_step_term
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let picked = @common.tm("(pick(kildall_worklist((st : \{st}))) : Option[(Positive, S)])")
  let pair = @common.tm("(chosen : (Positive, S))")
  let pc = @common.tm("(pc : Positive)")
  let remaining = @common.tm("(remaining : S)")
  let cases = @tactics.disj_cases_then2(
    eq => @tactics.assume_tac(eq),
    @tactics.x_choose_then(pair)(eq => seq([
      @tactics.assume_tac(eq),
      @tactics.x_choose_then(pc)(@tactics.x_choose_then(remaining)(h => @tactics.subst_all_tac(h)))(
        @bool.ispec(pair, @pair.thm("PAIR_SURJECTIVE"))),
      kildall_split("ptree_get((pc : Positive), (code : Ptree_tree[I]))", "option"),
    ])),
  )(@bool.ispec(picked, @ind_types.cases("option")))
  let eqs = [thm("kildall_step"), @ind_types.distinctness("sum"), @ind_types.injectivity("sum")]
  lemma("kildall_step_left",
    "\{kildall_step_args} ∀ st : \{st}, ∀ res : \{map}, \{step}(st) == INL(res) → pick(kildall_worklist(st)) == NONE && res == (bot, kildall_aval(st))",
    seq([gens, cases, kildall_asm_rw(eqs), op_meson([])]))
  let left = thm("kildall_step_left")
  lemma("kildall_step_right_cases",
    (
      $|\{kildall_step_args} ∀ st : \{st}, ∀ st' : \{st}, \{step}(st) == INR(st') →
      $| (∃ pc : Positive, ∃ remaining : S, pick(kildall_worklist(st)) == SOME((pc, remaining)) &&
      $|   ((ptree_get(pc, code) == NONE && st' == \{kildall_adjusted_state}) ||
      $|    (∃ instr : I, ptree_get(pc, code) == SOME(instr) && st' == \{kildall_pushed_state})))
    ),
    seq([
      gens, cases, kildall_asm_rw(eqs),
      @tactics.try_tac(seq([
        @tactics.disch_tac,
        @tactics.exists_tac(pc), @tactics.exists_tac(remaining),
        subst_vars(), kildall_asm_rw([]), op_meson([]),
      ])),
    ]))
  let rules = @bool.spec_all(thm("kildall_steps_rules"))
  let base = @bool.gen_all(@bool.conjunct1(rules))
  let right = @bool.gen_all(@bool.conjunct2(rules))
  lemma("kildall_steps_preserve",
    (
      $|∀ step : (\{st}) -> \{kildall_step_result}, ∀ P : (\{st}) -> Bool,
      $| (∀ s1 : \{st}, ∀ s2 : \{st}, step(s1) == INR(s2) → P(s1) → P(s2)) →
      $| (∀ s1 : \{st}, ∀ s2 : \{st}, kildall_steps(step, s1, s2) → P(s1) → P(s2))
    ),
    seq([gens, @tactics.disch_tac, @tactics.match_mp_tac(thm("kildall_steps_induct")), op_meson([])]))
  let at = @common.tm("(a : \{st})")
  let start = @common.tm("(start : \{st})")
  let res = @common.tm("(res : \{map})")
  let transition = @common.tm("(\{step} : (\{st}) -> \{kildall_step_result})")
  let first_step = @kernel.mk_comb(transition, at)
  let progress = @bool.ispec(first_step, @ind_types.cases("sum"))
  let proof_of_step = @tactics.disch_then(reached => {
    let done = @tactics.x_choose_then(@common.tm("(answer : \{map})"))(eq => {
      let result = @drule.match_mp(left)(eq)
      seq([
        rw([eq]),
        @tactics.exists_tac(at),
        rw([reached, result]),
      ])
    })
    let again = @tactics.x_choose_then(@common.tm("(next : \{st})"))(eq => {
      let continued = @drule.match_mp(right)(@bool.conj(reached, eq))
      rw([eq, continued])
    })
    @tactics.disj_cases_then2(done, again)(progress)
  })
  lemma("kildall_fixpoint_from_charact",
    "\{kildall_step_args} ∀ start : \{st}, ∀ res : \{map}, kildall_fixpoint_from(\{kildall_graph_step}, start) == SOME(res) → (\{kildall_final})",
    seq([
      gens, rw([thm("kildall_fixpoint_from")]), @tactics.disch_tac,
      @tactics.mp_tac(@bool.ispecl(@list.List([
        transition,
        @common.tm("(s : \{st}) => kildall_steps(\{step}, (start : \{st}), s)"),
        @common.tm("(res : \{map}) => (\{kildall_final})"),
      ]), thm("primiter_iterate_prop"))),
      @tactics.conv_tac(@equal.depth_conv(@equal.beta_conv)),
      @tactics.thenl(@tactics.ants_tac, @list.List([
        seq([@tactics.x_gen_tac(at), proof_of_step]),
        @tactics.disch_then(returned => {
          let condition = @bool.ispecl(@list.List([start, res]), returned)
          @tactics.first_assum(success => {
            let reached = @bool.mp(condition, success)
            seq([
              @tactics.mp_tac(reached),
              @tactics.thenl(@tactics.ants_tac, @list.List([
                @tactics.match_accept_tac(base),
                @tactics.disch_then(h => @tactics.accept_tac(h)),
              ])),
            ])
          })
        }),
      ])),
    ]))
}

// CompCert v3.18, common/Switch.v, correctness of comparison trees.
// See switch.mbt for authorship and license.

///|
/// Keep the split results as projections. Folding from right to left
/// preserves the first occurrence of a duplicate key in every split.
fn prove_switch_splits() -> Unit raise {
  let fallback = def("switch_action_default", (
    #|(switch_action_default : (Num, Option[Num]) -> Num)(dfl, NONE) == dfl &&
    #|switch_action_default(dfl, SOME(act)) == act
  ))
  let args = "∀ v : Int, ∀ dfl : Num, "
  let pivot = args + "∀ pivot : Int, "
  let table = "∀ cases : Switch_table, switch_target(v, dfl, cases) == "
  let rules = [@pair.thm("FST"), @pair.thm("SND"), thm("switch_target"), thm("zmap_gi"), thm("zmap_gsspec"), fallback]
  let eq = "switch_split_eq(pivot, cases)"
  let lt = "switch_split_lt(pivot, cases)"
  let inside = "switch_split_between(md, dfl, ofs, sz, cases)"
  for (kind, count, stmt) in [
    ("eq", 3, pivot + table + (
      $|(if v == pivot { switch_action_default(dfl, FST(\{eq})) } else { switch_target(v, dfl, SND(\{eq})) })
    )),
    ("lt", 3, pivot + table + (
      $|(if v < pivot { switch_target(v, dfl, FST(\{lt})) } else { switch_target(v, dfl, SND(\{lt})) })
    )),
    ("between", 5, args + "∀ md : Int, ∀ ofs : Int, ∀ sz : Int, " + table + (
      $|(if zmod(v - ofs, md) < sz { zmap_get(v, FST(\{inside})) } else { switch_target(v, dfl, SND(\{inside})) })
    )),
  ] {
    let name = "switch_split_" + kind
    let _ = lemma(name + "_prop", stmt, seq([
      @tactics.replicate_tac(count, @tactics.gen_tac), @lists.list_induct_tac,
      asm_rw([thm(name)] + rules),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, asm_rw(rules)])),
      subst_vars(), asm_rw(rules), meson([]),
    ]))
  }
}

///|
/// validate_jumptable checks consecutive entries of the integer map.
fn prove_switch_jumptable() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let aux = thm("list_length_z_aux")
  let shift = @tactics.prove(tm((
    #|∀ tbl : List[Num], ∀ n : Int,
    #|list_length_z_aux(tbl, n + int_of_num(1)) == list_length_z_aux(tbl, n) + int_of_num(1)
  )), seq([@lists.list_induct_tac, asm_rw([aux])]))
  let length = @tactics.prove(tm((
    #|list_length_z((NIL : List[Num])) == int_of_num(0) &&
    #| (∀ h : Num, ∀ t : List[Num], list_length_z(CONS(h, t)) == list_length_z(t) + int_of_num(1))
  )), rw([thm("list_length_z"), aux, shift]))
  let table = "∀ inside : (Num, Ptree_tree[Num]), ∀ tbl : List[Num], "
  let rules = [thm("switch_validate_jumptable"), thm("list_nth_z"), length]
  let next = int_arith_rule("∀ base : Int, ∀ v : Int, base + v == (base + int_of_num(1)) + (v - int_of_num(1))")
  let rec_rule = lemma("switch_validate_jumptable_correct_rec", table + (
    #|∀ base : Int, ∀ v : Int, switch_validate_jumptable(inside, tbl, base) →
    #|int_of_num(0) <= v && v < list_length_z(tbl) →
    #|list_nth_z(tbl, v) == SOME(zmap_get(base + v, inside))
  ), seq([
    @tactics.gen_tac, @tactics.match_mp_tac(@ind_types.thm("list_INDUCT")),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([rw(rules), int_arith()]),
      seq([gens, @tactics.disch_then(ih => seq([
        gens, rw(rules), @tactics.disch_then(h => {
          let (head, tail) = @bool.conj_pair(h)
          let rest = @drule.match_mp(ih)(tail)
          seq([
            @tactics.disch_tac,
            @tactics.thenl(@class.cond_cases_tac, @list.List([
              seq([subst_vars(), rw([head, @int.thm("INT_ADD_RID")])]),
              seq([
                @simp.once_rewrite_tac(ths([@bool.specl(@list.List([tm("(base : Int)"), tm("(v : Int)")]), next)])),
                @tactics.match_mp_tac(rest), asm_int_arith(),
              ]),
            ])),
          ])
        }),
      ]))]),
    ])),
  ]))
  // A wrapped delta for v < ofs cannot enter a non-wrapping table.
  let args = "∀ md : Int, ∀ ofs : Int, ∀ v : Int, ∀ sz : Int, "
  let bounds = (
    #|zmod(v - ofs, md) < sz && int_of_num(0) <= sz && int_of_num(0) <= ofs &&
    #|ofs + sz <= md && int_of_num(0) <= v && v < md
  )
  let delta = (q : String, r : String) => @bool.specl(@list.List([
    tm("(v : Int) - (ofs : Int)"), tm("(md : Int)"), tm(q), tm(r),
  ]), thm("Zmod_unique"))
  let index = lemma("switch_jumptable_index", args + bounds + (
    #| → zmod(v - ofs, md) == v - ofs && int_of_num(0) <= v - ofs && v - ofs < sz
  ), seq([
    gens, @tactics.disch_tac,
    @tactics.thenl(@class.asm_cases_tac(tm("(ofs : Int) <= (v : Int)")), @list.List([
      seq([@tactics.mp_tac(delta("int_of_num(0)", "(v : Int) - (ofs : Int)")), asm_int_arith()]),
      seq([@tactics.mp_tac(delta("int_of_num(0) - int_of_num(1)", "(v : Int) - (ofs : Int) + (md : Int)")), asm_int_arith()]),
    ])),
  ]))
  let add = int_arith_rule("∀ v : Int, ∀ ofs : Int, ofs + (v - ofs) == v")
  let _ = lemma("switch_validate_jumptable_correct", table + args +
    "switch_validate_jumptable(inside, tbl, ofs) → " + bounds + (
      #| → sz <= list_length_z(tbl) → list_nth_z(tbl, zmod(v - ofs, md)) == SOME(zmap_get(v, inside))
    ), seq([
      gens, @tactics.disch_then(valid => @tactics.disch_then(b => {
        let ix = @drule.match_mp(index)(b)
        let inst = @bool.spec(tm("(v : Int) - (ofs : Int)"), @drule.match_mp(rec_rule)(valid))
        seq([
          @tactics.disch_tac, rw([@bool.conjunct1(ix)]), @tactics.match_mp_tac(@simp.rewrite_rule(ths([add]))(inst)),
          @tactics.mp_tac(@bool.conjunct2(ix)), asm_int_arith(),
        ])
      })),
    ]))
}

///|
fn prove_switch_validate() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let args = "∀ md : Int, ∀ dfl : Num, "
  let range = "int_of_num(0) <= v && v < md"
  let validate = thm("switch_validate")
  let run = thm("switch_comptree_match")
  let leaf = seq([
    gens, @tactics.struct_cases_tac(@bool.ispec(tm("(cases : Switch_table)"), @ind_types.cases("list"))),
    rw([validate, run, thm("switch_validate_action"), thm("switch_target")]),
    strip(), asm_rw([]), @class.cond_cases_tac, asm_rw([]), asm_int_arith(),
  ])
  let params = ["(v : Int)", "(dfl : Num)", "(a0 : Int)", "(cases : Switch_table)"].map(tm)
  let eq = @bool.specl(@list.List(params), thm("switch_split_eq_prop"))
  let equal = seq([
    gens, @tactics.disch_then(ih => seq([
      gens, rw([run, validate]), @tactics.subst1_tac(eq), @tactics.disch_then(h => {
        let facts = @bool.conjuncts_rule(h).to_array()
        let child = @drule.match_mp(ih)(facts[3])
        seq([
          rw([facts[2], thm("switch_action_default")]), @tactics.disch_tac, @class.cond_cases_tac,
          rw([]), @tactics.match_mp_tac(child), @tactics.conj_tac,
          rw([thm("switch_refine_low_bound"), thm("switch_refine_high_bound")]),
          @class.cond_cases_tac, asm_int_arith(),
        ])
      }),
    ])),
  ])
  let lt = @bool.specl(@list.List(params), thm("switch_split_lt_prop"))
  let less = seq([
    gens, @tactics.disch_then(ih => seq([
      gens, rw([run, validate]), @tactics.subst1_tac(lt), @tactics.disch_then(h => {
        let facts = @bool.conjuncts_rule(h).to_array()
        let (l, r) = @bool.conj_pair(ih)
        seq([
          @tactics.disch_tac, @tactics.thenl(@class.cond_cases_tac, @list.List([
            seq([rw([]), @tactics.match_mp_tac(@drule.match_mp(l)(facts[2]))]),
            seq([rw([]), @tactics.match_mp_tac(@drule.match_mp(r)(facts[3]))]),
          ])), asm_int_arith(),
        ])
      }),
    ])),
  ])
  let split = @bool.specl(@list.List([
    params[0], params[1], tm("(md : Int)"), params[2], tm("(a1 : Int)"), params[3],
  ]), thm("switch_split_between_prop"))
  let small = @tactics.prove(tm((
    #|∀ x : Int, int_of_num(0) <= x && x < two_power_nat(32) → zmod(x, two_power_nat(32)) == x
  )), seq([
    gens, @tactics.disch_tac, @tactics.mp_tac(@bool.specl(@list.List([
      tm("(x : Int)"), tm("two_power_nat(32)"), tm("int_of_num(0)"), tm("(x : Int)"),
    ]), thm("Zmod_unique"))), asm_int_arith(),
  ]))
  let jump = seq([
    gens, @tactics.disch_then(ih => seq([
      gens, rw([run, validate]), @tactics.subst1_tac(split), @tactics.disch_then(h => {
        let facts = @bool.conjuncts_rule(h).to_array()
        let miss = @drule.match_mp(ih)(facts[8])
        let hit = @drule.match_mp(thm("switch_validate_jumptable_correct"))(facts[7])
        let table = @bool.specl(@list.List([tm("(md : Int)"), tm("(v : Int)"), tm("(a1 : Int)")]), hit)
        let lookup = @simp.rewrite_rule(ths([facts[5]]))(table)
        let checks = [facts[0], facts[2], facts[4], facts[6]].map(@tactics.assume_tac)
        seq([
          @tactics.disch_tac, @tactics.thenl(@class.cond_cases_tac, @list.List([
            seq(checks + [
              have("int_of_num(0) <= zmod(v - a0, md)", seq([
                have("int_of_num(0) < md", asm_int_arith()), asm_simp([thm("zmod_pos")]),
                @tactics.match_mp_tac(@int.thm("INT_REM_POS")), asm_int_arith(),
              ])),
              have("zmod(zmod(v - a0, md), two_power_nat(32)) == zmod(v - a0, md)",
                seq([@tactics.match_mp_tac(small), asm_int_arith()])),
              asm_rw([]), @tactics.match_mp_tac(lookup), asm_int_arith(),
            ]),
            seq([rw([]), @tactics.match_mp_tac(miss), asm_rw([])]),
          ])),
        ])
      }),
    ])),
  ])
  let correct = lemma("switch_validate_correct_rec",
    args + "∀ v : Int, " + range + " → (" + (
      #|∀ t : Switch_comptree, ∀ cases : Switch_table, ∀ lo : Int, ∀ hi : Int,
      #|switch_validate(md, dfl, cases, t, lo, hi) → lo <= v && v <= hi →
      #|switch_comptree_match(md, v, t) == SOME(switch_target(v, dfl, cases)))
    ), seq([
      gens, @tactics.disch_tac, @tactics.match_mp_tac(thm("switch_comptree_induct")),
      @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([leaf, equal, less, jump])),
    ]))
  let _ = lemma("switch_validate_switch_correct",
    args + (
      #|∀ cases : Switch_table, ∀ t : Switch_comptree, switch_validate_switch(md, dfl, cases, t) →
      #|switch_wf_comptree(md, t) && switch_table_tree_agree(md, dfl, cases, t)
    ), seq([
      gens, rw([thm("switch_validate_switch"), thm("switch_table_tree_agree")]),
      @tactics.disch_then(valid => @tactics.thenl(@tactics.conj_tac, @list.List([
        @tactics.accept_tac(@drule.match_mp(thm("switch_validate_wf"))(valid)),
        seq([gens, @tactics.disch_then(b => seq([
          @tactics.match_mp_tac(@drule.match_mp(@drule.match_mp(correct)(b))(valid)), @tactics.mp_tac(b), int_arith(),
        ]))]),
      ]))),
    ]))
}

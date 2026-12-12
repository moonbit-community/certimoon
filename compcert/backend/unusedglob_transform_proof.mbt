// CompCert's backend/Unusedglobproof.v (v3.18), TRANSFORMATION.
// The local add_def notation is the folding function used by ptree_of_list.

///|
fn prove_unusedglob_transformation() -> Unit raise {
  let defs = unusedglob_defs
  let set = unusedglob_set
  let pm = unusedglob_map
  let gd = unusedglob_gd
  let prog = unusedglob_program
  let term = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  let filter = thm("unusedglob_filter_globdefs")
  let append = @lists.thm("APPEND")
  let asm_simp = (facts : Array[@kernel.Thm]) => @simp.asm_simp_tac(@list.List(facts))
  let preserve_accu = "∀ l : \{defs}, ∀ accu1 : \{defs}, ∀ accu2 : \{defs}, ∀ u : \{set}, unusedglob_filter_globdefs(u, APPEND(accu1, accu2), l) == APPEND(unusedglob_filter_globdefs(u, accu1, l), accu2)"
  lemma(
    "unusedglob_filter_globdefs_accu",
    preserve_accu,
    seq([
      @tactics.thenl(@lists.list_induct_tac, @list.List([
        rw([filter]),
        seq([
          gens, rw([filter]),
          @tactics.thenl(@class.cond_cases_tac, @list.List([
            seq([
              @simp.once_rewrite_tac(@list.List([
                @equal.gsym(@bool.ispecl(@list.List([
                  term("(h : (Positive, \{gd}))"), term("(accu1 : \{defs})"), term("(accu2 : \{defs})"),
                ]), @bool.conjunct2(append))),
              ])),
              asm_rw([]),
            ]),
            asm_rw([]),
          ])),
        ]),
      ])),
    ]),
  )
  lemma(
    "unusedglob_filter_globdefs_nil",
    "∀ u : \{set}, ∀ accu : \{defs}, ∀ l : \{defs}, unusedglob_filter_globdefs(u, accu, l) == APPEND(unusedglob_filter_globdefs(u, NIL, l), accu)",
    seq([
      gens,
      @tactics.mp_tac(@bool.ispecl(@list.List([
        term("(l : \{defs})"), term("(NIL : \{defs})"),
        term("(accu : \{defs})"), term("(u : \{set})"),
      ]), thm("unusedglob_filter_globdefs_accu"))),
      rw([append]),
    ]),
  )
  let nil_at_cons = @bool.ispecl(@list.List([
    term("(u : \{set})"), term("(CONS(kv, accu) : \{defs})"),
    term("(l : \{defs})"),
  ]), thm("unusedglob_filter_globdefs_nil"))
  let add_def = "(m : \{pm}) => (kv : (Positive, \{gd})) => ptree_set(FST(kv), SND(kv), m)"
  let fold_call = (l : String, m : String) => "fold_left(\{add_def}, \{l}, \{m})"
  let fold_filter = (m : String) => fold_call("unusedglob_filter_globdefs(u, NIL, l)", m)
  let fold_rev = (m : String) => fold_call("REVERSE(l)", m)
  let get = (m : String) => "ptree_get(id, \{m})"
  let fold = thm("fold_left")
  let fold_app = thm("fold_left_app")
  let rev = @lists.thm("REVERSE")
  let gsspec = thm("ptree_gsspec")
  let remove = @simp.rewrite_rule(@list.List([thm("pset_in")]))(thm("pset_remove_iff"))
  let splitting = seq([gens, rw([filter]), @class.cond_cases_tac, rw([nil_at_cons, fold_app, fold, gsspec])])
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let merge_premises = @tactics.prove(
    term("∀ a : Bool, ∀ b : Bool, ∀ c : Bool, (a → b → c) == (a && b → c)"),
    meson([]),
  )
  let conclude_map = seq([
    asm_rw([]), strip, subst_vars(),
    @tactics.first_assum(ih => @tactics.match_mp_tac(
      @simp.rewrite_rule(@list.List([merge_premises]))(ih),
    )),
    asm_rw([remove]), asm_simp([]),
  ])
  let key_cases = @class.asm_cases_tac(term("(id : Positive) == FST((h : (Positive, \{gd})))"))
  lemma(
    "unusedglob_filter_globdefs_map_1",
    "∀ id : Positive, ∀ l : \{defs}, ∀ u : \{set}, ∀ m1 : \{pm}, pset_mem(id, u) == F → \{get("m1")} == NONE → \{get(fold_filter("m1"))} == NONE",
    seq([
      @tactics.gen_tac,
      @tactics.thenl(@lists.list_induct_tac, @list.List([
        rw([filter, fold]),
        seq([splitting, key_cases, conclude_map]),
      ])),
    ]),
  )
  lemma(
    "unusedglob_filter_globdefs_map_2",
    "∀ id : Positive, ∀ l : \{defs}, ∀ u : \{set}, ∀ m1 : \{pm}, ∀ m2 : \{pm}, pset_mem(id, u) == T → \{get("m1")} == \{get("m2")} → \{get(fold_filter("m1"))} == \{get(fold_rev("m2"))}",
    seq([
      @tactics.gen_tac,
      @tactics.thenl(@lists.list_induct_tac, @list.List([
        rw([filter, rev, fold]),
        seq([rw([rev]), splitting, key_cases, conclude_map]),
      ])),
    ]),
  )
  lemma(
    "unusedglob_filter_globdefs_map",
    "∀ id : Positive, ∀ u : \{set}, ∀ defs : \{defs}, ptree_get(id, ptree_of_list(unusedglob_filter_globdefs(u, NIL, REVERSE(defs)))) == (if pset_mem(id, u) { ptree_get(id, ptree_of_list(defs)) } else { NONE })",
    seq([
      gens, rw([thm("ptree_of_list")]),
      @tactics.thenl(@class.cond_cases_tac, @list.List([
        seq([
          @tactics.mp_tac(@bool.ispecl(@list.List([
            term("(id : Positive)"), term("REVERSE((defs : \{defs}))"), term("(u : \{set})"),
            term("(ptree_empty : \{pm})"), term("(ptree_empty : \{pm})"),
          ]), thm("unusedglob_filter_globdefs_map_2"))),
          asm_rw([@lists.thm("REVERSE_REVERSE")]),
        ]),
        @meson.asm_meson_tac(@list.List([thm("unusedglob_filter_globdefs_map_1"), thm("ptree_gempty")])),
      ])),
    ]),
  )
  let keys = @lists.thm("MAP")
  let mem = @lists.thm("MEM")
  let mem_app = @lists.thm("MEM_APPEND")
  let map_app = @lists.thm("MAP_APPEND")
  let in_mem = thm("pset_in")
  let split_filter = seq([
    gens, rw([filter]), @class.cond_cases_tac,
    rw([nil_at_cons, map_app, keys, mem_app, mem]),
  ])
  lemma(
    "unusedglob_filter_globdefs_domain",
    "∀ id : Positive, ∀ l : \{defs}, ∀ u : \{set}, MEM(id, MAP(FST, unusedglob_filter_globdefs(u, NIL, l))) → pset_in(id, u) && MEM(id, MAP(FST, l))",
    seq([
      @tactics.gen_tac,
      @tactics.thenl(@lists.list_induct_tac, @list.List([
        rw([filter, keys, mem]),
        seq([split_filter, meson([in_mem, thm("pset_remove_3")])]),
      ])),
    ]),
  )
  let nr = thm("list_norepet_cons_iff")
  lemma(
    "unusedglob_filter_globdefs_unique_names",
    "∀ l : \{defs}, ∀ u : \{set}, list_norepet(MAP(FST, unusedglob_filter_globdefs(u, NIL, l)))",
    seq([
      @tactics.thenl(@lists.list_induct_tac, @list.List([
        rw([filter, keys, thm("list_norepet_nil_iff")]),
        seq([
          gens, rw([filter]),
          @tactics.thenl(@class.cond_cases_tac, @list.List([
            seq([
              rw([nil_at_cons, map_app, keys]),
              @tactics.match_mp_tac(thm("list_norepet_append_conj")),
              rw([nr, mem, thm("list_norepet_nil_iff"), thm("list_disjoint")]),
              meson([thm("unusedglob_filter_globdefs_domain"), thm("pset_remove_iff")]),
            ]),
            asm_rw([]),
          ])),
        ]),
      ])),
    ]),
  )
  let success = thm("unusedglob_used_globals_valid")
  let used = "unusedglob_used_globals((p : \{prog}), prog_defmap(p))"
  let res_distinct = @ind_types.distinctness("res")
  let error = [res_distinct, @equal.gsym(res_distinct)]
  lemma(
    "unusedglob_transf_program_match",
    "∀ p : \{prog}, ∀ tp : \{prog}, unusedglob_transform_program(p) == OK(tp) → unusedglob_match_prog(p, tp)",
    seq([
      gens, rw([thm("unusedglob_transform_program")]),
      @tactics.disj_cases_then2(
        eq => rw([eq] + error),
        @tactics.x_choose_then(term("(u : \{set})"))(found => seq([
          rw([found]),
          @tactics.thenl(@class.cond_cases_tac, @list.List([
            seq([
              rw([@ind_types.injectivity("res")]),
              @tactics.disch_then(h => @tactics.subst1_tac(@equal.sym(h))),
              rw([thm("unusedglob_match_prog")]),
              @tactics.exists_tac(term("(u : \{set})")),
              rw([
                thm("unusedglob_match_prog_1"), thm("prog_defs_names"), thm("prog_defs"),
                thm("prog_public"), thm("prog_main"), thm("prog_defmap"),
                thm("unusedglob_filter_globdefs_map"), thm("unusedglob_filter_globdefs_unique_names"),
              ]),
              meson([@drule.match_mp(success)(found)]),
            ]),
            rw(error),
          ])),
        ])),
      )(@bool.ispec(term(used), @ind_types.cases("option"))),
    ]),
  )
}

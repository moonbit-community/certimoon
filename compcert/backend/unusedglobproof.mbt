// CompCert's backend/Unusedglobproof.v (v3.18), by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. Record fields are named predicates or projection lemmas.
// List.incl is expressed as membership implication. The fold lemmas
// below name inductions used inline in Coq's analysis proofs.
// Commutation with linking (line 1278 onward) is outside task 9.5.

///|
let unusedglob_workset = "Unusedglob_workset"

///|
fn define_unusedglob_spec() -> Unit raise {
  let prog = unusedglob_program
  let set = unusedglob_set
  let gd = unusedglob_gd
  let w = unusedglob_workset
  let match_args = "∀ u : \{set}, ∀ p : \{prog}, ∀ tp : \{prog}, "
  def(
    "unusedglob_match_prog_1",
    match_args +
    "unusedglob_match_prog_1(u, p, tp) == (prog_main(tp) == prog_main(p) && prog_public(tp) == prog_public(p) && (∀ id : Positive, ptree_get(id, prog_defmap(tp)) == (if pset_mem(id, u) { ptree_get(id, prog_defmap(p)) } else { NONE })) && list_norepet(prog_defs_names(tp)))",
  )
  def(
    "unusedglob_ref_function",
    "∀ f : Rtl_function, ∀ id : Positive, unusedglob_ref_function(f, id) == (∃ pc : Positive, ∃ i : Rtl_instruction, ptree_get(pc, rtl_fn_code(f)) == SOME(i) && MEM(id, unusedglob_ref_instruction(i)))",
  )
  def(
    "unusedglob_ref_fundef",
    "∀ fd : Fundef[Rtl_function], ∀ id : Positive, unusedglob_ref_fundef(fd, id) == (match fd { Internal(f) => unusedglob_ref_function(f, id); External(ef) => F })",
  )
  def(
    "unusedglob_ref_init",
    "∀ il : List[Init_data], ∀ id : Positive, unusedglob_ref_init(il, id) == (∃ ofs : Word[64], MEM(Init_addrof(id, ofs), il))",
  )
  def(
    "unusedglob_ref_def",
    "∀ gd : \{gd}, ∀ id : Positive, unusedglob_ref_def(gd, id) == (match gd { Gfun(fd) => unusedglob_ref_fundef(fd, id); Gvar(gv) => unusedglob_ref_init(gvar_init(gv), id) })",
  )
  def(
    "unusedglob_used_set_closed",
    "∀ p : \{prog}, ∀ u : \{set}, unusedglob_used_set_closed(p, u) == (∀ id : Positive, ∀ gd : \{gd}, ∀ id' : Positive, pset_in(id, u) → ptree_get(id, prog_defmap(p)) == SOME(gd) → unusedglob_ref_def(gd, id') → pset_in(id', u))",
  )
  def(
    "unusedglob_valid_used_set",
    "∀ p : \{prog}, ∀ u : \{set}, unusedglob_valid_used_set(p, u) == (unusedglob_used_set_closed(p, u) && pset_in(prog_main(p), u) && (∀ id : Positive, MEM(id, prog_public(p)) → pset_in(id, u)) && (∀ id : Positive, pset_in(id, u) → MEM(id, prog_defs_names(p)) || id == prog_main(p)))",
  )
  def(
    "unusedglob_match_prog",
    "∀ p : \{prog}, ∀ tp : \{prog}, unusedglob_match_prog(p, tp) == (∃ u : \{set}, unusedglob_valid_used_set(p, u) && unusedglob_match_prog_1(u, p, tp))",
  )
  def(
    "unusedglob_workset_incl",
    "∀ w1 : \{w}, ∀ w2 : \{w}, unusedglob_workset_incl(w1, w2) == (pset_subset(unusedglob_w_seen(w1), unusedglob_w_seen(w2)) && (∀ id : Positive, MEM(id, unusedglob_w_todo(w1)) → MEM(id, unusedglob_w_todo(w2))) && (∀ id : Positive, pset_in(id, unusedglob_w_seen(w2)) → pset_in(id, unusedglob_w_seen(w1)) || MEM(id, unusedglob_w_todo(w2))))",
  )
  def(
    "unusedglob_workset_invariant",
    "∀ p : \{prog}, ∀ w : \{w}, unusedglob_workset_invariant(p, w) == (∀ id : Positive, ∀ gd : \{gd}, ∀ id' : Positive, pset_in(id, unusedglob_w_seen(w)) → !MEM(id, unusedglob_w_todo(w)) → ptree_get(id, prog_defmap(p)) == SOME(gd) → unusedglob_ref_def(gd, id') → pset_in(id', unusedglob_w_seen(w)))",
  )
}

///|
fn prove_unusedglob_workset() -> Unit raise {
  let w = unusedglob_workset
  let prog = unusedglob_program
  let gd = unusedglob_gd
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  let incl = thm("unusedglob_workset_incl")
  let subset = thm("pset_subset")
  let rules = [incl, subset]
  let seen = thm("unusedglob_w_seen")
  let todo = thm("unusedglob_w_todo")
  let mem = @lists.thm("MEM")
  let in_mem = thm("pset_in")
  let add = thm("unusedglob_add_workset")
  let addlist = thm("unusedglob_addlist_workset")
  let fold = thm("fold_left")
  let pair = [@pair.thm("FST"), @pair.thm("SND")]
  let refl = "unusedglob_workset_incl((w : \{w}), w)"
  lemma(
    "unusedglob_seen_workset_incl",
    "∀ w1 : \{w}, ∀ w2 : \{w}, ∀ id : Positive, unusedglob_workset_incl(w1, w2) → pset_in(id, unusedglob_w_seen(w1)) → pset_in(id, unusedglob_w_seen(w2))",
    seq([rw(rules), meson([])]),
  )
  lemma("unusedglob_workset_incl_refl", "∀ w : \{w}, \{refl}", seq([rw(rules), meson([])]))
  lemma(
    "unusedglob_workset_incl_trans",
    "∀ w1 : \{w}, ∀ w2 : \{w}, ∀ w3 : \{w}, unusedglob_workset_incl(w1, w2) → unusedglob_workset_incl(w2, w3) → unusedglob_workset_incl(w1, w3)",
    seq([rw(rules), meson([])]),
  )
  let refl_th = thm("unusedglob_workset_incl_refl")
  let trans = thm("unusedglob_workset_incl_trans")
  let seen_incl = thm("unusedglob_seen_workset_incl")
  lemma(
    "unusedglob_add_workset_incl",
    "∀ id : Positive, ∀ w : \{w}, unusedglob_workset_incl(w, unusedglob_add_workset(id, w))",
    seq([
      gens, rw([add]), @class.cond_cases_tac,
      rw(rules + [seen, todo, mem, thm("pset_add_iff")]), meson([]),
    ]),
  )
  let add_incl = thm("unusedglob_add_workset_incl")
  lemma(
    "unusedglob_addlist_workset_incl",
    "∀ l : List[Positive], ∀ w : \{w}, unusedglob_workset_incl(w, unusedglob_addlist_workset(l, w))",
    seq([@lists.list_induct_tac, rw([addlist, refl_th]), meson([add_incl, trans])]),
  )
  let addlist_incl = thm("unusedglob_addlist_workset_incl")
  lemma(
    "unusedglob_fold_incl",
    "∀ f : (\{w}, A) -> \{w}, (∀ w : \{w}, ∀ a : A, unusedglob_workset_incl(w, f(w, a))) → (∀ l : List[A], ∀ w : \{w}, unusedglob_workset_incl(w, fold_left(f, l, w)))",
    seq([@tactics.gen_tac, @tactics.disch_tac, @lists.list_induct_tac, rw([fold, refl_th]), meson([trans])]),
  )
  let fold_incl = thm("unusedglob_fold_incl")
  let ref_i = thm("unusedglob_add_ref_instruction")
  let ref_f = thm("unusedglob_add_ref_function")
  let ref_g = thm("unusedglob_add_ref_globvar")
  let ref_d = thm("unusedglob_add_ref_definition")
  let ref_data = thm("unusedglob_add_ref_init_data")
  let initial = thm("unusedglob_initial_workset")
  let di = "List[Init_data]"
  let fi = "(w : \{w}) => (kv : (Positive, Rtl_instruction)) => unusedglob_add_ref_instruction(w, FST(kv), SND(kv))"
  let init_add = "(w : \{w}) => (id : Positive) => unusedglob_add_workset(id, w)"
  let empty = "Unusedglob_Mkworkset(pset_empty, NIL)"
  let specialized_fold = (step : String) => @simp.rewrite_rule(@list.List([]))(
    @bool.ispec(@common.tm(step), fold_incl),
  )
  lemma(
    "unusedglob_instruction_fold_incl",
    "∀ l : List[(Positive, Rtl_instruction)], ∀ w : \{w}, unusedglob_workset_incl(w, fold_left(\{fi}, l, w))",
    seq([@tactics.match_mp_tac(specialized_fold(fi)), rw([ref_i, addlist_incl])]),
  )
  lemma(
    "unusedglob_add_ref_function_incl",
    "∀ f : Rtl_function, ∀ w : \{w}, unusedglob_workset_incl(w, unusedglob_add_ref_function(f, w))",
    rw([ref_f, thm("ptree_fold_spec"), thm("unusedglob_instruction_fold_incl")]),
  )
  lemma(
    "unusedglob_add_ref_init_data_incl",
    "∀ w : \{w}, ∀ i : Init_data, unusedglob_workset_incl(w, unusedglob_add_ref_init_data(w, i))",
    seq([gens, cases_on("i", "Init_data", "init_data"), rw([ref_data, refl_th, add_incl])]),
  )
  let init_data_incl = thm("unusedglob_add_ref_init_data_incl")
  lemma(
    "unusedglob_init_data_fold_incl",
    "∀ l : \{di}, ∀ w : \{w}, unusedglob_workset_incl(w, fold_left(unusedglob_add_ref_init_data, l, w))",
    seq([@tactics.match_mp_tac(specialized_fold("unusedglob_add_ref_init_data")), rw([init_data_incl])]),
  )
  lemma(
    "unusedglob_add_ref_globvar_incl",
    "∀ gv : Globvar[Unit], ∀ w : \{w}, unusedglob_workset_incl(w, unusedglob_add_ref_globvar(gv, w))",
    rw([ref_g, thm("unusedglob_init_data_fold_incl")]),
  )
  let cases_for = (value : String, datatype : String, left : @tactics.ThmTactic, right : @tactics.ThmTactic) =>
    @tactics.disj_cases_then2(left, right)(
      @bool.ispec(@common.tm(value), @ind_types.cases(datatype)),
    )
  let finished = [refl_th, thm("unusedglob_add_ref_function_incl"), thm("unusedglob_add_ref_globvar_incl")]
  lemma(
    "unusedglob_add_ref_definition_incl",
    "∀ pm : \{unusedglob_map}, ∀ id : Positive, ∀ w : \{w}, unusedglob_workset_incl(w, unusedglob_add_ref_definition(pm, id, w))",
    seq([
      gens, rw([ref_d]),
      cases_for(
        "ptree_get((id : Positive), (pm : \{unusedglob_map}))", "option",
        eq => rw([eq] + finished),
        @tactics.x_choose_then(@common.tm("(gd : \{gd})"))(eq => seq([
          rw([eq]),
          cases_for(
            "(gd : \{gd})", "globdef",
            @tactics.x_choose_then(@common.tm("(fd : Fundef[Rtl_function])"))(fundef => seq([
              rw([fundef]),
              @tactics.struct_cases_tac(@bool.ispec(@common.tm("(fd : Fundef[Rtl_function])"), @ind_types.cases("fundef"))),
              rw(finished),
            ])),
            @tactics.choose_then(eq => rw([eq] + finished)),
          ),
        ])),
      ),
    ]),
  )
  lemma(
    "unusedglob_public_fold_incl",
    "∀ l : List[Positive], ∀ w : \{w}, unusedglob_workset_incl(w, fold_left(\{init_add}, l, w))",
    seq([
      @tactics.match_mp_tac(@simp.rewrite_rule(@list.List([]))(@bool.ispec(@common.tm(init_add), fold_incl))),
      rw([add_incl]),
    ]),
  )
  let public_incl = thm("unusedglob_public_fold_incl")
  lemma(
    "unusedglob_initial_workset_incl",
    "∀ p : \{prog}, unusedglob_workset_incl(\{empty}, unusedglob_initial_workset(p))",
    seq([rw([initial]), meson([public_incl, add_incl, trans])]),
  )
  lemma(
    "unusedglob_seen_add_workset",
    "∀ id : Positive, ∀ w : \{w}, pset_in(id, unusedglob_w_seen(unusedglob_add_workset(id, w)))",
    seq([
      gens, rw([add]),
      @tactics.thenl(@class.cond_cases_tac, @list.List([
        asm_rw([in_mem]),
        rw([seen, thm("pset_add_iff")]),
      ])),
    ]),
  )
  let seen_add = thm("unusedglob_seen_add_workset")
  lemma(
    "unusedglob_seen_addlist_workset",
    "∀ id : Positive, ∀ l : List[Positive], ∀ w : \{w}, MEM(id, l) → pset_in(id, unusedglob_w_seen(unusedglob_addlist_workset(l, w)))",
    seq([@tactics.gen_tac, @lists.list_induct_tac, rw([addlist, mem]), meson([addlist_incl, seen_add, seen_incl])]),
  )
  lemma(
    "unusedglob_fold_seen",
    "∀ f : (\{w}, A) -> \{w}, ∀ refs : (A, Positive) -> Bool, (∀ w : \{w}, ∀ a : A, unusedglob_workset_incl(w, f(w, a))) && (∀ w : \{w}, ∀ a : A, ∀ id : Positive, refs(a, id) → pset_in(id, unusedglob_w_seen(f(w, a)))) → (∀ l : List[A], ∀ id : Positive, ∀ w : \{w}, (∃ a : A, MEM(a, l) && refs(a, id)) → pset_in(id, unusedglob_w_seen(fold_left(f, l, w))))",
    seq([
      @tactics.gen_tac, @tactics.gen_tac, @tactics.disch_then(@tactics.strip_assume_tac),
      @lists.list_induct_tac, rw([fold, mem]), meson([fold_incl, seen_incl]),
    ]),
  )
  let fold_seen = thm("unusedglob_fold_seen")
  let selected_fold_seen = (step : String, refs : String) =>
    @simp.rewrite_rule(@list.List([]))(
      @bool.ispecl(@list.List([@common.tm(step), @common.tm(refs)]), fold_seen),
    )
  let seen_addlist = thm("unusedglob_seen_addlist_workset")
  lemma(
    "unusedglob_fold_elements_seen",
    "∀ l : List[(Positive, Rtl_instruction)], ∀ id : Positive, ∀ w : \{w}, (∃ kv : (Positive, Rtl_instruction), MEM(kv, l) && MEM(id, unusedglob_ref_instruction(SND(kv)))) → pset_in(id, unusedglob_w_seen(fold_left(\{fi}, l, w)))",
    seq([
      @tactics.match_mp_tac(selected_fold_seen(fi, "(kv : (Positive, Rtl_instruction)) => (id : Positive) => MEM(id, unusedglob_ref_instruction(SND(kv)))")),
      rw([ref_i, addlist_incl, seen_addlist]),
    ]),
  )
  lemma(
    "unusedglob_seen_add_ref_function",
    "∀ id : Positive, ∀ f : Rtl_function, ∀ w : \{w}, unusedglob_ref_function(f, id) → pset_in(id, unusedglob_w_seen(unusedglob_add_ref_function(f, w)))",
    seq([
      rw([ref_f, thm("unusedglob_ref_function"), thm("ptree_fold_spec")]), gens,
      @tactics.disch_then(@tactics.strip_assume_tac), @tactics.match_mp_tac(thm("unusedglob_fold_elements_seen")),
      meson(pair + [thm("ptree_elements_correct")]),
    ]),
  )
  let init_ref = "(i : Init_data) => (id : Positive) => ∃ ofs : Word[64], i == Init_addrof(id, ofs)"
  lemma(
    "unusedglob_fold_init_seen",
    "∀ l : \{di}, ∀ id : Positive, ∀ w : \{w}, (∃ i : Init_data, MEM(i, l) && (∃ ofs : Word[64], i == Init_addrof(id, ofs))) → pset_in(id, unusedglob_w_seen(fold_left(unusedglob_add_ref_init_data, l, w)))",
    seq([
      @tactics.match_mp_tac(selected_fold_seen("unusedglob_add_ref_init_data", init_ref)),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        rw([init_data_incl]),
        seq([gens, @tactics.disch_then(@tactics.choose_then(h => rw([h, ref_data, seen_add])))]),
      ])),
    ]),
  )
  lemma(
    "unusedglob_seen_add_ref_definition",
    "∀ pm : \{unusedglob_map}, ∀ id : Positive, ∀ gd : \{gd}, ∀ id' : Positive, ∀ w : \{w}, ptree_get(id, pm) == SOME(gd) → unusedglob_ref_def(gd, id') → pset_in(id', unusedglob_w_seen(unusedglob_add_ref_definition(pm, id, w)))",
    seq([
      gens, @tactics.disch_then(h => rw([ref_d, h])),
      cases_on("gd", gd, "globdef"),
      @tactics.try_tac(cases_on("a", "Fundef[Rtl_function]", "fundef")),
      rw([ref_d, ref_g, thm("unusedglob_ref_def"), thm("unusedglob_ref_fundef"), thm("unusedglob_ref_init"), thm("unusedglob_seen_add_ref_function")]),
      meson([thm("unusedglob_fold_init_seen")]),
    ]),
  )
  lemma(
    "unusedglob_seen_main_initial_workset",
    "∀ p : \{prog}, pset_in(prog_main(p), unusedglob_w_seen(unusedglob_initial_workset(p)))",
    rw([initial, seen_add]),
  )
  lemma(
    "unusedglob_fold_public_seen",
    "∀ l : List[Positive], ∀ id : Positive, ∀ w : \{w}, (∃ a : Positive, MEM(a, l) && a == id) → pset_in(id, unusedglob_w_seen(fold_left(\{init_add}, l, w)))",
    seq([
      @tactics.match_mp_tac(selected_fold_seen(init_add, "(a : Positive) => (id : Positive) => a == id")),
      rw([add_incl]), meson([seen_add]),
    ]),
  )
  lemma(
    "unusedglob_seen_public_initial_workset",
    "∀ p : \{prog}, ∀ id : Positive, MEM(id, prog_public(p)) → pset_in(id, unusedglob_w_seen(unusedglob_initial_workset(p)))",
    seq([rw([initial]), meson([thm("unusedglob_fold_public_seen"), add_incl, seen_incl])]),
  )
}

///|
fn prove_unusedglob_analysis() -> Unit raise {
  let prog = unusedglob_program
  let set = unusedglob_set
  let w = unusedglob_workset
  let term = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let mem = @lists.thm("MEM")
  let seen = thm("unusedglob_w_seen")
  let todo = thm("unusedglob_w_todo")
  let incl = thm("unusedglob_workset_incl")
  let subset = thm("pset_subset")
  let invariant = thm("unusedglob_workset_invariant")
  let closure = thm("unusedglob_used_set_closed")
  let step = thm("unusedglob_iter_step")
  let used = thm("unusedglob_used_globals")
  let pm = "prog_defmap((p : \{prog}))"
  let pop = "Unusedglob_Mkworkset(unusedglob_w_seen(w), pending)"
  let inclusion = thm("unusedglob_add_ref_definition_incl")
  let keep = thm("unusedglob_seen_add_ref_definition")
  let pop_incl = (tac : @tactics.ThmTactic) => seq([
    @tactics.mp_tac(@bool.ispecl(@list.List([
      term(pm), term("(head : Positive)"), term(pop),
    ]), inclusion)),
    @tactics.disch_then(tac),
  ])
  let todo_cases = @bool.ispec(
    term("unusedglob_w_todo((w : \{w}))"), @lists.thm("list_CASES"),
  )
  let todo_case = (empty : @tactics.Tactic, cons : @tactics.Tactic) => seq([
    rw([step]),
    @tactics.disj_cases_then2(
      h => seq([rw([h]), empty]),
      @tactics.x_choose_then(term("(head : Positive)"))(
        @tactics.x_choose_then(term("(pending : List[Positive])"))(eq => seq([rw([eq]), cons])),
      ),
    )(todo_cases),
  ])
  let id = term("(id : Positive)")
  let gd = term("(gd : \{unusedglob_gd})")
  let id_next = term("(id' : Positive)")
  let head = term("(head : Positive)")
  let is_pending = term("MEM((id : Positive), (pending : List[Positive]))")
  let is_head = term("(id : Positive) == (head : Positive)")
  let is_queued = term("(id : Positive) == head || MEM(id, (pending : List[Positive]))")
  lemma(
    "unusedglob_iter_step_invariant",
    "∀ p : \{prog}, ∀ w : \{w}, unusedglob_workset_invariant(p, w) → (match unusedglob_iter_step(\{pm}, w) { INL(u) => unusedglob_used_set_closed(p, u); INR(w') => unusedglob_workset_invariant(p, w') })",
    seq([
      gens, @tactics.disch_then(old => @tactics.disj_cases_then2(
        eq => {
          let complete = @simp.rewrite_rule(@list.List([invariant, eq, mem]))(old)
          seq([rw([step, eq, closure]), @tactics.accept_tac(complete)])
        },
        @tactics.x_choose_then(head)(
          @tactics.x_choose_then(term("(pending : List[Positive])"))(eq => seq([
            rw([step, eq, invariant]), gens,
            @tactics.disch_then(found => @tactics.disch_then(not_queued =>
              @tactics.disch_then(definition => @tactics.disch_then(reference => {
                let this_case = @class.asm_cases_tac(term("(id : Positive) == head"))
                @tactics.thenl(this_case, @list.List([
                  @tactics.pop_assum(same => {
                    let binding = @simp.rewrite_rule(@list.List([same]))(definition)
                    @tactics.match_accept_tac(@drule.match_mp(@drule.match_mp(keep)(binding))(reference))
                  }),
                  @tactics.pop_assum(distinct => pop_incl(h => {
                    let fields = @simp.rewrite_rule(@list.List([incl, subset, seen, todo]))(h)
                    let kept_seen = @bool.conjunct1(fields)
                    let kept_todo = @bool.conjunct1(@bool.conjunct2(fields))
                    let track = @bool.conjunct2(@bool.conjunct2(fields))
                    let queued_again = @bool.mp(@bool.spec(id, kept_todo), @kernel.assume_rule(is_pending))
                    let impossible = @bool.mp(@bool.not_elim(not_queued), queued_again)
                    let same = @bool.mp(@bool.not_elim(distinct), @kernel.assume_rule(is_head))
                    let impossible_queue = @bool.disj_cases(@kernel.assume_rule(is_queued), same, impossible)
                    let not_todo = @bool.not_intro(@bool.disch(is_queued, impossible_queue))
                    let earlier = @bool.specl(@list.List([id, gd, id_next]),
                      @simp.rewrite_rule(@list.List([invariant, eq, mem]))(old))
                    @tactics.disj_cases_then2(
                      previous => {
                        let closed = @bool.mp(@bool.mp(@bool.mp(@bool.mp(earlier, previous), not_todo), definition), reference)
                        @tactics.match_accept_tac(@drule.match_mp(kept_seen)(closed))
                      },
                      queued => @tactics.contr_tac(@bool.mp(@bool.not_elim(not_queued), queued)),
                    )(@bool.mp(@bool.spec(id, track), found))
                  })),
                ]))
              })),
            )),
          ])),
        ),
      )(todo_cases)),
    ]),
  )
  let iteration = (pre : String, post : String) => @bool.ispecl(@list.List([
    term("unusedglob_iter_step(\{pm})"), term(pre), term(post),
  ]), thm("primiter_iterate_prop"))
  let initial = "unusedglob_initial_workset((p : \{prog}))"
  lemma(
    "unusedglob_used_globals_sound",
    "∀ p : \{prog}, ∀ u : \{set}, unusedglob_used_globals(p, \{pm}) == SOME(u) → unusedglob_used_set_closed(p, u)",
    seq([
      gens, rw([used]), @tactics.disch_then(h => {
        let iter = iteration("unusedglob_workset_invariant(p)", "unusedglob_used_set_closed(p)")
        seq([
          @tactics.match_mp_tac(@drule.match_mp(
            @drule.match_mp(iter)(@bool.spec(term("(p : \{prog})"), thm("unusedglob_iter_step_invariant"))),
          )(h)),
          @tactics.mp_tac(@bool.spec(term("(p : \{prog})"), thm("unusedglob_initial_workset_incl"))),
          rw([incl, seen, todo, invariant, mem, thm("pset_empty_1")]),
          meson([]),
        ])
      }),
    ]),
  )
  lemma(
    "unusedglob_used_globals_incl",
    "∀ p : \{prog}, ∀ u : \{set}, unusedglob_used_globals(p, \{pm}) == SOME(u) → pset_subset(unusedglob_w_seen(\{initial}), u)",
    seq([
      gens, rw([used]), @tactics.disch_then(h => {
        let pre = "(w : \{w}) => pset_subset(unusedglob_w_seen(\{initial}), unusedglob_w_seen(w))"
        let post = "(u : \{set}) => pset_subset(unusedglob_w_seen(\{initial}), u)"
        let iter = @simp.rewrite_rule(@list.List([]))(iteration(pre, post))
        let pre_step = @tactics.prove(
          term("∀ w : \{w}, (\{pre})(w) → (match unusedglob_iter_step(\{pm}, w) { INL(u) => (\{post})(u); INR(w') => (\{pre})(w') })"),
          seq([
            gens, todo_case(rw([]), seq([
              rw([subset]), strip,
              pop_incl(h => meson([@simp.rewrite_rule(@list.List([incl, subset, seen]))(h)])),
            ])),
          ]),
        )
        seq([
          @tactics.match_mp_tac(@drule.match_mp(
            @drule.match_mp(iter)(@simp.rewrite_rule(@list.List([]))(pre_step)),
          )(h)),
          rw([subset]), meson([]),
        ])
      }),
    ]),
  )
  let valid = thm("unusedglob_valid_used_set")
  let used_args = "∀ p : \{prog}, ∀ u : \{set}, unusedglob_valid_used_set(p, u) → "
  for (name, statement) in [
    ("used_closed", "unusedglob_used_set_closed(p, u)"),
    ("used_main", "pset_in(prog_main(p), u)"),
    ("used_public", "(∀ id : Positive, MEM(id, prog_public(p)) → pset_in(id, u))"),
    ("used_defined", "(∀ id : Positive, pset_in(id, u) → MEM(id, prog_defs_names(p)) || id == prog_main(p))"),
  ] {
    lemma("unusedglob_" + name, used_args + statement, seq([rw([valid]), meson([])]))
  }
  let used_incl = thm("unusedglob_used_globals_incl")
  let defined = thm("unusedglob_global_defined")
  lemma(
    "unusedglob_used_globals_valid",
    "∀ p : \{prog}, ∀ u : \{set}, unusedglob_used_globals(p, \{pm}) == SOME(u) → pset_for_all(unusedglob_global_defined(p, \{pm}), u) == T → unusedglob_valid_used_set(p, u)",
    seq([
      gens, @tactics.disch_then(h => @tactics.disch_then(hall => {
        let closed = @drule.match_mp(thm("unusedglob_used_globals_sound"))(h)
        let subs = @simp.rewrite_rule(@list.List([subset]))(@drule.match_mp(used_incl)(h))
        let all = @drule.match_mp(thm("pset_for_all_2"))(hall)
        seq([
          rw([valid, closed]),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            meson([subs, thm("unusedglob_seen_main_initial_workset")]),
            @tactics.thenl(@tactics.conj_tac, @list.List([
              meson([subs, thm("unusedglob_seen_public_initial_workset")]),
              seq([
                gens, @tactics.disch_then(hid => {
                  let truth = @drule.match_mp(all)(hid)
                  @tactics.mp_tac(@simp.rewrite_rule(@list.List([defined]))(truth))
                }),
                @tactics.disj_cases_tac(@bool.ispec(term("ptree_get((id : Positive), \{pm})"), @ind_types.cases("option"))),
                @tactics.repeat_tac(@tactics.first_assum(h => @tactics.changed_tac(rw([h])))),
                rw([thm("prog_defs_names"), @lists.thm("MEM_MAP")]),
                meson([thm("in_prog_defmap"), @pair.thm("FST")]),
              ]),
            ])),
          ])),
        ])
      })),
    ]),
  )
}

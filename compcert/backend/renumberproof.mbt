// CompCert's backend/Renumberproof.v (v3.18), by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement.
// The section's pnum and reach definitions take the source RTL function
// explicitly. The helpers successors_get, get_renum_node and fold_nodes
// expose the successor lookup and the invariants of the PTree fold over
// elements. The TR_AT tactic is expressed by applications of
// transf_function_at in renumber_simulation.mbt. Commutation with linking
// is outside the port.

///|
fn define_renumberproof() -> Unit raise {
  let prog = "Program[Fundef[Rtl_function], Unit]"
  let fd = "Fundef[Rtl_function]"
  def(
    "renumber_match_prog",
    "∀ p : \{prog}, ∀ tp : \{prog}, renumber_match_prog(p, tp) == match_program(linker_fundef, linker_unit, (ctx : \{prog}) => (f : \{fd}) => (tf : \{fd}) => tf == renumber_transf_fundef(f), (x : Unit) => (y : Unit) => x == y, p, tp)",
  )
  def(
    "renumber_pnum", "∀ f : Rtl_function, renumber_pnum(f) == postorder_postorder(rtl_successors_map(f), rtl_fn_entrypoint(f))",
  )
  def(
    "renumber_reach", "∀ f : Rtl_function, ∀ pc : Positive, renumber_reach(f, pc) == postorder_reachable(rtl_successors_map(f), rtl_fn_entrypoint(f), pc)",
  )
}

///|
fn prove_renumberproof() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (facts : Array[@kernel.Thm]) => {
    @simp.asm_rewrite_tac(@list.List(facts))
  }
  lemma(
    "renumber_transf_program_match",
    "∀ p : Program[Fundef[Rtl_function], Unit], renumber_match_prog(p, renumber_transf_program(p))",
    rw([
      thm("renumber_match_prog"),
      thm("renumber_transf_program"),
      thm("match_transform_program"),
    ]),
  )
  lemma(
    "renumber_sig_preserved",
    "∀ f : Fundef[Rtl_function], rtl_funsig(renumber_transf_fundef(f)) == rtl_funsig(f)",
    seq([
      gens,
      cases_on("f", "Fundef[Rtl_function]", "fundef"),
      rw([
        thm("renumber_transf_fundef"),
        thm("transf_fundef"),
        thm("rtl_funsig"),
        thm("renumber_transf_function"),
        thm("rtl_fn_sig"),
      ]),
    ]),
  )
  lemma(
    "renumber_successors_get",
    "∀ f : Rtl_function, ∀ pc : Positive, ∀ i : Rtl_instruction, ptree_get(pc, rtl_fn_code(f)) == SOME(i) → ptree_get(pc, rtl_successors_map(f)) == SOME(rtl_successors_instr(i))",
    seq([
      strip,
      asm_rw([thm("rtl_successors_map"), thm("ptree_gmap1"), thm("option_map")]),
    ]),
  )
  lemma(
    "renumber_reach_succ",
    "∀ f : Rtl_function, ∀ pc : Positive, ∀ i : Rtl_instruction, ∀ s : Positive, ptree_get(pc, rtl_fn_code(f)) == SOME(i) → MEM(s, rtl_successors_instr(i)) → renumber_reach(f, pc) → renumber_reach(f, s)",
    seq([
      rw([thm("renumber_reach")]),
      strip,
      @tactics.match_mp_tac(@bool.conjunct2(thm("postorder_reachable_rules"))),
      @meson.asm_meson_tac(@list.List([thm("renumber_successors_get")])),
    ]),
  )
}

///|
fn prove_renumber_nodes() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let meson = (facts : Array[@kernel.Thm]) => {
    @meson.asm_meson_tac(@list.List(facts))
  }
  let asm_rw = (facts : Array[@kernel.Thm]) => {
    @simp.asm_rewrite_tac(@list.List(facts))
  }
  let opt_inj = @ind_types.injectivity("option")
  let opt_dist = @ind_types.distinctness("option")
  let code = "Ptree_tree[Rtl_instruction]"
  let numbering = "Ptree_tree[Positive]"
  let inj = "(∀ x1 : Positive, ∀ x2 : Positive, ∀ v : Positive, ptree_get(x1, f) == SOME(v) && ptree_get(x2, f) == SOME(v) → x1 == x2)"
  let node = "((c : \{code}) => (p : (Positive, Rtl_instruction)) => renumber_renum_node(f, c, FST(p), SND(p)))"
  lemma(
    "renumber_get_renum_node",
    "∀ f : \{numbering}, ∀ c : \{code}, ∀ k : Positive, ∀ j : Rtl_instruction, ∀ y : Positive, ptree_get(y, renumber_renum_node(f, c, k, j)) == (if ptree_get(k, f) == SOME(y) { SOME(renumber_renum_instr(f, j)) } else { ptree_get(y, c) })",
    seq([
      gens,
      rw([thm("renumber_renum_node")]),
      @tactics.struct_cases_tac(
        @bool.ispec(
          @common.tm("ptree_get((k : Positive), (f : Ptree_tree[Positive]))"),
          @ind_types.cases("option"),
        ),
      ),
      rw([thm("ptree_gsspec"), opt_inj, opt_dist]),
      @class.cond_cases_tac,
      asm_rw([]),
      meson([]),
    ]),
  )
  let invariant = "(∀ k : Positive, ∀ j : Rtl_instruction, MEM((k, j), l) && ptree_get(k, f) == SOME(y) → j == i)"
  let seen = "((∃ k : Positive, MEM((k, i), l) && ptree_get(k, f) == SOME(y)) || ptree_get(y, c) == SOME(renumber_renum_instr(f, i)))"
  lemma(
    "renumber_fold_nodes",
    "∀ l : List[(Positive, Rtl_instruction)], ∀ c : \{code}, ∀ f : \{numbering}, ∀ y : Positive, ∀ i : Rtl_instruction, \{invariant} && \{seen} → ptree_get(y, fold_left(\{node}, l, c)) == SOME(renumber_renum_instr(f, i))",
    seq([
      @lists.list_induct_tac,
      rw([thm("fold_left"), @lists.thm("MEM")]),
      @tactics.struct_cases_tac(
        @bool.ispec(
          @common.tm("(h : (Positive, Rtl_instruction))"),
          @pair.thm("PAIR_SURJECTIVE"),
        ),
      ),
      rw([@pair.thm("FST"), @pair.thm("SND"), @pair.thm("PAIR_EQ")]),
      gens,
      @tactics.disch_tac,
      @tactics.first_assum(@tactics.match_mp_tac),
      rw([thm("renumber_get_renum_node")]),
      @class.cond_cases_tac,
      asm_rw([]),
      meson([]),
    ]),
  )
  lemma(
    "renumber_renum_cfg_nodes",
    "∀ f : \{numbering}, \{inj} → (∀ c : \{code}, ∀ x : Positive, ∀ y : Positive, ∀ i : Rtl_instruction, ptree_get(x, c) == SOME(i) → ptree_get(x, f) == SOME(y) → ptree_get(y, renumber_renum_cfg(f, c)) == SOME(renumber_renum_instr(f, i)))",
    seq([
      strip,
      rw([thm("renumber_renum_cfg"), thm("ptree_fold_spec")]),
      @tactics.match_mp_tac(thm("renumber_fold_nodes")),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([strip, meson([thm("ptree_elements_complete"), opt_inj])]),
          seq([
            @tactics.disj1_tac,
            @tactics.exists_tac(@common.tm("(x : Positive)")),
            asm_rw([]),
            meson([thm("ptree_elements_correct")]),
          ]),
        ]),
      ),
    ]),
  )
}

///|
fn define_renumber_states() -> Unit raise {
  relation(
    "renumber_match_frames",
    "(Rtl_stackframe, Rtl_stackframe) -> Bool",
    [
      "renumber_reach(f, pc) → renumber_match_frames(Stackframe(res, f, sp, pc, rs), Stackframe(res, renumber_transf_function(f), sp, renumber_renum_pc(renumber_pnum(f), pc), rs))",
    ],
  )
  relation("renumber_match_states", "(Rtl_state, Rtl_state) -> Bool", [
    "list_forall2(renumber_match_frames, stk, stk1) && renumber_reach(f, pc) → renumber_match_states(State(stk, f, sp, pc, rs, m), State(stk1, renumber_transf_function(f), sp, renumber_renum_pc(renumber_pnum(f), pc), rs, m))",
    "list_forall2(renumber_match_frames, stk, stk1) → renumber_match_states(Callstate(stk, f, args, m), Callstate(stk1, renumber_transf_fundef(f), args, m))",
    "list_forall2(renumber_match_frames, stk, stk1) → renumber_match_states(Returnstate(stk, v, m), Returnstate(stk1, v, m))",
  ])
}

///|
fn prove_renumber_states() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (facts : Array[@kernel.Thm]) => {
    @simp.asm_rewrite_tac(@list.List(facts))
  }
  let meson = (facts : Array[@kernel.Thm]) => {
    @meson.asm_meson_tac(@list.List(facts))
  }
  let pnum = thm("renumber_pnum")
  let reach = thm("renumber_reach")
  let code = @tactics.prove(
    @common.tm(
      "∀ f : Rtl_function, rtl_fn_code(renumber_transf_function(f)) == renumber_renum_cfg(renumber_pnum(f), rtl_fn_code(f))",
    ),
    rw([pnum, thm("renumber_transf_function"), thm("rtl_fn_code")]),
  )
  let correct = @tactics.prove(
    @common.tm(
      "∀ f : Rtl_function, (∀ x1 : Positive, ∀ x2 : Positive, ∀ y : Positive, ptree_get(x1, renumber_pnum(f)) == SOME(y) && ptree_get(x2, renumber_pnum(f)) == SOME(y) → x1 == x2) && (∀ x : Positive, renumber_reach(f, x) → !(ptree_get(x, rtl_successors_map(f)) == NONE) → !(ptree_get(x, renumber_pnum(f)) == NONE))",
    ),
    rw([pnum, reach, thm("postorder_postorder_correct")]),
  )
  let ren = @bool.conjunct1(
    @bool.ispec(@common.tm("(f : Rtl_function)"), correct),
  )
  let domain = @bool.conjunct2(
    @bool.ispec(@common.tm("(f : Rtl_function)"), correct),
  )
  let mapped = @bool.ispec(
    @common.tm("ptree_get((pc : Positive), renumber_pnum((f : Rtl_function)))"),
    @ind_types.cases("option"),
  )
  lemma(
    "renumber_transf_function_at",
    "∀ f : Rtl_function, ∀ pc : Positive, ∀ i : Rtl_instruction, ptree_get(pc, rtl_fn_code(f)) == SOME(i) → renumber_reach(f, pc) → ptree_get(renumber_renum_pc(renumber_pnum(f), pc), rtl_fn_code(renumber_transf_function(f))) == SOME(renumber_renum_instr(renumber_pnum(f), i))",
    seq([
      strip,
      @tactics.thenl(
        @tactics.strip_assume_tac(mapped),
        @list.List([
          seq([
            @tactics.mp_tac(@bool.ispec(@common.tm("(pc : Positive)"), domain)),
            asm_rw([
              thm("rtl_successors_map"),
              thm("ptree_gmap1"),
              thm("option_map"),
              @ind_types.distinctness("option"),
            ]),
          ]),
          seq([
            asm_rw([code, thm("renumber_renum_pc")]),
            @tactics.first_assum(hc => {
              @tactics.first_assum(hn => {
                @tactics.accept_tac(
                  @drule.match_mp(
                    @drule.match_mp(
                      @drule.match_mp(thm("renumber_renum_cfg_nodes"))(ren),
                    )(hc),
                  )(hn),
                )
              })
            }),
          ]),
        ]),
      ),
    ]),
  )
  lemma(
    "renumber_transf_final_states",
    "∀ s1 : Rtl_state, ∀ s2 : Rtl_state, ∀ r : Word[32], renumber_match_states(s1, s2) → rtl_final_state(s1, r) → rtl_final_state(s2, r)",
    seq([
      gens,
      rw([thm("rtl_final_state_cases"), thm("renumber_match_states_cases")]),
      strip,
      meson([
        @ind_types.injectivity("rtl_state"),
        @ind_types.distinctness("rtl_state"),
        thm("list_forall2_nil_l"),
      ]),
    ]),
  )
}

///|
fn prove_renumber_globalenvs() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let asm_rw = (facts : Array[@kernel.Thm]) => {
    @simp.asm_rewrite_tac(@list.List(facts))
  }
  let prog = "Program[Fundef[Rtl_function], Unit]"
  let fd = "Fundef[Rtl_function]"
  let rs = "(Val, Ptree_tree[Val])"
  let ctx = "∀ p : \{prog}, ∀ tp : \{prog}, renumber_match_prog(p, tp) → "
  let translate = (name : String) => {
    seq([
      rw([thm("renumber_match_prog")]),
      gens,
      @tactics.disch_then(h => @tactics.accept_tac(@drule.match_mp(thm(name))(h))),
    ])
  }
  lemma(
    "renumber_functions_translated",
    ctx +
    "(∀ v : Val, ∀ f : \{fd}, genv_find_funct(genv_globalenv(p), v) == SOME(f) → genv_find_funct(genv_globalenv(tp), v) == SOME(renumber_transf_fundef(f)))",
    translate("genv_find_funct_transf"),
  )
  lemma(
    "renumber_function_ptr_translated",
    ctx +
    "(∀ b : Positive, ∀ f : \{fd}, genv_find_funct_ptr(genv_globalenv(p), b) == SOME(f) → genv_find_funct_ptr(genv_globalenv(tp), b) == SOME(renumber_transf_fundef(f)))",
    translate("genv_find_funct_ptr_transf"),
  )
  lemma(
    "renumber_symbols_preserved",
    ctx +
    "(∀ id : Positive, genv_find_symbol(genv_globalenv(tp), id) == genv_find_symbol(genv_globalenv(p), id))",
    translate("genv_find_symbol_transf"),
  )
  lemma(
    "renumber_senv_preserved",
    ctx +
    "senv_equiv(genv_to_senv(genv_globalenv(p)), genv_to_senv(genv_globalenv(tp)))",
    translate("genv_senv_transf"),
  )
  lemma(
    "renumber_find_function_translated",
    ctx +
    "(∀ ros : Sum[Positive, Positive], ∀ rs : \{rs}, ∀ f : \{fd}, rtl_find_function(genv_globalenv(p), ros, rs) == SOME(f) → rtl_find_function(genv_globalenv(tp), ros, rs) == SOME(renumber_transf_fundef(f)))",
    seq([
      gens,
      @tactics.disch_then(h => {
        seq([
          gens,
          cases_on("ros", "Sum[Positive, Positive]", "sum"),
          rw([
            thm("rtl_find_function"),
            @drule.match_mp(thm("renumber_symbols_preserved"))(h),
          ]),
          @tactics.first(
            @list.List([
              seq([
                @tactics.disch_then(hf => {
                  @tactics.accept_tac(
                    @drule.match_mp(
                      @drule.match_mp(thm("renumber_functions_translated"))(h),
                    )(hf),
                  )
                }),
              ]),
              seq([
                @tactics.struct_cases_tac(
                  @bool.ispec(
                    @common.tm(
                      "genv_find_symbol(genv_globalenv((p : \{prog})), (a : Positive))",
                    ),
                    @ind_types.cases("option"),
                  ),
                ),
                rw([@ind_types.distinctness("option")]),
                @tactics.disch_then(hf => {
                  @tactics.accept_tac(
                    @drule.match_mp(
                      @drule.match_mp(thm("renumber_function_ptr_translated"))(h),
                    )(hf),
                  )
                }),
              ]),
            ]),
          ),
        ])
      }),
    ]),
  )
  lemma(
    "renumber_transf_initial_states",
    ctx +
    "(∀ s1 : Rtl_state, rtl_initial_state(p, s1) → (∃ s2 : Rtl_state, rtl_initial_state(tp, s2) && renumber_match_states(s1, s2)))",
    seq([
      gens,
      @tactics.disch_then(h => {
        let matched = @simp.rewrite_rule(
          @list.List([thm("renumber_match_prog")]),
        )(h)
        let main = @drule.match_mp(thm("match_program_main"))(matched)
        let inits = @drule.match_mp(thm("genv_init_mem_transf"))(matched)
        let symbols = @drule.match_mp(thm("renumber_symbols_preserved"))(h)
        let ptrs = @drule.match_mp(thm("renumber_function_ptr_translated"))(h)
        return seq([
          gens,
          rw([thm("rtl_initial_state_cases")]),
          @tactics.disch_then(@tactics.strip_assume_tac),
          asm_rw([main, symbols]),
          @meson.asm_meson_tac(
            @list.List([
              inits,
              ptrs,
              thm("renumber_sig_preserved"),
              @bool.conjunct1(
                @bool.conjunct2(thm("renumber_match_states_rules")),
              ),
              @bool.conjunct1(thm("list_forall2_rules")),
            ]),
          ),
        ])
      }),
    ]),
  )
}

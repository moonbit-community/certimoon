// CompCert's backend/CleanupLabelsproof.v (v3.18), by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. The CLEANUP section parameters are explicit where used.
// LabelsetFacts' add and mem laws come from pset. The linking instance is
// omitted, as for Tailcall. The fold invariants are local kernel proofs.

///|
let cleanuplabels_context =
  "∀ p : Linear_program, ∀ tp : Linear_program, cleanuplabels_match_prog(p, tp) → "

///|
fn define_cleanuplabels_proof() -> Unit raise {
  def(
    "cleanuplabels_match_prog",
    (
      #|∀ p : Linear_program, ∀ tp : Linear_program,
      #|cleanuplabels_match_prog(p, tp) == match_program(linker_fundef, linker_unit,
      #|  (ctx : Linear_program) => (f : Linear_fundef) => (tf : Linear_fundef) => tf == cleanuplabels_transf_fundef(f),
      #|  (x : Unit) => (y : Unit) => x == y, p, tp)
    ),
  )
  def(
    "cleanuplabels_instr_branches_to",
    (
      #|∀ i : Linear_instruction, ∀ lbl : Positive,
      #|cleanuplabels_instr_branches_to(i, lbl) == (match i {
      #|  Linear_Lgoto(lbl') => lbl == lbl';
      #|  Linear_Lcond(cond, args, lbl') => lbl == lbl';
      #|  Linear_Ljumptable(arg, tbl) => MEM(lbl, tbl);
      #|  other => F
      #|})
    ),
  )
}

///|
fn prove_cleanuplabels_globalenvs() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ctx = cleanuplabels_context
  let translate = (name : String) => seq([
    rw([thm("cleanuplabels_match_prog")]), gens,
    @tactics.disch_then(h => @tactics.accept_tac(@drule.match_mp(thm(name))(h))),
  ])
  lemma(
    "cleanuplabels_transf_program_match",
    "∀ p : Linear_program, cleanuplabels_match_prog(p, cleanuplabels_transf_program(p))",
    rw([thm("cleanuplabels_match_prog"), thm("cleanuplabels_transf_program"), thm("match_transform_program")]),
  )
  lemma(
    "cleanuplabels_symbols_preserved",
    ctx + "(∀ id : Positive, genv_find_symbol(genv_globalenv(tp), id) == genv_find_symbol(genv_globalenv(p), id))",
    translate("genv_find_symbol_transf"),
  )
  lemma(
    "cleanuplabels_senv_preserved",
    ctx + "senv_equiv(genv_to_senv(genv_globalenv(p)), genv_to_senv(genv_globalenv(tp)))",
    translate("genv_senv_transf"),
  )
  lemma(
    "cleanuplabels_functions_translated",
    ctx + "(∀ v : Val, ∀ f : Linear_fundef, genv_find_funct(genv_globalenv(p), v) == SOME(f) → genv_find_funct(genv_globalenv(tp), v) == SOME(cleanuplabels_transf_fundef(f)))",
    translate("genv_find_funct_transf"),
  )
  lemma(
    "cleanuplabels_function_ptr_translated",
    ctx + "(∀ b : Positive, ∀ f : Linear_fundef, genv_find_funct_ptr(genv_globalenv(p), b) == SOME(f) → genv_find_funct_ptr(genv_globalenv(tp), b) == SOME(cleanuplabels_transf_fundef(f)))",
    translate("genv_find_funct_ptr_transf"),
  )
  lemma(
    "cleanuplabels_sig_function_translated",
    "∀ f : Linear_fundef, linear_funsig(cleanuplabels_transf_fundef(f)) == linear_funsig(f)",
    seq([
      gens, cases_on("f", "Linear_fundef", "fundef"),
      rw([
        thm("cleanuplabels_transf_fundef"), thm("transf_fundef"), thm("linear_funsig"),
        thm("cleanuplabels_transf_function"), thm("linear_fn_sig"),
      ]),
    ]),
  )
  lemma(
    "cleanuplabels_find_function_translated",
    ctx + "(∀ ros : Sum[Mreg, Positive], ∀ ls : Linear_locset, ∀ f : Linear_fundef, linear_find_function(genv_globalenv(p), ros, ls) == SOME(f) → linear_find_function(genv_globalenv(tp), ros, ls) == SOME(cleanuplabels_transf_fundef(f)))",
    seq([
      gens, @tactics.disch_then(h => {
        let sym = @drule.match_mp(thm("cleanuplabels_symbols_preserved"))(h)
        let functions = @drule.match_mp(thm("cleanuplabels_functions_translated"))(h)
        let pointers = @drule.match_mp(thm("cleanuplabels_function_ptr_translated"))(h)
        seq([
          gens, @tactics.thenl(
            cases_on("ros", "Sum[Mreg, Positive]", "sum"),
            @list.List([
              seq([
                rw([thm("linear_find_function")]),
                @tactics.disch_then(hf => @tactics.accept_tac(@drule.match_mp(functions)(hf))),
              ]),
              seq([
                rw([thm("linear_find_function"), sym]),
                @tactics.struct_cases_tac(@bool.ispec(
                  @common.tm("genv_find_symbol(genv_globalenv((p : Linear_program)), (a : Positive))"),
                  @ind_types.cases("option"),
                )),
                rw([@ind_types.distinctness("option")]),
                @tactics.disch_then(hf => @tactics.accept_tac(@drule.match_mp(pointers)(hf))),
              ]),
            ]),
          ),
        ])
      }),
    ]),
  )
}

///|
fn prove_cleanuplabels_branches() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let set = "Ptree_tree[Unit]"
  let add = thm("cleanuplabels_add_label_branched_to")
  let subset = thm("pset_subset")
  let branches = thm("cleanuplabels_instr_branches_to")
  let add_new = thm("pset_add_1")
  let add_old = thm("pset_add_2")
  let itlist = @lists.thm("ITLIST")
  let mem = @lists.thm("MEM")
  let table_incr = () => @tactics.prove(
    @common.tm("∀ tbl : List[Positive], ∀ ls : \{set}, ∀ lbl : Positive, pset_in(lbl, ls) → pset_in(lbl, ITLIST(pset_add, tbl, ls))"),
    seq([@lists.list_induct_tac, rw([itlist]), meson([add_old])]),
  )
  let table_contains = () => @tactics.prove(
    @common.tm("∀ tbl : List[Positive], ∀ ls : \{set}, ∀ lbl : Positive, MEM(lbl, tbl) → pset_in(lbl, ITLIST(pset_add, tbl, ls))"),
    seq([@lists.list_induct_tac, rw([itlist, mem]), meson([add_new, add_old])]),
  )
  lemma(
    "cleanuplabels_add_label_branched_to_incr",
    "∀ ls : \{set}, ∀ i : Linear_instruction, pset_subset(ls, cleanuplabels_add_label_branched_to(ls, i))",
    seq([
      gens, cases_on("i", "Linear_instruction", "linear_instruction"),
      rw([add, subset]), g => meson([add_old, table_incr()])(g),
    ]),
  )
  lemma(
    "cleanuplabels_add_label_branched_to_contains",
    "∀ ls : \{set}, ∀ i : Linear_instruction, ∀ lbl : Positive, cleanuplabels_instr_branches_to(i, lbl) → pset_in(lbl, cleanuplabels_add_label_branched_to(ls, i))",
    seq([
      gens, cases_on("i", "Linear_instruction", "linear_instruction"),
      rw([add, branches]), g => meson([add_new, table_contains()])(g),
    ]),
  )
  let fold = thm("fold_left")
  let collect = "fold_left(cleanuplabels_add_label_branched_to, c, ls)"
  lemma(
    "cleanuplabels_labels_branched_to_correct",
    "∀ c : Linear_code, ∀ i : Linear_instruction, ∀ lbl : Positive, MEM(i, c) → cleanuplabels_instr_branches_to(i, lbl) → pset_in(lbl, cleanuplabels_labels_branched_to(c))",
    g => {
      let incr = @simp.rewrite_rule(@list.List([subset]))(thm("cleanuplabels_add_label_branched_to_incr"))
      let fold_incr = @tactics.prove(
        @common.tm("∀ c : Linear_code, ∀ ls : \{set}, ∀ lbl : Positive, pset_in(lbl, ls) → pset_in(lbl, \{collect})"),
        seq([@lists.list_induct_tac, rw([fold]), meson([incr])]),
      )
      let fold_contains = @tactics.prove(
        @common.tm("∀ c : Linear_code, ∀ ls : \{set}, ∀ i : Linear_instruction, ∀ lbl : Positive, MEM(i, c) → cleanuplabels_instr_branches_to(i, lbl) → pset_in(lbl, \{collect})"),
        seq([
          @lists.list_induct_tac, rw([fold, mem]),
          meson([fold_incr, thm("cleanuplabels_add_label_branched_to_contains")]),
        ]),
      )
      rw([thm("cleanuplabels_labels_branched_to"), fold_contains])(g)
    },
  )
}

///|
fn prove_cleanuplabels_labels() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  let set = "Ptree_tree[Unit]"
  let remove = thm("cleanuplabels_remove_unused_labels")
  let cons = "cleanuplabels_remove_unused_labels(bto, c)"
  let find = thm("linear_find_label")
  let is_label = thm("linear_is_label")
  let opt_distinct = @ind_types.distinctness("option")
  let opt_inj = @ind_types.injectivity("option")
  lemma(
    "cleanuplabels_remove_unused_labels_cons",
    (
      $|∀ bto : \{set}, ∀ i : Linear_instruction, ∀ c : Linear_code,
      $|cleanuplabels_remove_unused_labels(bto, CONS(i, c)) == (match i {
      $|  Linear_Llabel(lbl) => if pset_mem(lbl, bto) { CONS(i, \{cons}) } else { \{cons} };
      $|  other => CONS(i, \{cons})
      $|})
    ),
    rw([remove, thm("list_fold_right_eq"), thm("cleanuplabels_remove_unused")]),
  )
  lemma(
    "cleanuplabels_find_label_commut",
    "∀ lbl : Positive, ∀ bto : \{set}, pset_in(lbl, bto) → (∀ c : Linear_code, ∀ c' : Linear_code, linear_find_label(lbl, c) == SOME(c') → linear_find_label(lbl, cleanuplabels_remove_unused_labels(bto, c)) == SOME(cleanuplabels_remove_unused_labels(bto, c')))",
    seq([
      gens, @tactics.disch_then(h => {
        let kept = @drule.match_mp(thm("pset_mem_1"))(h)
        let simple = seq([rw([find, is_label]), @tactics.first_assum(h => @tactics.match_accept_tac(h))])
        let label = seq([
          @tactics.thenl(@class.asm_cases_tac(@common.tm("(lbl : Positive) == a")), @list.List([
            seq([
              @tactics.pop_assum(eq => {
                let mem = @simp.rewrite_rule(@list.List([eq]))(kept)
                rw([eq, mem, find, is_label, opt_inj])
              }),
              @tactics.disch_then(h => @tactics.subst1_tac(h)), @tactics.refl_tac,
            ]),
            seq([@class.cond_cases_tac, asm_rw([find, is_label]), @tactics.first_assum(h => @tactics.match_accept_tac(h))]),
          ])),
        ])
        let cases = Array::make(13, simple)
        cases[8] = label
        @tactics.thenl(@lists.list_induct_tac, @list.List([
          rw([find, opt_distinct]),
          seq([
            gens, @tactics.thenl(cases_on("h", "Linear_instruction", "linear_instruction"), @list.List(
              cases.map(tac => seq([rw([thm("cleanuplabels_remove_unused_labels_cons")]), tac])),
            )),
          ]),
        ]))
      }),
    ]),
  )
  lemma(
    "cleanuplabels_find_label_translated",
    "∀ f : Linear_function, ∀ i : Linear_instruction, ∀ c' : Linear_code, ∀ lbl : Positive, ∀ c : Linear_code, incl(CONS(i, c'), linear_fn_code(f)) → linear_find_label(lbl, linear_fn_code(f)) == SOME(c) → cleanuplabels_instr_branches_to(i, lbl) → linear_find_label(lbl, linear_fn_code(cleanuplabels_transf_function(f))) == SOME(cleanuplabels_remove_unused_labels(cleanuplabels_labels_branched_to(linear_fn_code(f)), c))",
    seq([
      rw([thm("cleanuplabels_transf_function"), thm("linear_fn_code"), thm("cleanuplabels_cleanup_labels")]),
      gens, @tactics.disch_then(h => {
        let mem = @bool.ispec(@common.tm("(i : Linear_instruction)"),
          @simp.rewrite_rule(@list.List([thm("incl"), @lists.thm("MEM")]))(h),
        )
        let occurs = @simp.rewrite_rule(@list.List([]))(mem)
        let target = @drule.match_mp(thm("cleanuplabels_labels_branched_to_correct"))(occurs)
        @tactics.disch_then(hfind => @tactics.disch_then(hbranch => {
          let keep = @drule.match_mp(target)(hbranch)
          let commute = @drule.match_mp(thm("cleanuplabels_find_label_commut"))(keep)
          @tactics.accept_tac(@drule.match_mp(commute)(hfind))
        }))
      }),
    ]),
  )
  lemma(
    "cleanuplabels_find_label_incl",
    "∀ lbl : Positive, ∀ c : Linear_code, ∀ c' : Linear_code, linear_find_label(lbl, c) == SOME(c') → incl(c', c)",
    seq([
      @tactics.gen_tac, @lists.list_induct_tac, rw([find, opt_distinct]),
      gens, @class.cond_cases_tac, rw([opt_inj]), @tactics.disch_tac,
      meson([thm("incl"), @lists.thm("MEM")]),
    ]),
  )
}

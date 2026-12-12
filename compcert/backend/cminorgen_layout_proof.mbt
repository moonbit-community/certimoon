// Cminorgenproof.v, properties of the compilation environment.
// See cminorgen.mbt for the license. As in Postorder, count whole
// elements, so variables of equal size retain their multiplicities.

///|
fn prove_cminorgen_varsort() -> Unit raise {
  let ps = "List[(Positive, Int)]"
  let stack = "List[Option[\{ps}]]"
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let asm_rw = (rules : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(rules))
  lemma("cminorgen_varorder_leb_total",
    "∀ x : (Positive, Int), ∀ y : (Positive, Int), cminorgen_varorder_leb(x, y) || cminorgen_varorder_leb(y, x)",
    seq([rw([thm("cminorgen_varorder_leb")]), @int.int_arith_tac]))
  let count = @morelist.thm("COUNT")
  let count_cons = @tactics.prove(
    @common.tm("∀ x : A, ∀ h : A, ∀ t : List[A], COUNT(x, CONS(h, t)) == (if x == h { 1 } else { 0 }) + COUNT(x, t)"),
    seq([gens, rw([count]), @class.cond_cases_tac, @int.arith_tac]),
  )
  let add_zero = @arith.thm("ADD_CLAUSES")
  let merge = thm("cminorgen_varsort_merge")
  lemma(
    "cminorgen_varsort_merge_count",
    "∀ l1 : \{ps}, ∀ l2 : \{ps}, ∀ x : (Positive, Int), COUNT(x, cminorgen_varsort_merge(l1, l2)) == COUNT(x, l1) + COUNT(x, l2)",
    seq([
      @lists.list_induct_tac,
      rw([merge, count, add_zero]),
      @lists.list_induct_tac,
      rw([merge, count, add_zero]),
      @class.cond_cases_tac,
      asm_rw([count_cons]),
      @int.arith_tac,
    ]),
  )
  let merge_count = thm("cminorgen_varsort_merge_count")
  let merge_stack = thm("cminorgen_varsort_merge_stack")
  let merge_list_to_stack = thm("cminorgen_varsort_merge_list_to_stack")
  lemma(
    "cminorgen_varsort_merge_list_to_stack_count",
    "∀ s : \{stack}, ∀ l : \{ps}, ∀ x : (Positive, Int), COUNT(x, cminorgen_varsort_merge_stack(cminorgen_varsort_merge_list_to_stack(s, l))) == COUNT(x, cminorgen_varsort_merge_stack(s)) + COUNT(x, l)",
    seq([
      @tactics.match_mp_tac(@ind_types.thm("list_INDUCT")),
      rw([@ind_types.thm("FORALL_OPTION_THM")]),
      @tactics.repeat_tac(@tactics.strip_tac),
      asm_rw([merge_list_to_stack, merge_stack, merge_count, count, add_zero]),
      @int.arith_tac,
    ]),
  )
  let push_count = thm("cminorgen_varsort_merge_list_to_stack_count")
  lemma(
    "cminorgen_varsort_iter_merge_count",
    "∀ l : \{ps}, ∀ s : \{stack}, ∀ x : (Positive, Int), COUNT(x, cminorgen_varsort_iter_merge(s, l)) == COUNT(x, cminorgen_varsort_merge_stack(s)) + COUNT(x, l)",
    seq([
      @lists.list_induct_tac,
      asm_rw([thm("cminorgen_varsort_iter_merge"), push_count, count_cons, count, add_zero]),
      @int.arith_tac,
    ]),
  )
  let iter_count = thm("cminorgen_varsort_iter_merge_count")
  lemma(
    "cminorgen_varsort_permuted_sort",
    "∀ l : \{ps}, PERMUTED(l, cminorgen_varsort_sort(l))",
    rw([@permuted.thm("PERMUTED_COUNT"), thm("cminorgen_varsort_sort"), iter_count, merge_stack, count, add_zero]),
  )
}

///|
fn prove_cminorgen_permutation() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ps = "List[(Positive, Int)]"
  let fst = @common.tm("(FST : ((Positive, Int)) -> Positive)")
  let sorted = thm("cminorgen_varsort_permuted_sort")
  let v = @common.tm("(vars : \{ps})")
  let sv = @bool.spec(v, sorted)
  let map_perm = @drule.match_mp(@bool.ispec(fst, @permuted.thm("PERMUTED_MAP")))(sv)
  let mem = @permuted.thm("PERMUTED_MEM")
  lemma("cminorgen_varsort_mem",
    "∀ vars : \{ps}, ∀ v : (Positive, Int), MEM(v, cminorgen_varsort_sort(vars)) == MEM(v, vars)",
    seq([gens, rw([@equal.gsym(@drule.match_mp(mem)(sv))])]))
  lemma("cminorgen_varsort_mem_id",
    "∀ vars : \{ps}, ∀ id : Positive, MEM(id, MAP(FST, cminorgen_varsort_sort(vars))) == MEM(id, MAP(FST, vars))",
    seq([gens, rw([@equal.gsym(@drule.match_mp(mem)(map_perm))])]))
  lemma("cminorgen_list_norepet_uniq",
    "∀ l : List[A], list_norepet(l) == LIST_UNIQ(l)",
    seq([
      @lists.list_induct_tac,
      @simp.asm_rewrite_tac(@list.List([
        thm("list_norepet_nil_iff"), thm("list_norepet_cons_iff"), @morelist.thm("LIST_UNIQ"),
      ])),
    ]))
  lemma("cminorgen_permutation_norepet",
    "∀ l : List[A], ∀ l' : List[A], PERMUTED(l, l') → list_norepet(l) == list_norepet(l')",
    seq([rw([thm("cminorgen_list_norepet_uniq")]), @tactics.match_accept_tac(@permuted.thm("PERMUTED_LIST_UNIQ"))]))
  lemma("cminorgen_varsort_norepet",
    "∀ vars : \{ps}, list_norepet(MAP(FST, vars)) == list_norepet(MAP(FST, cminorgen_varsort_sort(vars)))",
    @tactics.accept_tac(@bool.gen(v, @drule.match_mp(thm("cminorgen_permutation_norepet"))(map_perm))))
}

///|
fn prove_cminorgen_assign_bounds() -> Unit raise {
  let tm = @common.tm
  let st = "(Cminorgen_compilenv, Int)"
  let vars = "List[(Positive, Int)]"
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let assign = thm("cminorgen_assign_variable")
  let snd = @pair.thm("SND")
  let arith = @int.int_arith_tac
  let pos = @bool.spec(tm("SND((v : (Positive, Int)))"), thm("min_safe_alignment_pos"))
  let bound = @drule.match_mp(@bool.spec(tm("SND((st : \{st}))"), thm("align_le")))(pos)
  lemma("cminorgen_inj_offset_aligned_block",
    "∀ n : Int, ∀ sz : Int, mem_inj_offset_aligned(align(n, min_safe_alignment(sz)), sz)",
    seq([
      rw([thm("mem_inj_offset_aligned")]),
      gens, @tactics.match_mp_tac(thm("align_divides")), @tactics.match_accept_tac(thm("min_safe_alignment_pos")),
    ]))
  lemma("cminorgen_assign_variable_incr",
    "∀ st : \{st}, ∀ v : (Positive, Int), SND(st) <= SND(cminorgen_assign_variable(st, v))",
    seq([
      gens, rw([assign, snd]),
      @tactics.mp_tac(bound),
      arith,
    ]))
  lemma("cminorgen_assign_variables_incr",
    "∀ vars : \{vars}, ∀ st : \{st}, SND(st) <= SND(cminorgen_assign_variables(st, vars))",
    seq([
      rw([thm("cminorgen_assign_variables")]),
      @tactics.match_mp_tac(@ind_types.thm("list_INDUCT")),
      rw([thm("fold_left")]),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        arith,
        seq([
          @tactics.x_gen_tac(tm("(v : (Positive, Int))")), @tactics.gen_tac,
          @tactics.disch_then(ih => seq([
            @tactics.x_gen_tac(tm("(st : \{st})")),
            @tactics.mp_tac(@bool.spec(tm("cminorgen_assign_variable((st : \{st}), (v : (Positive, Int)))"), ih)),
            @tactics.mp_tac(@bool.specl(@list.List([tm("(st : \{st})"), tm("(v : (Positive, Int))")]),
              thm("cminorgen_assign_variable_incr"))),
            arith,
          ])),
        ]),
      ])),
    ]))
}

///|
/// Characterize the full domain, even if the input repeats a name.
/// The lookup lemma also lets us keep an earlier offset through a fold.
fn prove_cminorgen_assign_domain() -> Unit raise {
  let st = "(Cminorgen_compilenv, Int)"
  let vars = "List[(Positive, Int)]"
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let defs = [
    thm("fold_left"), thm("cminorgen_assign_variable"), @pair.thm("FST"),
    thm("ptree_gsspec"), @lists.thm("MAP"), @lists.thm("MEM"),
  ]
  let arg = "∀ vars : \{vars}, ∀ st : \{st}, ∀ id : Positive, "
  let lookup = "ptree_get(id, FST(cminorgen_assign_variables(st, vars)))"
  let dis = @ind_types.distinctness("option")
  lemma("cminorgen_assign_variables_domain",
    arg + "(\{lookup} == NONE) == (ptree_get(id, FST(st)) == NONE && !MEM(id, MAP(FST, vars)))",
    seq([
      rw([thm("cminorgen_assign_variables")]), @lists.list_induct_tac,
      gens, @simp.asm_rewrite_tac(@list.List(defs)), @class.cond_cases_tac,
      @simp.asm_rewrite_tac(@list.List([dis])),
    ]))
  lemma("cminorgen_assign_variables_other",
    arg + "!MEM(id, MAP(FST, vars)) → \{lookup} == ptree_get(id, FST(st))",
    seq([
      rw([thm("cminorgen_assign_variables")]), @lists.list_induct_tac,
      rw(defs + [@class.thm("DE_MORGAN_THM")]), @tactics.repeat_tac(@tactics.strip_tac),
      @simp.asm_simp_tac(@list.List(defs)),
    ]))
  lemma("cminorgen_build_compilenv_domain",
    (
      #|∀ f : Csharpminor_function, ∀ id : Positive,
      #|(ptree_get(id, FST(cminorgen_build_compilenv(f))) == NONE) ==
      #|  !MEM(id, MAP(FST, csharpminor_fn_vars(f)))
    ),
    rw([thm("cminorgen_build_compilenv"), thm("cminorgen_assign_variables_domain"),
        @pair.thm("FST"), thm("ptree_gempty"), thm("cminorgen_varsort_mem_id")]))
  lemma("cminorgen_build_compilenv_incr",
    "∀ f : Csharpminor_function, int_of_num(0) <= SND(cminorgen_build_compilenv(f))",
    seq([
      gens, rw([thm("cminorgen_build_compilenv")]),
      @tactics.mp_tac(@bool.specl(@list.List([
        @common.tm("cminorgen_varsort_sort(csharpminor_fn_vars((f : Csharpminor_function)))"),
        @common.tm("((ptree_empty, int_of_num(0)) : \{st})"),
      ]), thm("cminorgen_assign_variables_incr"))),
      rw([@pair.thm("SND")]),
    ]))
}

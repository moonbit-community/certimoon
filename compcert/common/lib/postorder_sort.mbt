// CompCert's LGPL lib/Postorder.v uses Coq's Mergesort.Sort(PositiveOrd).
// The stack and merge lemmas below prove Permuted_sort by counting
// every value, using HOL Light's polymorphic PERMUTED_COUNT.

///|
fn prove_postorder_sort_permutation() -> Unit raise {
  let ps = "List[Positive]"
  let stack = "List[Option[\{ps}]]"
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let _ = lemma(
    "positiveord_leb_total",
    "∀ x : Positive, ∀ y : Positive, positiveord_leb(x, y) || positiveord_leb(y, x)",
    seq([rw([thm("positiveord_leb"), thm("plt")]), arith()]),
  )
  let count = @morelist.thm("COUNT")
  let count_cons = @tactics.prove(
    tm("∀ x : A, ∀ h : A, ∀ t : List[A], COUNT(x, CONS(h, t)) == (if x == h { 1 } else { 0 }) + COUNT(x, t)"),
    seq([gens, rw([count]), @class.cond_cases_tac, arith()]),
  )
  let add_zero = @arith.thm("ADD_CLAUSES")
  let merge = thm("sort_merge")
  let merge_count = lemma(
    "sort_merge_count",
    "∀ l1 : \{ps}, ∀ l2 : \{ps}, ∀ x : Positive, COUNT(x, sort_merge(l1, l2)) == COUNT(x, l1) + COUNT(x, l2)",
    seq([
      @lists.list_induct_tac,
      rw([merge, count, add_zero]),
      @lists.list_induct_tac,
      rw([merge, count, add_zero]),
      @class.cond_cases_tac,
      asm_rw([count_cons]),
      arith(),
    ]),
  )
  let merge_stack = thm("sort_merge_stack")
  let merge_list_to_stack = thm("sort_merge_list_to_stack")
  let push_count = lemma(
    "sort_merge_list_to_stack_count",
    "∀ s : \{stack}, ∀ l : \{ps}, ∀ x : Positive, COUNT(x, sort_merge_stack(sort_merge_list_to_stack(s, l))) == COUNT(x, sort_merge_stack(s)) + COUNT(x, l)",
    seq([
      @tactics.match_mp_tac(@ind_types.thm("list_INDUCT")),
      rw([@ind_types.thm("FORALL_OPTION_THM")]),
      strip(),
      asm_rw([merge_list_to_stack, merge_stack, merge_count, count, add_zero]),
      arith(),
    ]),
  )
  let iter_count = lemma(
    "sort_iter_merge_count",
    "∀ l : \{ps}, ∀ s : \{stack}, ∀ x : Positive, COUNT(x, sort_iter_merge(s, l)) == COUNT(x, sort_merge_stack(s)) + COUNT(x, l)",
    seq([
      @lists.list_induct_tac,
      asm_rw([thm("sort_iter_merge"), push_count, count_cons, count, add_zero]),
      arith(),
    ]),
  )
  let _ = lemma(
    "sort_permuted_sort",
    "∀ l : \{ps}, PERMUTED(l, sort_sort(l))",
    rw([@permuted.thm("PERMUTED_COUNT"), thm("sort_sort"), iter_count, merge_stack, count, add_zero]),
  )
}

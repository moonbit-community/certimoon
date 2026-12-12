// CompCert v3.18, common/Switch.v, comparison trees and their validator.
// See switch.mbt for authorship and license. The section parameter
// modulus is explicit. Jump table indices have a second reduction
// modulo Int.modulus, even when the original switch uses 64-bit keys.

///|
fn define_switch_tree() -> Unit raise {
  let _ = datatype("switch_comptree", (
    #|enum Switch_comptree {
    #|  Switch_CTaction(Num);
    #|  Switch_CTifeq(Int, Num, Switch_comptree);
    #|  Switch_CTiflt(Int, Switch_comptree, Switch_comptree);
    #|  Switch_CTjumptable(Int, Int, List[Num], Switch_comptree)
    #|}
  ))
  let _ = def("switch_comptree_match", (
    #|(switch_comptree_match : (Int, Int, Switch_comptree) -> Option[Num])(md, n, Switch_CTaction(act)) == SOME(act) &&
    #|switch_comptree_match(md, n, Switch_CTifeq(pivot, act, more)) ==
    #|  (if n == pivot { SOME(act) } else { switch_comptree_match(md, n, more) }) &&
    #|switch_comptree_match(md, n, Switch_CTiflt(pivot, l, r)) ==
    #|  (if n < pivot { switch_comptree_match(md, n, l) } else { switch_comptree_match(md, n, r) }) &&
    #|switch_comptree_match(md, n, Switch_CTjumptable(ofs, sz, tbl, more)) ==
    #|  (if zmod(n - ofs, md) < sz {
    #|     list_nth_z(tbl, zmod(zmod(n - ofs, md), two_power_nat(32)))
    #|   } else { switch_comptree_match(md, n, more) })
  ))
  let _ = def("switch_split_lt", (
    #|(switch_split_lt : (Int, Switch_table) -> (Switch_table, Switch_table))(pivot, NIL) == (NIL, NIL) &&
    #|switch_split_lt(pivot, CONS(h, rest)) ==
    #|  (if FST(h) < pivot {
    #|     (CONS(h, FST(switch_split_lt(pivot, rest))), SND(switch_split_lt(pivot, rest)))
    #|   } else { (FST(switch_split_lt(pivot, rest)), CONS(h, SND(switch_split_lt(pivot, rest)))) })
  ))
  let _ = def("switch_split_eq", (
    #|(switch_split_eq : (Int, Switch_table) -> (Option[Num], Switch_table))(pivot, NIL) == (NONE, NIL) &&
    #|switch_split_eq(pivot, CONS(h, rest)) ==
    #|  (if FST(h) == pivot {
    #|     (SOME(SND(h)), SND(switch_split_eq(pivot, rest)))
    #|   } else { (FST(switch_split_eq(pivot, rest)), CONS(h, SND(switch_split_eq(pivot, rest)))) })
  ))
  let _ = def("switch_split_between", (
    #|(switch_split_between : (Int, Num, Int, Int, Switch_table) -> ((Num, Ptree_tree[Num]), Switch_table))
    #|  (md, dfl, ofs, sz, NIL) == (zmap_init(dfl), NIL) &&
    #|switch_split_between(md, dfl, ofs, sz, CONS(h, rest)) ==
    #|  (if zmod(FST(h) - ofs, md) < sz {
    #|     (zmap_set(FST(h), SND(h), FST(switch_split_between(md, dfl, ofs, sz, rest))),
    #|      SND(switch_split_between(md, dfl, ofs, sz, rest)))
    #|   } else {
    #|     (FST(switch_split_between(md, dfl, ofs, sz, rest)),
    #|      CONS(h, SND(switch_split_between(md, dfl, ofs, sz, rest))))
    #|   })
  ))
  let _ = def("switch_refine_low_bound", (
    #|∀ v : Int, ∀ lo : Int, switch_refine_low_bound(v, lo) == (if v == lo { lo + int_of_num(1) } else { lo })
  ))
  let _ = def("switch_refine_high_bound", (
    #|∀ v : Int, ∀ hi : Int, switch_refine_high_bound(v, hi) == (if v == hi { hi - int_of_num(1) } else { hi })
  ))
  let _ = def("switch_validate_jumptable", (
    #|(switch_validate_jumptable : ((Num, Ptree_tree[Num]), List[Num], Int) -> Bool)(inside, NIL, n) == T &&
    #|switch_validate_jumptable(inside, CONS(act, rest), n) ==
    #|  (act == zmap_get(n, inside) && switch_validate_jumptable(inside, rest, n + int_of_num(1)))
  ))
}

///|
/// Checking that split_eq returned SOME(act) combines the successful
/// match and Nat.eqb in validate. The action case tests the first
/// remaining key only when the feasible interval is a singleton.
fn define_switch_validate() -> Unit raise {
  let _ = def("switch_validate_action", (
    #|(switch_validate_action : (Num, Num, Switch_table, Int, Int) -> Bool)(dfl, act, NIL, lo, hi) == (act == dfl) &&
    #|switch_validate_action(dfl, act, CONS(h, rest), lo, hi) == (FST(h) == lo && lo == hi && act == SND(h))
  ))
  let _ = def("switch_validate", (
    #|(switch_validate : (Int, Num, Switch_table, Switch_comptree, Int, Int) -> Bool)
    #|  (md, dfl, cases, Switch_CTaction(act), lo, hi) == switch_validate_action(dfl, act, cases, lo, hi) &&
    #|switch_validate(md, dfl, cases, Switch_CTifeq(pivot, act, more), lo, hi) ==
    #|  (int_of_num(0) <= pivot && pivot < md && FST(switch_split_eq(pivot, cases)) == SOME(act) &&
    #|   switch_validate(md, dfl, SND(switch_split_eq(pivot, cases)), more,
    #|     switch_refine_low_bound(pivot, lo), switch_refine_high_bound(pivot, hi))) &&
    #|switch_validate(md, dfl, cases, Switch_CTiflt(pivot, l, r), lo, hi) ==
    #|  (int_of_num(0) <= pivot && pivot < md &&
    #|   switch_validate(md, dfl, FST(switch_split_lt(pivot, cases)), l, lo, pivot - int_of_num(1)) &&
    #|   switch_validate(md, dfl, SND(switch_split_lt(pivot, cases)), r, pivot, hi)) &&
    #|switch_validate(md, dfl, cases, Switch_CTjumptable(ofs, sz, tbl, more), lo, hi) ==
    #|  (int_of_num(0) <= ofs && ofs < md && int_of_num(0) <= sz && sz < md &&
    #|   ofs + sz <= md && sz <= list_length_z(tbl) && sz < two_power_nat(32) &&
    #|   switch_validate_jumptable(FST(switch_split_between(md, dfl, ofs, sz, cases)), tbl, ofs) &&
    #|   switch_validate(md, dfl, SND(switch_split_between(md, dfl, ofs, sz, cases)), more, lo, hi))
  ))
  let _ = def("switch_validate_switch", (
    #|∀ md : Int, ∀ dfl : Num, ∀ cases : Switch_table, ∀ t : Switch_comptree,
    #|switch_validate_switch(md, dfl, cases, t) == switch_validate(md, dfl, cases, t, int_of_num(0), md - int_of_num(1))
  ))
  let _ = def("switch_wf_comptree", (
    #|(switch_wf_comptree : (Int, Switch_comptree) -> Bool)(md, Switch_CTaction(act)) == T &&
    #|switch_wf_comptree(md, Switch_CTifeq(pivot, act, more)) ==
    #|  (int_of_num(0) <= pivot && pivot < md && switch_wf_comptree(md, more)) &&
    #|switch_wf_comptree(md, Switch_CTiflt(pivot, l, r)) ==
    #|  (int_of_num(0) <= pivot && pivot < md && switch_wf_comptree(md, l) && switch_wf_comptree(md, r)) &&
    #|switch_wf_comptree(md, Switch_CTjumptable(ofs, sz, tbl, more)) ==
    #|  (int_of_num(0) <= ofs && ofs < md && int_of_num(0) <= sz && sz < md && switch_wf_comptree(md, more))
  ))
  let _ = def("switch_table_tree_agree", (
    #|∀ md : Int, ∀ dfl : Num, ∀ cases : Switch_table, ∀ t : Switch_comptree,
    #|switch_table_tree_agree(md, dfl, cases, t) ==
    #|  (∀ v : Int, int_of_num(0) <= v && v < md →
    #|    switch_comptree_match(md, v, t) == SOME(switch_target(v, dfl, cases)))
  ))
  let _ = lemma("switch_validate_wf", (
    #|∀ md : Int, ∀ dfl : Num, ∀ t : Switch_comptree, ∀ cases : Switch_table, ∀ lo : Int, ∀ hi : Int,
    #|switch_validate(md, dfl, cases, t, lo, hi) → switch_wf_comptree(md, t)
  ), seq([
    @tactics.gen_tac, @tactics.gen_tac, @tactics.match_mp_tac(thm("switch_comptree_induct")),
    rw([thm("switch_validate"), thm("switch_wf_comptree")]), strip(), meson([]),
  ]))
}

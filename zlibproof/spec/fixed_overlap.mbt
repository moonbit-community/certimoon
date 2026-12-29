// The comparison reads from the original input. After the first byte
// is proved, move it across the span boundary and continue at distance d.

///|
fn fixed_overlap() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let p = "(p : \{bs})"
  let xs = "(xs : \{bs})"

  let d = "(d : Num)"
  let h = "REVERSE(\{p})"

  let app = @equal.gsym(l("APPEND_ASSOC"))
  let joins = [l("APPEND"),l("LENGTH_APPEND"),l("LENGTH"),app,a("ADD_CLAUSES")]
  def("match_span","match_span(\{p},\{xs},\{d}) == (1 <= d && d <= LENGTH(p) && d <= 32768 && "+
    "(∀ j : Num, j < LENGTH(xs) → EL(j,xs) == EL(LENGTH(p)+j-d,APPEND(p,xs))))")
  let vars = "∀ x : Word[8], ∀ xs : \{bs}, ∀ p : \{bs}, ∀ d : Num, "
  let _ = lemma("match_span_cons",vars+"match_span(p,CONS(x,xs),d) → "+
    "EL(d-1,REVERSE(p)) == x && match_span(APPEND(p,[x]),xs,d)",
    seq([rw([thm("match_span")]),gz_gen,
      @tactics.disch_then(all=> {
        let t = @bool.conjuncts_rule(all).to_array()[3]
        let at_zero = @bool.spec(tm("0"),t)
        let at_next = @bool.spec(tm("SUC((j : Num))"),t)
        seq([seq(@bool.conjuncts_rule(all).to_array()[:3].to_owned().map(@tactics.assume_tac)),@tactics.thenl(@tactics.conj_tac,@list.List([
          seq([
            have("LENGTH(\{p})-\{d} < LENGTH(p) && d-1 < LENGTH(p) && SUC(d-1) == d",@int.asm_arith_tac),
            @logic.split_conjs(),@tactics.mp_tac(at_zero),arw([l("LENGTH"),l("EL"),l("HD"),l("EL_APPEND"),a("ADD_CLAUSES"),arith("∀ n : Num, 0 < SUC(n)")]),
            @tactics.mp_tac(at("history_forward",[h,"\{d}-1"])),arw([l("LENGTH_REVERSE"),l("REVERSE_REVERSE")]),
            gz_strip,arw([])]),
          seq([arw(joins),@tactics.repeat_tac(@tactics.conj_tac),@tactics.first(@list.List([@logic.solve(@int.asm_arith_tac),
            seq([@tactics.gen_tac,@tactics.mp_tac(at_next),
              rw(joins+[l("EL"),l("TL"),a("LT_SUC"),arith("∀ n : Num, ∀ j : Num, n+SUC(j) == SUC(n)+j")])])]))]),
        ]))])
      })]))
  let _ = lemma("match_span_copy","∀ xs : \{bs}, ∀ p : \{bs}, ∀ d : Num, match_span(p,xs,d) → "+
    "copy(LENGTH(xs),d,REVERSE(p)) == REVERSE(APPEND(p,xs))",
    @tactics.thenl(@lists.list_induct_tac,@list.List([
      rw([l("LENGTH"),thm("copy"),l("APPEND_NIL")]),
      seq([gz_strip,
        fixed_fact("match_span_cons",["(h : Word[8])","(t : \{bs})",p,d],arw([])),
        @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.ispecl(@list.List([
          tm("APPEND(\{p},[(h : Word[8])])"),tm(d)]),t))),
        arw([l("LENGTH"),thm("copy"),app,l("APPEND"),l("REVERSE_APPEND"),l("REVERSE"),l("APPEND_NIL")])]),
    ])))
  let _ = lemma("match_span_seed_copy","∀ seed : \{bs}, ∀ h : \{bs}, ∀ xs : \{bs}, ∀ d : Num, "+
    "match_span(APPEND(seed,REVERSE(h)),xs,d) → "+
    "seed_copy(LENGTH(xs),d,h,seed) == APPEND(REVERSE(xs),h)",
    seq([gz_strip,@tactics.mp_tac(at("match_span_copy",[xs,"APPEND((seed : \{bs}),REVERSE((h : \{bs})))",d])),
      arw([]),rw([app,l("REVERSE_APPEND"),l("REVERSE_REVERSE")]),
      @tactics.disch_then(t=>rw([app,thm("seed_copy"),t,l("REVERSE_APPEND"),l("REVERSE_REVERSE"),thm("unseed_append")]))]),
    kind="theorem")
}

// CompCert's common/Events.v (v3.18), volatile calls under a memory
// injection. Only mapped bytes that were accessible in the source can
// change in the target. The interval lemma accounts for block offsets.

///|
fn event_inject_post(op : String, enlarge : Bool) -> String {
  let f = if enlarge { "f'" } else { "f" }
  let rest = "\{op}(ge2, vargs', m1', t, vres', m2') && val_inject(\{f}, vres, vres') && mem_inject(\{f}, m2, m2') && mem_unchanged_on(loc_unmapped(f), m1, m2) && mem_unchanged_on(loc_out_of_reach(f, m1), m1', m2')"
  if enlarge {
    "(∃ f' : \{injection_type}, ∃ vres' : Val, ∃ m2' : Mem, \{rest} && inject_incr(f, f') && inject_separated(f, f', m1, m1'))"
  } else {
    "(∃ vres' : Val, ∃ m2' : Mem, \{rest})"
  }
}

///|
fn event_inject_body(op : String, enlarge : Bool) -> String {
  "∀ ge1 : Senv, ∀ ge2 : Senv, ∀ vargs : List[Val], ∀ m1 : Mem, ∀ t : List[Event], ∀ vres : Val, ∀ m2 : Mem, ∀ f : \{injection_type}, ∀ m1' : Mem, ∀ vargs' : List[Val], symbols_inject(f, ge1, ge2) → \{op}(ge1, vargs, m1, t, vres, m2) → mem_inject(f, m1, m1') → val_inject_list(f, vargs, vargs') → " + event_inject_post(op, enlarge)
}

///|
fn prove_event_inject_operations() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let f = "∀ f : \{injection_type}, "
  let mapping = "f(b) == SOME((b', delta))"
  let block = "∀ b : Positive, ∀ b' : Positive, ∀ delta : Int, "
  let ptr = "∀ ofs : Word[64], ∀ ofs' : Word[64], "
  let parsed = lemma(
    "event_inject_ptr",
    f + "∀ b : Positive, ∀ b' : Positive, " + ptr + "val_inject(f, Vptr(b, ofs), Vptr(b', ofs')) == (∃ delta : Int, \{mapping} && ofs' == integers_add(ofs, integers_repr(delta)))",
    seq([rw([thm("val_inject_ptr_l"), @ind_types.injectivity("val")]), meson([])]),
  )
  let unmapped = lemma("event_mapped_location", f + block + "\{mapping} → (∀ i : Int, !loc_unmapped(f, b, i))", seq([rw([thm("loc_unmapped")]), meson([@ind_types.distinctness("option")])]))
  let interval = lemma(
    "event_mapped_interval", f + "∀ m : Mem, " + block + "∀ lo : Int, ∀ hi : Int, \{mapping} → (∀ i : Int, lo <= i && i < hi → !loc_out_of_bounds(m, b, i)) → (∀ q : Int, lo + delta <= q && q < hi + delta → !loc_out_of_reach(f, m, b', q))",
    seq([
      rw([thm("loc_out_of_bounds"), thm("loc_out_of_reach")]), strip(),
      have("(lo : Int) <= q - delta && q - delta < hi", asm_int_arith()), meson([]),
    ]),
  )
  let zero = thm("val_integers_add_repr_zero")
  let sy = "symbols_inject(f, ge1, ge2)"
  let src = f + "∀ ge1 : Senv, ∀ ge2 : Senv, ∀ chunk : Memory_chunk, ∀ m : Mem, ∀ b : Positive, ∀ ofs : Word[64], "
  let dst = "∀ b' : Positive, ∀ ofs' : Word[64], ∀ u : Mem, "
  let pi = "val_inject(f, Vptr(b, ofs), Vptr(b', ofs'))"
  let init = (name : String, after : (@kernel.Thm, @kernel.Thm) -> @tactics.Tactic raise) => seq([
    gens, @tactics.disch_then(h => {
      let fields = @bool.conjuncts_rule(@simp.rewrite_rule(ths([thm("symbols_inject")]))(h)).to_array()
      seq([@tactics.assume_tac(h), @tactics.disch_then(hv => event_cases(@simp.rewrite_rule(ths([thm(name + "_cases")]))(hv))),
        subst_vars(), @tactics.disch_then(hp => seq([@tactics.assume_tac(hp), event_fields(@simp.rewrite_rule(ths([parsed]))(hp))])),
        @tactics.repeat_tac(@tactics.disch_tac), subst_vars(), event_forward(fields[3], 1), after(h, fields[1])])
    }),
  ])
  let load = lemma(
    "volatile_load_inject", src + "∀ t : List[Event], ∀ v : Val, " + dst + "\{sy} → volatile_load(ge1, chunk, m, b, ofs, t, v) → \{pi} → mem_inject(f, m, u) → (∃ v' : Val, volatile_load(ge2, chunk, u, b', ofs', t, v') && val_inject(f, v, v'))",
    init("volatile_load", (h, lookup) => @tactics.first(@list.List([
      seq([event_forward(lookup, 2), subst_vars(), rw([zero]), event_forward(@drule.match_mp(thm("eventval_match_inject_2"))(h), 1),
        meson([thm("volatile_load_rules"), thm("load_result_inject")])]),
      seq([event_forward(thm("mem_loadv_inject"), 3), meson([thm("volatile_load_rules")])]),
    ]))),
  )
  let sh = "integers_add(ofs, integers_repr(delta))"
  let mems = "∀ m : Mem, ∀ u : Mem, ∀ n : Mem, ∀ u2 : Mem, "
  let meminject = "mem_inject(f, m, u)"
  let uc = "mem_unchanged_on(loc_unmapped(f), m, n) && mem_unchanged_on(loc_out_of_reach(f, m), u, u2)"
  let st = lemma(
    "event_storev_inject_unchanged",
    f + mems + block + "∀ ofs : Word[64], ∀ chunk : Memory_chunk, ∀ v : Val, ∀ v' : Val, \{meminject} → \{mapping} → mem_storev(chunk, m, Vptr(b, ofs), v) == SOME(n) → mem_storev(chunk, u, Vptr(b', \{sh}), v') == SOME(u2) → \{uc}",
    seq([
      gens, @tactics.disch_then(inj => @tactics.disch_then(map => @tactics.disch_then(before => @tactics.disch_then(after => {
        let simple = @drule.match_mp(thm("mem_storev_store"))(before)
        let writable = @drule.match_mp(thm("mem_store_valid_access_3"))(simple)
        let nonempty = @bool.ispec(tm("Writable"), @bool.conjuncts_rule(thm("perm_order_rules")).to_array()[3])
        let valid = inj_match(thm("mem_valid_access_implies"), [writable, nonempty])
        let addr = inj_match(thm("mem_address_inject'"), [inj, valid, map])
        let covered = inj_match(interval, [map, @drule.match_mp(thm("extcall_store_in_bounds"))(simple)])
        @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([@tactics.match_mp_tac(@drule.match_mp(thm("mem_storev_unchanged_on"))(before)), meson([@drule.match_mp(unmapped)(map)])]),
          seq([@tactics.match_mp_tac(@drule.match_mp(thm("mem_storev_unchanged_on"))(after)),
            rw([addr]), @tactics.gen_tac, @tactics.disch_tac, @tactics.match_mp_tac(covered), asm_int_arith()]),
        ]))
      })))),
    ]),
  )
  let uc2 = "mem_unchanged_on(loc_unmapped(f), m, n) && mem_unchanged_on(loc_out_of_reach(f, m), u, u2)"
  let store = lemma(
    "volatile_store_inject", src + "∀ v : Val, ∀ t : List[Event], ∀ n : Mem, " + dst + "∀ v' : Val, \{sy} → volatile_store(ge1, chunk, m, b, ofs, v, t, n) → \{pi} → val_inject(f, v, v') → mem_inject(f, m, u) → (∃ u2 : Mem, volatile_store(ge2, chunk, u, b', ofs', v', t, u2) && mem_inject(f, n, u2) && \{uc2})",
    init("volatile_store", (h, lookup) => @tactics.first(@list.List([
      seq([event_forward(lookup, 2), subst_vars(), rw([zero]),
        meson([@drule.match_mp(thm("eventval_match_inject"))(h), thm("load_result_inject"), thm("volatile_store_rules"), thm("mem_unchanged_on_refl")])]),
      seq([event_forward(thm("mem_storev_mapped_inject"), 4), event_forward(st, 4), meson([thm("volatile_store_rules")])]),
    ]))),
  )
  let inv = [thm("val_inject_list_cons_l"), thm("val_inject_list_nil"), thm("val_inject_ptr_l")]
  for item in [("volatile_load_sem", load), ("volatile_store_sem", store)] {
    let rules = thm(item.0 + "_rules")
    let _ = lemma(item.0 + "_inject", "∀ chunk : Memory_chunk, " + event_inject_body(item.0 + "(chunk)", false),
      seq([
        gens, @tactics.disch_tac, @tactics.disch_then(h => event_cases(@simp.rewrite_rule(ths([thm(item.0 + "_cases")]))(h))),
        subst_vars(), @tactics.disch_tac, rw(inv), strip(), subst_vars(),
        have("val_inject((f : \{injection_type}), Vptr(b, ofs), Vptr(b2, integers_add(ofs, integers_repr(delta))))", seq([rw([parsed]), meson([])])),
        meson([item.1, rules, thm("mem_unchanged_on_refl"), thm("val_inject_undef_l")]),
      ]))
  }
}

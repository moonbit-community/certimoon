// CompCert v3.18, backend/Stackingproof.v, accessing and updating slots.
// See stacking_program.mbt for the license.

///|
fn prove_stacking_locations() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let lhs = stacking_location_lhs
  let pred = thm("stacking_contains_locations_pred")
  let footprint = thm("stacking_contains_locations_footprint")
  let frame = [thm("sepconj_pred"), thm("disjoint_footprint"), footprint]
  let j = "∀ j : \{op_injection_type}, "
  let area = "∀ sp : Positive, ∀ pos : Int, ∀ bound : Int, "
  let align = "int_divides(int_of_num(8), pos)"
  let perm = "mem_range_perm(m, sp, pos, pos + int_of_num(4) * bound, Cur, Freeable)"
  let off = "pos + int_of_num(4) * ofs"
  let addr = "m, Vptr(sp, integers_zero), ty, integers_repr(\{off})"
  let slot = stacking_slot_args
  let valid = stacking_slot_valid
  let args = "∀ m : Mem, " + stacking_location_args
  let premises = "m_pred(\{lhs}, m) → \{valid}"
  let cell = "sep_contains(chunk_of_type(ty), sp, \{off}, val_inject(j, ls(S(sl, ofs, ty))))"
  let add = @bool.specl(@list.List([tm("int_of_num(4)"), tm("int_of_num(8)")]), @int.integer_rule(tm((
    #|∀ k : Int, ∀ b : Int, ∀ a : Int, ∀ x : Int, ∀ y : Int,
    #|int_divides(k * a, b) && int_divides(b, x) &&
    #|int_divides(a, y) → int_divides(k * a, x + k * y)
  ))))
  let factor = @simp.rewrite_rule(@list.List([thm("stacking_align_type_chunk")]))(
    @bool.spec(tm("chunk_of_type((ty : Typ))"), thm("align_chunk_max")))
  lemma("stacking_valid_access_location", "∀ m : Mem, " + area + slot + (
    $|∀ p : Permission, \{align} → \{perm} → \{valid}
    $|mem_valid_access(m, chunk_of_type(ty), sp, \{off}, p)
  ), seq([
    gens, rw([thm("mem_valid_access"), thm("mem_range_perm"), thm("stacking_align_type_chunk")]),
    @tactics.repeat_tac(@tactics.disch_tac),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      op_meson([thm("mem_perm_implies"), thm("perm_order_rules"), thm("stacking_slot_footprint")]),
      seq([@tactics.match_mp_tac(add), kildall_asm_rw([factor])]),
    ])),
  ]))
  let access = thm("stacking_valid_access_location")
  let bounds = @tactics.prove(tm((
    $|∀ pos : Int, ∀ bound : Int, \{slot}
    #|int_of_num(0) <= pos → pos + int_of_num(4) * bound <= two_power_nat(64) →
    #|int_of_num(0) <= ofs → ofs + locations_typesize(ty) <= bound →
    $|int_of_num(0) <= \{off} && \{off} + size_chunk(chunk_of_type(ty)) <= two_power_nat(64)
  )), seq([
    rw([thm("stacking_size_type_chunk"), thm("stacking_typesize_typesize")]),
    @int.int_arith_tac,
  ]))
  // The individual cell carries exactly the ordinary separation-logic
  // load and store preconditions, including the RV64 no-overflow check.
  lemma("stacking_location_contains", args + slot + premises + "m_pred(\{cell}, m)", seq([
    rw([pred, thm("sep_contains_pred")]), strip,
    op_meson([bounds, access]),
  ]))
  let contains = thm("stacking_location_contains")
  lemma("stacking_get_location", args + slot + premises + (
    $|(∃ v : Val, mach_load_stack(\{addr}) == SOME(v) && val_inject(j, ls(S(sl, ofs, ty)), v))
  ), seq([strip, op_meson([contains, thm("stacking_contains_get_stack")])]))
  let after = stacking_slot_after_store()
  let repr = @tactics.prove(tm((
    #|∀ x : Int, int_of_num(0) <= x && x <= two_power_nat(64) - int_of_num(1) →
    #|  integers_unsigned((integers_repr(x) : Word[64])) == x
  )), seq([
    strip, @tactics.match_mp_tac(thm("integers_unsigned_repr")), kildall_asm_rw([@words.thm("DIMINDEX_64")]),
  ]))
  let preserve = @tactics.prove(tm((
    #|∀ chunk : Memory_chunk, ∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ v : Val, ∀ m' : Mem,
    #|mem_store(chunk, m, b, ofs, v) == SOME(m') → (∀ lo : Int, ∀ hi : Int,
    #|mem_range_perm(m, b, lo, hi, Cur, Freeable) → mem_range_perm(m', b, lo, hi, Cur, Freeable))
  )), seq([
    gens, @tactics.disch_then(write => seq([
      rw([thm("mem_range_perm")]), op_meson([@drule.match_mp(thm("mem_perm_store_1"))(write)]),
    ])),
  ]))
  let applied = (rule : @kernel.Thm, hs : Array[@kernel.Thm]) => {
    let mut result = rule
    for h in hs {
      result = @drule.match_mp(result)(h)
    }
    result
  }
  let parts = (rule : @kernel.Thm, h : @kernel.Thm) =>
    @bool.conjuncts_rule(@simp.rewrite_rule(@list.List([rule]))(h)).to_array()
  lemma("stacking_set_location", args + "∀ p : Massert, " + slot + (
    $|∀ v : Val, ∀ v' : Val, m_pred(sepconj(\{lhs}, p), m) → \{valid} val_inject(j, v, v') →
    $|(∃ m' : Mem, mach_store_stack(\{addr}, v') == SOME(m') &&
    #|   m_pred(sepconj(stacking_contains_locations(j, sp, pos, bound, sl,
    #|     locmap_set(S(sl, ofs, ty), v, ls)), p), m'))
  ), seq([
    gens, cminorgen_intros(5, hs => {
      let state = parts(thm("sepconj_pred"), hs[0])
      let facts = parts(pred, state[0])
      let cell = applied(contains, [state[0], hs[1], hs[2], hs[3]])
      let exact = applied(repr, [applied(thm("contains_no_overflow"), [cell])])
      let end_bound = parts(thm("sep_contains_pred"), cell)[1]
      let ready = applied(access, [facts[0], facts[3], hs[1], hs[2], hs[3]])
      let writable = @bool.spec(tm("Writable"), ready)
      let success = @bool.spec(tm("(v' : Val)"), applied(thm("mem_valid_access_store"), [writable]))
      let disjoint = @simp.rewrite_rule(@list.List([thm("disjoint_footprint"), footprint]))(state[2])
      let subset = applied(thm("stacking_slot_footprint"), [hs[1], hs[2]])
      @tactics.choose_then(write => {
        let target = @kernel.rand(@kernel.rand(@kernel.concl(write)))
        let perm = applied(preserve, [write, facts[3]])
        let stable = @bool.spec(tm("m_footprint((p : Massert))"),
          applied(thm("mem_store_unchanged_on"), [write]))
        seq([
          @tactics.exists_tac(target),
          rw(frame + [thm("mach_store_stack"), thm("val_offset_ptr"), thm("integers_add_zero_l"),
            thm("mem_storev"), exact, end_bound, write, pred, facts[0], facts[1], facts[2], perm, disjoint]),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            seq([
              gens, @tactics.repeat_tac(@tactics.disch_tac),
              @tactics.match_mp_tac(applied(after, [write, hs[4]])),
              @tactics.conj_tac, op_meson([facts[4], access, perm, facts[0]]),
            ]),
            seq([
              @tactics.match_mp_tac(applied(thm("m_invar"), [state[1]])),
              @tactics.match_mp_tac(stable), op_meson([disjoint, subset]),
            ]),
          ])),
        ])
      })(success)
    }),
  ]))
  lemma("stacking_initial_locations", j + area + (
    #|∀ p : Massert, ∀ sl : Slot, ∀ ls : Linear_locset, ∀ m : Mem,
    #|m_pred(sepconj(sep_range(sp, pos, pos + int_of_num(4) * bound), p), m) →
    $|\{align} → (∀ ofs : Int, ∀ ty : Typ, ls(S(sl, ofs, ty)) == Vundef) →
    $|m_pred(sepconj(\{lhs}, p), m)
  ), seq([
    rw(frame + [thm("sep_range_pred"), thm("sep_range_footprint"), pred]),
    gens, @tactics.disch_then(@tactics.strip_assume_tac), @tactics.disch_tac, @tactics.disch_tac,
    kildall_asm_rw([thm("val_inject_undef_l")]),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([rw([thm("mem_range_perm")]), op_meson([])]),
      op_meson([thm("mem_valid_access_load"), access, thm("mem_range_perm")]),
    ])),
  ]))
  let entail = (extra : Array[@kernel.Thm]) => seq([
    rw([thm("massert_imp"), pred, footprint]), gens,
    @tactics.disch_tac, @tactics.gen_tac, @tactics.disch_then(@tactics.strip_assume_tac),
    kildall_asm_rw([]), op_meson(extra),
  ])
  lemma("stacking_contains_locations_exten", "∀ ls : Linear_locset, ∀ ls' : Linear_locset, " + j + area + (
    #|∀ sl : Slot, (∀ ofs : Int, ∀ ty : Typ, val_lessdef(ls'(S(sl, ofs, ty)), ls(S(sl, ofs, ty)))) →
    $|massert_imp(\{lhs}, stacking_contains_locations(j, sp, pos, bound, sl, ls'))
  ), entail([thm("val_lessdef_iff"), thm("val_inject_undef_l")]))
  lemma("stacking_contains_locations_incr", j + "∀ j' : \{op_injection_type}, " + area + (
    #|∀ sl : Slot, ∀ ls : Linear_locset, inject_incr(j, j') →
    $|massert_imp(\{lhs}, stacking_contains_locations(j', sp, pos, bound, sl, ls))
  ), entail([thm("val_inject_incr")]))
}

///|
// Reading after a store has three cases. An exact hit uses load_result,
// disjoint slots keep their previous loads, and a partially overwritten
// slot becomes Vundef in the Linear location map.
fn stacking_slot_after_store() -> @kernel.Thm raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let old = "S((sl : Slot), (ofs : Int), (ty : Typ))"
  let read = "S((sl : Slot), (ofs' : Int), (ty' : Typ))"
  let left = "pos + int_of_num(4) * ofs"
  let right = "pos + int_of_num(4) * ofs'"
  let apart = @tactics.prove(tm((
    #|∀ pos : Int, ∀ sl : Slot, ∀ ofs : Int, ∀ ty : Typ, ∀ ofs' : Int, ∀ ty' : Typ,
    #|loc_diff(S(sl, ofs, ty), S(sl, ofs', ty')) →
    $|\{right} + size_chunk(chunk_of_type(ty')) <= \{left} ||
    $|\{left} + size_chunk(chunk_of_type(ty)) <= \{right}
  )), seq([
    rw([thm("loc_diff"), thm("stacking_size_type_chunk"), thm("stacking_typesize_typesize")]),
    @int.int_arith_tac,
  ]))
  let split = (s : String) => @bool.spec(tm(s), @class.thm("EXCLUDED_MIDDLE"))
  @tactics.prove(tm((
    $|∀ j : \{op_injection_type}, ∀ sp : Positive, ∀ pos : Int, ∀ sl : Slot, ∀ ls : Linear_locset,
    #|∀ ofs : Int, ∀ ty : Typ, ∀ ofs' : Int, ∀ ty' : Typ, ∀ v : Val, ∀ v' : Val, ∀ m : Mem, ∀ m' : Mem,
    $|mem_store(chunk_of_type(ty), m, sp, \{left}, v') == SOME(m') → val_inject(j, v, v') →
    $|(∃ w : Val, mem_load(chunk_of_type(ty'), m, sp, \{right}) == SOME(w) &&
    #|  val_inject(j, ls(S(sl, ofs', ty')), w)) &&
    $|mem_valid_access(m', chunk_of_type(ty'), sp, \{right}, Readable) →
    $|(∃ w : Val, mem_load(chunk_of_type(ty'), m', sp, \{right}) == SOME(w) &&
    #|  val_inject(j, locmap_set(S(sl, ofs, ty), v, ls, S(sl, ofs', ty')), w))
  )), seq([
    gens, cminorgen_intros(3, hs => {
      let (loaded, valid) = @bool.conj_pair(hs[2])
      let write = hs[0]
      let same = @drule.match_mp(thm("mem_load_store_same"))(write)
      let other = @bool.specl(@list.List([
        tm("chunk_of_type((ty' : Typ))"), tm("(sp : Positive)"), tm("(pos : Int) + int_of_num(4) * (ofs' : Int)"),
      ]), @drule.match_mp(thm("mem_load_store_other"))(write))
      @tactics.disj_cases_then2(
        eq => seq([
          @tactics.mp_tac(same), @tactics.mp_tac(eq), rw([@ind_types.injectivity("loc")]),
          @tactics.repeat_tac(@tactics.strip_tac), subst_vars(), rw([thm("locmap_gss")]),
          op_meson([@drule.match_mp(thm("load_result_inject"))(hs[1])]),
        ]),
        ne => @tactics.disj_cases_then2(
          diff => {
            let bounds = @bool.spec(tm("(pos : Int)"), @drule.match_mp(apart)(diff))
            let keep = @bool.mp(@simp.rewrite_rule(@list.List([]))(other), bounds)
            seq([
              rw([thm("locmap_set"), ne, diff, keep]),
              @tactics.accept_tac(loaded),
            ])
          },
          overlap => seq([
            rw([thm("locmap_set"), ne, overlap, thm("val_inject_undef_l")]),
            @tactics.accept_tac(@drule.match_mp(thm("mem_valid_access_load"))(valid)),
          ]),
        )(split("loc_diff(\{old}, \{read})")),
      )(split("\{old} == \{read}"))
    }),
  ]))
}

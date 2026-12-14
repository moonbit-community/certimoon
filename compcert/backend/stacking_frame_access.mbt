// CompCert v3.18, backend/Stackingproof.v, frame projections and updates.
// See stacking_frame.mbt for the license.

///|
fn prove_stacking_frame_permissions() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let perm = (
    #|(∀ i : Int, ∀ k : Perm_kind, ∀ q : Permission,
    #|  mem_perm(m, sp, i, k, q) → mem_perm(m', sp, i, k, q))
  )
  let args = "∀ m : Mem, ∀ m' : Mem, ∀ sp : Positive, "
  lemma("stacking_store_stack_perm", args + (
    #|∀ ty : Typ, ∀ ofs : Word[64], ∀ v : Val,
    #|mach_store_stack(m, Vptr(sp, integers_zero), ty, ofs, v) == SOME(m') →
  ) + perm, seq([
    gens, rw([thm("mach_store_stack"), thm("val_offset_ptr")]),
    @tactics.disch_then(h => @tactics.match_accept_tac(
      @drule.match_mp(thm("mem_perm_store_1"))(@drule.match_mp(thm("mem_storev_store"))(h)))),
  ]))
  // Retain the permission assertion for the complete frame while
  // replacing its live fields. The prologue also uses this after
  // saving the parent pointer, return address and registers.
  let ranges = "sepconj(sep_range(sp, int_of_num(0), lo), sep_range(sp, hi, size))"
  let post = (x : String, m : String) => "m_pred(sepconj(mconj(\{x}, \{ranges}), p), \{m})"
  lemma("stacking_frame_preserved", args + (
    #|∀ lo : Int, ∀ hi : Int, ∀ size : Int, ∀ a : Massert, ∀ a' : Massert, ∀ p : Massert,
    $|\{post("a", "m")} → (m_pred(sepconj(a', p), m') && \{perm}) → \{post("a'", "m'")}
  ), seq([
    gens, cminorgen_intros(2, hs => {
      let (fields, keep) = @bool.conj_pair(hs[1])
      let right = cminorgen_apply("mconj_proj2", [hs[0]])
      let before = cminorgen_apply("sep_proj1", [right])
      let rule = @simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))(
        @drule.match_mp(thm("sep_preserved"))(before))
      seq([
        @tactics.match_mp_tac(cminorgen_apply("frame_mconj", [hs[0], fields])),
        @tactics.match_mp_tac(rule), @tactics.conj_tac,
        @tactics.disch_then(h => seq([
          @tactics.match_mp_tac(@drule.match_mp(thm("range_preserved"))(h)), op_meson([keep]),
        ])),
      ])
    }),
  ]))
}

///|
fn prove_stacking_frame_links() -> Unit raise {
  let args = "∀ f : Linear_function, " + stacking_frame_args + "∀ m : Mem, ∀ p : Massert, "
  let fields = [thm("stacking_frame_contents"), thm("stacking_frame_contents_1")]
  let rule = @simp.rewrite_rule(@list.List([thm("chunk_of_Tptr")]))(
    @bool.spec(@common.tm("tptr"), thm("stacking_hasvalue_get_stack")))
  for (name, offset, index) in [("parent", "fe_ofs_link", 3), ("retaddr", "fe_ofs_retaddr", 4)] {
    lemma("stacking_frame_get_" + name, args + (
      $|\{stacking_frame_pre} →
      $|mach_load_stack(m, Vptr(sp, integers_zero), tptr, integers_repr(\{offset}(\{stacking_env}))) == SOME(\{name})
    ), seq([
      @tactics.repeat_tac(@tactics.gen_tac), rw(fields),
      @tactics.disch_then(h => {
        let live = cminorgen_apply("sep_proj1", [cminorgen_apply("mconj_proj1", [h])])
        let value = cminorgen_apply("sep_pick\{index}", [live])
        @tactics.accept_tac(@drule.match_mp(rule)(value))
      }),
    ]))
  }
}

///|
fn prove_stacking_frame_slots() -> Unit raise {
  let prefix = "∀ f : Linear_function, " + stacking_slot_args
  let args = stacking_frame_args + "∀ m : Mem, ∀ p : Massert, "
  let fields = [thm("stacking_frame_contents"), thm("stacking_frame_contents_1")]
  let assoc = stacking_assoc()
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  for (name, sl, index, offset, offset_rule) in [
    ("local", "Local", 1, "stacking_offset_local(\{stacking_env}, ofs)", "stacking_offset_local"),
    ("outgoing", "Outgoing", 2, "stacking_offset_arg(ofs)", "stacking_offset_arg"),
  ] {
    let access = args + (
      $|\{stacking_frame_pre} → bounds_slot_within_bounds(\{stacking_bounds}, \{sl}, ofs, ty) →
      $|lineartyping_slot_valid(f, \{sl}, ofs, ty) →
    )
    let expand = rw(fields + [thm("bounds_slot_within_bounds"), thm("lineartyping_slot_valid"),
      @ind_types.distinctness("slot"), @int.thm("INT_GE"), thm(offset_rule)])
    let addr = "m, Vptr(sp, integers_zero), ty, integers_repr(\{offset})"
    lemma("stacking_frame_get_" + name, prefix + access + (
      $|(∃ v : Val, mach_load_stack(\{addr}) == SOME(v) && val_inject(j, ls(S(\{sl}, ofs, ty)), v))
    ), seq([
      gens, expand, cminorgen_intros(3, h => {
        let live = cminorgen_apply("sep_proj1", [cminorgen_apply("mconj_proj1", [h[0]])])
        let cell = cminorgen_apply("sep_pick\{index}", [live])
        let (pos, aligned) = @bool.conj_pair(h[2])
        @tactics.accept_tac(cminorgen_apply("stacking_get_location", [cell, pos, h[1], aligned]))
      }),
    ]))
    let updated = "locmap_set(S(\{sl}, ofs, ty), v, ls)"
    // Updating a local leaves every outgoing lookup unchanged, and
    // conversely. This equality lets the other assertion use the new
    // location set without changing its predicate or its footprint.
    let other = if index == 1 { "Outgoing" } else { "Local" }
    let unchanged = @tactics.prove(@common.tm((
      $|∀ j : \{op_injection_type}, ∀ sp : Positive, ∀ pos : Int, ∀ bound : Int,
      #|∀ ls : Linear_locset, ∀ ofs : Int, ∀ ty : Typ,
      $|∀ v : Val, stacking_contains_locations(j, sp, pos, bound, \{other}, \{updated}) ==
      $|  stacking_contains_locations(j, sp, pos, bound, \{other}, ls)
    )), seq([
      gens, @tactics.conv_tac(@simp.rewr_conv(@equal.gsym(thm("massert_eqv_eq")))),
      rw([thm("massert_eqv"), thm("massert_imp"), thm("stacking_contains_locations_footprint"),
        thm("stacking_contains_locations_pred"), thm("locmap_set"), thm("loc_diff"),
        @ind_types.injectivity("loc"), @ind_types.distinctness("slot")]),
    ]))
    lemma("stacking_frame_set_" + name, prefix + "∀ v : Val, ∀ v' : Val, " + access + (
      #|val_inject(j, v, v') →
      $|(∃ m' : Mem, mach_store_stack(\{addr}, v') == SOME(m') &&
      $|  m_pred(sepconj(stacking_frame_contents(f, j, sp, \{updated}, ls0, parent, retaddr), p), m'))
    ), seq([
      gens, expand, cminorgen_intros(4, h => {
        // The selected slot area comes first. Its frame includes the
        // other area, both links, the saved registers and the caller.
        let live = cminorgen_apply("mconj_proj1", [h[0]])
        let before = stacking_swap(index, @simp.rewrite_rule(@list.List([assoc]))(live))
        let (pos, aligned) = @bool.conj_pair(h[2])
        let result = cminorgen_apply("stacking_set_location", [before, pos, h[1], aligned, h[3]])
        @tactics.choose_then(pair => {
          let (store, rest) = @bool.conj_pair(pair)
          let after = stacking_swap(index, rest)
          let perms = cminorgen_apply("stacking_store_stack_perm", [store])
          seq([
            @tactics.exists_tac(@kernel.rand(@kernel.rand(@kernel.concl(store)))), rw([store]),
            @tactics.match_mp_tac(cminorgen_apply("stacking_frame_preserved", [h[0]])),
            @tactics.thenl(@tactics.conj_tac, @list.List([
              seq([rw([assoc, unchanged]), @tactics.accept_tac(after)]), @tactics.accept_tac(perms),
            ])),
          ])
        })(result)
      }),
    ]))
  }
}

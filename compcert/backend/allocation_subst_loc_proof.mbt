// CompCert v3.18, backend/Allocproof.v. See allocation.mbt for the
// license. A successful substitution validates every original hit and
// contains its complete image. This also handles a source equal to dst.

///|
fn prove_allocation_subst_loc() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let tm = @common.tm
  let q = "∀ q : Allocation_equation, "
  let eqs = "∀ e : Allocation_eqs, ∀ e' : Allocation_eqs, "
  let image = "∀ image : (Allocation_equation) -> Allocation_eqs, "
  let range = thm("allocation_equations_loc_iff")
  let all = @equal.gsym(@lists.thm("ALL_MEM"))
  let flat = @tactics.prove(tm(image + q + (
    #|∀ e : Allocation_eqs,
    #|MEM(q, ITLIST((p : Allocation_equation) => (acc : Allocation_eqs) => APPEND(image(p), acc), e, NIL)) ==
    #|  (∃ p : Allocation_equation, MEM(p, e) && MEM(q, image(p)))
  )), seq([
    @tactics.gen_tac, @tactics.gen_tac, @lists.list_induct_tac,
    rw([@lists.thm("ITLIST"), @lists.thm("MEM"), @lists.thm("MEM_APPEND")]), op_meson([]),
  ]))
  let ctx = "∀ dst : Loc, ∀ ok : (Allocation_equation) -> Bool, " + image + eqs
  let success = "allocation_subst_loc_map(dst, ok, image, e) == SOME(e')"
  let valid = "(∀ p : Allocation_equation, MEM(p, e) && !loc_diff(dst, allocation_eloc(p)) → allocation_eloc(p) == dst && ok(p))"
  let opt = [@ind_types.injectivity("option"), @ind_types.distinctness("option")]
  let unfold = seq([
    gens, rw([thm("allocation_subst_loc_map")]), @class.cond_cases_tac, rw(opt),
    @tactics.disch_tac, subst_vars(),
  ])
  lemma("allocation_subst_loc_map_iff", ctx + success + " → " + valid + (
    #| && (∀ q : Allocation_equation, MEM(q, e') ==
    #|   ((loc_diff(dst, allocation_eloc(q)) && MEM(q, e)) ||
    #|    (∃ p : Allocation_equation, MEM(p, e) && !loc_diff(dst, allocation_eloc(p)) && MEM(q, image(p)))))
  ), seq([
    unfold, @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List([all, range]))),
    rw([thm("allocation_eqs2_iff"), @lists.thm("MEM_APPEND"), @lists.thm("MEM_FILTER"), flat, range]),
    op_meson([]),
  ]))
  lemma("allocation_in_subst_loc_map", ctx + q + "MEM(q, e) → " + success + (
    #| → ((allocation_eloc(q) == dst && ok(q) && allocation_subset(image(q), e')) ||
    #|     (loc_diff(dst, allocation_eloc(q)) && MEM(q, e')))
  ), seq([
    gens, @tactics.disch_tac, @tactics.disch_then(h => @tactics.mp_tac(@drule.match_mp(thm("allocation_subst_loc_map_iff"))(h))),
    rw([thm("allocation_subset")]), @tactics.strip_tac,
    @class.asm_cases_tac(tm("loc_diff((dst : Loc), allocation_eloc((q : Allocation_equation)))")), op_meson([]),
  ]))
  let membership = (name : String) => seq([
    gens, rw([thm(name)]),
    @tactics.disch_then(mem => @tactics.disch_then(run =>
      @tactics.mp_tac(cminorgen_apply("allocation_in_subst_loc_map", [mem, run])))),
    rw([thm("allocation_subset"), @lists.thm("MEM")]), op_meson([]),
  ])
  let locs = "∀ l1 : Loc, ∀ l2 : Loc, "
  let input = q + eqs + "MEM(q, e) → "
  let keep = "(loc_diff(l1, allocation_eloc(q)) && MEM(q, e'))"
  lemma("allocation_in_subst_loc", locs + input + (
    #|allocation_subst_loc(l1, l2, e) == SOME(e') →
    #|  ((allocation_eloc(q) == l1 && MEM(Alloc_Eq(allocation_ekind(q), allocation_ereg(q), l2), e')) ||
    $|   \{keep})
  ), membership("allocation_subst_loc"))
  lemma("allocation_in_subst_loc_part", locs + "∀ k : Allocation_equation_kind, " + input + (
    #|allocation_subst_loc_part(l1, l2, k, e) == SOME(e') →
    #|  ((allocation_eloc(q) == l1 && allocation_ekind(q) == k &&
    $|    MEM(Alloc_Eq(Alloc_Full, allocation_ereg(q), l2), e')) || \{keep})
  ), membership("allocation_subst_loc_part"))
  lemma("allocation_in_subst_loc_pair", locs + "∀ l2' : Loc, " + input + (
    #|allocation_subst_loc_pair(l1, l2, l2', e) == SOME(e') →
    #|  ((allocation_eloc(q) == l1 && allocation_ekind(q) == Alloc_Full &&
    #|    MEM(Alloc_Eq(Alloc_High, allocation_ereg(q), l2), e') &&
    $|    MEM(Alloc_Eq(Alloc_Low, allocation_ereg(q), l2'), e')) || \{keep})
  ), membership("allocation_subst_loc_pair"))
  let env = "∀ env : \{cmty_te}, "
  let types = env + "∀ l : Loc, ∀ e : Allocation_eqs, "
  for (name, condition) in [
    ("allocation_loc_type_compat", "subtype(allocation_sel_type(allocation_ekind(q), env(allocation_ereg(q))), loc_type(l))"),
    ("allocation_long_type_compat", "subtype(env(allocation_ereg(q)), Tlong)"),
  ] {
    lemma(name + "_charact", types + q +
      "\{name}(env, l, e) → MEM(q, e) → \{condition} || loc_diff(l, allocation_eloc(q))",
      seq([rw([thm(name), all, range]), op_meson([])]))
  }
  let selected = @tactics.prove(tm((
    #|∀ k : Allocation_equation_kind, ∀ ty : Typ, ∀ v : Val, val_has_type(v, ty) →
    #|  val_has_type(allocation_sel_val(k, v), allocation_sel_type(k, ty))
  )), seq([
    gens, cases_on("k", "Allocation_equation_kind", "allocation_equation_kind"),
    rw([thm("allocation_sel_type"), thm("allocation_sel_val")]), cases_on("v", "Val", "val"),
    rw([thm("val_loword"), thm("val_hiword"), thm("val_has_type")]),
  ]))
  let fields = [thm("allocation_ereg"), thm("allocation_ekind"), thm("allocation_eloc")]
  let compat = @bool.specl(@list.List([
    tm("(env : \{cmty_te})"), tm("(l : Loc)"), tm("(e : Allocation_eqs)"),
    tm("Alloc_Eq((k : Allocation_equation_kind), (r : Positive), (l : Loc))"),
  ]), thm("allocation_loc_type_compat_charact"))
  lemma("allocation_well_typed_move_charact", types + (
    $|∀ k : Allocation_equation_kind, ∀ r : Positive, ∀ rs : \{rtlgen_rs},
    #|allocation_well_typed_move(env, l, e) → MEM(Alloc_Eq(k, r, l), e) → rtltyping_wt_regset(env, rs) →
    #|  (match l { R(mr) => T; S(sl, ofs, ty) => val_has_type(allocation_sel_val(k, pmap_get(r, rs)), ty) })
  ), seq([
    gens, @tactics.mp_tac(compat), cases_on("l", "Loc", "loc"),
    rw(fields + [thm("allocation_well_typed_move"), thm("loc_same_not_diff"), thm("loc_type"), thm("rtltyping_wt_regset")]),
    op_meson([selected, thm("has_subtype")]),
  ]))
  lemma("allocation_val_lessdef_normalize", (
    #|∀ v : Val, ∀ v' : Val, ∀ ty : Typ, val_has_type(v, ty) → val_lessdef(v, v') →
    #|  val_lessdef(v, val_load_result(chunk_of_type(ty), v'))
  ), seq([rw([thm("val_lessdef_cases")]), op_meson([thm("load_result_same")])]))

  let states = "∀ rs : \{rtlgen_rs}, ∀ ls : Ltl_locset, " + eqs
  let sat = thm("allocation_satisf")
  let check = @simp.rewrite_rule(@list.List([sat]))
  let project = @simp.rewrite_rule(@list.List(fields + [thm("allocation_sel_val")]))
  let preserve = (name : String, run : @kernel.Thm, valid : @kernel.Thm,
                  hit : (@kernel.Thm, @kernel.Thm, @kernel.Thm) -> @tactics.Tactic raise) => {
    let holds = check(valid)
    seq([
      rw([sat]), @tactics.x_gen_tac(tm("(q : Allocation_equation)")),
      cases_on("q", "Allocation_equation", "allocation_equation"), rw(fields),
      @tactics.disch_then(mem => {
        let cases = project(cminorgen_apply("allocation_in_subst_loc" + name, [mem, run]))
        @tactics.disj_cases_then2(
          replaced => hit(mem, holds, replaced),
          other => {
            let (apart, kept) = @bool.conj_pair(other)
            seq([
              rw([@drule.match_mp(thm("locmap_gso"))(apart)]),
              @tactics.accept_tac(project(@drule.match_mp(holds)(kept))),
            ])
          },
        )(cases)
      }),
    ])
  }
  let move_ok = "rtltyping_wt_regset(env, rs) → allocation_satisf(rs, ls, e') → "
  lemma("allocation_subst_loc_satisf", env + "∀ src : Loc, ∀ dst : Loc, " + states + (
    #|allocation_subst_loc(dst, src, e) == SOME(e') → allocation_well_typed_move(env, dst, e) →
    $|\{move_ok}allocation_satisf(rs, locmap_set(dst, ls(src), ls), e)
  ), seq([
    gens, @tactics.disch_then(run => @tactics.disch_then(typed => @tactics.disch_then(regs =>
      @tactics.disch_then(valid => preserve("", run, valid, (mem, holds, hit) => {
        let (same, moved) = @bool.conj_pair(hit)
        let at_dst = @simp.rewrite_rule(@list.List([same]))(mem)
        let wt = cminorgen_apply("allocation_well_typed_move_charact", [typed, at_dst, regs])
        seq([
          @tactics.mp_tac(wt), @tactics.mp_tac(project(@drule.match_mp(holds)(moved))),
          rw([same, thm("locmap_gss")]), cases_on("dst", "Loc", "loc"), rw([]),
          op_meson([thm("allocation_val_lessdef_normalize")]),
        ])
      }))))),
  ]))
  let update = (v : String) => "allocation_satisf(rs, locmap_set(R(dst), \{v}, ls), e)"
  for (op, kind, word) in [("lowlong", "Low", "loword"), ("highlong", "High", "hiword")] {
    lemma("allocation_subst_loc_part_satisf_" + op, "∀ src : Mreg, ∀ dst : Mreg, " + states + (
      $|allocation_subst_loc_part(R(dst), R(src), Alloc_\{kind}, e) == SOME(e') → allocation_satisf(rs, ls, e') →
    ) + update("val_\{word}(ls(R(src)))"), seq([
      gens, @tactics.disch_then(run => @tactics.disch_then(valid =>
        preserve("_part", run, valid, (_, holds, hit) => {
          let (same, rest) = @bool.conj_pair(hit)
          let (part, moved) = @bool.conj_pair(rest)
          seq([
            rw([same, part, thm("allocation_sel_val"), thm("locmap_gss_reg")]),
            @tactics.match_mp_tac(thm(word + "_lessdef")),
            @tactics.accept_tac(project(@drule.match_mp(holds)(moved))),
          ])
        }))),
    ]))
  }
  // The Coq makelong proof assumes a 32-bit target. On RV64 a pointer
  // has type Tlong but cannot be reconstructed from two words. Exclude
  // pointers only at the registers whose Full equations are being split.
  // This gives a nonvacuous lemma even though track_moves rejects the
  // split instruction on RV64.
  let scalar = (v : String) => "!(∃ b : Positive, ∃ ofs : Word[64], \{v} == Vptr(b, ofs))"
  let reassemble = @tactics.prove(tm("∀ v : Val, val_has_type(v, Tlong) → " + scalar("v") + (
    #| → val_longofwords(val_hiword(v), val_loword(v)) == v
  )), seq([
    gens, cases_on("v", "Val", "val"),
    rw([thm("val_has_type"), thm("val_hiword"), thm("val_loword"),
        thm("val_longofwords"), thm("int64_ofwords_recompose")]), op_meson([]),
  ]))
  let long = "∀ src1 : Mreg, ∀ src2 : Mreg, ∀ dst : Mreg, "
  let make = update("val_longofwords(ls(R(src1)), ls(R(src2)))")
  lemma("allocation_subst_loc_pair_satisf_makelong", env + long + states + (
    #|allocation_subst_loc_pair(R(dst), R(src1), R(src2), e) == SOME(e') →
    $|allocation_long_type_compat(env, R(dst), e) → \{move_ok}
    $|(∀ r : Positive, MEM(Alloc_Eq(Alloc_Full, r, R(dst)), e) → \{scalar("pmap_get(r, rs)")}) → \{make}
  ), seq([
    gens, @tactics.disch_then(run => @tactics.disch_then(typed => @tactics.disch_then(regs =>
      @tactics.disch_then(valid => @tactics.disch_then(no_ptr =>
        preserve("_pair", run, valid, (mem, holds, hit) => {
          let (same, rest) = @bool.conj_pair(hit)
          let (full, pair) = @bool.conj_pair(rest)
          let (hi, lo) = @bool.conj_pair(pair)
          let at_dst = @simp.rewrite_rule(@list.List([same, full]))(mem)
          let ty = cminorgen_apply("allocation_long_type_compat_charact", [typed, at_dst])
          let combined = cminorgen_apply("longofwords_lessdef", [
            project(@drule.match_mp(holds)(hi)), project(@drule.match_mp(holds)(lo)),
          ])
          seq([
            @tactics.mp_tac(combined), @tactics.mp_tac(@drule.match_mp(no_ptr)(at_dst)),
            @tactics.mp_tac(ty), @tactics.mp_tac(regs),
            rw(fields + [same, full, thm("allocation_sel_val"), thm("locmap_gss_reg"),
              thm("loc_same_not_diff"), thm("rtltyping_wt_regset")]),
            op_meson([thm("has_subtype"), reassemble]),
          ])
        })))))),
  ]))
}

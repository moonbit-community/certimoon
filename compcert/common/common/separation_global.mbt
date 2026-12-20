// CompCert v3.18, common/Separation.v, global environments and
// parallel updates. Copyright INRIA. See separation.mbt for the license.

///|
fn define_separation_global() -> Unit raise {
  let args = "∀ ge : Genv[F, V], ∀ j : \{injection_type}, "
  let params = args + "∀ bound : Positive, "
  let lhs = "globalenv_preserved(ge, j, bound)"
  let fields = [
    "(∀ b : Positive, plt(b, bound) → j(b) == SOME((b, int_of_num(0))))",
    "(∀ b1 : Positive, ∀ b2 : Positive, ∀ delta : Int, j(b1) == SOME((b2, delta)) → plt(b2, bound) → b1 == b2)",
    "(∀ id : Positive, ∀ b : Positive, genv_find_symbol(ge, id) == SOME(b) → plt(b, bound))",
    "(∀ b : Positive, ∀ fd : F, genv_find_funct_ptr(ge, b) == SOME(fd) → plt(b, bound))",
    "(∀ b : Positive, ∀ gv : Globvar[V], genv_find_var_info(ge, b) == SOME(gv) → plt(b, bound))",
  ]
  let preserved = def("globalenv_preserved", params + lhs + " == (" + fields.join(" && ") + ")")
  let _ = lemma("globalenv_preserved_intro", params + fields.join(" → ") + " → " + lhs,
    seq([rw([preserved]), strip(), meson([])]))
  sep_assertion("globalenv_inject", args, "globalenv_inject(ge, j)", (
    #|(m : Mem) => (∃ bound : Positive, ple(bound, mem_nextblock(m)) && globalenv_preserved(ge, j, bound))
  ), "(b : Positive) => (ofs : Int) => F",
    seq([strip(), @tactics.exists_tac(tm("(bound : Positive)")),
      meson([thm("Ple_trans"), thm("mem_unchanged_on_nextblock")])]), rw([]))
}

///|
// A separated extension can add a mapping only into a fresh target
// block. This covers global blocks and the old frame of an external call.
fn separation_old_image() -> @kernel.Thm raise {
  @tactics.prove(tm((
    $|∀ j : \{injection_type}, ∀ j' : \{injection_type}, ∀ m0 : Mem, ∀ m : Mem,
    #|∀ b : Positive, ∀ b' : Positive, ∀ delta : Int,
    #|inject_incr(j, j') → inject_separated(j, j', m0, m) →
    #|  j'(b) == SOME((b', delta)) → mem_valid_block(m, b') → j(b) == SOME((b', delta))
  )), seq([
    rw([thm("inject_incr"), thm("inject_separated")]), strip(),
    @tactics.thenl(@tactics.strip_assume_tac(
      @bool.ispec(tm("(j : \{injection_type})((b : Positive))"), @ind_types.cases("option"))),
      @list.List([
        meson([]),
        seq([
          @tactics.strip_assume_tac(@bool.ispec(tm("(a : (Positive, Int))"), @pair.thm("PAIR_SURJECTIVE"))),
          subst_vars(), meson([]),
        ]),
      ])),
  ]))
}

///|
fn prove_separation_global() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let pred = thm("globalenv_inject_pred")
  let preserved = thm("globalenv_preserved")
  let _ = lemma("globalenv_inject_preserves_globals", (
    $|∀ ge : Genv[F, V], ∀ j : \{injection_type}, ∀ m : Mem,
    #|m_pred(globalenv_inject(ge, j), m) → meminj_preserves_globals(ge, j)
  ), seq([rw([pred, preserved, thm("meminj_preserves_globals")]), strip(), meson([])]))
  let old = separation_old_image()
  let params = (
    $|∀ j : \{injection_type}, ∀ m0 : Mem, ∀ ge : Genv[F, V], ∀ m : Mem, ∀ j' : \{injection_type},
  )
  let incr = "inject_incr(j, j') → inject_separated(j, j', m0, m) → "
  let extension = @tactics.prove(tm(params + "∀ bound : Positive, " + incr + (
    #|ple(bound, mem_nextblock(m)) → globalenv_preserved(ge, j, bound) → globalenv_preserved(ge, j', bound)
  )), seq([
    gens, @tactics.disch_then(grow => @tactics.disch_then(separated => {
      let domain = @simp.rewrite_rule(ths([thm("inject_incr")]))(grow)
      let image = @simp.rewrite_rule(ths([thm("mem_valid_block")]))(inj_match(old, [grow, separated]))
      seq([rw([preserved]), strip(), meson([domain, image, thm("Plt_Ple_trans")])])
    })),
  ]))
  let _ = lemma("globalenv_inject_incr", params + "∀ p : Massert, " + incr + (
    #|m_pred(sepconj(globalenv_inject(ge, j), p), m) → m_pred(sepconj(globalenv_inject(ge, j'), p), m)
  ), seq([
    rw([thm("sepconj_pred"), thm("disjoint_footprint"), thm("globalenv_inject_footprint"), pred]),
    strip(), asm_rw([]), @tactics.exists_tac(tm("(bound : Positive)")), meson([extension]),
  ]))
  prove_separation_external(old)
  prove_separation_alloc_global()
}

// CompCert v3.18, Cminorgenproof.v, matching temporaries and local
// environments. See cminorgen.mbt for the license. The match_env record
// is a conjunction. Its five projections keep their Coq names.

///|
fn prove_cminorgen_match_temps() -> Unit raise {
  let inj = op_injection_type
  let envs = "∀ le : Csharpminor_temp_env, ∀ te : Cminor_env, "
  let args = "∀ f : \{inj}, " + envs
  def("cminorgen_match_temps",
    args + (
      #|cminorgen_match_temps(f, le, te) ==
      #|  (∀ id : Positive, ∀ v : Val, ptree_get(id, le) == SOME(v) →
      #|    (∃ tv : Val, ptree_get(id, te) == SOME(tv) && val_inject(f, v, tv)))
    ))
  let temps = thm("cminorgen_match_temps")
  lemma("cminorgen_match_temps_invariant",
    args + "∀ g : \{inj}, cminorgen_match_temps(f, le, te) → inject_incr(f, g) → cminorgen_match_temps(g, le, te)",
    seq([rw([temps]), @meson.meson_tac(@list.List([thm("val_inject_incr")]))]))
  lemma("cminorgen_match_temps_assign",
    args + (
      #|∀ id : Positive, ∀ v : Val, ∀ tv : Val,
      #|cminorgen_match_temps(f, le, te) → val_inject(f, v, tv) →
      #|  cminorgen_match_temps(f, ptree_set(id, v, le), ptree_set(id, tv, te))
    ),
    seq([
      rw([temps, thm("ptree_gsspec")]), @tactics.repeat_tac(@tactics.strip_tac),
      @class.cond_cases_tac, @simp.asm_rewrite_tac(@list.List([])),
      @meson.asm_meson_tac(@list.List([@ind_types.injectivity("option")])),
    ]))
}

///|
/// match_var has only two constructors. Use their disjunction directly
/// so that inverting a lookup does not require an induction principle.
fn define_cminorgen_match_env() -> Unit raise {
  let inj = op_injection_type
  def("cminorgen_match_var",
    (
      $|∀ f : \{inj}, ∀ sp : Positive, ∀ src : Option[(Positive, Int)], ∀ dst : Option[Int],
      $|cminorgen_match_var(f, sp, src, dst) ==
      $|  ((src == NONE && dst == NONE) ||
      $|    (∃ b : Positive, ∃ sz : Int, ∃ ofs : Int,
      $|      src == SOME((b, sz)) && dst == SOME(ofs) &&
      $|      val_inject(f, Vptr(b, integers_zero), Vptr(sp, integers_repr(ofs)))))
    ))
  let env = "∀ f : \{inj}, ∀ ce : Cminorgen_compilenv, ∀ e : Csharpminor_env, "
  let args = env + "∀ sp : Positive, ∀ lo : Positive, ∀ hi : Positive, "
  let fields = [
    ("vars", "∀ id : Positive, cminorgen_match_var(f, sp, ptree_get(id, e), ptree_get(id, ce))"),
    ("low_high", "ple(lo, hi)"),
    ("bounded", "∀ id : Positive, ∀ b : Positive, ∀ sz : Int, ptree_get(id, e) == SOME((b, sz)) → ple(lo, b) && plt(b, hi)"),
    ("inv", "∀ b : Positive, ∀ d : Int, f(b) == SOME((sp, d)) → (∃ id : Positive, ∃ sz : Int, ptree_get(id, e) == SOME((b, sz)))"),
    ("incr", "∀ b : Positive, ∀ tb : Positive, ∀ d : Int, f(b) == SOME((tb, d)) → plt(b, lo) → plt(tb, sp)"),
  ]
  let matched = "cminorgen_match_env(f, ce, e, sp, lo, hi)"
  let body = fields.map(pair => "(" + pair.1 + ")").join(" && ")
  def("cminorgen_match_env", args + matched + " == (" + body + ")")
  let unfold = @simp.rewrite_rule(@list.List([thm("cminorgen_match_env")]))
  for i, field in fields {
    lemma("cminorgen_me_" + field.0, args + matched + " → (" + field.1 + ")",
      seq([
        @tactics.repeat_tac(@tactics.gen_tac),
        @tactics.disch_then(h => @tactics.accept_tac(@bool.conjuncts_rule(unfold(h)).to_array()[i])),
      ]))
  }
}

///|
fn prove_cminorgen_env_invariant() -> Unit raise {
  let inj = op_injection_type
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let args = "∀ f : \{inj}, ∀ g : \{inj}, ∀ sp : Positive, "
  lemma("cminorgen_match_var_invariant",
    args + (
      #|∀ src : Option[(Positive, Int)], ∀ dst : Option[Int],
      #|cminorgen_match_var(f, sp, src, dst) → inject_incr(f, g) → cminorgen_match_var(g, sp, src, dst)
    ),
    seq([rw([thm("cminorgen_match_var")]), strip, subst_vars(), op_meson([thm("val_inject_incr")])]))
  lemma("cminorgen_match_env_invariant",
    args + (
      #|∀ ce : Cminorgen_compilenv, ∀ e : Csharpminor_env, ∀ lo : Positive, ∀ hi : Positive,
      #|cminorgen_match_env(f, ce, e, sp, lo, hi) → inject_incr(f, g) →
      #|(∀ b : Positive, ∀ d : Int, g(b) == SOME((sp, d)) → f(b) == SOME((sp, d))) →
      #|(∀ b : Positive, plt(b, lo) → g(b) == f(b)) → cminorgen_match_env(g, ce, e, sp, lo, hi)
    ),
    seq([
      rw([thm("cminorgen_match_env")]), strip, op_meson([thm("cminorgen_match_var_invariant")]),
    ]))
  let prefix = "∀ f : \{inj}, ∀ g : \{inj}, ∀ m : Mem, ∀ tm : Mem, "
  let pre = prefix + "inject_incr(f, g) → inject_separated(f, g, m, tm) → "
  let split = (name : String) => {
    let cases = @bool.ispec(@common.tm("(\{name} : \{inj})((b : Positive))"), @ind_types.cases("option"))
    @tactics.strip_assume_tac(@simp.rewrite_rule(@list.List([@pair.thm("EXISTS_PAIR_THM")]))(cases))
  }
  let unfold = rw([thm("inject_incr"), thm("inject_separated")])
  lemma("cminorgen_inject_incr_separated_same",
    pre + "(∀ b : Positive, mem_valid_block(m, b) → g(b) == f(b))",
    seq([
      unfold, strip, split("f"), split("g"), op_meson([@ind_types.distinctness("option")]),
    ]))
  lemma("cminorgen_inject_incr_separated_same'",
    pre + (
      #|(∀ b : Positive, ∀ b' : Positive, ∀ d : Int,
      #|  g(b) == SOME((b', d)) → mem_valid_block(tm, b') → f(b) == SOME((b', d)))
    ),
    seq([unfold, strip, split("f"), op_meson([])]))
  lemma("cminorgen_match_env_external_call",
    prefix + (
      #|∀ ce : Cminorgen_compilenv, ∀ e : Csharpminor_env, ∀ sp : Positive, ∀ lo : Positive, ∀ hi : Positive,
      #|cminorgen_match_env(f, ce, e, sp, lo, hi) → inject_incr(f, g) → inject_separated(f, g, m, tm) →
      #|ple(hi, mem_nextblock(m)) → plt(sp, mem_nextblock(tm)) → cminorgen_match_env(g, ce, e, sp, lo, hi)
    ),
    seq([
      gens, @tactics.disch_then(env => {
        let next = @drule.match_mp(thm("cminorgen_match_env_invariant"))(env)
        let bounds = @drule.match_mp(thm("cminorgen_me_low_high"))(env)
        @tactics.disch_then(inc => @tactics.disch_then(sep => {
          let same = (name : String) => @drule.match_mp(@drule.match_mp(thm(name))(inc))(sep)
          let same1 = same("cminorgen_inject_incr_separated_same")
          let same2 = same("cminorgen_inject_incr_separated_same'")
          let step = @simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))(@drule.match_mp(next)(inc))
          seq([
            strip, @tactics.assume_tac(bounds), @tactics.match_mp_tac(step),
            @tactics.thenl(@tactics.conj_tac, @list.List([
              seq([strip, op_meson([same2, thm("mem_valid_block")])]),
              seq([strip, @tactics.match_mp_tac(same1), rw([thm("mem_valid_block")]), op_meson([thm("Plt_Ple_trans")])]),
            ])),
          ])
        }))
      }),
    ]))
}

///|
fn prove_cminorgen_env_alloc() -> Unit raise {
  let inj = op_injection_type
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (xs : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(xs))
  let opt = [@ind_types.injectivity("option"), @ind_types.distinctness("option"), @pair.thm("PAIR_EQ")]
  lemma("cminorgen_match_var_local",
    (
      $|∀ f : \{inj}, ∀ sp : Positive, ∀ b : Positive, ∀ sz : Int, ∀ ofs : Int,
      $|f(b) == SOME((sp, ofs)) → cminorgen_match_var(f, sp, SOME((b, sz)), SOME(ofs))
    ),
    seq([
      gens, @tactics.disch_tac, rw([thm("cminorgen_match_var")] + opt),
      @tactics.exists_tac(tm("(b : Positive)")), @tactics.exists_tac(tm("(sz : Int)")),
      @tactics.exists_tac(tm("(ofs : Int)")), rw([thm("val_inject_ptr_l")]),
      @tactics.exists_tac(tm("(sp : Positive)")), @tactics.exists_tac(tm("(ofs : Int)")),
      asm_rw([thm("integers_add_zero_l")]),
    ]))
  let below = @tactics.prove(tm(
    "∀ b : Positive, ∀ lo : Positive, ∀ hi : Positive, ple(lo, hi) → plt(b, lo) → !(b == hi)"),
    op_meson([thm("Plt_Ple_trans"), thm("Plt_ne")]))
  let vars = thm("cminorgen_me_vars")
  let bounded = thm("cminorgen_me_bounded")
  let inv = thm("cminorgen_me_inv")
  let keep = @tactics.prove(tm((
    #|∀ e : Csharpminor_env, ∀ id : Positive, ∀ v : (Positive, Int), ∀ x : Positive, ∀ w : (Positive, Int),
    #|ptree_get(id, e) == NONE → ptree_get(x, e) == SOME(w) →
    #|  ptree_get(x, ptree_set(id, v, e)) == SOME(w)
  )), seq([gens, rw([thm("ptree_gsspec")]), @class.cond_cases_tac, subst_vars(), rw(opt),
    op_meson([@ind_types.distinctness("option")])]))
  let incr = thm("cminorgen_me_incr")
  let low = thm("cminorgen_me_low_high")
  let same = thm("ptree_gss")
  let other = thm("ptree_gso")
  let arg = "∀ f : \{inj}, ∀ g : \{inj}, ∀ id : Positive, ∀ ce : Cminorgen_compilenv, ∀ e : Csharpminor_env, "
  let head = arg + "∀ sp : Positive, ∀ lo : Positive, ∀ b : Positive, ∀ sz : Int, ∀ ofs : Int, "
  let before = "cminorgen_match_env(f, ptree_remove(id, ce), e, sp, lo, b)"
  let assumptions = (
    $|\{before} → ptree_get(id, ce) == SOME(ofs) → inject_incr(f, g) →
    $|g(b) == SOME((sp, ofs)) → (∀ x : Positive, !(x == b) → g(x) == f(x)) →
    $|ptree_get(id, e) == NONE →
  )
  let get = "ptree_set(id, (b, sz), e)"
  lemma("cminorgen_match_env_fresh",
    head + assumptions + "cminorgen_match_env(g, ce, \{get}, sp, lo, pos_succ(b))",
    seq([
      strip, rw([thm("cminorgen_match_env")]),
      @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
        seq([
          @tactics.x_gen_tac(tm("(x : Positive)")),
          @tactics.thenl(@class.asm_cases_tac(tm("(x : Positive) == (id : Positive)")), @list.List([
            seq([subst_vars(), asm_rw([same]), op_meson([thm("cminorgen_match_var_local")])]),
            seq([
              @simp.asm_simp_tac(@list.List([other])),
              @tactics.first_assum(h => {
                let match_x = @bool.spec(tm("(x : Positive)"), @drule.match_mp(vars)(h))
                seq([@tactics.mp_tac(match_x), @simp.asm_simp_tac(@list.List([thm("ptree_gro")])),
                  op_meson([thm("cminorgen_match_var_invariant")])])
              }),
            ]),
          ])),
        ]),
        op_meson([low, thm("Ple_succ"), thm("Ple_trans")]),
        seq([
          gens, rw([thm("ptree_gsspec")]), @class.cond_cases_tac, rw(opt), strip, subst_vars(),
          op_meson([low, bounded, thm("Plt_succ"), thm("Plt_trans_succ")]),
        ]),
        seq([
          @tactics.x_gen_tac(tm("(x : Positive)")), @tactics.gen_tac,
          @tactics.thenl(@class.asm_cases_tac(tm("(x : Positive) == (b : Positive)")), @list.List([
            seq([
              subst_vars(), @tactics.disch_tac, @tactics.exists_tac(tm("(id : Positive)")),
              @tactics.exists_tac(tm("(sz : Int)")), rw([same]),
            ]),
            seq([
              @simp.asm_simp_tac(@list.List([])), @tactics.disch_tac,
              @tactics.first_assum(h => op_meson([@drule.match_mp(inv)(h), keep])),
            ]),
          ])),
        ]),
        seq([
          strip, @tactics.first_assum(h => @tactics.assume_tac(@drule.match_mp(low)(h))),
          op_meson([below, incr]),
        ]),
      ])),
    ]))
  lemma("cminorgen_match_env_alloc",
    arg + (
      $|∀ sp : Positive, ∀ lo : Positive, ∀ m : Mem, ∀ sz : Int, ∀ m' : Mem, ∀ b : Positive, ∀ ofs : Int,
      $|cminorgen_match_env(f, ptree_remove(id, ce), e, sp, lo, mem_nextblock(m)) →
      $|mem_alloc(m, int_of_num(0), sz) == (m', b) → ptree_get(id, ce) == SOME(ofs) →
      $|inject_incr(f, g) → g(b) == SOME((sp, ofs)) → (∀ x : Positive, !(x == b) → g(x) == f(x)) →
      $|ptree_get(id, e) == NONE → cminorgen_match_env(g, ce, \{get}, sp, lo, mem_nextblock(m'))
    ),
    seq([
      gens, @tactics.disch_tac, @tactics.disch_then(h => seq([
        rw([@drule.match_mp(thm("mem_nextblock_alloc"))(h), @drule.match_mp(thm("mem_alloc_result"))(h)]),
        op_meson([thm("cminorgen_match_env_fresh")]),
      ])),
    ]))
}

///|
/// Reachability has one constructor, represented by its witnesses.
/// The HOL statement is a proposition, so classical case analysis
/// replaces the decidability proof used in the Coq simulation.
fn prove_cminorgen_padding() -> Unit raise {
  let inj = op_injection_type
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let env = "∀ e : Csharpminor_env, "
  let block = "∀ id : Positive, ∀ b : Positive, ∀ sz : Int, ∀ ofs : Int, ∀ p : Permission, "
  let entry = "ptree_get(id, e) == SOME((b, sz))"
  def("cminorgen_match_bounds",
    env + "∀ m : Mem, cminorgen_match_bounds(e, m) == (" + block +
    "\{entry} → mem_perm(m, b, ofs, Max, p) → int_of_num(0) <= ofs && ofs < sz)")
  lemma("cminorgen_match_bounds_invariant",
    env + "∀ m : Mem, ∀ m' : Mem, cminorgen_match_bounds(e, m) → (" + block +
    "\{entry} → mem_perm(m', b, ofs, Max, p) → mem_perm(m, b, ofs, Max, p)) → cminorgen_match_bounds(e, m')",
    seq([rw([thm("cminorgen_match_bounds")]), strip, op_meson([])]))
  let args = "∀ f : \{inj}, " + env
  def("cminorgen_is_reachable_from_env",
    args + (
      #|∀ sp : Positive, ∀ ofs : Int, cminorgen_is_reachable_from_env(f, e, sp, ofs) ==
      #|  (∃ id : Positive, ∃ b : Positive, ∃ sz : Int, ∃ d : Int,
      #|    ptree_get(id, e) == SOME((b, sz)) && f(b) == SOME((sp, d)) && d <= ofs && ofs < d + sz)
    ))
  def("cminorgen_padding_freeable",
    args + (
      #|∀ tm : Mem, ∀ sp : Positive, ∀ sz : Int, cminorgen_padding_freeable(f, e, tm, sp, sz) ==
      #|  (∀ ofs : Int, int_of_num(0) <= ofs && ofs < sz →
      #|    mem_perm(tm, sp, ofs, Cur, Freeable) || cminorgen_is_reachable_from_env(f, e, sp, ofs))
    ))
  let matched = "cminorgen_match_env(f, ce, e, sp, lo, hi)"
  let ctx = args + "∀ g : \{inj}, ∀ ce : Cminorgen_compilenv, ∀ sp : Positive, ∀ lo : Positive, ∀ hi : Positive, "
  let fixed = "(∀ b : Positive, plt(b, hi) → g(b) == f(b))"
  lemma("cminorgen_reachable_invariant",
    ctx + "∀ ofs : Int, \{matched} → \{fixed} → cminorgen_is_reachable_from_env(f, e, sp, ofs) → cminorgen_is_reachable_from_env(g, e, sp, ofs)",
    seq([
      rw([thm("cminorgen_is_reachable_from_env")]), strip,
      @tactics.first_assum(h => {
        let bound = @drule.match_mp(thm("cminorgen_me_bounded"))(h)
        @tactics.first_assum(lookup => {
          let valid = @bool.conjunct2(@drule.match_mp(bound)(lookup))
          seq([@tactics.assume_tac(valid), op_meson([])])
        })
      }),
    ]))
  lemma("cminorgen_padding_freeable_invariant",
    ctx + (
      $|∀ tm : Mem, ∀ tm' : Mem, ∀ sz : Int,
      $|cminorgen_padding_freeable(f, e, tm, sp, sz) → \{matched} →
      $|(∀ ofs : Int, mem_perm(tm, sp, ofs, Cur, Freeable) → mem_perm(tm', sp, ofs, Cur, Freeable)) →
      $|\{fixed} → cminorgen_padding_freeable(g, e, tm', sp, sz)
    ),
    seq([
      rw([thm("cminorgen_padding_freeable")]), strip,
      @tactics.first_assum(h => op_meson([@drule.match_mp(thm("cminorgen_reachable_invariant"))(h)])),
    ]))
}

///|
fn prove_cminorgen_match_globalenvs() -> Unit raise {
  let inj = op_injection_type
  let args = "∀ ge : Csharpminor_genv, ∀ f : \{inj}, ∀ hi : Positive, "
  let matched = "cminorgen_match_globalenvs(ge, f, hi)"
  def("cminorgen_match_globalenvs",
    args + matched + (
      #| == (
      #|  (∀ b : Positive, plt(b, hi) → f(b) == SOME((b, int_of_num(0)))) &&
      #|  (∀ b : Positive, ∀ tb : Positive, ∀ d : Int, f(b) == SOME((tb, d)) → plt(tb, hi) → b == tb) &&
      #|  (∀ id : Positive, ∀ b : Positive, genv_find_symbol(ge, id) == SOME(b) → plt(b, hi)) &&
      #|  (∀ b : Positive, ∀ fd : Csharpminor_fundef, genv_find_funct_ptr(ge, b) == SOME(fd) → plt(b, hi)) &&
      #|  (∀ b : Positive, ∀ gv : Globvar[Unit], genv_find_var_info(ge, b) == SOME(gv) → plt(b, hi)))
    ))
  let unfold = thm("cminorgen_match_globalenvs")
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  lemma("cminorgen_inj_preserves_globals",
    args + matched + " → meminj_preserves_globals(ge, f)",
    seq([rw([unfold, thm("meminj_preserves_globals")]), strip, op_meson([])]))
  lemma("cminorgen_match_globalenvs_invariant",
    args + (
      $|∀ g : \{inj}, cminorgen_match_globalenvs(ge, f, hi) → inject_incr(f, g) →
      $|(∀ b : Positive, ∀ tb : Positive, ∀ d : Int,
      $|  g(b) == SOME((tb, d)) → plt(tb, hi) → f(b) == SOME((tb, d))) →
      $|cminorgen_match_globalenvs(ge, g, hi)
    ),
    seq([rw([unfold, thm("inject_incr")]), strip, op_meson([])]))
  lemma("cminorgen_match_globalenvs_init",
    (
      #|∀ p : Csharpminor_program, ∀ m : Mem, genv_init_mem(p) == SOME(m) →
      #|  cminorgen_match_globalenvs(genv_globalenv(p), mem_flat_inj(mem_nextblock(m)), mem_nextblock(m))
    ),
    seq([
      rw([unfold, thm("mem_flat_inj_some")]), strip, subst_vars(), rw([]),
      op_meson([thm("mem_valid_block"), thm("genv_find_symbol_not_fresh"),
        thm("genv_find_funct_ptr_not_fresh"), thm("genv_find_var_info_not_fresh")]),
    ]))
}

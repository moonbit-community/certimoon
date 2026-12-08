// CompCert's common/Events.v (v3.18), EVAL_BUILTIN_ARG and
// EVAL_BUILTIN_ARG_PRESERVED. eval_builtin_arg_symbols generalizes the
// preservation induction to an arbitrary target symbol environment.
// Renumber preserves this evaluation by preserving symbols. Asm uses the
// determinacy lemmas and shares the HOL helper list_forall2_right_unique.
// The memory-dependence and lessdef lemmas wait for a caller.

///|
fn define_events_builtin_args() -> Unit raise {
  let ev = "eval_builtin_arg(ge, e, sp, m, "
  let _ = inductive("eval_builtin_arg", [("eval_builtin_arg", "(Senv, (A) -> Val, Val, Mem, Builtin_arg[A], Val) -> Bool")], [
    "\{ev}BA(x), e(x))",
    "\{ev}BA_int(n), Vint(n))",
    "\{ev}BA_long(n), Vlong(n))",
    "\{ev}BA_float(n), Vfloat(n))",
    "\{ev}BA_single(n), Vsingle(n))",
    "mem_loadv(chunk, m, val_offset_ptr(sp, ofs)) == SOME(v) → \{ev}BA_loadstack(chunk, ofs), v)",
    "\{ev}BA_addrstack(ofs), val_offset_ptr(sp, ofs))",
    "mem_loadv(chunk, m, senv_symbol_address(ge, id, ofs)) == SOME(v) → \{ev}BA_loadglobal(chunk, id, ofs), v)",
    "\{ev}BA_addrglobal(id, ofs), senv_symbol_address(ge, id, ofs))",
    "\{ev}hi, vhi) && \{ev}lo, vlo) → \{ev}BA_splitlong(hi, lo), val_longofwords(vhi, vlo))",
    "\{ev}a1, v1) && \{ev}a2, v2) → \{ev}BA_addptr(a1, a2), (if archi_ptr64 { val_addl(v1, v2) } else { val_add(v1, v2) }))",
  ])
  let _ = def(
    "eval_builtin_args",
    "∀ ge : Senv, ∀ e : (A) -> Val, ∀ sp : Val, ∀ m : Mem, ∀ al : List[Builtin_arg[A]], ∀ vl : List[Val], eval_builtin_args(ge, e, sp, m, al, vl) == list_forall2(eval_builtin_arg(ge, e, sp, m), al, vl)",
  )
}

///|
fn prove_events_builtin_args() -> Unit raise {
  let regs = "∀ e : (A) -> Val, ∀ sp : Val, ∀ m : Mem, "
  let arg = "∀ a : Builtin_arg[A], ∀ v : Val, "
  let args = "∀ al : List[Builtin_arg[A]], ∀ vl : List[Val], "
  let rules = @bool.conjuncts_rule(thm("eval_builtin_arg_rules")).to_array()
  let sym = "(∀ id : Positive, senv_find_symbol(se2, id) == senv_find_symbol(se1, id))"
  let gen = "(∀ id : Positive, genv_find_symbol(ge2, id) == genv_find_symbol(ge1, id))"
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let addr = lemma(
    "senv_symbol_address_preserved",
    "∀ se1 : Senv, ∀ se2 : Senv, \{sym} → (∀ id : Positive, ∀ ofs : Word[64], senv_symbol_address(se2, id, ofs) == senv_symbol_address(se1, id, ofs))",
    seq([gens, @tactics.disch_then(h => rw([thm("senv_symbol_address"), h]))]),
  )
  let symarg = lemma(
    "eval_builtin_arg_symbols",
    "∀ se1 : Senv, " + regs + arg + "eval_builtin_arg(se1, e, sp, m, a, v) → (∀ se2 : Senv, \{sym} → eval_builtin_arg(se2, e, sp, m, a, v))",
    seq([
      @decl.match_mp_tac(thm("eval_builtin_arg_induct")), @tactics.repeat_tac(@tactics.conj_tac),
      gens, @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.first_assum(h => @tactics.assume_tac(@decl.match_mp(addr)(h))),
      @tactics.first(@list.List(rules.map(r => @decl.match_accept_tac(r)) + rules.map(r => g => seq([@decl.match_mp_tac(r), asm_rw([])])(g)) + [meson(rules)])),
      @tactics.conj_tac, @tactics.first_assum(@decl.match_mp_tac), asm_rw([]),
    ]),
  )
  let ges = "∀ ge1 : Genv[F, V], ∀ ge2 : Genv[G, W], "
  let _ = lemma(
    "eval_builtin_arg_preserved",
    ges + gen + " → (\{regs}\{arg}eval_builtin_arg(genv_to_senv(ge1), e, sp, m, a, v) → eval_builtin_arg(genv_to_senv(ge2), e, sp, m, a, v))",
    seq([gens, @tactics.disch_tac, gens, @tactics.disch_then(h => @decl.match_mp_tac(@decl.match_mp(symarg)(h))), asm_rw([thm("genv_to_senv_fields")])]),
  )
  let _ = lemma(
    "eval_builtin_args_preserved",
    ges + gen + " → (\{regs}\{args}eval_builtin_args(genv_to_senv(ge1), e, sp, m, al, vl) → eval_builtin_args(genv_to_senv(ge2), e, sp, m, al, vl))",
    seq([
      gens, @tactics.disch_then(h => seq([
        rw([thm("eval_builtin_args")]), gens, @tactics.disch_then(hl => @decl.match_mp_tac(
          @bool.ispec(tm("eval_builtin_arg(genv_to_senv((ge2 : Genv[G, W])), (e : (A) -> Val), sp, m)"), @decl.match_mp(thm("list_forall2_imply"))(hl)),
        )),
        gens, @tactics.disch_tac, @tactics.disch_tac, @decl.match_accept_tac(@decl.match_mp(thm("eval_builtin_arg_preserved"))(h)),
      ])),
    ]),
  )
}

///|
fn prove_events_builtin_args_determ() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let env = "∀ ge : Senv, ∀ e : (A) -> Val, ∀ sp : Val, ∀ m : Mem, "
  let eval = "eval_builtin_arg(ge, e, sp, m"
  let cases = thm("eval_builtin_arg_cases")
  let constructors = [
    @ind_types.distinctness("builtin_arg"), @ind_types.injectivity("builtin_arg"),
    @ind_types.injectivity("option"),
  ]
  let arg = lemma(
    "eval_builtin_arg_determ",
    env + "∀ a : Builtin_arg[A], ∀ v : Val, \{eval}, a, v) → (∀ v' : Val, \{eval}, a, v') → v' == v)",
    seq([
      @decl.match_mp_tac(thm("eval_builtin_arg_induct")),
      @tactics.repeat_tac(@tactics.conj_tac), gens, @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.first_x_assum(h => {
        let (head, _) = @basics.strip_comb(@kernel.concl(h))
        if @kernel.dest_const(head).0 != "eval_builtin_arg" {
          raise Failure("expected a builtin argument evaluation")
        }
        // The competing evaluation is the last assumption introduced.
        @tactics.strip_assume_tac(
          @decl.rewrite_rule(ths(constructors))(@decl.once_rewrite_rule(ths([cases]))(h)),
        )
      }),
      subst_vars(),
      @tactics.try_tac(asm_rw([])),
      @tactics.try_tac(@tactics.ap_term_tac),
      meson(constructors),
    ]),
  )
  // Coq uses induction 1 in both Events and Asm. Lift right-uniqueness
  // through list_forall2 once so both proofs can use the same induction.
  let lists = lemma(
    "list_forall2_right_unique",
    (
      #|∀ p : (A, B) -> Bool,
      #|(∀ x : A, ∀ y1 : B, p(x, y1) → (∀ y2 : B, p(x, y2) → y2 == y1)) →
      #|(∀ xs : List[A], ∀ ys : List[B], list_forall2(p, xs, ys) →
      #| (∀ zs : List[B], list_forall2(p, xs, zs) → zs == ys))
    ),
    seq([
      @tactics.gen_tac, @tactics.disch_tac,
      @decl.match_mp_tac(thm("list_forall2_induct_at")),
      rw([thm("list_forall2_nil_l"), thm("list_forall2_cons_l")]),
      strip(), subst_vars(), rw([@ind_types.injectivity("list")]),
      meson([]),
    ]),
  )
  let _ = lemma(
    "eval_builtin_args_determ",
    env + "∀ al : List[Builtin_arg[A]], ∀ vl : List[Val], eval_builtin_args(ge, e, sp, m, al, vl) → " +
      "(∀ vl' : List[Val], eval_builtin_args(ge, e, sp, m, al, vl') → vl' == vl)",
    g => {
      let params = [
        tm("(ge : Senv)"), tm("(e : (A) -> Val)"), tm("(sp : Val)"), tm("(m : Mem)"),
      ]
      let at = @bool.ispec(tm("eval_builtin_arg((ge : Senv), (e : (A) -> Val), (sp : Val), (m : Mem))"), lists)
      seq([
        seq(params.map(v => @tactics.x_gen_tac(v))),
        rw([thm("eval_builtin_args")]),
        @decl.match_accept_tac(@bool.mp(at, @bool.specl(@list.List(params), arg))),
      ])(g)
    },
  )
}

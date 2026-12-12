// CompCert's backend/Debugvarproof.v (v3.18), by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. The PRESERVATION section's program parameters are explicit.
// The linking instance is omitted, as with Tailcall.
// The debuginfo fields lemma makes the subtype equations available to
// rewriting. match_function_fields exposes the projections Coq obtains
// by inversion, and the proof of transf_code_match uses the stronger
// induction hypothesis for transf_code_rec's extra flag.

///|
let debugvar_context =
  "∀ p : Linear_program, ∀ tp : Linear_program, debugvar_match_prog(p, tp) → "

///|
fn define_debugvar_relations() -> Unit raise {
  def(
    "debugvar_match_prog",
    (
      #|∀ p : Linear_program, ∀ tp : Linear_program,
      #|debugvar_match_prog(p, tp) == match_program(linker_fundef, linker_unit,
      #|  (ctx : Linear_program) => (f : Linear_fundef) => (tf : Linear_fundef) => debugvar_transf_fundef(f) == OK(tf),
      #|  (x : Unit) => (y : Unit) => x == y, p, tp)
    ),
  )
  relation("debugvar_match_code", "(Linear_code, Linear_code) -> Bool", [
    "debugvar_match_code(NIL, NIL)",
    "debugvar_match_code(c, tc) → debugvar_match_code(CONS(i, c), CONS(i, debugvar_add_delta_ranges(before, after, tc)))",
  ])
  relation("debugvar_match_function", "(Linear_function, Linear_function) -> Bool", [
    "debugvar_match_code(linear_fn_code(f), c) → debugvar_match_function(f, Linear_Mkfunction(linear_fn_sig(f), linear_fn_stacksize(f), c))",
  ])
}

///|
fn prove_debugvar_code() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  let a = "Debugvar_avail"
  let lm = "Debugvar_labelmap"
  let bij = thm("debugvar_debuginfo_tybij")
  let add = thm("debugvar_add_delta_ranges")
  let folds = @lists.thm("ITLIST")
  let pair = [@pair.thm("FST"), @pair.thm("SND"), @pair.thm("LET_DEF")]
  let rules = @bool.conjuncts_rule(thm("debugvar_match_code_rules")).to_array()
  let opt = tailcall_constructor_rules(["option"])
  lemma(
    "debugvar_debuginfo_fields",
    (
      #|(∀ a : Builtin_arg[Loc], debugvar_safe_builtin_arg(a) →
      #|   debugvar_dest_debuginfo(debugvar_abs_debuginfo(a)) == a) &&
      #|(∀ i : Debugvar_debuginfo, debugvar_safe_builtin_arg(debugvar_dest_debuginfo(i))) &&
      #|(∀ i : Debugvar_debuginfo, ∀ j : Debugvar_debuginfo,
      #|   (i == j) == (debugvar_dest_debuginfo(i) == debugvar_dest_debuginfo(j)))
    ),
    meson([bij]),
  )
  lemma(
    "debugvar_transf_program_match",
    "∀ p : Linear_program, ∀ tp : Linear_program, debugvar_transf_program(p) == OK(tp) → debugvar_match_prog(p, tp)",
    seq([
      rw([thm("debugvar_match_prog"), thm("debugvar_transf_program")]),
      @tactics.match_accept_tac(thm("match_transform_partial_program")),
    ]),
  )
  lemma(
    "debugvar_diff_same",
    "∀ s : \{a}, debugvar_diff(s, s) == NIL",
    seq([
      @lists.list_induct_tac,
      asm_rw([thm("debugvar_diff"), thm("debugvar_diff2")]),
    ]),
  )
  lemma(
    "debugvar_delta_state_same",
    "∀ s : Option[\{a}], debugvar_delta_state(s, s) == (NIL, NIL)",
    seq([
      gens, cases_on("s", "Option[\{a}]", "option"),
      rw([thm("debugvar_delta_state"), thm("debugvar_diff_same")]),
    ]),
  )
  let add_same = () => @tactics.prove(
    @common.tm("∀ s : Option[\{a}], ∀ c : Linear_code, debugvar_add_delta_ranges(s, s, c) == c"),
    rw([add, thm("debugvar_delta_state_same"), folds] + pair),
  )
  lemma(
    "debugvar_transf_code_match",
    "∀ lm : \{lm}, ∀ c : Linear_code, ∀ before : Option[\{a}], debugvar_match_code(c, debugvar_transf_code(lm, before, c))",
    g => {
      let plain_cons = @simp.rewrite_rule(@list.List([add_same()]))(
        @kernel.inst_rule(@list.List([
          (@common.tm("(before : Option[\{a}])"), @common.tm("(after : Option[\{a}])")),
        ]), @bool.spec_all(rules[1])),
      )
      let stronger = @tactics.prove(
        @common.tm("∀ lm : \{lm}, ∀ c : Linear_code, ∀ before : Option[\{a}], ∀ flag : Bool, debugvar_match_code(c, debugvar_transf_code_rec(c, lm, before, flag))"),
        seq([
          @tactics.gen_tac, @lists.list_induct_tac,
          rw([thm("debugvar_transf_code_rec"), @pair.thm("LET_DEF"), rules[0]]),
          gens, @class.cond_cases_tac,
          @tactics.first(@list.List([
            seq([@tactics.match_mp_tac(@bool.gen_all(plain_cons)), @tactics.first_assum(h => @tactics.match_accept_tac(h))]),
            seq([@tactics.match_mp_tac(rules[1]), @tactics.first_assum(h => @tactics.match_accept_tac(h))]),
          ])),
        ]),
      )
      rw([thm("debugvar_transf_code"), stronger])(g)
    },
  )
  lemma(
    "debugvar_transf_function_match",
    "∀ f : Linear_function, ∀ tf : Linear_function, debugvar_transf_function(f) == OK(tf) → debugvar_match_function(f, tf)",
    seq([
      gens, rw([thm("debugvar_transf_function")]),
      @tactics.struct_cases_tac(@bool.ispec(
        @common.tm("debugvar_ana_function((f : Linear_function))"), @ind_types.cases("option"),
      )),
      rw(tailcall_constructor_rules(["res"])),
      @tactics.disch_then(h => @tactics.subst1_tac(@equal.sym(h))),
      @tactics.match_mp_tac(thm("debugvar_match_function_rules")),
      rw([thm("debugvar_transf_code_match")]),
    ]),
  )
  lemma(
    "debugvar_match_function_fields",
    "∀ f : Linear_function, ∀ tf : Linear_function, debugvar_match_function(f, tf) → linear_fn_sig(tf) == linear_fn_sig(f) && linear_fn_stacksize(tf) == linear_fn_stacksize(f) && debugvar_match_code(linear_fn_code(f), linear_fn_code(tf))",
    seq([
      gens, @tactics.disch_then(tailcall_inversion("debugvar_match_function", [])),
      asm_rw([thm("linear_fn_sig"), thm("linear_fn_stacksize"), thm("linear_fn_code")]),
    ]),
  )
  let find = thm("linear_find_label")
  let no_label = thm("linear_is_label")
  lemma(
    "debugvar_find_label_add_delta_ranges",
    "∀ lbl : Positive, ∀ c : Linear_code, ∀ before : Option[\{a}], ∀ after : Option[\{a}], linear_find_label(lbl, debugvar_add_delta_ranges(before, after, c)) == linear_find_label(lbl, c)",
    g => {
      let lemmas = ["start", "end"].map(kind => {
        let name = "debugvar_add_" + kind + "_range"
        @tactics.prove(
          @common.tm("∀ lbl : Positive, ∀ c : Linear_code, ∀ ranges : \{a}, linear_find_label(lbl, ITLIST(\{name}, ranges, c)) == linear_find_label(lbl, c)"),
          seq([@tactics.gen_tac, @tactics.gen_tac, @lists.list_induct_tac,
            asm_rw([folds, thm(name), find, no_label])]),
        )
      })
      rw([add, @pair.thm("LET_DEF")] + lemmas)(g)
    },
  )
  let label_commutes = thm("debugvar_find_label_add_delta_ranges")
  let match_label = (source : String, target : String, rest : String) =>
    "linear_find_label(lbl, \{source}) == SOME(\{rest}) → (∃ before : Option[\{a}], ∃ after : Option[\{a}], ∃ tc' : Linear_code, linear_find_label(lbl, \{target}) == SOME(debugvar_add_delta_ranges(before, after, tc')) && debugvar_match_code(\{rest}, tc'))"
  lemma(
    "debugvar_find_label_match_rec",
    "∀ lbl : Positive, ∀ c' : Linear_code, ∀ c : Linear_code, ∀ tc : Linear_code, debugvar_match_code(c, tc) → " +
      match_label("c", "tc", "c'"),
    g => {
      let stronger = @tactics.prove(
        @common.tm(
          "∀ lbl : Positive, ∀ c' : Linear_code, ∀ c : Linear_code, ∀ tc : Linear_code, debugvar_match_code(c, tc) → debugvar_match_code(c, tc) && (" +
          match_label("c", "tc", "c'") + ")",
        ),
        seq([
          @tactics.gen_tac, @tactics.gen_tac,
          @tactics.match_mp_tac(thm("debugvar_match_code_induct")),
          rw([find, rules[0]] + opt),
          gens, @tactics.disch_then(@tactics.strip_assume_tac),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            seq([@tactics.match_mp_tac(rules[1]), asm_rw([])]),
            @tactics.thenl(@class.cond_cases_tac, @list.List([
              seq([rw(opt), @tactics.disch_then(h => @tactics.subst_all_tac(h)), meson([])]),
              seq([asm_rw([label_commutes]), @tactics.first_assum(h => @tactics.match_accept_tac(h))]),
            ])),
          ])),
        ]),
      )
      meson([stronger])(g)
    },
  )
  lemma(
    "debugvar_find_label_match",
    "∀ f : Linear_function, ∀ tf : Linear_function, ∀ lbl : Positive, ∀ c : Linear_code, debugvar_match_function(f, tf) → " +
      match_label("linear_fn_code(f)", "linear_fn_code(tf)", "c"),
    seq([
      gens, @tactics.disch_then(h => @tactics.assume_tac(
        @bool.conjunct2(@bool.conjunct2(@drule.match_mp(thm("debugvar_match_function_fields"))(h))),
      )),
      meson([thm("debugvar_find_label_match_rec")]),
    ]),
  )
}

///|
fn prove_debugvar_globalenvs() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let ctx = debugvar_context
  let match_gen = @simp.rewrite_rule(@list.List([thm("debugvar_match_prog"), thm("match_program")]))
  let from_match = (name : String, tac : @tactics.ThmTactic) => seq([
    gens, @tactics.disch_then(h => tac(@drule.match_mp(thm(name))(match_gen(h)))),
  ])
  let translated = (arguments : String, lookup : (String) -> String) =>
    ctx + "(\{arguments}∀ f : Linear_fundef, \{lookup("p")} == SOME(f) → (∃ tf : Linear_fundef, \{lookup("tp")} == SOME(tf) && debugvar_transf_fundef(f) == OK(tf)))"
  let take_translation = (name : String) => from_match(name, h => seq([@tactics.mp_tac(h), meson([])]))
  lemma(
    "debugvar_symbols_preserved",
    ctx + "(∀ id : Positive, genv_find_symbol(genv_globalenv(tp), id) == genv_find_symbol(genv_globalenv(p), id))",
    from_match("genv_find_symbol_match", h => @tactics.accept_tac(h)),
  )
  lemma(
    "debugvar_senv_preserved",
    ctx + "senv_equiv(genv_to_senv(genv_globalenv(p)), genv_to_senv(genv_globalenv(tp)))",
    from_match("genv_senv_match", h => @tactics.accept_tac(h)),
  )
  lemma(
    "debugvar_functions_translated",
    translated("∀ v : Val, ", p => "genv_find_funct(genv_globalenv(\{p}), v)"),
    take_translation("genv_find_funct_match"),
  )
  lemma(
    "debugvar_function_ptr_translated",
    translated("∀ b : Positive, ", p => "genv_find_funct_ptr(genv_globalenv(\{p}), b)"),
    take_translation("genv_find_funct_ptr_match"),
  )
  lemma(
    "debugvar_sig_preserved",
    "∀ f : Linear_fundef, ∀ tf : Linear_fundef, debugvar_transf_fundef(f) == OK(tf) → linear_funsig(tf) == linear_funsig(f)",
    seq([
      gens,
      @tactics.thenl(seq([
        cases_on("f", "Linear_fundef", "fundef"),
        rw([thm("debugvar_transf_fundef"), thm("transf_partial_fundef")]),
        @tactics.disch_tac,
      ]), @list.List([
        seq([
          @tactics.first_assum(h => @tactics.strip_assume_tac(@drule.match_mp(thm("bind_inversion"))(h))),
          @tactics.first_assum(h => {
            let matched = @drule.match_mp(thm("debugvar_transf_function_match"))(h)
            @tactics.assume_tac(@bool.conjunct1(@drule.match_mp(thm("debugvar_match_function_fields"))(matched)))
          }),
          meson([thm("linear_funsig"), @ind_types.injectivity("res")]),
        ]),
        meson([@ind_types.injectivity("res")]),
      ])),
    ]),
  )
  lemma(
    "debugvar_find_function_translated",
    translated("∀ ros : Sum[Mreg, Positive], ∀ rs : Linear_locset, ", p => "linear_find_function(genv_globalenv(\{p}), ros, rs)"),
    seq([
      gens, @tactics.disch_then(h => {
        let sym = @drule.match_mp(thm("debugvar_symbols_preserved"))(h)
        let fn_lookup = @drule.match_mp(thm("debugvar_functions_translated"))(h)
        let ptr_lookup = @drule.match_mp(thm("debugvar_function_ptr_translated"))(h)
        seq([
          gens, cases_on("ros", "Sum[Mreg, Positive]", "sum"),
          rw([thm("linear_find_function"), sym]),
          @tactics.first(@list.List([
            @tactics.match_accept_tac(fn_lookup),
            seq([
              @tactics.struct_cases_tac(@bool.ispec(
                @common.tm("genv_find_symbol(genv_globalenv((p : Linear_program)), (a : Positive))"),
                @ind_types.cases("option"),
              )),
              rw([@ind_types.distinctness("option")]),
              @tactics.match_accept_tac(ptr_lookup),
            ]),
          ])),
        ])
      }),
    ]),
  )
}

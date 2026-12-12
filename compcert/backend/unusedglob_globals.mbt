// CompCert's backend/Unusedglobproof.v (v3.18), global lookups and the
// definition of the initial memory injection. The five fields of
// meminj_preserves_globals are named predicates. The SOUNDNESS section's
// source and target global environments are derived from the programs.

///|
let unusedglob_inj = "(Positive) -> Option[(Positive, Int)]"

///|
let unusedglob_zero = "int_of_num(0)"

///|
let unusedglob_programs = "∀ p : \{unusedglob_program}, ∀ tp : \{unusedglob_program}, "

///|
let unusedglob_soundness : String =
  unusedglob_programs +
  "∀ used : \{unusedglob_set}, unusedglob_valid_used_set(p, used) → unusedglob_match_prog_1(used, p, tp) → "

///|
let unusedglob_ge = "genv_globalenv((p : \{unusedglob_program}))"

///|
let unusedglob_tge = "genv_globalenv((tp : \{unusedglob_program}))"

///|
fn define_unusedglob_globals() -> Unit raise {
  let set = unusedglob_set
  let ge = unusedglob_ge
  let tge = unusedglob_tge
  let z = unusedglob_zero
  let j = unusedglob_inj
  let gd = unusedglob_gd
  let programs = unusedglob_programs
  def("unusedglob_kept", "∀ used : \{set}, ∀ id : Positive, unusedglob_kept(used, id) == pset_in(id, used)")
  let context = programs + "∀ j : \{j}, "
  def(
    "unusedglob_symbols_inject_1",
    context + "unusedglob_symbols_inject_1(p, tp, j) == (∀ id : Positive, ∀ b : Positive, ∀ b' : Positive, ∀ delta : Int, j(b) == SOME((b', delta)) → genv_find_symbol(\{ge}, id) == SOME(b) → delta == \{z} && genv_find_symbol(\{tge}, id) == SOME(b'))",
  )
  def(
    "unusedglob_symbols_inject_2",
    programs + "∀ used : \{set}, ∀ j : \{j}, unusedglob_symbols_inject_2(p, tp, used, j) == (∀ id : Positive, ∀ b : Positive, unusedglob_kept(used, id) → genv_find_symbol(\{ge}, id) == SOME(b) → (∃ b' : Positive, genv_find_symbol(\{tge}, id) == SOME(b') && j(b) == SOME((b', \{z}))))",
  )
  def(
    "unusedglob_symbols_inject_3",
    context + "unusedglob_symbols_inject_3(p, tp, j) == (∀ id : Positive, ∀ b' : Positive, genv_find_symbol(\{tge}, id) == SOME(b') → (∃ b : Positive, genv_find_symbol(\{ge}, id) == SOME(b) && j(b) == SOME((b', \{z}))))",
  )
  def(
    "unusedglob_defs_inject",
    programs + "∀ used : \{set}, ∀ j : \{j}, unusedglob_defs_inject(p, tp, used, j) == (∀ b : Positive, ∀ b' : Positive, ∀ delta : Int, ∀ gd : \{gd}, j(b) == SOME((b', delta)) → genv_find_def(\{ge}, b) == SOME(gd) → genv_find_def(\{tge}, b') == SOME(gd) && delta == \{z} && (∀ id : Positive, unusedglob_ref_def(gd, id) → unusedglob_kept(used, id)))",
  )
  def(
    "unusedglob_defs_rev_inject",
    context + "unusedglob_defs_rev_inject(p, tp, j) == (∀ b : Positive, ∀ b' : Positive, ∀ delta : Int, ∀ gd : \{gd}, j(b) == SOME((b', delta)) → genv_find_def(\{tge}, b') == SOME(gd) → genv_find_def(\{ge}, b) == SOME(gd) && delta == \{z})",
  )
  def(
    "unusedglob_meminj_preserves_globals",
    programs + "∀ used : \{set}, ∀ j : \{j}, unusedglob_meminj_preserves_globals(p, tp, used, j) == (unusedglob_symbols_inject_1(p, tp, j) && unusedglob_symbols_inject_2(p, tp, used, j) && unusedglob_symbols_inject_3(p, tp, j) && unusedglob_defs_inject(p, tp, used, j) && unusedglob_defs_rev_inject(p, tp, j))",
  )
  def(
    "unusedglob_init_meminj",
    programs + "∀ b : Positive, unusedglob_init_meminj(p, tp, b) == (match genv_invert_symbol(\{ge}, b) { NONE => NONE; SOME(id) => (match genv_find_symbol(\{tge}, id) { NONE => NONE; SOME(b') => SOME((b', \{z})) }) })",
  )
}

///|
fn prove_unusedglob_global_bindings() -> Unit raise {
  let prog = unusedglob_program
  let set = unusedglob_set
  let gd = unusedglob_gd
  let ge = unusedglob_ge
  let tge = unusedglob_tge
  let context = unusedglob_soundness
  let programs = unusedglob_programs
  let z = unusedglob_zero
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  let term = @common.tm
  let valid = thm("unusedglob_valid_used_set")
  let is_kept = thm("unusedglob_kept")
  let source_symbol = (id : String, b : String) => "genv_find_symbol(\{ge}, \{id}) == SOME(\{b})"
  let target_symbol = (id : String, b : String) => "genv_find_symbol(\{tge}, \{id}) == SOME(\{b})"
  let defmap = "ptree_get(id, prog_defmap(tp)) == (if pset_mem(id, used) { ptree_get(id, prog_defmap(p)) } else { NONE })"
  for (name, property) in [
    ("main", "prog_main(tp) == prog_main(p)"),
    ("public", "prog_public(tp) == prog_public(p)"),
    ("def", "∀ id : Positive, \{defmap}"),
    ("unique", "list_norepet(prog_defs_names(tp))"),
  ] {
    lemma(
      "unusedglob_match_prog_" + name,
      "∀ used : \{set}, ∀ p : \{prog}, ∀ tp : \{prog}, unusedglob_match_prog_1(used, p, tp) → (\{property})",
      seq([rw([thm("unusedglob_match_prog_1")]), meson([])]),
    )
  }
  let kept = "∀ p : \{prog}, ∀ used : \{set}, unusedglob_valid_used_set(p, used) → "
  for (name, property, facts) in [
    ("closed", "(∀ id : Positive, ∀ gd : \{gd}, ∀ id' : Positive, unusedglob_kept(used, id) → ptree_get(id, prog_defmap(p)) == SOME(gd) → unusedglob_ref_def(gd, id') → unusedglob_kept(used, id'))", [thm("unusedglob_used_set_closed")]),
    ("main", "unusedglob_kept(used, prog_main(p))", []),
    ("public", "(∀ id : Positive, MEM(id, prog_public(p)) → unusedglob_kept(used, id))", []),
  ] {
    lemma("unusedglob_kept_" + name, kept + property, seq([rw([valid, is_kept] + facts), meson([])]))
  }
  let prog_map = thm("unusedglob_match_prog_def")
  let option = [@ind_types.distinctness("option"), @equal.gsym(@ind_types.distinctness("option"))]
  let domain = thm("prog_defmap_dom")
  let symbol_in_dom = thm("genv_find_symbol_inversion")
  let find_symbol = thm("genv_find_symbol_exists")
  let in_defs = thm("in_prog_defmap")
  lemma(
    "unusedglob_transform_find_symbol_1",
    context + "(∀ id : Positive, ∀ b : Positive, \{source_symbol("id", "b")} → unusedglob_kept(used, id) → (∃ b' : Positive, \{target_symbol("id", "b'")}))",
    seq([
      gens, @tactics.disch_tac, @tactics.disch_then(h => {
        let mapping = @drule.match_mp(prog_map)(h)
        seq([strip, @tactics.mp_tac(@bool.spec(term("(id : Positive)"), mapping)),
          asm_rw([is_kept, thm("pset_in")]), meson([domain, symbol_in_dom, find_symbol, in_defs, is_kept, thm("pset_in")]),
        ])
      }),
    ]),
  )
  lemma(
    "unusedglob_transform_find_symbol_2",
    context + "(∀ id : Positive, ∀ b : Positive, \{target_symbol("id", "b")} → unusedglob_kept(used, id) && (∃ b' : Positive, \{source_symbol("id", "b'")}))",
    seq([
      gens, @tactics.disch_tac, @tactics.disch_then(h => {
        let mapping = @drule.match_mp(prog_map)(h)
        seq([
          strip, @tactics.mp_tac(@bool.spec(term("(id : Positive)"), mapping)),
          @class.asm_cases_tac(term("pset_mem((id : Positive), (used : \{set}))")),
          asm_rw([is_kept, thm("pset_in")]),
          meson([domain, symbol_in_dom, find_symbol, in_defs] + option),
        ])
      }),
    ]),
  )
  let init = thm("unusedglob_init_meminj")
  let invert = thm("genv_find_invert_symbol")
  lemma(
    "unusedglob_init_meminj_eq",
    programs + "∀ id : Positive, ∀ b : Positive, ∀ b' : Positive, \{source_symbol("id", "b")} → \{target_symbol("id", "b'")} → unusedglob_init_meminj(p, tp, b) == SOME((b', \{z}))",
    seq([gens, @tactics.disch_then(h => @tactics.disch_then(target => rw([init, @drule.match_mp(invert)(h), target])))]),
  )
  lemma(
    "unusedglob_init_meminj_invert",
    programs + "∀ b : Positive, ∀ b' : Positive, ∀ delta : Int, unusedglob_init_meminj(p, tp, b) == SOME((b', delta)) → delta == \{z} && (∃ id : Positive, \{source_symbol("id", "b")} && \{target_symbol("id", "b'")})",
    seq([
      gens, rw([init]),
      @tactics.thenl(@tactics.disj_cases_tac(@bool.ispec(
        term("genv_invert_symbol(\{ge}, (b : Positive))"), @ind_types.cases("option"),
      )), @list.List([
        asm_rw(option),
        @tactics.first_assum(h => @tactics.x_choose_then(term("(id : Positive)"))(eq => seq([
          rw([eq]),
          @tactics.disj_cases_tac(@bool.ispec(term("genv_find_symbol(\{tge}, (id : Positive))"), @ind_types.cases("option"))),
          @tactics.try_tac(@tactics.first_assum(e => @tactics.x_choose_then(term("(tb : Positive)"))(eq => @tactics.assume_tac(eq))(e))),
          asm_rw(option + [@ind_types.injectivity("option"), @pair.thm("PAIR_EQ")]),
          meson([@drule.match_mp(thm("genv_invert_find_symbol"))(eq)]),
        ]))(h)),
      ])),
    ]),
  )
}

// Linking the pass-specific global injection fields to Events' Senv
// contract. These theorems hold for every injection with those fields.

///|
fn prove_unusedglob_symbols_inject() -> Unit raise {
  let ge = unusedglob_ge
  let tge = unusedglob_tge
  let set = unusedglob_set
  let inj = unusedglob_inj
  let context = unusedglob_soundness
  let programs = unusedglob_programs
  let term = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  let preserves = thm("unusedglob_meminj_preserves_globals")
  let symbols1 = thm("unusedglob_symbols_inject_1")
  let symbols2 = thm("unusedglob_symbols_inject_2")
  let option = [@ind_types.injectivity("option"), @ind_types.distinctness("option"), @equal.gsym(@ind_types.distinctness("option"))]
  let ge_senv = "genv_to_senv(\{ge})"
  let tge_senv = "genv_to_senv(\{tge})"
  let senv = thm("genv_to_senv_fields")
  let public = thm("genv_public_symbol")
  let genv_public = thm("genv_globalenv_public")
  let projections = [preserves, symbols1, symbols2, thm("unusedglob_symbols_inject_3"), thm("unusedglob_defs_inject"), thm("unusedglob_defs_rev_inject")]
  let split_public = seq([
    @tactics.disj_cases_tac(@bool.ispec(term("genv_find_symbol(\{tge}, (id : Positive))"), @ind_types.cases("option"))),
    @tactics.try_tac(@tactics.first_assum(h => @tactics.choose_then(eq => @tactics.assume_tac(eq))(h))),
    @tactics.disj_cases_tac(@bool.ispec(term("genv_find_symbol(\{ge}, (id : Positive))"), @ind_types.cases("option"))),
    @tactics.try_tac(@tactics.first_assum(h => @tactics.choose_then(eq => @tactics.assume_tac(eq))(h))),
    asm_rw(option),
  ])
  lemma(
    "unusedglob_globals_symbols_inject",
    context + "(∀ j : \{inj}, unusedglob_meminj_preserves_globals(p, tp, used, j) → symbols_inject(j, \{ge_senv}, \{tge_senv}))",
    seq([
      gens, @tactics.disch_then(hv => @tactics.disch_then(ht => {
        let kept_public = @drule.match_mp(thm("unusedglob_kept_public"))(hv)
        let same_public = @drule.match_mp(thm("unusedglob_match_prog_public"))(ht)
        seq([
          gens, rw(projections + [thm("symbols_inject"), senv]),
          @tactics.disch_then(@tactics.strip_assume_tac),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            seq([gens, rw([public, genv_public, same_public]), split_public, meson([kept_public] + option)]),
            @tactics.thenl(@tactics.conj_tac, @list.List([
              meson([]),
              @tactics.thenl(@tactics.conj_tac, @list.List([
                seq([
                  gens, rw([public, genv_public]),
                  @tactics.disj_cases_tac(@bool.ispec(term("genv_find_symbol(\{ge}, (id : Positive))"), @ind_types.cases("option"))),
                  @tactics.try_tac(@tactics.first_assum(h => @tactics.choose_then(eq => @tactics.assume_tac(eq))(h))),
                  asm_rw(option), meson([kept_public] + option),
                ]),
                seq([
                  gens, rw([thm("genv_block_is_volatile")]),
                  @tactics.disj_cases_tac(@bool.ispec(term("genv_find_var_info(\{ge}, (b1 : Positive))"), @ind_types.cases("option"))),
                  @tactics.try_tac(@tactics.first_assum(h => @tactics.choose_then(eq => @tactics.assume_tac(eq))(h))),
                  @tactics.disj_cases_tac(@bool.ispec(term("genv_find_var_info(\{tge}, (b2 : Positive))"), @ind_types.cases("option"))),
                  @tactics.try_tac(@tactics.first_assum(h => @tactics.choose_then(eq => @tactics.assume_tac(eq))(h))),
                  asm_rw(option), meson([thm("genv_find_var_info_iff")] + option),
                ]),
              ])),
            ])),
          ])),
        ])
      })),
    ]),
  )
  lemma(
    "unusedglob_symbol_address_inject",
    programs + "∀ used : \{set}, ∀ j : \{inj}, ∀ id : Positive, ∀ ofs : Word[64], unusedglob_meminj_preserves_globals(p, tp, used, j) → unusedglob_kept(used, id) → val_inject(j, genv_symbol_address(\{ge}, id, ofs), genv_symbol_address(\{tge}, id, ofs))",
    seq([
      gens, rw([preserves, symbols2, thm("genv_symbol_address")]),
      @tactics.disch_then(@tactics.strip_assume_tac), @tactics.disch_tac,
      split_public,
      rw([thm("val_inject_ptr_l"), thm("val_inject_rules"), @ind_types.injectivity("val")]),
      meson([thm("integers_zero"), thm("integers_add_zero")] + option),
    ]),
  )
}

///|
fn prove_unusedglob_initial_globals() -> Unit raise {
  let ge = unusedglob_ge
  let tge = unusedglob_tge
  let z = unusedglob_zero
  let gd = unusedglob_gd
  let prog = unusedglob_program
  let context = unusedglob_soundness
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let specialize = (args : Array[@kernel.Term], rule : @kernel.Thm) =>
    @bool.ispecl(@list.List(args), rule)
  let p = tm("(p : \{prog})")
  let tp = tm("(tp : \{prog})")
  let used = tm("(used : \{unusedglob_set})")
  let id = tm("(id : Positive)")
  let name = tm("(name : Positive)")
  let block = tm("(b : Positive)")
  let target = tm("(b' : Positive)")
  let defn = tm("(gd : \{gd})")
  let other = tm("(other : Positive)")
  let find_def = thm("genv_find_def_symbol")
  let invert = thm("unusedglob_init_meminj_invert")
  let inject = thm("unusedglob_init_meminj_eq")
  let preserve = thm("unusedglob_meminj_preserves_globals")
  let defs = thm("unusedglob_defs_inject")
  let option = @ind_types.injectivity("option")
  let with_mapping = (mapping : @kernel.Thm, next : (@kernel.Thm, @kernel.Thm, @kernel.Thm) -> @tactics.Tactic raise) => {
    let (zero, witnesses) = @bool.conj_pair(@drule.match_mp(invert)(mapping))
    @tactics.x_choose_then(name)(pair => {
      let (left, right) = @bool.conj_pair(pair)
      next(zero, left, right)
    })(witnesses)
  }
  // Coq uses find_def_symbol in both directions, identifying blocks whose
  // symbol lookups return the same option.
  let with_definition = (program : @kernel.Term, symbol : @kernel.Thm, binding : @kernel.Thm, next : @tactics.ThmTactic) => {
    let lookup = specialize([program, name, defn], find_def)
    @tactics.x_choose_then(other)(pair => {
      let (lookup_other, definition) = @bool.conj_pair(pair)
      let same_block = @simp.rewrite_rule(@list.List([option]))(
        @kernel.trans(@equal.sym(lookup_other), symbol),
      )
      next(@simp.rewrite_rule(@list.List([same_block]))(definition))
    })(@kernel.eq_mp(lookup, binding))
  }
  let binding_at = (program : @kernel.Term, symbol : @kernel.Thm, definition : @kernel.Thm) => {
    let lookup = specialize([program, name, defn], find_def)
    let witness = @kernel.rand(@kernel.rand(@kernel.concl(symbol)))
    let exists = @kernel.rand(@kernel.concl(lookup))
    @kernel.eq_mp(@equal.sym(lookup), @bool.exists_rule(exists, witness, @bool.conj(symbol, definition)))
  }
  lemma(
    "unusedglob_init_meminj_preserves_globals",
    context + "unusedglob_meminj_preserves_globals(p, tp, used, unusedglob_init_meminj(p, tp))",
    seq([
      gens, @tactics.disch_then(valid => @tactics.disch_then(transf => {
        let under_match = (theorem : String) => @bool.mp(
          @bool.mp(specialize([p, tp, used], thm(theorem)), valid), transf,
        )
        let to_target = under_match("unusedglob_transform_find_symbol_1")
        let from_target = under_match("unusedglob_transform_find_symbol_2")
        let map = @bool.mp(specialize([used, p, tp], thm("unusedglob_match_prog_def")), transf)
        let kept_context = @bool.mp(specialize([p, used], thm("unusedglob_kept_closed")), valid)
        let kept_mem = (kept : @kernel.Thm) =>
          @simp.rewrite_rule(@list.List([thm("unusedglob_kept"), thm("pset_in")]))(kept)
        let translate = (forward : Bool) => seq([
          gens, @tactics.disch_then(mapping => @tactics.disch_then(definition =>
            with_mapping(mapping, (zero, left, right) => {
              let kept_id = @bool.conjunct1(@bool.mp(specialize([name, target], from_target), right))
              let maps = @simp.rewrite_rule(@list.List([kept_mem(kept_id)]))(@bool.spec(name, map))
              if forward {
                let binding = binding_at(p, left, definition)
                let target_binding = @simp.rewrite_rule(@list.List([@equal.sym(maps)]))(binding)
                let closed = @drule.match_mp(
                  @drule.match_mp(specialize([name, defn], kept_context))(kept_id),
                )(binding)
                with_definition(tp, right, target_binding, target_definition =>
                  @tactics.accept_tac(@bool.conj(target_definition, @bool.conj(zero, closed))))
              } else {
                let binding = binding_at(tp, right, definition)
                let source_binding = @simp.rewrite_rule(@list.List([maps]))(binding)
                with_definition(p, left, source_binding, source_definition =>
                  @tactics.accept_tac(@bool.conj(source_definition, zero)))
              }
            }))),
        ])
        let symbol1 = seq([
          gens, @tactics.disch_then(mapping => @tactics.disch_then(symbol =>
            with_mapping(mapping, (zero, left, right) => {
              let variables = thm("genv_vars_inj")
              let expand = @simp.rewrite_rule(@list.List([thm("genv_find_symbol")]))
              let same_id = @drule.match_mp(@drule.match_mp(variables)(expand(left)))(expand(symbol))
              let target_symbol = @simp.rewrite_rule(@list.List([same_id]))(right)
              @tactics.accept_tac(@bool.conj(zero, target_symbol))
            }))),
        ])
        let symbol2 = seq([
          gens, @tactics.disch_then(kept => @tactics.disch_then(symbol => {
            let target_exists = @bool.mp(@bool.mp(specialize([id, block], to_target), symbol), kept)
            @tactics.x_choose_then(target)(found => seq([
              @tactics.exists_tac(target),
              @tactics.accept_tac(@bool.conj(found, @drule.match_mp(@drule.match_mp(inject)(symbol))(found))),
            ]))(target_exists)
          })),
        ])
        let symbol3 = seq([
          gens, @tactics.disch_then(symbol => {
            let source_exists = @bool.conjunct2(@bool.mp(specialize([id, target], from_target), symbol))
            @tactics.x_choose_then(block)(found => seq([
              @tactics.exists_tac(block),
              @tactics.accept_tac(@bool.conj(found, @drule.match_mp(@drule.match_mp(inject)(found))(symbol))),
            ]))(source_exists)
          }),
        ])
        seq([
          rw([preserve, thm("unusedglob_symbols_inject_1"), thm("unusedglob_symbols_inject_2"),
            thm("unusedglob_symbols_inject_3"), defs, thm("unusedglob_defs_rev_inject")]),
          @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
            symbol1, symbol2, symbol3, translate(true), translate(false),
          ])),
        ])
      })),
    ]),
  )
  lemma(
    "unusedglob_init_meminj_invert_strong",
    context + "(∀ b : Positive, ∀ b' : Positive, ∀ delta : Int, unusedglob_init_meminj(p, tp, b) == SOME((b', delta)) → delta == \{z} && (∃ id : Positive, ∃ gd : \{gd}, genv_find_symbol(\{ge}, id) == SOME(b) && genv_find_symbol(\{tge}, id) == SOME(b') && genv_find_def(\{ge}, b) == SOME(gd) && genv_find_def(\{tge}, b') == SOME(gd) && (∀ i : Positive, unusedglob_ref_def(gd, i) → unusedglob_kept(used, i))))",
    seq([
      gens, @tactics.disch_then(valid => @tactics.disch_then(transf => {
        let preserved = @bool.mp(@bool.mp(
          specialize([p, tp, used], thm("unusedglob_init_meminj_preserves_globals")), valid,
        ), transf)
        let forward = @simp.rewrite_rule(@list.List([defs]))(
          @bool.conjuncts_rule(@simp.rewrite_rule(@list.List([preserve]))(preserved)).to_array()[3],
        )
        seq([
          gens, @tactics.disch_then(mapping => with_mapping(mapping, (zero, left, right) => {
            let in_names = @drule.match_mp(thm("genv_find_symbol_inversion"))(left)
            let binding_exists = @drule.match_mp(thm("prog_defmap_dom"))(in_names)
            @tactics.x_choose_then(defn)(binding => with_definition(p, left, binding, definition => {
              let zero_mapping = @simp.rewrite_rule(@list.List([zero]))(mapping)
              let related = @bool.mp(@bool.mp(specialize([block, target, tm(z), defn], forward), zero_mapping), definition)
              let (target_def, tail) = @bool.conj_pair(related)
              seq([
                rw([zero]), @tactics.exists_tac(name), @tactics.exists_tac(defn),
                rw([left, right, definition, target_def, @bool.conjunct2(tail)]),
              ])
            }))(binding_exists)
          })),
        ])
      })),
    ]),
  )
}

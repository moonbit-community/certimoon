// CompCert's cfrontend/Ctypes.v (v3.18), canonical field layout under extension.
// Copyright INRIA. Distributed under the GNU Lesser General Public License,
// version 2.1 or later, and under the INRIA Non-Commercial License Agreement.

///|
fn prove_ctypes_field_stability() -> Unit raise {
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let envs = "∀ env : Ctypes_composite_env, ∀ env' : Ctypes_composite_env, "
  let ext = "(∀ id : Positive, ∀ co : Ctypes_composite, ptree_get(id, env) == SOME(co) → ptree_get(id, env') == SOME(co)) → "
  let prefix = envs + ext
  let add_stability = (names : Array[String]) => @tactics.disch_then(e => {
    let laws = names.map(name => @drule.match_mp(thm(name))(e))
    seq(laws.map(h => @tactics.assume_tac(h)))
  })
  let complete = "ctypes_complete_type(env, ctypes_type_member(m))"
  for (name, defs) in [
    ("next_field", ["ctypes_next_field", "ctypes_bitalignof", "ctypes_bitsizeof"]),
    ("layout_field", ["ctypes_layout_field", "ctypes_bitalignof"]),
  ] {
    lemma("ctypes_\{name}_stable",
      prefix + "(∀ m : Ctypes_member, ∀ pos : Int, \{complete} → ctypes_\{name}(env', pos, m) == ctypes_\{name}(env, pos, m))",
      seq([
        @tactics.gen_tac, @tactics.gen_tac, add_stability(["ctypes_alignof_stable", "ctypes_sizeof_stable"]),
        gens, cases_on("(m : Ctypes_member)", "ctypes_member"),
        rw((defs + ["ctypes_type_member"]).map(thm)), strip, asm_simp([]),
      ]))
  }
  for name in ["field_offset_rec", "union_field_offset"] {
    let extra = if name == "field_offset_rec" { "∀ pos : Int, " } else { "" }
    let position = if name == "field_offset_rec" { ", pos" } else { "" }
    lemma("ctypes_\{name}_stable",
      prefix + "(∀ id : Positive, ∀ ms : Ctypes_members, \{extra}ctypes_complete_members(env, ms) → ctypes_\{name}(env', id, ms\{position}) == ctypes_\{name}(env, id, ms\{position}))",
      seq([
        @tactics.gen_tac, @tactics.gen_tac, add_stability(["ctypes_layout_field_stable", "ctypes_next_field_stable"]),
        @tactics.gen_tac, @lists.list_induct_tac, rw([thm("ctypes_" + name), thm("ctypes_complete_members")]),
        strip, @class.cond_cases_tac, asm_simp([]),
      ]))
  }
  lemma("ctypes_field_offset_stable",
    prefix + "(∀ id : Positive, ∀ ms : Ctypes_members, ctypes_complete_members(env, ms) → ctypes_field_offset(env', id, ms) == ctypes_field_offset(env, id, ms))",
    seq([
      @tactics.gen_tac, @tactics.gen_tac, add_stability(["ctypes_field_offset_rec_stable"]),
      rw([thm("ctypes_field_offset")]), strip, asm_simp([]),
    ]))
}

///|
fn prove_ctypes_complete_stability() -> Unit raise {
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let prefix = "∀ env : Ctypes_composite_env, ∀ env' : Ctypes_composite_env, (∀ id : Positive, ∀ co : Ctypes_composite, ptree_get(id, env) == SOME(co) → ptree_get(id, env') == SOME(co)) → "
  let complete = thm("ctypes_complete_type")
  let reduce = @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv))
  let source = tm("ptree_get((a0 : Positive), (env : Ctypes_composite_env))")
  let ind = specialize(thm("ctypes_type_induct"), [
    "(P : (Ctypes_type) -> Bool)", "(ts : List[Ctypes_type]) => T",
  ])
  let ind = @bool.gen_all(@simp.rewrite_rule(@list.List([]))(ind))
  let base = seq([gens, rw([complete])])
  let composite = seq([
    gens, rw([complete]),
    @tactics.thenl(@tactics.strip_assume_tac(@bool.ispec(source, @ind_types.cases("option"))), @list.List([
      seq([asm_rw([]), reduce, rw([])]),
      seq([
        @tactics.first_assum(h => @tactics.first_assum(g => @tactics.assume_tac(@drule.match_mp(h)(g)))),
        asm_rw([]), reduce, rw([]),
      ]),
    ])),
  ])
  lemma("ctypes_complete_type_stable",
    prefix + "(∀ t : Ctypes_type, ctypes_complete_type(env, t) → ctypes_complete_type(env', t))",
    seq([
      @tactics.gen_tac, @tactics.gen_tac, @tactics.disch_tac,
      @tactics.thenl(seq([@tactics.match_mp_tac(ind), @tactics.repeat_tac(@tactics.conj_tac)]), @list.List([
        base, base, base, base, base,
        seq([gens, @tactics.disch_tac, rw([complete]), asm_rw([])]),
        base, composite, composite,
      ])),
    ]))
  lemma("ctypes_complete_members_stable",
    prefix + "(∀ ms : Ctypes_members, ctypes_complete_members(env, ms) → ctypes_complete_members(env', ms))",
    seq([
      @tactics.gen_tac, @tactics.gen_tac,
      @tactics.disch_then(h => @tactics.assume_tac(@drule.match_mp(thm("ctypes_complete_type_stable"))(h))),
      @lists.list_induct_tac, rw([thm("ctypes_complete_members")]), strip, asm_simp([]),
    ]))
}

///|
fn prove_ctypes_composite_members_complete() -> Unit raise {
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let substitute = @tactics.repeat_tac(@tactics.first_x_assum(h => {
    let (l, r) = @kernel.dest_eq(@kernel.concl(h))
    if @kernel.is_var(l) && !@kernel.vfree_in(l, r) {
      @tactics.subst_all_tac(h)
    } else if @kernel.is_var(r) && !@kernel.vfree_in(r, l) {
      @tactics.subst_all_tac(@equal.sym(h))
    } else {
      raise Failure("expected an equation for a variable")
    }
  }))
  let env = "(env : Ctypes_composite_env)"
  let lookup = "ptree_get((id : Positive), \{env})"
  let args = "∀ env : Ctypes_composite_env, ∀ id : Positive, ∀ su : Ctypes_struct_or_union, ∀ ms : Ctypes_members, ∀ a : Ctypes_attr, ∀ co : Ctypes_composite, "
  let al = "ctypes_align_attr((a : Ctypes_attr), ctypes_alignof_composite(\{env}, (ms : Ctypes_members)))"
  let sz = "align(ctypes_sizeof_composite(\{env}, (su : Ctypes_struct_or_union), (ms : Ctypes_members)), \{al})"
  let rank = "ctypes_rank_members(\{env}, (ms : Ctypes_members))"
  let build_members = @tactics.prove(tm(
    "\{args} ctypes_co_members(Ctypes_Build_composite(su, ms, a, \{sz}, \{al}, \{rank})) == ms",
  ), seq([
    gens, @tactics.mp_tac(specialize(thm("ctypes_mk_composite_fields"), [
      "(su : Ctypes_struct_or_union)", "(ms : Ctypes_members)", "(a : Ctypes_attr)", sz, al, rank,
    ])),
    rw([thm("ctypes_composite_of_def_wf")]), strip, asm_rw([]),
  ]))
  let cons_complete = "ctypes_composite_of_def_members_complete"
  let shape = "ctypes_complete_members(env, ctypes_co_members(co))"
  lemma(cons_complete,
    "\{args} ctypes_composite_of_def(env, id, su, ms, a) == OK(co) → \{lookup} == NONE && \{shape}",
    seq([
      gens, rw([thm("ctypes_composite_of_def")]),
      @tactics.disj_cases_then(h => @tactics.strip_assume_tac(h))(@bool.ispec(tm(lookup), @ind_types.cases("option"))),
      asm_rw([]), @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv)),
      rw([@ind_types.distinctness("res")]),
      @class.cond_cases_tac,
      asm_rw([@ind_types.injectivity("res"), @ind_types.distinctness("res")]), strip, substitute,
      asm_rw([build_members]),
    ]))
  let all = (e : String) =>
    "(∀ i : Positive, ∀ c : Ctypes_composite, ptree_get(i, \{e}) == SOME(c) → ctypes_complete_members(\{e}, ctypes_co_members(c)))"
  let updated = "ptree_set(id, co, env)"
  let ext = "∀ i : Positive, ∀ c : Ctypes_composite, ptree_get(i, env) == SOME(c) → ptree_get(i, \{updated}) == SOME(c)"
  let set = "ctypes_complete_members_set"
  lemma(set,
    "∀ env : Ctypes_composite_env, ∀ id : Positive, ∀ co : Ctypes_composite, \{lookup} == NONE → \{shape} → \{all("env")} → \{all(updated)}",
    seq([
      gens, strip,
      have(ext, seq([
        gens, rw([thm("ptree_gsspec")]), @class.cond_cases_tac,
        asm_rw([@ind_types.distinctness("option")]),
      ])),
      @tactics.first_assum(h => @tactics.assume_tac(@drule.match_mp(thm("ctypes_complete_members_stable"))(h))),
      @tactics.first_x_assum(h => {
        let (left, _) = @kernel.dest_eq(@kernel.concl(h))
        guard left is Comb(Comb(Const("ptree_get", _), _), tree) &&
          tree is Comb(Comb(Comb(Const("ptree_set", _), _), _), _) else {
          raise Failure("expected the updated binding")
        }
        @tactics.mp_tac(h)
      }),
      rw([thm("ptree_gsspec")]), @class.cond_cases_tac, asm_rw([@ind_types.injectivity("option")]),
      strip, substitute, asm_simp([]),
      @tactics.first_assum(get => @tactics.first_assum(all => {
        let old = @drule.match_mp(all)(get)
        @tactics.first_assum(stable => @tactics.accept_tac(@drule.match_mp(stable)(old)))
      })),
    ]))
  let induction = "ctypes_add_composite_definitions_members_complete"
  let args = "∀ defs : List[Ctypes_composite_definition], ∀ env : Ctypes_composite_env, ∀ out : Ctypes_composite_env, "
  let compute = "ctypes_add_composite_definitions(env, defs) == OK(out)"
  let bind_inv = @drule.match_mp(thm("bind_inversion"))
  let splits : @tactics.Tactic = goal => {
    let typed = @term_syntax.parse_type("Ctypes_composite_definition")
    for v in @kernel.frees(goal.1) {
      if @kernel.type_of(v) == typed {
        return @tactics.struct_cases_tac(@bool.ispec(v, @ind_types.cases("ctypes_composite_definition")))(goal)
      }
    }
    raise Failure("expected a composite definition")
  }
  lemma(induction,
    "\{args} \{compute} → \{all("env")} → \{all("out")}",
    @tactics.thenl(@lists.list_induct_tac, @list.List([
      seq([
        rw([thm("ctypes_add_composite_definitions"), @ind_types.injectivity("res")]), strip, substitute,
        @tactics.first_assum(rule => @tactics.first_assum(h => @tactics.accept_tac(@drule.match_mp(rule)(h)))),
      ]),
      seq([
        gens, splits, rw([thm("ctypes_add_composite_definitions")]),
        @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv)),
        @tactics.disch_then(h => @tactics.strip_assume_tac(bind_inv(h))),
        @tactics.disch_tac,
        @tactics.first_assum(h => {
          let facts = @drule.match_mp(thm(cons_complete))(h)
          let rule = @drule.match_mp(thm(set))(@bool.conjunct1(facts))
          let all_complete = @drule.match_mp(rule)(@bool.conjunct2(facts))
          @tactics.first_assum(inv => @tactics.assume_tac(@drule.match_mp(all_complete)(inv)))
        }),
        @tactics.rule_assum_tac(h => @equal.conv_rule(@equal.depth_conv(@equal.beta_conv), h)),
        @tactics.first_assum(h => @tactics.first_assum(a => {
          let rule = @drule.match_mp(h)(a)
          @tactics.first_assum(inv => @tactics.accept_tac(@drule.match_mp(rule)(inv)))
        })),
      ]),
    ])))
  lemma("ctypes_build_composite_env_members_complete",
    "∀ defs : List[Ctypes_composite_definition], ∀ env : Ctypes_composite_env, ctypes_build_composite_env(defs) == OK(env) → \{all("env")}",
    seq([
      @tactics.gen_tac, @tactics.gen_tac, rw([thm("ctypes_build_composite_env")]),
      @tactics.disch_then(h => @tactics.match_mp_tac(@drule.match_mp(thm(induction))(h))),
      rw([thm("ptree_gempty"), @ind_types.distinctness("option")]),
    ]))
}

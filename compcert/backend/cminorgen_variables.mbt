// CompCert v3.18, Cminorgenproof.v, matching an allocation list.
// See cminorgen.mbt for the license. cenv_remove is the recursion for
// the right fold in Coq. The memory separation predicate uses a whole
// (identifier, size) pair to agree with the stack-layout lemmas.

///|
fn define_cminorgen_allocation() -> Unit raise {
  let vars = "List[(Positive, Int)]"
  let ce = "Cminorgen_compilenv"
  let inj = op_injection_type
  def("cminorgen_cenv_remove",
    (
      $|(cminorgen_cenv_remove : (\{ce}, \{vars}) -> \{ce})(ce, NIL) == ce &&
      $|cminorgen_cenv_remove(ce, CONS(v, vars)) == ptree_remove(FST(v), cminorgen_cenv_remove(ce, vars))
    ))
  def("cminorgen_cenv_mem_separated",
    (
      $|∀ ce : \{ce}, ∀ vars : \{vars}, ∀ f : \{inj}, ∀ sp : Positive, ∀ m : Mem,
      $|cminorgen_cenv_mem_separated(ce, vars, f, sp, m) ==
      $|  (∀ v : (Positive, Int), ∀ ofs : Int, ∀ b : Positive, ∀ d : Int, ∀ x : Int, ∀ k : Perm_kind, ∀ p : Permission,
      $|   MEM(v, vars) → ptree_get(FST(v), ce) == SOME(ofs) → f(b) == SOME((sp, d)) →
      $|   mem_perm(m, b, x, k, p) → !(ofs <= x + d && x + d < SND(v) + ofs))
    ))
  def("cminorgen_unbound",
    (
      $|∀ e : Csharpminor_env, ∀ vars : \{vars}, cminorgen_unbound(e, vars) ==
      $|  (∀ id : Positive, MEM(id, MAP(FST, vars)) → ptree_get(id, e) == NONE)
    ))
  def("cminorgen_stack_block",
    (
      #|∀ tm : Mem, ∀ sp : Positive, ∀ size : Int, cminorgen_stack_block(tm, sp, size) ==
      #|  (mem_valid_block(tm, sp) && size <= two_power_nat(64) - int_of_num(1) &&
      #|   (∀ x : Int, ∀ k : Perm_kind, ∀ p : Permission,
      #|     mem_perm(tm, sp, x, k, p) == (int_of_num(0) <= x && x < size)))
    ))
}

///|
fn prove_cminorgen_remove() -> Unit raise {
  let vars = "List[(Positive, Int)]"
  let args = "∀ vars : \{vars}, ∀ ce : Cminorgen_compilenv, ∀ id : Positive, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let in_vars = "MEM(id, MAP(FST, vars))"
  let get = "ptree_get(id, cminorgen_cenv_remove(ce, vars))"
  lemma("cminorgen_cenv_remove_get",
    args + "\{get} == (if \{in_vars} { NONE } else { ptree_get(id, ce) })",
    seq([
      @lists.list_induct_tac, gens,
      @simp.asm_rewrite_tac(@list.List([thm("cminorgen_cenv_remove"), thm("ptree_grspec"),
        @lists.thm("MAP"), @lists.thm("MEM")])),
      @class.cond_cases_tac, @simp.asm_rewrite_tac(@list.List([])),
    ]))
  for (name, clause) in [
    ("gso", "!\{in_vars} → \{get} == ptree_get(id, ce)"),
    ("gss", "\{in_vars} → \{get} == NONE"),
  ] {
    lemma("cminorgen_cenv_remove_" + name, args + clause,
      seq([strip, @simp.asm_rewrite_tac(@list.List([thm("cminorgen_cenv_remove_get")]))]))
  }
  lemma("cminorgen_cenv_remove_all",
    (
      $|∀ ce : Cminorgen_compilenv, ∀ vars : \{vars},
      $|(∀ id : Positive, !\{in_vars} → ptree_get(id, ce) == NONE) →
      $|  (∀ id : Positive, \{get} == NONE)
    ),
    seq([gens, @tactics.disch_tac, gens, rw([thm("cminorgen_cenv_remove_get")]),
      @class.cond_cases_tac, op_meson([])]))
  lemma("cminorgen_unbound_cons",
    (
      $|∀ e : Csharpminor_env, ∀ id : Positive, ∀ sz : Int, ∀ vars : \{vars},
      $|cminorgen_unbound(e, CONS((id, sz), vars)) ==
      $|  (ptree_get(id, e) == NONE && cminorgen_unbound(e, vars))
    ),
    seq([rw([thm("cminorgen_unbound"), @lists.thm("MAP"), @lists.thm("MEM"), @pair.thm("FST")]),
      op_meson([])]))
  lemma("cminorgen_unbound_set",
    (
      $|∀ e : Csharpminor_env, ∀ id : Positive, ∀ v : (Positive, Int), ∀ vars : \{vars},
      $|!\{in_vars} → cminorgen_unbound(e, vars) → cminorgen_unbound(ptree_set(id, v, e), vars)
    ), seq([rw([thm("cminorgen_unbound")]), strip, op_meson([thm("ptree_gso")])]))
  lemma("cminorgen_stack_block_alloc",
    (
      #|∀ m : Mem, ∀ sz : Int, ∀ tm : Mem, ∀ sp : Positive,
      #|mem_alloc(m, int_of_num(0), sz) == (tm, sp) → sz <= two_power_nat(64) - int_of_num(1) →
      #|  cminorgen_stack_block(tm, sp, sz)
    ),
    seq([
      gens, @tactics.disch_then(alloc => {
        let valid = cminorgen_apply("mem_valid_new_block", [alloc])
        let access = cminorgen_apply("mem_perm_alloc_2", [alloc])
        let within = cminorgen_apply("mem_perm_alloc_3", [alloc])
        let order = @bool.conjuncts_rule(thm("perm_order_rules")).to_array()[1]
        seq([
          @tactics.disch_tac, @simp.asm_rewrite_tac(@list.List([thm("cminorgen_stack_block"), valid])),
          gens, @tactics.eq_tac, strip, op_meson([within, access, order, thm("mem_perm_implies")]),
        ])
      }),
    ]))
}

///|
let cminorgen_single_var : String = (
  $|∀ ce : Cminorgen_compilenv, ∀ id : Positive, ∀ sz : Int, ∀ vars : List[(Positive, Int)],
  $|∀ f : \{op_injection_type}, ∀ sp : Positive, ∀ m : Mem, ∀ m' : Mem, ∀ b : Positive, ∀ ofs : Int,
)

///|
let cminorgen_var_extension : String = (
  #|inject_incr(f, g) && g(b) == SOME((sp, ofs)) && (∀ x : Positive, !(x == b) → g(x) == f(x))
)

///|
fn prove_cminorgen_alloc_local() -> Unit raise {
  let tm = @common.tm
  let apply = cminorgen_apply
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let z = "int_of_num(0)"
  let slot = "ptree_get(id, ce) == SOME(ofs)"
  let allocation = "mem_alloc(m, \{z}, sz) == (m', b)"
  let sep = "cminorgen_cenv_mem_separated(ce, CONS((id, sz), vars), f, sp, m)"
  lemma("cminorgen_alloc_local_disjoint",
    (
      $|∀ ce : Cminorgen_compilenv, ∀ id : Positive, ∀ sz : Int, ∀ vars : List[(Positive, Int)],
      $|∀ f : \{op_injection_type}, ∀ sp : Positive, ∀ m : Mem, ∀ ofs : Int,
      $|\{sep} → \{slot} →
      $|  (∀ x : Positive, ∀ d : Int, ∀ y : Int, ∀ k : Perm_kind, ∀ p : Permission,
      $|   f(x) == SOME((sp, d)) → mem_perm(m, x, y, k, p) → !(\{z} + ofs <= y + d && y + d < sz + ofs))
    ),
    seq([
      gens, @tactics.disch_then(h => {
        let split = @simp.rewrite_rule(@list.List([thm("cminorgen_cenv_mem_separated")]))(h)
        let head = @bool.spec(tm("((id : Positive), (sz : Int))"), split)
        let rule = @simp.rewrite_rule(@list.List([@lists.thm("MEM"), @pair.thm("FST"), @pair.thm("SND")]))(head)
        seq([rw([@int.thm("INT_ADD_LID")]), strip, op_meson([rule])])
      }),
    ]))
  let params = [
    "(f : \{op_injection_type})", "(m : Mem)", "(tm : Mem)", z, "(sz : Int)", "(m' : Mem)",
    "(b : Positive)", "(sp : Positive)", "(ofs : Int)",
  ]
  let rule = @bool.specl(@list.List(params.map(tm)), thm("mem_alloc_left_mapped_inject"))
  let arith = @int.asm_int_arith_tac
  lemma("cminorgen_alloc_local",
    cminorgen_single_var + (
      $|∀ tm : Mem, ∀ n : Int, \{allocation} → mem_inject(f, m, tm) → cminorgen_stack_block(tm, sp, n) →
      $|\{slot} → mem_inj_offset_aligned(ofs, sz) → \{z} <= ofs → ofs + max(\{z}, sz) <= n →
      $|\{sep} → (∃ g : \{op_injection_type}, mem_inject(g, m', tm) && \{cminorgen_var_extension})
    ),
    seq([
      gens, @tactics.disch_then(alloc => @tactics.disch_then(inject => {
        let rest = @bool.mp(@bool.mp(rule, inject), alloc)
        @tactics.disch_then(stack => {
          let facts = @bool.conjuncts_rule(
            @simp.rewrite_rule(@list.List([thm("cminorgen_stack_block")]))(stack)).to_array()
          let perms = rw([facts[2]])
          seq([
            @tactics.assume_tac(facts[1]), strip,
            @tactics.thenl(cminorgen_premises(@bool.mp(rest, facts[0])), @list.List([
              arith, @int.int_arith_tac, seq([perms, strip, arith]), seq([perms, strip, arith]),
              @simp.asm_rewrite_tac(@list.List([@int.thm("INT_SUB_RZERO")])),
              @tactics.first_assum(h => {
                let disjoint = apply("cminorgen_alloc_local_disjoint", [h])
                @tactics.first_assum(found => @tactics.accept_tac(@drule.match_mp(disjoint)(found)))
              }),
            ])),
          ])
        })
      })),
    ]))
}

///|
fn prove_cminorgen_alloc_separation() -> Unit raise {
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let tm = @common.tm
  let inj = op_injection_type
  let vars = "List[(Positive, Int)]"
  let ce = "∀ ce : Cminorgen_compilenv, ∀ id : Positive, ∀ sz : Int, ∀ vars : \{vars}, "
  let distinct = "!MEM(id, MAP(FST, vars))"
  let separated = "cminorgen_cenv_separated(ce, CONS((id, sz), vars))"
  let get = "ptree_get(id, ce) == SOME(ofs)"
  let remaining = "MEM(v, vars) → ptree_get(FST(v), ce) == SOME(a)"
  lemma("cminorgen_alloc_slots_disjoint",
    ce + (
      $|∀ ofs : Int, ∀ v : (Positive, Int), ∀ a : Int,
      $|\{distinct} → \{separated} → \{get} → \{remaining} →
      $|  ofs + sz <= a || a + SND(v) <= ofs
    ),
    seq([
      gens, @tactics.disch_tac, @tactics.disch_then(h => {
        let sep = @simp.rewrite_rule(@list.List([thm("cminorgen_cenv_separated")]))(h)
        let slots = @bool.specl(@list.List([tm("((id : Positive), (sz : Int))"), tm("(v : (Positive, Int))")]), sep)
        let rule = @simp.rewrite_rule(@list.List([@lists.thm("MEM"), thm("cminorgen_slots_separated"),
          @pair.thm("FST"), @pair.thm("SND")]))(slots)
        let in_map = @tactics.prove(tm(
          "∀ l : \{vars}, ∀ w : (Positive, Int), MEM(w, l) → MEM(FST(w), MAP(FST, l))"),
          seq([rw([@lists.thm("MEM_MAP")]), op_meson([])]))
        seq([@tactics.disch_tac, @tactics.disch_then(present => {
          seq([@tactics.disch_tac, op_meson([rule, present, @drule.match_mp(in_map)(present)])])
        })])
      }),
    ]))
  let pred = "cminorgen_cenv_mem_separated"
  let lhs = "\{pred}(ce, CONS((id, sz), vars), f, sp, m)"
  let head = ce + "∀ f : \{inj}, ∀ sp : Positive, ∀ m : Mem, "
  lemma("cminorgen_mem_separated_tail",
    head + "\{lhs} → \{pred}(ce, vars, f, sp, m)",
    seq([rw([thm(pred), @lists.thm("MEM")]), strip, op_meson([])]))
  let extension = "g(b) == SOME((sp, ofs)) → (∀ y : Positive, !(y == b) → g(y) == f(y))"
  let upper = "!(a <= x + d && x + d < SND(v) + a)"
  lemma("cminorgen_fresh_separated",
    ce + (
      $|∀ ofs : Int, ∀ v : (Positive, Int), ∀ a : Int, ∀ x : Int,
      $|\{distinct} → \{separated} → \{get} → \{remaining} → int_of_num(0) <= x && x < sz →
      $|!(a <= x + ofs && x + ofs < SND(v) + a)
    ),
    seq([
      gens, @tactics.disch_then(fresh => @tactics.disch_then(layout => @tactics.disch_then(slot =>
        @tactics.disch_then(present => @tactics.disch_then(found => {
          let neq = cminorgen_apply("cminorgen_alloc_slots_disjoint", [fresh, layout, slot, present, found])
          seq([@tactics.mp_tac(neq), @int.int_arith_tac])
        }))
      ))),
    ]))
  let var_args = (
    #|∀ v : (Positive, Int), ∀ a : Int, ∀ y : Positive, ∀ d : Int,
    #|∀ x : Int, ∀ k : Perm_kind, ∀ p : Permission,
  )
  lemma("cminorgen_alloc_old_separated",
    head + "∀ m' : Mem, ∀ b : Positive, ∀ g : \{inj}, " + var_args + (
      $|\{lhs} → mem_alloc(m, int_of_num(0), sz) == (m', b) →
      $|(∀ y : Positive, !(y == b) → g(y) == f(y)) → \{remaining} →
      $|g(y) == SOME((sp, d)) → mem_perm(m', y, x, k, p) → !(y == b) → \{upper}
    ),
    seq([
      gens, @tactics.disch_then(h => @tactics.disch_then(alloc => {
        let tail = @simp.rewrite_rule(@list.List([thm(pred)]))(cminorgen_apply("cminorgen_mem_separated_tail", [h]))
        let old = cminorgen_apply("mem_perm_alloc_4", [alloc])
        seq([strip, op_meson([tail, old])])
      })),
    ]))
  lemma("cminorgen_mem_separated_alloc",
    cminorgen_single_var + (
      $|∀ g : \{inj}, \{distinct} → \{separated} → \{lhs} →
      $|mem_alloc(m, int_of_num(0), sz) == (m', b) → \{get} → \{extension} →
      $|\{pred}(ce, vars, g, sp, m')
    ),
    seq([
      gens, @tactics.disch_tac, @tactics.disch_tac, @tactics.disch_tac,
      @tactics.disch_then(alloc => {
        let fresh = cminorgen_apply("mem_perm_alloc_3", [alloc])
        seq([
          @tactics.assume_tac(alloc), @tactics.disch_tac, @tactics.disch_tac, @tactics.disch_tac,
          rw([thm(pred)]), @tactics.gen_tac, @tactics.gen_tac, @tactics.x_gen_tac(tm("(y : Positive)")), gens,
          @tactics.thenl(@class.asm_cases_tac(tm("(y : Positive) == (b : Positive)")), @list.List([
            seq([
              @simp.asm_rewrite_tac(@list.List([@ind_types.injectivity("option"), @pair.thm("PAIR_EQ")])),
              @tactics.assume_tac(fresh), strip, subst_vars(), op_meson([thm("cminorgen_fresh_separated")]),
            ]),
            op_meson([thm("cminorgen_alloc_old_separated")]),
          ])),
        ])
      }),
    ]))
}

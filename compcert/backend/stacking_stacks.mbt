// CompCert v3.18, backend/Stackingproof.v, call stack invariants.
// See stacking_frame.mbt for the license. stack_contents_nil and
// stack_contents_cons expose the two successful recursion equations.
// tailcall_no_stack_argument isolates the empty-stack case shared by
// change of signature and argument passing.

///|
let stacking_stacks : String = "∀ cs : List[Linear_stackframe], ∀ cs' : List[Mach_stackframe], "

///|
let stacking_stack_params : String =
  "∀ tge : Mach_genv, ∀ j : \{op_injection_type}, " + stacking_stacks + "∀ sg : Signature, "

///|
fn define_stacking_stacks() -> Unit raise {
  let ty = op_injection_type
  let frame = "Linear_Stackframe(f, v, ls, c)"
  let target = "Mach_Stackframe(fb, Vptr(sp', ofs), ra, c')"
  let cell = (tail : String) => (
    $|sepconj(stacking_frame_contents(f, j, sp', ls, linear_parent_locset(cs),
    $|  mach_parent_sp(\{tail}), mach_parent_ra(\{tail})), stacking_stack_contents(j, cs, \{tail}))
  )
  rec_def("stacking_stack_contents", @ind_types.thm("list_RECURSION"), (
    $|(stacking_stack_contents : (\{ty}, List[Linear_stackframe], List[Mach_stackframe]) -> Massert)(j, NIL, cs') ==
    #|  (match cs' { NIL => sep_pure_assert(T); other => sep_pure_assert(F) }) &&
    #|stacking_stack_contents(j, CONS(fr, cs), cs') ==
    #|  (match (fr, cs') {
    $|    (\{frame}, CONS(\{target}, rest)) => \{cell("rest")};
    #|    other => sep_pure_assert(F)
    #|  })
  ))
  let contents = rw([thm("stacking_stack_contents")])
  lemma("stacking_stack_contents_nil", "∀ j : \{ty}, stacking_stack_contents(j, NIL, NIL) == sep_pure_assert(T)",
    contents)
  lemma("stacking_stack_contents_cons", (
    $|∀ j : \{ty}, ∀ f : Linear_function, ∀ v : Val, ∀ ls : Linear_locset, ∀ c : Linear_code,
    #|∀ fb : Positive, ∀ sp' : Positive, ∀ ofs : Word[64], ∀ ra : Val, ∀ c' : Mach_code,
    $|\{stacking_stacks} stacking_stack_contents(j, CONS(\{frame}, cs), CONS(\{target}, cs')) == \{cell("cs'")}
  ), contents)
  let args = "∀ tge : Mach_genv, ∀ j : \{ty}, "
  relation("stacking_match_stacks", "(Mach_genv, \{ty}, List[Linear_stackframe], List[Mach_stackframe], Signature) -> Bool", [
    args + "∀ sg : Signature, tailcall_possible(sg) → stacking_match_stacks(tge, j, NIL, NIL, sg)",
    args + (
      #|∀ f : Linear_function, ∀ sp : Positive, ∀ ls : Linear_locset, ∀ c : Linear_code,
      #|∀ cs : List[Linear_stackframe], ∀ fb : Positive, ∀ sp' : Positive, ∀ ra : Val, ∀ c' : Mach_code,
      #|∀ cs' : List[Mach_stackframe], ∀ sg : Signature, ∀ trf : Mach_function,
      #|is_tail(c, linear_fn_code(f)) &&
      #|genv_find_funct_ptr(tge, fb) == SOME(Internal(trf)) &&
      #|stacking_transf_function(f) == OK(trf) &&
      $|stacking_transl_code(\{stacking_env}, c) == c' &&
      $|j(sp) == SOME((sp', fe_stack_data(\{stacking_env}))) &&
      #|val_has_type(ra, tptr) &&
      #|stacking_agree_locs(f, ls, linear_parent_locset(cs)) &&
      #|(∀ ofs : Int, ∀ ty : Typ, MEM(S(Outgoing, ofs, ty), regs_of_rpairs(loc_arguments(sg))) →
      $|  bounds_slot_within_bounds(\{stacking_bounds}, Outgoing, ofs, ty)) &&
      #|stacking_match_stacks(tge, j, cs, cs', linear_fn_sig(f)) →
      #|stacking_match_stacks(tge, j, CONS(Linear_Stackframe(f, Vptr(sp, integers_zero), ls, c), cs),
      #|  CONS(Mach_Stackframe(fb, Vptr(sp', integers_zero), ra, c'), cs'), sg)
    ),
  ])
  let (nil, cons) = @bool.conj_pair(thm("stacking_match_stacks_rules"))
  record("stacking_match_stacks_empty", nil, "lemma")
  record("stacking_match_stacks_cons",
    @simp.rewrite_rule(@list.List([@equal.gsym(@theorems.thm("IMP_IMP"))]))(cons), "lemma")
}

///|
fn prove_stacking_stacks() -> Unit raise {
  let tm = @common.tm
  let gen = @tactics.gen_tac
  let gens = @tactics.repeat_tac(gen)
  let ty = op_injection_type
  let contents = thm("stacking_stack_contents")
  let target = @tactics.prove(tm((
    #|∀ s : List[Mach_stackframe], s == NIL ||
    #|  (∃ fb : Positive, ∃ v : Val, ∃ ra : Val, ∃ c : Mach_code, ∃ tail : List[Mach_stackframe],
    #|    s == CONS(Mach_Stackframe(fb, v, ra, c), tail))
  )), seq([
    gen, cases_on("s", "List[Mach_stackframe]", "list"),
    rw([@ind_types.injectivity("list"), @ind_types.distinctness("list")]),
    op_meson([@ind_types.cases("mach_stackframe")]),
  ]))
  let incr = "∀ j : \{ty}, ∀ j' : \{ty}, inject_incr(j, j') → "
  lemma("stacking_stack_contents_change_meminj", "∀ m : Mem, " + incr + "(" + stacking_stacks + (
    #|∀ p : Massert, m_pred(sepconj(stacking_stack_contents(j, cs, cs'), p), m) →
    #|  m_pred(sepconj(stacking_stack_contents(j', cs, cs'), p), m))
  ), seq([
    gens, @tactics.disch_then(increase => seq([
      @lists.list_induct_tac, rw([contents]),
      cases_on("h", "Linear_stackframe", "linear_stackframe"), gens,
      @tactics.struct_cases_tac(@bool.spec(tm("(cs' : List[Mach_stackframe])"), target)),
      rw([]), cases_on("v", "Val", "val"), rw([stacking_assoc()]),
      @tactics.disch_then(present => @tactics.first_assum(ih => {
        let later = @drule.match_mp(ih)(stacking_swap(2, present))
        @tactics.accept_tac(cminorgen_apply("stacking_frame_contents_incr", [stacking_swap(2, later), increase]))
      })),
    ])),
  ]))
  let induction = thm("stacking_match_stacks_induct")
  let rules = thm("stacking_match_stacks_rules")
  let (empty, cons) = @bool.conj_pair(rules)
  let matched = "stacking_match_stacks(tge, j, cs, cs', sg) → "
  let header = stacking_stack_params + matched
  let next = @tactics.prove(tm(header + (
    $|(∀ j' : \{ty}, inject_incr(j, j') → stacking_match_stacks(tge, j', cs, cs', sg))
  )), seq([
    @tactics.match_mp_tac(induction), @tactics.thenl(@tactics.conj_tac, @list.List([
      op_meson([empty]),
      seq([gens, @tactics.disch_then(step => {
        let h = @bool.conjuncts_rule(step).to_array()
        seq([gen, @tactics.disch_then(larger => {
          let maps = @simp.rewrite_rule(@list.List([thm("inject_incr")]))(larger)
          let mapped = @drule.match_mp(maps)(h[4])
          let tail = @drule.match_mp(h[8])(larger)
          @tactics.accept_tac(cminorgen_apply("stacking_match_stacks_cons", [
            h[0], h[1], h[2], h[3], mapped, h[5], h[6], h[7], tail,
          ]))
        })])
      })]),
    ])),
  ]))
  let ge = "∀ tge : Mach_genv, "
  lemma("stacking_match_stacks_change_meminj", ge + incr + "(" + stacking_stacks + "∀ sg : Signature, " +
    matched + "stacking_match_stacks(tge, j', cs, cs', sg))", op_meson([next]))
  lemma("stacking_tailcall_no_stack_argument", (
    #|∀ sg : Signature, tailcall_possible(sg) →
    #|  (∀ ofs : Int, ∀ ty : Typ, !MEM(S(Outgoing, ofs, ty), regs_of_rpairs(loc_arguments(sg))))
  ), seq([
    gen, rw([thm("tailcall_possible")]), @tactics.disch_then(no => seq([
      gens, @tactics.mp_tac(@bool.spec(tm("S(Outgoing, (ofs : Int), (ty : Typ))"), no)), rw([]),
    ])),
  ]))
  let sg = "∀ sg1 : Signature, "
  lemma("stacking_match_stacks_change_sig", ge + sg + "∀ j : \{ty}, " + stacking_stacks +
    "∀ sg : Signature, " + matched + "tailcall_possible(sg1) → stacking_match_stacks(tge, j, cs, cs', sg1)", seq([
    gens, cminorgen_intros(2, h => {
      let no = @drule.match_mp(thm("stacking_tailcall_no_stack_argument"))(h[1])
      seq([
        @tactics.mp_tac(@simp.once_rewrite_rule(@list.List([thm("stacking_match_stacks_cases")]))(h[0])),
        @tactics.thenl(@tactics.disch_then(@tactics.strip_assume_tac), @list.List([
          seq([subst_vars(), @tactics.match_mp_tac(empty), @tactics.accept_tac(h[1])]),
          seq([
            subst_vars(), @tactics.match_mp_tac(cons), @tactics.exists_tac(tm("(trf : Mach_function)")),
            kildall_asm_rw([no]),
          ]),
        ])),
      ])
    }),
  ]))
  for (name, projection) in [("sp", "mach_parent_sp"), ("retaddr", "mach_parent_ra")] {
    lemma("stacking_match_stacks_type_" + name, header + "val_has_type(\{projection}(cs'), tptr)", seq([
      @tactics.match_mp_tac(induction), rw([thm(projection), thm("Vnullptr_has_type"), thm("Vptr_has_type")]),
      op_meson([]),
    ]))
  }
}

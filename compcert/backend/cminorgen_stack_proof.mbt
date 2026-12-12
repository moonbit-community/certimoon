// Cminorgenproof.v, build_compilenv_sound. See cminorgen.mbt for the
// license. Prove the folded suffix fits between the incoming and final
// stack sizes. This gives separation from the head without quantifying
// over an additional prefix of already assigned variables.

///|
fn define_cminorgen_stack_invariants() -> Unit raise {
  def("cminorgen_slot",
    (
      #|∀ ce : Cminorgen_compilenv, ∀ lo : Int, ∀ hi : Int, ∀ v : (Positive, Int),
      #|cminorgen_slot(ce, lo, hi, v) ==
      #|  (∃ ofs : Int, ptree_get(FST(v), ce) == SOME(ofs) &&
      #|    mem_inj_offset_aligned(ofs, SND(v)) && lo <= ofs &&
      #|    ofs + max(int_of_num(0), SND(v)) <= hi)
    ))
  def("cminorgen_slots_separated",
    (
      #|∀ ce : Cminorgen_compilenv, ∀ a : (Positive, Int), ∀ b : (Positive, Int),
      #|cminorgen_slots_separated(ce, a, b) ==
      #|  (∀ x : Int, ∀ y : Int, ptree_get(FST(a), ce) == SOME(x) →
      #|    ptree_get(FST(b), ce) == SOME(y) → !(FST(a) == FST(b)) →
      #|    x + SND(a) <= y || y + SND(b) <= x)
    ))
  def("cminorgen_cenv_range",
    (
      #|∀ ce : Cminorgen_compilenv, ∀ vars : List[(Positive, Int)], ∀ lo : Int, ∀ hi : Int,
      #|cminorgen_cenv_range(ce, vars, lo, hi) ==
      #|  (∀ v : (Positive, Int), MEM(v, vars) → cminorgen_slot(ce, lo, hi, v))
    ))
  def("cminorgen_cenv_compat",
    (
      #|∀ ce : Cminorgen_compilenv, ∀ vars : List[(Positive, Int)], ∀ sz : Int,
      #|cminorgen_cenv_compat(ce, vars, sz) == cminorgen_cenv_range(ce, vars, int_of_num(0), sz)
    ))
  def("cminorgen_cenv_separated",
    (
      #|∀ ce : Cminorgen_compilenv, ∀ vars : List[(Positive, Int)],
      #|cminorgen_cenv_separated(ce, vars) ==
      #|  (∀ a : (Positive, Int), ∀ b : (Positive, Int),
      #|    MEM(a, vars) → MEM(b, vars) → cminorgen_slots_separated(ce, a, b))
    ))
}

///|
fn prove_cminorgen_slots() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let slot = thm("cminorgen_slot")
  let sep = thm("cminorgen_slots_separated")
  let arg = "∀ ce : Cminorgen_compilenv, ∀ lo : Int, ∀ mid : Int, ∀ hi : Int, "
  let pair = "∀ a : (Positive, Int), ∀ b : (Positive, Int), "
  for (name, premise) in [
    ("lower", "lo <= mid → cminorgen_slot(ce, mid, hi, v)"),
    ("upper", "mid <= hi → cminorgen_slot(ce, lo, mid, v)"),
  ] {
    lemma("cminorgen_slot_" + name,
      arg + "∀ v : (Positive, Int), \{premise} → cminorgen_slot(ce, lo, hi, v)",
      seq([
        rw([slot]), gens, @tactics.disch_tac,
        @tactics.disch_then(@tactics.choose_then(facts => {
          let first = @bool.conjunct1(facts)
          let ofs = @kernel.rand(@kernel.rand(@kernel.concl(first)))
          seq([
            @tactics.exists_tac(ofs), @tactics.strip_assume_tac(facts),
            @simp.asm_rewrite_tac(@list.List([])), @int.asm_int_arith_tac,
          ])
        })),
      ]))
  }
  lemma("cminorgen_slots_self",
    "∀ ce : Cminorgen_compilenv, ∀ a : (Positive, Int), cminorgen_slots_separated(ce, a, a)",
    rw([sep]))
  lemma("cminorgen_slots_sym",
    "∀ ce : Cminorgen_compilenv, " + pair +
    "cminorgen_slots_separated(ce, a, b) → cminorgen_slots_separated(ce, b, a)",
    seq([rw([sep]), @meson.meson_tac(@list.List([]))]))
  lemma("cminorgen_slots_ordered",
    arg + pair + (
      #|cminorgen_slot(ce, lo, mid, a) → cminorgen_slot(ce, mid, hi, b) →
      #|  cminorgen_slots_separated(ce, a, b)
    ),
    seq([
      rw([slot, sep]), gens, @tactics.disch_then(@tactics.choose_then(@tactics.strip_assume_tac)),
      @tactics.disch_then(@tactics.choose_then(@tactics.strip_assume_tac)),
      @simp.asm_rewrite_tac(@list.List([@ind_types.injectivity("option")])),
      strip, subst_vars(), @tactics.disj1_tac, @int.asm_int_arith_tac,
    ]))
}

///|
fn prove_cminorgen_stack_step() -> Unit raise {
  let slot = thm("cminorgen_slot")
  let region = thm("cminorgen_cenv_range")
  let sep = thm("cminorgen_cenv_separated")
  let st = "(Cminorgen_compilenv, Int)"
  let ps = "List[(Positive, Int)]"
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let next = "cminorgen_assign_variable(st, v)"
  let ofs = tm("align(SND((st : \{st})), min_safe_alignment(SND((v : (Positive, Int)))))")
  lemma("cminorgen_assign_variable_sound",
    (
      $|∀ st : \{st}, ∀ v : (Positive, Int), ∀ vars : \{ps},
      $|!MEM(FST(v), MAP(FST, vars)) →
      $|  cminorgen_slot(FST(cminorgen_assign_variables(\{next}, vars)), SND(st), SND(\{next}), v)
    ),
    seq([
      gens, @tactics.disch_tac, rw([slot]), @tactics.exists_tac(ofs),
      @simp.asm_simp_tac(@list.List([thm("cminorgen_assign_variables_other")])),
      rw([thm("cminorgen_assign_variable"), @pair.thm("FST"), @pair.thm("SND"), thm("ptree_gss"),
          thm("cminorgen_inj_offset_aligned_block"), @int.thm("INT_LE_REFL")]),
      @tactics.match_mp_tac(thm("align_le")), @tactics.match_accept_tac(thm("min_safe_alignment_pos")),
    ]))
  let arg = (
    $|∀ ce : Cminorgen_compilenv, ∀ lo : Int, ∀ mid : Int, ∀ hi : Int,
    $|∀ v : (Positive, Int), ∀ vars : \{ps},
  )
  lemma("cminorgen_range_cons",
    arg + (
      #|lo <= mid → mid <= hi → cminorgen_slot(ce, lo, mid, v) →
      #|cminorgen_cenv_range(ce, vars, mid, hi) →
      #|  cminorgen_cenv_range(ce, CONS(v, vars), lo, hi)
    ),
    seq([
      rw([region, @lists.thm("MEM")]), strip, subst_vars(),
      @meson.asm_meson_tac(@list.List([thm("cminorgen_slot_lower"), thm("cminorgen_slot_upper")])),
    ]))
  lemma("cminorgen_separated_cons",
    arg + (
      #|cminorgen_slot(ce, lo, mid, v) → cminorgen_cenv_range(ce, vars, mid, hi) →
      #|cminorgen_cenv_separated(ce, vars) → cminorgen_cenv_separated(ce, CONS(v, vars))
    ),
    seq([
      rw([region, sep, @lists.thm("MEM")]), strip, subst_vars(),
      rw([thm("cminorgen_slots_self")]),
      @meson.asm_meson_tac(@list.List([thm("cminorgen_slots_ordered"), thm("cminorgen_slots_sym")])),
    ]))
}

///|
fn prove_cminorgen_stack_sound() -> Unit raise {
  let tm = @common.tm
  let st = "(Cminorgen_compilenv, Int)"
  let ps = "List[(Positive, Int)]"
  let arg = "∀ vars : \{ps}, ∀ st : \{st}, "
  let result = "cminorgen_assign_variables(st, vars)"
  let assign = thm("cminorgen_assign_variables")
  let v = tm("(v : (Positive, Int))")
  let t = tm("(vars : \{ps})")
  let s = tm("(st : \{st})")
  let next = tm("cminorgen_assign_variable((st : \{st}), (v : (Positive, Int)))")
  let mp = @bool.mp
  let spec = (name : String, args : Array[@kernel.Term]) => @bool.specl(@list.List(args), thm(name))
  lemma("cminorgen_assign_variables_cons",
    arg + (
      #|∀ v : (Positive, Int), cminorgen_assign_variables(st, CONS(v, vars)) ==
      #|  cminorgen_assign_variables(cminorgen_assign_variable(st, v), vars)
    ), rw([assign, thm("fold_left")]))
  lemma("cminorgen_assign_variables_sound",
    arg + (
      $|list_norepet(MAP(FST, vars)) →
      $|  cminorgen_cenv_range(FST(\{result}), vars, SND(st), SND(\{result})) &&
      $|  cminorgen_cenv_separated(FST(\{result}), vars)
    ),
    seq([
      @tactics.match_mp_tac(@ind_types.thm("list_INDUCT")),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        rw([thm("cminorgen_cenv_range"), thm("cminorgen_cenv_separated"), @lists.thm("MEM")]),
        seq([
          @tactics.x_gen_tac(v), @tactics.x_gen_tac(t),
          @tactics.disch_then(ih => seq([
            @tactics.x_gen_tac(s),
            rw([thm("cminorgen_assign_variables_cons"), @lists.thm("MAP"), thm("list_norepet_cons_iff")]),
            @tactics.disch_then(nodup => {
              let (fresh, rest) = @bool.conj_pair(nodup)
              let (range, sep) = @bool.conj_pair(mp(@bool.spec(next, ih), rest))
              let head = mp(spec("cminorgen_assign_variable_sound", [s, v, t]), fresh)
              let inc = spec("cminorgen_assign_variable_incr", [s, v])
              let bound = spec("cminorgen_assign_variables_incr", [t, next])
              let apply = (name : String, args : Array[@kernel.Thm]) => {
                let mut proof = thm(name)
                for h in args {
                  proof = @drule.match_mp(proof)(h)
                }
                proof
              }
              @tactics.accept_tac(@bool.conj(
                apply("cminorgen_range_cons", [inc, bound, head, range]),
                apply("cminorgen_separated_cons", [head, range, sep]),
              ))
            }),
          ])),
        ]),
      ])),
    ]))
  lemma("cminorgen_build_compilenv_sound",
    (
      #|∀ f : Csharpminor_function, list_norepet(MAP(FST, csharpminor_fn_vars(f))) →
      #|  cminorgen_cenv_compat(FST(cminorgen_build_compilenv(f)), csharpminor_fn_vars(f),
      #|    SND(cminorgen_build_compilenv(f))) &&
      #|  cminorgen_cenv_separated(FST(cminorgen_build_compilenv(f)), csharpminor_fn_vars(f))
    ),
    seq([
      @tactics.gen_tac, @tactics.disch_then(nodup => {
        let vars = tm("csharpminor_fn_vars((f : Csharpminor_function))")
        let sorted = tm("cminorgen_varsort_sort(csharpminor_fn_vars((f : Csharpminor_function)))")
        let empty = tm("((ptree_empty, int_of_num(0)) : \{st})")
        let sorted_ok = @kernel.eq_mp(spec("cminorgen_varsort_norepet", [vars]), nodup)
        let sound = mp(spec("cminorgen_assign_variables_sound", [sorted, empty]), sorted_ok)
        seq([
          @tactics.mp_tac(sound),
          rw([thm("cminorgen_build_compilenv"), thm("cminorgen_cenv_compat"),
              thm("cminorgen_cenv_range"), thm("cminorgen_cenv_separated"),
              @pair.thm("SND"), thm("cminorgen_varsort_mem")]),
        ])
      }),
    ]))
}

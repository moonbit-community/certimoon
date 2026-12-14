// CompCert v3.18, backend/Stackingproof.v, translation of builtin arguments.
// See stacking_program.mbt for the license.

///|
fn prove_stacking_builtin() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let apply = rtlgen_apply
  let frame = "stacking_frame_contents(f, j, sp', ls, ls0, parent, retaddr)"
  let b = "bounds_function_bounds(f)"
  let fe = "stacklayout_make_env(\{b})"
  let inj = "∀ j : \{op_injection_type}, "
  let ctx = "∀ ge : Linear_genv, ∀ f : Linear_function, " + inj + (
    #|∀ m : Mem, ∀ m' : Mem, ∀ ls : Linear_locset, ∀ ls0 : Linear_locset, ∀ rs : Mach_regset,
    #|∀ sp : Positive, ∀ sp' : Positive, ∀ parent : Val, ∀ retaddr : Val,
    $|j(sp) == SOME((sp', fe_stack_data(\{fe}))) → stacking_agree_regs(j, ls, rs) →
    $|m_pred(sepconj(\{frame}, sepconj(minjection(j, m), globalenv_inject(ge, j))), m') →
  )
  let source = "genv_to_senv(ge), ls, Vptr(sp, integers_zero), m"
  let target = "genv_to_senv(ge), rs, Vptr(sp', integers_zero), m'"
  let valid = (params : String) => "(∀ l : Loc, MEM(l, \{params}) → lineartyping_loc_valid(f, l))"
  let bounded = (params : String) => (
    $|(∀ sl : Slot, ∀ ofs : Int, ∀ ty : Typ, MEM(S(sl, ofs, ty), \{params}) →
    $|   bounds_slot_within_bounds(\{b}, sl, ofs, ty))
  )
  let conditions = (params : String) => "\{valid(params)} → \{bounded(params)} → "
  // Both constructors with two operands and the list constructor collect
  // their location parameters by appending the two sublists.
  let split = (constraint : (String) -> String) => @tactics.prove(tm((
    #|∀ f : Linear_function, ∀ l1 : List[Loc], ∀ l2 : List[Loc],
    $|\{constraint("APPEND(l1, l2)")} == (\{constraint("l1")} && \{constraint("l2")})
  )), seq([rw([@lists.thm("MEM_APPEND")]), op_meson([])]))
  let halves = [split(valid), split(bounded)]
  let eval = @bool.conjuncts_rule(thm("eval_builtin_arg_rules")).to_array()
  let injected = @bool.conjuncts_rule(thm("val_inject_rules")).to_array()
  let transl = thm("stacking_transl_builtin_arg")
  let refs = thm("params_of_builtin_arg")
  let ptr64 = thm("archi_ptr64")
  let symbol = @tactics.prove(tm("∀ ge : Linear_genv, " + inj + (
    #|∀ m' : Mem, m_pred(globalenv_inject(ge, j), m') → (∀ id : Positive, ∀ ofs : Word[64],
    #| val_inject(j, senv_symbol_address(genv_to_senv(ge), id, ofs),
    #|   senv_symbol_address(genv_to_senv(ge), id, ofs)))
  )), seq([
    rw([thm("senv_symbol_address"), thm("genv_to_senv_fields"), @equal.gsym(thm("genv_symbol_address"))]),
    strip, @tactics.match_mp_tac(thm("symbol_address_inject")),
    op_meson([thm("globalenv_inject_preserves_globals")]),
  ]))
  let shift = @tactics.prove(tm(inj + (
    #|∀ sp : Positive, ∀ sp' : Positive, ∀ delta : Int,
    #|j(sp) == SOME((sp', delta)) → (∀ ofs : Word[64],
    #| val_inject(j, val_offset_ptr(Vptr(sp, integers_zero), ofs),
    #|   val_offset_ptr(Vptr(sp', integers_zero), integers_add(ofs, integers_repr(delta)))))
  )), seq([
    rw([thm("val_offset_ptr"), thm("integers_add_zero_l")]),
    strip, @tactics.match_mp_tac(thm("op_mapped_pointer_inject")), kildall_asm_rw([]),
  ]))
  // A well-typed location operand is either a register or a local slot.
  // The latter is read as a load from the translated frame.
  let location = @tactics.prove(tm(ctx + " (∀ x : Loc, lineartyping_loc_valid(f, x) → " +
    bounded("CONS(x, NIL)") + (
      $| → (∃ v' : Val, eval_builtin_arg(\{target}, stacking_transl_builtin_arg(\{fe}, BA(x)), v') &&
      #|     val_inject(j, ls(x), v')))
    )), seq([
      gens, cminorgen_intros(3, h => {
        let read_slot = apply(thm("stacking_frame_get_local"), [h[2]])
        let read = @simp.rewrite_rule(@list.List([thm("mach_load_stack")]))(read_slot)
        let reg = @simp.rewrite_rule(@list.List([thm("stacking_agree_regs")]))(h[1])
        seq([
          gens, cases_on("x", "Loc", "loc"),
          rw([thm("lineartyping_loc_valid"), @lists.thm("MEM")]), strip, subst_vars(),
          rw([transl]), op_meson([reg, read, eval[0], eval[5]]),
        ])
      }),
    ]))
  // Induct over the argument syntax. Invert each source evaluation once
  // so the recursive cases retain both subevaluations as hypotheses.
  let invert = @tactics.disch_then(h => @tactics.strip_assume_tac(
    @simp.rewrite_rule(@list.List([@ind_types.distinctness("builtin_arg"), @ind_types.injectivity("builtin_arg")]))(
      @simp.once_rewrite_rule(@list.List([thm("eval_builtin_arg_cases")]))(h))))
  let one = "(∀ a : Builtin_arg[Loc], ∀ v : Val, eval_builtin_arg(\{source}, a, v) → " +
    conditions("params_of_builtin_arg(a)") + (
      $|(∃ v' : Val, eval_builtin_arg(\{target}, stacking_transl_builtin_arg(\{fe}, a), v') &&
      #|    val_inject(j, v, v')))
    )
  lemma("stacking_transl_builtin_arg_correct", ctx + one, seq([
    gens, cminorgen_intros(3, hs => {
      let rest = apply(thm("sep_proj2"), [hs[2]])
      let global = apply(symbol, [apply(thm("sep_proj2"), [rest])])
      let stack = apply(shift, [hs[0]])
      let load = apply(thm("loadv_parallel_rule"), [apply(thm("sep_proj1"), [rest])])
      @tactics.thenl(seq([
        @tactics.match_mp_tac(thm("builtin_arg_induct")), @tactics.repeat_tac(@tactics.conj_tac),
      ]), @list.List(eval.mapi((i, rule) => {
        if i == 0 {
          let singleton = @lists.thm("MEM")
          let leaf = @simp.rewrite_rule(@list.List([singleton]))(apply(location, hs))
          seq([gens, invert, subst_vars(), rw([refs, singleton]), op_meson([leaf])])
        } else if i < 9 {
          let facts = if i < 5 { [injected[i - 1]] } else if i < 7 { [stack, load] } else { [global, load] }
          seq([gens, invert, subst_vars(), rw([transl, refs, @lists.thm("MEM")]), op_meson([rule] + facts)])
        } else {
          let intro = @simp.rewrite_rule(@list.List([ptr64]))(rule)
          let combine = thm(if i == 9 { "longofwords_inject" } else { "addl_inject" })
          seq([
            gens, @tactics.strip_tac, gens, invert, subst_vars(),
            rw([transl, refs, ptr64] + halves),
            cminorgen_intros(2, bound => {
              let branch = (part : (@kernel.Thm) -> @kernel.Thm raise, next : @tactics.ThmTactic) =>
                @tactics.first_assum(ih => @tactics.first_assum(ev =>
                  next(apply(ih, [ev, part(bound[0]), part(bound[1])]))))
              branch(@bool.conjunct1, left => branch(@bool.conjunct2, right =>
                @meson.meson_tac(@list.List([intro, combine, left, right]))))
            }),
          ])
        }
      })))
    }),
  ]))
  let many = "(∀ al : List[Builtin_arg[Loc]], ∀ vl : List[Val], eval_builtin_args(\{source}, al, vl) → " +
    conditions("params_of_builtin_args(al)") + (
      $|(∃ vl' : List[Val], eval_builtin_args(\{target}, MAP(stacking_transl_builtin_arg(\{fe}), al), vl') &&
      #|    val_inject_list(j, vl, vl')))
    )
  let values = thm("val_inject_list_rules")
  let lists = thm("list_forall2_rules")
  let map = @lists.thm("MAP")
  lemma("stacking_transl_builtin_args_correct", ctx + many, seq([
    gens, cminorgen_intros(3, hs => {
      let each = apply(thm("stacking_transl_builtin_arg_correct"), hs)
      let intro = @bool.ispec(tm((
        #|eval_builtin_arg(genv_to_senv((ge : Linear_genv)), (rs : Mach_regset),
        #|  Vptr((sp' : Positive), integers_zero), (m' : Mem))
      )),
        @bool.conjunct2(lists))
      seq([
        rw([thm("eval_builtin_args")]), @tactics.match_mp_tac(thm("list_forall2_induct_at")),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([
            strip, @tactics.exists_tac(tm("(NIL : List[Val])")),
            rw([map, @bool.conjunct1(lists), @bool.conjunct1(values)]),
          ]),
          seq([
            gens, @tactics.disch_then(h => {
              let head = @bool.conjunct1(h)
              let tail = @bool.conjunct2(@bool.conjunct2(h))
              seq([
                rw([map, thm("params_of_builtin_args")] + halves),
                cminorgen_intros(2, bounds => {
                  let first = apply(each, [head, @bool.conjunct1(bounds[0]), @bool.conjunct1(bounds[1])])
                  let rest = apply(tail, [@bool.conjunct2(bounds[0]), @bool.conjunct2(bounds[1])])
                  op_meson([first, rest, intro, @bool.conjunct2(values)])
                }),
              ])
            }),
          ]),
        ])),
      ])
    }),
  ]))
}

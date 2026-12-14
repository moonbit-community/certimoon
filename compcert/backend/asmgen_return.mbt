// CompCert v3.18, backend/Asmgenproof0.v and riscV/Asmgenproof.v.
// See asmgen.mbt for the license. Count instructions in the generated
// code, including the prologue. The bound on the entire function also
// covers the empty suffix after a final call. The RV64 instruction and
// prologue lemmas discharge the hypotheses of the general Coq section
// RETADDR_EXISTS here, so the two files share one return_address_exists.

///|
fn define_asmgen_return_address() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let funs = asmgen_reloc + asmgen_function
  relation("asmgen_transl_code_at_pc",
    "((Positive) -> Bool, Mach_genv, Val, Positive, Mach_function, Mach_code, Bool, Asm_function, Asm_code) -> Bool", [
    funs + (
      #|∀ ge : Mach_genv, ∀ b : Positive, ∀ ofs : Word[64], ∀ c : Mach_code, ∀ ep : Bool,
      #|∀ tf : Asm_function, ∀ tc : Asm_code,
      #|genv_find_funct_ptr(ge, b) == SOME(Internal(f)) &&
      #|asmgen_transf_function(reloc, f) == OK(tf) &&
      #|asmgen_transl_code(reloc, f, c, ep) == OK(tc) &&
      #|asmgen_code_tail(integers_unsigned(ofs), asm_fn_code(tf), tc) →
      #|asmgen_transl_code_at_pc(reloc, ge, Vptr(b, ofs), b, f, c, ep, tf, tc)
    ),
  ])
  def("asmgen_return_address_offset", funs + (
    #|∀ c : Mach_code, ∀ ofs : Word[64], asmgen_return_address_offset(reloc, f, c, ofs) ==
    #|  (∀ tf : Asm_function, ∀ tc : Asm_code, asmgen_transf_function(reloc, f) == OK(tf) →
    #|    asmgen_transl_code(reloc, f, c, F) == OK(tc) →
    #|    asmgen_code_tail(integers_unsigned(ofs), asm_fn_code(tf), tc))
  ))
  lemma("asmgen_code_tail_repr", asmgen_translated + (
    #|(∀ pos : Int, ∀ tc : Asm_code, asmgen_code_tail(pos, asm_fn_code(tf), tc) →
    #|  asmgen_code_tail(integers_unsigned((integers_repr(pos) : Word[64])), asm_fn_code(tf), tc))
  ), seq([
    gens, @tactics.disch_then(h => seq([
      gens, @tactics.disch_then(tail => {
        let limit = cminorgen_apply("asmgen_transf_function_no_overflow", [h])
        let bounds = cminorgen_apply("asmgen_code_tail_bounds_1", [tail])
        let range = @tactics.prove(@common.tm((
          #|∀ pos : Int, ∀ n : Int, ∀ maxlen : Int, n <= maxlen →
          #| int_of_num(0) <= pos && pos <= n → int_of_num(0) <= pos && pos <= maxlen
        )), @int.int_arith_tac)
        let fits = rtlgen_apply(range, [limit, bounds])
        let repr = @common.tm("integers_unsigned((integers_repr((pos : Int)) : Word[64])) == pos")
        @tactics.thenl(@tactics.subgoal_then(repr, eq => rw([eq, tail])), @list.List([
          seq([@tactics.match_mp_tac(thm("integers_unsigned_repr")), rw([@words.thm("DIMINDEX_64"), fits])]),
        ]))
      }),
    ])),
  ]))
}

///|
fn prove_asmgen_return_address() -> Unit raise {
  let tm = @common.tm
  let gen = @tactics.gen_tac
  let gens = @tactics.repeat_tac(gen)
  let funs = asmgen_reloc + asmgen_function
  let unique = @tactics.prove(tm((
    #|∀ x : Word[64], ∀ y : Word[64], integers_unsigned(x) == integers_unsigned(y) → x == y
  )), seq([
    gens, @tactics.disch_then(eq =>
      @tactics.accept_tac(@simp.rewrite_rule(@list.List([thm("integers_repr_unsigned")]))(
        @equal.ap_term(tm("(integers_repr : (Int) -> Word[64])"), eq)))),
  ]))
  lemma("asmgen_return_address_offset_correct", asmgen_reloc + (
    #|∀ ge : Mach_genv, ∀ b : Positive, ∀ ofs : Word[64], ∀ fb : Positive,
    #|∀ f : Mach_function, ∀ c : Mach_code, ∀ tf : Asm_function, ∀ tc : Asm_code, ∀ ofs' : Word[64],
    #|asmgen_transl_code_at_pc(reloc, ge, Vptr(b, ofs), fb, f, c, F, tf, tc) →
    #|asmgen_return_address_offset(reloc, f, c, ofs') → ofs' == ofs
  ), seq([
    gens, @tactics.disch_then(tailcall_inversion("asmgen_transl_code_at_pc", [@ind_types.injectivity("val")])),
    rw([thm("asmgen_return_address_offset")]), @tactics.disch_tac,
    @tactics.match_mp_tac(unique), op_meson([thm("asmgen_code_tail_unique")]),
  ]))
  let base = seq([
    gens, @tactics.disch_then(h => seq([
      @tactics.exists_tac(tm("(tc2 : Asm_code)")), @tactics.exists_tac(tm("(ep2 : Bool)")),
      rw([h, @bool.conjunct1(thm("is_tail_rules"))]),
    ])),
  ])
  let step = seq([
    gens, @tactics.disch_then(ih => seq([
      gens, rw([thm("asmgen_transl_code")]), @tactics.disch_then(h => cminorgen_binds(1, h, (facts, instr) => {
        let suffix = cminorgen_apply("asmgen_transl_instr_tail", [instr])
        @tactics.choose_then(@tactics.choose_then(pair => {
          let (tr, tail) = @bool.conj_pair(pair)
          let code = @kernel.rand(@kernel.rand(@kernel.concl(tr)))
          let flag = @kernel.rand(@equal.lhand(@kernel.concl(tr)))
          seq([
            @tactics.exists_tac(code), @tactics.exists_tac(flag),
            rw([tr, cminorgen_apply("asmgen_is_tail_trans", [suffix, tail])]),
          ])
        }))(@drule.match_mp(ih)(facts[0]))
      })),
    ])),
  ])
  lemma("asmgen_transl_code_tail", funs + (
    #|∀ c1 : Mach_code, ∀ c2 : Mach_code, is_tail(c1, c2) →
    #| (∀ tc2 : Asm_code, ∀ ep2 : Bool, asmgen_transl_code(reloc, f, c2, ep2) == OK(tc2) →
    #|  (∃ tc1 : Asm_code, ∃ ep1 : Bool, asmgen_transl_code(reloc, f, c1, ep1) == OK(tc1) && is_tail(tc1, tc2)))
  ), seq([
    gen, gen, @tactics.match_mp_tac(thm("is_tail_induct")),
    @tactics.thenl(@tactics.conj_tac, @list.List([base, step])),
  ]))
}

///|
/// Under successful translation, locate the suffix immediately following
/// the call. A failed function translation puts no constraint on the
/// return address in Mach, as in Asmgenproof0.
fn prove_asmgen_return_address_exists() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ok = @ind_types.injectivity("res")
  let offset = thm("asmgen_return_address_offset")
  let success = tm((
    #|∃ tf : Asm_function,
    #|asmgen_transf_function((reloc : (Positive) -> Bool), (f : Mach_function)) == OK(tf)
  ))
  let trans = (outer : @kernel.Thm, inner : @kernel.Thm) =>
    cminorgen_apply("asmgen_is_tail_trans", [outer, inner])
  lemma("asmgen_return_address_exists", asmgen_reloc + asmgen_function + (
    #|∀ sg : Signature, ∀ ros : Sum[Mreg, Positive], ∀ c : Mach_code,
    #|is_tail(CONS(Mach_Mcall(sg, ros), c), mach_fn_code(f)) →
    #| (∃ ofs : Word[64], asmgen_return_address_offset(reloc, f, c, ofs))
  ), seq([
    gens, @tactics.disch_then(call => {
      let translated = @tactics.pop_assum(@tactics.choose_then(tf => @tactics.choose_then(body => {
        let (code, prologue) = @bool.conj_pair(body)
        let inside = cminorgen_apply("asmgen_tail_nolabel_is_tail", [prologue])
        @tactics.choose_then(@tactics.choose_then(part => {
          let (tr, tail) = @bool.conj_pair(part)
          let split = @simp.rewrite_rule(@list.List([
            thm("asmgen_transl_code"), thm("asmgen_it1_is_parent"),
          ]))(tr)
          cminorgen_binds(1, split, (facts, instr) => {
            let after_call = cminorgen_apply("asmgen_transl_instr_tail", [instr])
            let suffix = trans(inside, trans(tail, after_call))
            @tactics.x_choose_then(tm("(pos : Int)"))(pos => {
              let exact = cminorgen_apply("asmgen_code_tail_repr", [tf, pos])
              seq([
                @tactics.exists_tac(tm("(integers_repr((pos : Int)) : Word[64])")),
                rw([offset, tf, facts[0], ok]), gens,
                @tactics.repeat_tac(@tactics.disch_then(eq => @tactics.subst1_tac(@equal.sym(eq)))),
                @tactics.accept_tac(exact),
              ])
            })(cminorgen_apply("asmgen_is_tail_code_tail", [suffix]))
          })
        }))(cminorgen_apply("asmgen_transl_code_tail", [call, code]))
      })(cminorgen_apply("asmgen_transf_function_tail", [tf]))))
      let failed = seq([
        @tactics.exists_tac(tm("(integers_zero : Word[64])")), rw([offset]), op_meson([]),
      ])
      @tactics.thenl(@class.asm_cases_tac(success), @list.List([translated, failed]))
    }),
  ]))
}

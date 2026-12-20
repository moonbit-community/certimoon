// CompCert v3.18, Cminorgenproof.v, abstract call stacks. See
// cminorgen.mbt for the license. The two constructors of match_callstack
// inspect the list, so we give the equivalent recursive equations. The
// source global environment is an explicit section parameter.

///|
let cminorgen_frame_args : String = (
  #|∀ ce : Cminorgen_compilenv, ∀ tf : Cminor_function, ∀ e : Csharpminor_env,
  #|∀ le : Csharpminor_temp_env, ∀ te : Cminor_env, ∀ sp : Positive, ∀ lo : Positive, ∀ hi : Positive,
)

///|
let cminorgen_frame_term : String = "Cminorgen_Frame(ce, tf, e, le, te, sp, lo, hi)"

///|
let cminorgen_stack_args : String = "∀ ge : Csharpminor_genv, ∀ f : \{op_injection_type}, ∀ m : Mem, ∀ tm : Mem, "

///|
let cminorgen_limits : String = "∀ bound : Positive, ∀ tbound : Positive, "

///|
fn define_cminorgen_callstack() -> Unit raise {
  datatype("cminorgen_frame", (
    #|enum Cminorgen_frame {
    #|  Cminorgen_Frame(Cminorgen_compilenv, Cminor_function, Csharpminor_env,
    #|    Csharpminor_temp_env, Cminor_env, Positive, Positive, Positive)
    #|}
  ))
  @preterm.new_type_abbrev("cminorgen_callstack", @term_syntax.parse_type("List[Cminorgen_frame]"))
  let inj = op_injection_type
  let frame = cminorgen_frame_term
  let fields = (
    #|ple(hi, bound) && plt(sp, tbound) && cminorgen_match_temps(f, le, te) &&
    #|cminorgen_match_env(f, ce, e, sp, lo, hi) && cminorgen_match_bounds(e, m) &&
    #|cminorgen_padding_freeable(f, e, tm, sp, cminor_fn_stackspace(tf)) &&
    #|cminorgen_match_callstack(ge, f, m, tm, cs, lo, sp)
  )
  rec_def("cminorgen_match_callstack", @ind_types.thm("list_RECURSION"),
    (
      $|(cminorgen_match_callstack :
      $|  (Csharpminor_genv, \{inj}, Mem, Mem, Cminorgen_callstack, Positive, Positive) -> Bool)
      $|  (ge, f, m, tm, NIL, bound, tbound) ==
      $|  (∃ hi : Positive, cminorgen_match_globalenvs(ge, f, hi) && ple(hi, bound) && ple(hi, tbound)) &&
      $|cminorgen_match_callstack(ge, f, m, tm, CONS(fr, cs), bound, tbound) ==
      $|  (match fr { \{frame} => \{fields} })
    ))
  lemma("cminorgen_match_callstack_cons",
    cminorgen_stack_args + cminorgen_frame_args + "∀ cs : Cminorgen_callstack, " + cminorgen_limits +
    "cminorgen_match_callstack(ge, f, m, tm, CONS(\{frame}, cs), bound, tbound) == (\{fields})",
    seq([rw([thm("cminorgen_match_callstack")]), @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv)), rw([])]))
  lemma("cminorgen_callstack_induct",
    (
      $|∀ p : (Cminorgen_callstack) -> Bool, p(NIL) &&
      $|  (\{cminorgen_frame_args} ∀ cs : Cminorgen_callstack, p(cs) → p(CONS(\{frame}, cs))) →
      $|  (∀ cs : Cminorgen_callstack, p(cs))
    ),
    seq([
      @tactics.gen_tac, @tactics.disch_tac,
      @tactics.match_mp_tac(@ind_types.thm("list_INDUCT")), @tactics.conj_tac,
      @tactics.try_tac(@tactics.match_mp_tac(thm("cminorgen_frame_induct"))), op_meson([]),
    ]))
}

///|
fn prove_cminorgen_callstack_facts() -> Unit raise {
  let frame = cminorgen_frame_term
  let cs = "∀ cs : Cminorgen_callstack, "
  let limits = cminorgen_limits
  let env = cminorgen_stack_args
  let nil = @bool.conjunct1(thm("cminorgen_match_callstack"))
  let cons = thm("cminorgen_match_callstack_cons")
  let induction = @tactics.match_mp_tac(thm("cminorgen_callstack_induct"))
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let stack = "cminorgen_match_callstack(ge, f, m, tm, cs, bound, tbound)"
  lemma("cminorgen_match_callstack_match_globalenvs",
    cs + env + limits + stack + " → (∃ hi : Positive, cminorgen_match_globalenvs(ge, f, hi))",
    seq([induction, rw([nil, cons]), strip, op_meson([])]))
  lemma("cminorgen_match_callstack_incr_bound",
    cs + env + limits + (
      $|∀ bound' : Positive, ∀ tbound' : Positive, \{stack} → ple(bound, bound') → ple(tbound, tbound') →
      $|  cminorgen_match_callstack(ge, f, m, tm, cs, bound', tbound')
    ),
    seq([induction, rw([nil, cons]), strip, op_meson([thm("Ple_trans"), thm("Plt_Ple_trans")])]))
  lemma("cminorgen_match_callstack_set_temp",
    env + cminorgen_frame_args + cs + limits + (
      $|∀ id : Positive, ∀ v : Val, ∀ tv : Val, val_inject(f, v, tv) →
      $|cminorgen_match_callstack(ge, f, m, tm, CONS(\{frame}, cs), bound, tbound) →
      $|  cminorgen_match_callstack(ge, f, m, tm,
      $|    CONS(Cminorgen_Frame(ce, tf, e, ptree_set(id, v, le), ptree_set(id, tv, te), sp, lo, hi), cs),
      $|    bound, tbound)
    ),
    seq([rw([cons]), strip, op_meson([thm("cminorgen_match_temps_assign")])]))
}

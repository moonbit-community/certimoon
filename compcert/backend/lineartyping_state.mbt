// CompCert v3.18, backend/Lineartyping.v, state typing and lookup.
// See lineartyping.mbt. The caller supplies the outgoing arguments,
// and a return clears every outgoing slot before the caller resumes.

///|
fn define_lineartyping_state() -> Unit raise {
  def("lineartyping_agree_outgoing_arguments", (
    #|∀ sg : Signature, ∀ ls : Linear_locset, ∀ pls : Linear_locset,
    #|lineartyping_agree_outgoing_arguments(sg, ls, pls) ==
    #|  (∀ ty : Typ, ∀ ofs : Int, MEM(S(Outgoing, ofs, ty), regs_of_rpairs(loc_arguments(sg))) →
    #|    ls(S(Outgoing, ofs, ty)) == pls(S(Outgoing, ofs, ty)))
  ))
  def("lineartyping_outgoing_undef", (
    #|∀ ls : Linear_locset, lineartyping_outgoing_undef(ls) ==
    #|  (∀ ty : Typ, ∀ ofs : Int, ls(S(Outgoing, ofs, ty)) == Vundef)
  ))
  def("lineartyping_wt_fundef", (
    #|(lineartyping_wt_fundef : (Linear_fundef) -> Bool)(Internal(f)) == lineartyping_wt_function(f) &&
    #|lineartyping_wt_fundef(External(ef)) == T
  ))
  def("lineartyping_wt_program", (
    #|∀ p : Linear_program, lineartyping_wt_program(p) ==
    #|  (∀ id : Positive, ∀ fd : Linear_fundef, MEM((id, Gfun(fd)), prog_defs(p)) → lineartyping_wt_fundef(fd))
  ))
  let regular = (
    #|lineartyping_wt_callstack(s) && lineartyping_wt_function(f) &&
    #|  lineartyping_wt_code(f, c) && lineartyping_wt_locset(rs)
  )
  let frame = "Linear_Stackframe(f, sp, rs, c)"
  rec_def("lineartyping_wt_callstack", @ind_types.thm("list_RECURSION"), (
    #|(lineartyping_wt_callstack : (List[Linear_stackframe]) -> Bool)(NIL) == T &&
    $|lineartyping_wt_callstack(CONS(fr, s)) == (match fr { \{frame} => \{regular} })
  ))
  lemma("lineartyping_wt_callstack_cons", (
    #|∀ f : Linear_function, ∀ sp : Val, ∀ rs : Linear_locset, ∀ c : Linear_code,
    $|∀ s : List[Linear_stackframe], lineartyping_wt_callstack(CONS(\{frame}, s)) == (\{regular})
  ), seq([rw([thm("lineartyping_wt_callstack")]), cshmgen_match_conv(), rw([])]))
  def("lineartyping_wt_state", (
    $|(lineartyping_wt_state : (Linear_state) -> Bool)(Linear_State(s, f, sp, c, rs, m)) == (\{regular}) &&
    #|lineartyping_wt_state(Linear_Callstate(s, fd, rs, m)) ==
    #|  (lineartyping_wt_callstack(s) && lineartyping_wt_fundef(fd) && lineartyping_wt_locset(rs) &&
    #|   agree_callee_save(rs, linear_parent_locset(s)) &&
    #|   lineartyping_agree_outgoing_arguments(linear_funsig(fd), rs, linear_parent_locset(s))) &&
    #|lineartyping_wt_state(Linear_Returnstate(s, rs, m)) ==
    #|  (lineartyping_wt_callstack(s) && lineartyping_wt_locset(rs) &&
    #|   agree_callee_save(rs, linear_parent_locset(s)) && lineartyping_outgoing_undef(rs))
  ))
}

///|
fn prove_lineartyping_state() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let code = thm("lineartyping_wt_code")
  let function_ = thm("lineartyping_wt_function")
  let state = thm("lineartyping_wt_state")
  let cons = thm("lineartyping_wt_callstack_cons")
  let parent = thm("linear_parent_locset")
  let init = thm("lineartyping_wt_init")
  lemma("lineartyping_wt_parent_locset", (
    #|∀ s : List[Linear_stackframe], lineartyping_wt_callstack(s) →
    #|  lineartyping_wt_locset(linear_parent_locset(s))
  ), seq([
    gens, cases_on("s", "List[Linear_stackframe]", "list"), rw([parent, init]),
    cases_on("a0", "Linear_stackframe", "linear_stackframe"),
    rw([cons]), cshmgen_match_conv(), op_meson([]),
  ]))
  lemma("lineartyping_wt_code_cons", (
    #|∀ f : Linear_function, ∀ i : Linear_instruction, ∀ c : Linear_code,
    #|lineartyping_wt_code(f, CONS(i, c)) == (lineartyping_wt_instr(f, i) && lineartyping_wt_code(f, c))
  ), rw([code, @lists.thm("ALL")]))
  let suffix = @tactics.prove(tm((
    #|∀ f : Linear_function, ∀ lbl : Positive, ∀ body : Linear_code, ∀ c : Linear_code,
    #|lineartyping_wt_code(f, body) → linear_find_label(lbl, body) == SOME(c) → lineartyping_wt_code(f, c)
  )), seq([
    @tactics.gen_tac, @tactics.gen_tac, @lists.list_induct_tac, gens,
    rw([thm("linear_find_label"), thm("lineartyping_wt_code_cons"), @ind_types.distinctness("option")]),
    @class.cond_cases_tac, rw([@ind_types.injectivity("option")]), op_meson([]),
  ]))
  lemma("lineartyping_wt_find_label", (
    #|∀ f : Linear_function, ∀ lbl : Positive, ∀ c : Linear_code,
    #|lineartyping_wt_function(f) → linear_find_label(lbl, linear_fn_code(f)) == SOME(c) →
    #|  lineartyping_wt_code(f, c)
  ), seq([rw([function_]), op_meson([suffix])]))
  prove_typing_lookup("linear", "Linear_fundef", "Sum[Mreg, Positive]", "Linear_locset")
  lemma("lineartyping_wt_initial_state", (
    #|∀ p : Linear_program, lineartyping_wt_program(p) →
    #|  (∀ st : Linear_state, linear_initial_state(p, st) → lineartyping_wt_state(st))
  ), seq([
    @tactics.gen_tac, @tactics.disch_then(wt => seq([
      @tactics.gen_tac, @tactics.disch_then(h => @tactics.strip_assume_tac(
        @simp.once_rewrite_rule(@list.List([thm("linear_initial_state_cases")]))(h))),
      subst_vars(), rw([state, thm("lineartyping_wt_callstack"), parent, init,
        thm("agree_callee_save"), thm("lineartyping_agree_outgoing_arguments")]),
      op_meson([@drule.match_mp(thm("lineartyping_wt_find_funct_ptr"))(wt)]),
    ])),
  ]))
}

///|
// These are the projections used by Stackingproof. In particular,
// register typing alone would lose the conditions on stack accesses.
fn prove_lineartyping_inversion() -> Unit raise {
  let state = thm("lineartyping_wt_state")
  let stack = "∀ s : List[Linear_stackframe], "
  let prefix = stack + "∀ f : Linear_function, ∀ sp : Val, "
  let suffix = "∀ c : Linear_code, ∀ rs : Linear_locset, ∀ m : Mem, "
  let instruction = (name : String, params : String, instr : String, result : String) =>
    lemma("lineartyping_wt_state_" + name, prefix + params + suffix +
      "lineartyping_wt_state(Linear_State(s, f, sp, CONS(Linear_L\{name}(\{instr}), c), rs, m)) → " + result,
      seq([rw([state, thm("lineartyping_wt_code_cons"), thm("lineartyping_wt_instr")]), op_meson([])]))
  let slot = "∀ sl : Slot, ∀ ofs : Int, ∀ ty : Typ, ∀ r : Mreg, "
  let valid = "lineartyping_slot_valid(f, sl, ofs, ty)"
  instruction("getstack", slot, "sl, ofs, ty, r", valid)
  instruction("setstack", slot, "r, sl, ofs, ty", valid + " && lineartyping_slot_writable(sl)")
  instruction("tailcall", "∀ sg : Signature, ∀ ros : Sum[Mreg, Positive], ", "sg, ros",
    "size_arguments(sg) == int_of_num(0)")
  instruction("builtin", "∀ ef : External_function, ∀ args : List[Builtin_arg[Loc]], ∀ res : Builtin_res[Mreg], ",
    "ef, args, res", "ALL(lineartyping_loc_valid(f), params_of_builtin_args(args))")
  let regs = "∀ rs : Linear_locset, ∀ m : Mem, "
  let call = stack + "∀ fd : Linear_fundef, " + regs +
    "lineartyping_wt_state(Linear_Callstate(s, fd, rs, m)) → "
  lemma("lineartyping_wt_callstate_wt_regs", call + "(∀ r : Mreg, val_has_type(rs(R(r)), mreg_type(r)))",
    seq([rw([state]), op_meson([thm("lineartyping_wt_read_reg")])]))
  let saved = "agree_callee_save(rs, linear_parent_locset(s)) && "
  lemma("lineartyping_wt_callstate_agree", call + saved +
    "lineartyping_agree_outgoing_arguments(linear_funsig(fd), rs, linear_parent_locset(s))",
    seq([rw([state]), op_meson([])]))
  lemma("lineartyping_wt_returnstate_agree", stack + regs +
    "lineartyping_wt_state(Linear_Returnstate(s, rs, m)) → " + saved + "lineartyping_outgoing_undef(rs)",
    seq([rw([state]), op_meson([])]))
}

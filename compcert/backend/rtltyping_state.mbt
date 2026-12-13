// CompCert v3.18, backend/RTLtyping.v, well-typed stacks and states.
// See rtltyping.mbt for the license. A stack frame saves the caller's
// assignment. The destination in that assignment takes the callee's
// result type. The empty stack expects main's integer result.

///|
fn define_rtltyping_state() -> Unit raise {
  let frame = "Stackframe(res, f, sp, pc, rs)"
  let saved = (
    $|∃ env : \{cmty_te}, rtltyping_wt_function(f, env) && rtltyping_wt_regset(env, rs) &&
    #|  env(res) == proj_sig_res(sg) && rtltyping_wt_stackframes(s, rtl_fn_sig(f))
  )
  rec_def("rtltyping_wt_stackframes", @ind_types.thm("list_RECURSION"), (
    #|(rtltyping_wt_stackframes : (List[Rtl_stackframe], Signature) -> Bool)(NIL, sg) ==
    #|  (sig_res(sg) == Xint) &&
    #|rtltyping_wt_stackframes(CONS(fr, s), sg) ==
    $|  (match fr { \{frame} => \{saved} })
  ))
  lemma("rtltyping_wt_stackframes_cons", (
    #|∀ s : List[Rtl_stackframe], ∀ res : Positive, ∀ f : Rtl_function,
    $|∀ sp : Val, ∀ pc : Positive, ∀ rs : \{rtlgen_rs}, ∀ sg : Signature,
    $|rtltyping_wt_stackframes(CONS(\{frame}, s), sg) == (\{saved})
  ), seq([
    rw([thm("rtltyping_wt_stackframes")]),
    @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv)), rw([]),
  ]))
  def("rtltyping_wt_state", (
    #|(rtltyping_wt_state : (Rtl_state) -> Bool)(State(s, f, sp, pc, rs, m)) ==
    $|  (∃ env : \{cmty_te}, rtltyping_wt_stackframes(s, rtl_fn_sig(f)) &&
    #|    rtltyping_wt_function(f, env) && rtltyping_wt_regset(env, rs)) &&
    #|rtltyping_wt_state(Callstate(s, fd, args, m)) ==
    #|  (rtltyping_wt_stackframes(s, rtl_funsig(fd)) && rtltyping_wt_fundef(fd) &&
    #|    val_has_type_list(args, proj_sig_args(rtl_funsig(fd)))) &&
    #|rtltyping_wt_state(Returnstate(s, v, m)) ==
    #|  (∃ sg : Signature, rtltyping_wt_stackframes(s, sg) && val_has_type(v, proj_sig_res(sg)))
  ))
}

///|
// Each function in the global environment comes from a program
// definition. RTL and Linear both resolve calls through a register
// or a symbol. Only their types and the lookup definitions differ.
fn prove_typing_lookup(
  ir : String, fd_ty : String, ros_ty : String, rs_ty : String,
) -> Unit raise {
  let prog = "Program[\{fd_ty}, Unit]"
  let ctx = "∀ p : \{prog}, \{ir}typing_wt_program(p) → "
  let pred = @common.tm((
    $|(ge : Genv[\{fd_ty}, Unit]) => (∀ b : Positive, ∀ fd : \{fd_ty},
    $|  genv_find_def(ge, b) == SOME(Gfun(fd)) → \{ir}typing_wt_fundef(fd))
  ))
  let preserve = @simp.rewrite_rule(@list.List([]))(@bool.ispec(pred,
    @simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))(thm("genv_add_globals_preserves"))))
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  lemma("\{ir}typing_wt_find_funct_ptr", ctx + (
    $|(∀ b : Positive, ∀ fd : \{fd_ty},
    $|  genv_find_funct_ptr(genv_globalenv(p), b) == SOME(fd) → \{ir}typing_wt_fundef(fd))
  ), seq([
    @tactics.gen_tac, rw([thm("\{ir}typing_wt_program"), thm("genv_find_funct_ptr_iff"), thm("genv_globalenv")]),
    @tactics.disch_tac, @tactics.match_mp_tac(preserve),
    rw([thm("genv_find_def"), thm("genv_add_global_fields"), thm("genv_empty_genv_fields"),
      thm("ptree_gsspec"), @pair.thm("SND"), thm("ptree_gempty"), @ind_types.distinctness("option")]),
    gens, @tactics.strip_tac, gens, @class.cond_cases_tac,
    rw([@ind_types.injectivity("option")]), op_meson([]),
  ]))
  lemma("\{ir}typing_wt_find_function", ctx + (
    $|(∀ ros : \{ros_ty}, ∀ rs : \{rs_ty}, ∀ fd : \{fd_ty},
    $|  \{ir}_find_function(genv_globalenv(p), ros, rs) == SOME(fd) → \{ir}typing_wt_fundef(fd))
  ), seq([
    @tactics.gen_tac, @tactics.disch_then(wt => {
      let ptr = @drule.match_mp(thm("\{ir}typing_wt_find_funct_ptr"))(wt)
      seq([
        gens, @tactics.thenl(cases_on("ros", ros_ty, "sum"), @list.List([
          seq([
            rw([thm("\{ir}_find_function")]), @tactics.disch_then(h =>
              @tactics.choose_then(eq => seq([
                @tactics.mp_tac(h), rw([eq, thm("genv_find_funct_find_funct_ptr")]), op_meson([ptr]),
              ]))(@drule.match_mp(thm("genv_find_funct_inv"))(h))),
          ]),
          seq([
            rw([thm("\{ir}_find_function")]),
            @tactics.struct_cases_tac(@bool.ispec(
              @common.tm("genv_find_symbol(genv_globalenv((p : \{prog})), (a : Positive))"),
              @ind_types.cases("option"),
            )),
            rw([@ind_types.distinctness("option")]), op_meson([ptr]),
          ]),
        ])),
      ])
    }),
  ]))
}

///|
fn prove_rtltyping_state() -> Unit raise {
  let stack = thm("rtltyping_wt_stackframes")
  let state = thm("rtltyping_wt_state")
  lemma("rtltyping_wt_stackframes_change_sig", (
    #|∀ s : List[Rtl_stackframe], ∀ sg1 : Signature, ∀ sg2 : Signature,
    #|sig_res(sg1) == sig_res(sg2) → rtltyping_wt_stackframes(s, sg1) → rtltyping_wt_stackframes(s, sg2)
  ), seq([
    @tactics.repeat_tac(@tactics.gen_tac), cases_on("s", "List[Rtl_stackframe]", "list"),
    rw([stack, thm("proj_sig_res")]), @tactics.disch_then(eq => rw([eq])),
  ]))
  prove_typing_lookup("rtl", "Fundef[Rtl_function]", "Sum[Positive, Positive]", rtlgen_rs)
  lemma("rtltyping_wt_initial_state", (
    #|∀ p : Program[Fundef[Rtl_function], Unit], rtltyping_wt_program(p) →
    #|  (∀ st : Rtl_state, rtl_initial_state(p, st) → rtltyping_wt_state(st))
  ), seq([
    @tactics.gen_tac, @tactics.disch_then(wt => seq([
      @tactics.gen_tac, @tactics.disch_then(h => @tactics.strip_assume_tac(
        @simp.once_rewrite_rule(@list.List([thm("rtl_initial_state_cases")]))(h))),
      subst_vars(), @simp.asm_rewrite_tac(@list.List([state, stack, thm("signature_main"),
        thm("sig_res"), thm("proj_sig_args"), thm("sig_args"), @lists.thm("MAP"), thm("val_has_type_list")])),
      op_meson([@drule.match_mp(thm("rtltyping_wt_find_funct_ptr"))(wt)]),
    ])),
  ]))
  lemma("rtltyping_wt_instr_inv", (
    #|∀ s : List[Rtl_stackframe], ∀ f : Rtl_function, ∀ sp : Val, ∀ pc : Positive,
    $|∀ rs : \{rtlgen_rs}, ∀ m : Mem, ∀ i : Rtl_instruction,
    #|rtltyping_wt_state(State(s, f, sp, pc, rs, m)) → ptree_get(pc, rtl_fn_code(f)) == SOME(i) →
    $|  (∃ env : \{cmty_te}, rtltyping_wt_instr(f, env, i) && rtltyping_wt_regset(env, rs))
  ), seq([rw([state]), op_meson([thm("rtltyping_wt_instr_at")])]))
}

///|
/// Node 1 is a self-loop and node 2 is unreachable. The numbering maps
/// node 1 to 3. Check both the renamed edge and the absence of node 2
/// by reducing the entire output tree, including its key structure.
test "Renumber rewrites a loop and removes an unnumbered node" {
  @compcert_backend.load()
  let goal = @common.tm(
    "renumber_renum_cfg(Nodes(Node010(XI(XH))), Nodes(Node110(Node010(Ireturn(NONE)), Inop(XH)))) == Nodes(Node001(Node010(Inop(XI(XH)))))",
  )
  let rules = [
    "renumber_renum_cfg", "renumber_renum_node", "renumber_renum_instr", "renumber_renum_pc",
    "ptree_fold", "ptree_fold'", "ptree_empty", "ptree_set", "ptree_set0", "ptree_get",
    "ptree_get'", "prev", "prev_append",
  ]
  let _ = @tactics.prove(
    goal,
    @simp.rewrite_tac(@list.List(rules.map(@compcert_backend.thm))),
  )
}

///|
/// main calls the second internal function, which returns to node 2.
/// Its back edge returns control to the call at node 1.
test "a closed RTL program with a loop and a call has a forward simulation" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let term = @common.tm
  let rw = (rules : Array[@kernel.Thm]) => @simp.rewrite_tac(@list.List(rules))
  let seq = (proofs : Array[@tactics.Tactic]) => {
    @tactics.every(@list.List(proofs))
  }
  let site = "Icall(signature_main, INR(XO(XH)), NIL, XH, XO(XH))"
  let main = "Mkfunction(signature_main, NIL, int_of_num(0), Nodes(Node110(Node010(Inop(XH)), \{site})), XH)"
  let callee = "Mkfunction(signature_main, NIL, int_of_num(0), Nodes(Node010(Ireturn(NONE))), XH)"
  let program = "(Mkprogram([(XH, Gfun(Internal(\{main}))), (XO(XH), Gfun(Internal(\{callee})))], [XH], XH) : Program[Fundef[Rtl_function], Unit])"
  let source = term(program)
  let ge = "genv_globalenv(\{program})"
  let code = @tactics.prove(
    term(
      "ptree_get(XH, rtl_fn_code(\{main})) == SOME(\{site}) && ptree_get(XO(XH), rtl_fn_code(\{main})) == SOME(Inop(XH))",
    ),
    rw([th("rtl_fn_code"), th("ptree_get"), th("ptree_get'")]),
  )
  let bound = @tactics.prove(
    term(
      "ptree_get(XO(XH), prog_defmap(\{program})) == SOME(Gfun(Internal(\{callee})))",
    ),
    rw([
      th("prog_defmap"),
      th("prog_defs"),
      th("ptree_of_list"),
      th("fold_left"),
      @pair.thm("FST"),
      @pair.thm("SND"),
      th("ptree_gss"),
    ]),
  )
  let symbol = @kernel.eq_mp(
    @bool.ispecl(
      @list.List([
        source,
        term("XO(XH)"),
        term(
          "(Gfun(Internal(\{callee})) : Globdef[Fundef[Rtl_function], Unit])",
        ),
      ]),
      th("genv_find_def_symbol"),
    ),
    bound,
  )
  let function = @tactics.prove(
    term(
      "∀ rs : (Val, Ptree_tree[Val]), rtl_find_function(\{ge}, INR(XO(XH)), rs) == SOME(Internal(\{callee}))",
    ),
    seq([
      @tactics.strip_assume_tac(symbol),
      @simp.asm_rewrite_tac(
        @list.List([th("rtl_find_function"), th("genv_find_funct_ptr")]),
      ),
    ]),
  )
  let steps = @bool.conjuncts_rule(th("rtl_step_rules")).to_array()
  let pre = "∀ s : List[Rtl_stackframe], ∀ sp : Val, ∀ rs : (Val, Ptree_tree[Val]), ∀ m : Mem, "
  let state = (pc : String) => "State(s, \{main}, sp, \{pc}, rs, m)"
  let target = "Callstate(CONS(Stackframe(XH, \{main}, sp, XO(XH), rs), s), Internal(\{callee}), MAP((r : Positive) => pmap_get(r, rs), (NIL : List[Positive])), m)"
  let _ = @tactics.prove(
    term(
      pre +
      "rtl_step(\{ge}, \{state("XH")}, NIL, \{target}) && rtl_step(\{ge}, \{state("XO(XH)")}, NIL, \{state("XH")})",
    ),
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            @tactics.match_mp_tac(steps[4]),
            @tactics.exists_tac(term("(INR(XO(XH)) : Sum[Positive, Positive])")),
            @tactics.exists_tac(term("signature_main")),
            rw([
              code,
              function,
              th("rtl_funsig"),
              th("rtl_fn_sig"),
              @lists.thm("MAP"),
              @ind_types.injectivity("option"),
              @ind_types.injectivity("rtl_instruction"),
            ]),
            @meson.meson_tac(@list.List([])),
          ]),
          seq([@tactics.match_mp_tac(steps[0]), rw([code])]),
        ]),
      ),
    ]),
  )
  let correct = @drule.match_mp(th("renumber_transf_program_correct"))(
    @bool.ispec(source, th("renumber_transf_program_match")),
  )
  let expected = term(
    "smallstep_forward_simulation(rtl_semantics(\{program}), rtl_semantics(renumber_transf_program(\{program})))",
  )
  if !@kernel.frees(source).is_empty() ||
    !@kernel.hyp(correct).is_empty() ||
    !@basics.aconv(@kernel.concl(correct), expected) {
    raise Failure("expected a closed forward simulation for the loop and call")
  }
}

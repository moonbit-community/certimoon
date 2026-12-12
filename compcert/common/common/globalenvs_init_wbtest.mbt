// Kernel exercise for Globalenvs.v's initial-memory existence and readback.

///|
test "initial memory exists and contains the initialized global integer" {
  load()
  let zero = "int_of_num(0)"
  let value = "(integers_repr(int_of_num(42)) : Word[32])"
  let data = "[Init_int32(\{value}), Init_space(int_of_num(4))]"
  let gv = "Mkglobvar(XH, \{data}, F, F)"
  let prog = "(Mkprogram([(XH, Gfun(XH)), (XO(XH), Gvar(\{gv}))], [XH], XH) : Program[Positive, Positive])"
  let block = "pos_succ(XH)"
  let exists = @bool.ispec(tm(prog), thm("genv_init_mem_exists"))
  let found = @tactics.prove(
    tm("genv_find_var_info(genv_globalenv(\{prog}), \{block}) == SOME(\{gv})"),
    rw([
      thm("genv_find_var_info_iff"), thm("genv_find_def"), thm("genv_globalenv"),
      thm("genv_add_globals"), thm("prog_defs"), thm("fold_left"),
      thm("genv_add_global_fields"), thm("genv_empty_genv_fields"),
      @pair.thm("SND"), thm("ptree_gss"),
    ]),
  )
  let result = @tactics.prove(
    tm("∃ m : Mem, genv_init_mem(\{prog}) == SOME(m) && mem_load(Mint32, m, \{block}, \{zero}) == SOME(Vint(\{value}))"),
    seq([
      have("∃ m : Mem, genv_init_mem(\{prog}) == SOME(m)", seq([
        @tactics.match_mp_tac(exists),
        rw([
          thm("prog_defs"), @lists.thm("MEM"), @pair.thm("PAIR_EQ"),
          @ind_types.injectivity("globdef"), @ind_types.distinctness("globdef"),
          @equal.gsym(@ind_types.distinctness("globdef")),
        ]),
        @tactics.gen_tac, @tactics.gen_tac, @tactics.strip_tac, subst_vars(),
        rw([
          thm("gvar_init"), thm("genv_init_data_list_aligned"), thm("genv_init_data_alignment"),
          thm("init_data_size"), @lists.thm("MEM"), @ind_types.distinctness("init_data"),
          @equal.gsym(@ind_types.distinctness("init_data")), @int.thm("INT_ADD_LID"),
        ]),
        by_rule(@int.integer_rule),
      ])),
      @tactics.pop_assum(@tactics.x_choose_then(tm("(m : Mem)"))(h => seq([
        @tactics.exists_tac(tm("(m : Mem)")), rw([h]),
        @tactics.mp_tac(@drule.match_mp(@drule.match_mp(thm("genv_init_mem_characterization"))(found))(h)),
        rw([thm("gvar_volatile"), thm("gvar_init"), thm("genv_load_store_init_data")]),
        meson([]),
      ]))),
    ]),
  )
  assert_true(@kernel.hyp(result).is_empty())
  @testkit.check_axioms()
}

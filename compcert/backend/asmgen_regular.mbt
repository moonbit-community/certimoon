// CompCert v3.18, riscV/Asmgenproof.v, ordinary instructions in the
// simulation diagram. Copyright INRIA. See asmgen.mbt for the license.

///|
/// X30 is the parent pointer cache. Writing a different Mach register
/// preserves it, including when a stack load uses X30 as its base.
fn prove_asmgen_parent_register() -> Unit raise {
  lemma("asmgen_preg_of_not_X30", (
    #|∀ r : Mreg, !(r == R30) → !(Asm_IR(Asm_X30) == asm_preg_of(r))
  ), seq([
    @tactics.gen_tac, @tactics.disch_tac, @tactics.disch_then(eq => {
      let parent = @simp.rewrite_rule(@list.List([thm("asm_preg_of")]))(
        @bool.spec(@common.tm("R30"), thm("asmgen_mreg_of_preg_of")))
      seq([
        @tactics.mp_tac(@equal.ap_term(@common.tm("asmgen_mreg_of"), eq)),
        rw([parent, thm("asmgen_mreg_of_preg_of"), @ind_types.injectivity("option")]), op_meson([]),
      ])
    }),
  ]))
}

///|
fn asmgen_regular_env(name : String) -> @kernel.Thm raise {
  kildall_spec_at(thm("asmgen_" + name), ["genv_globalenv((tp : Asm_program))", "(tf : Asm_function)"])
}

///|
fn asmgen_regular_step(tr : @kernel.Thm) -> @kernel.Thm raise {
  @simp.rewrite_rule(@list.List([thm("asmgen_transl_instr")]))(tr)
}

///|
fn asmgen_regular_data() -> Array[@kernel.Thm] raise {
  ["Asm_PC", "Asm_IR(Asm_X31)"].map(r => @tactics.prove(@common.tm("!asm_data_preg(\{r})"), rw([thm("asm_data_preg")])))
}

///|
/// The addressing and operation constructors protect all registers
/// except their destination, PC and X31. The latter two are not data
/// registers, so the same bound suffices for the agreement lemmas.
fn asmgen_regular_agree(rule : @kernel.Thm, keep : @kernel.Thm) -> @kernel.Thm raise {
  let premise = @basics.dest_imp(@kernel.concl(rule)).0
  let excluded = asmgen_regular_data()
  let enough = @tactics.tac_proof((@list.List([]), premise), seq([
    @tactics.gen_tac, @tactics.disch_then(data => {
      let diff = excluded.map(h => cminorgen_apply("asmgen_data_diff", [data, h]))
      op_meson([keep] + diff)
    }),
  ]))
  @bool.mp(rule, enough)
}

///|
fn asmgen_regular_dest(
  agree : @kernel.Thm, value : @kernel.Thm, write : @kernel.Thm, keep : @kernel.Thm,
) -> @kernel.Thm raise {
  let ld = @equal.subs(@list.List([@equal.sym(write)]), value)
  asmgen_regular_agree(cminorgen_apply("asmgen_agree_set_mreg", [agree, ld]), keep)
}

///|
fn asmgen_regular_result(
  run : @kernel.Thm, agree : @kernel.Thm, ext : @kernel.Thm, parent : @tactics.Tactic,
) -> @tactics.Tactic raise {
  let args = @basics.strip_comb(@kernel.concl(run)).1.to_array()
  seq([
    @tactics.exists_tac(args[6]), @tactics.exists_tac(args[7]),
    rw([run, agree, ext, thm("asmgen_it1_is_parent")]), parent,
  ])
}

///|
fn asmgen_regular_stack(
  load : Bool, access : @kernel.Thm, ext : @kernel.Thm, agree : @kernel.Thm,
) -> @kernel.Thm raise {
  let name = if load { "load" } else { "store" }
  let src = @simp.rewrite_rule(@list.List([thm("mach_" + name + "_stack")]))(access)
  let addr = @basics.strip_comb(@equal.lhs(@kernel.concl(src))).1.unsafe_nth(2)
  let same = @bool.spec(addr, @bool.conjunct1(thm("val_lessdef_rules")))
  let rule = cminorgen_apply("mem_" + name + "v_extends", [ext, src, same])
  if load { rule } else {
    let val_src = @bool.spec(@common.tm("(src : Mreg)"), cminorgen_apply("asmgen_preg_val", [agree]))
    @drule.match_mp(rule)(val_src)
  }
}

///|
/// Transfer the source evaluation to the target symbol table before
/// extending the argument values and, for operations, the memory.
fn asmgen_regular_eval(
  op : Bool, prog : @kernel.Thm, agree : @kernel.Thm, ext : @kernel.Thm, ev : @kernel.Thm,
) -> @kernel.Thm raise {
  let name = if op { "eval_operation" } else { "eval_addressing" }
  let symbols = cminorgen_apply("asmgen_symbols_preserved", [prog])
  let preserved = cminorgen_apply(name + "_preserved", [symbols])
  let mapped = @simp.rewrite_rule(@list.List([@equal.gsym(preserved)]))(ev)
  let args = @bool.spec(@common.tm("(args : List[Mreg])"), cminorgen_apply("asmgen_preg_vals", [agree]))
  let lifted = cminorgen_apply(name + "_lessdef", if op { [args, ext, mapped] } else { [args, mapped] })
  @equal.subs(@list.List([cminorgen_apply("asmgen_sp_val", [agree])]), lifted)
}

///|
fn asmgen_regular_keep(agree : @kernel.Thm, keep : @kernel.Thm) -> @kernel.Thm raise {
  let rule = @bool.spec(@common.tm("(out : Asm_regset)"), cminorgen_apply("asmgen_agree_exten", [agree]))
  asmgen_regular_agree(rule, keep)
}

///|
fn asmgen_regular_stack_ptr(agree : @kernel.Thm, fact : @kernel.Thm) -> @kernel.Thm raise {
  @equal.subs(@list.List([cminorgen_apply("asmgen_sp_val", [agree])]), fact)
}

///|
fn asmgen_regular_store(
  h : Array[@kernel.Thm], write : @kernel.Thm, address : @kernel.Thm?,
) -> @tactics.Tactic raise {
  let (store, ext) = @bool.conj_pair(write)
  let tr = asmgen_regular_step(h[h.length() - 1])
  let after = h[h.length() - 2]
  let run = if address is Some(addr) {
    rtlgen_apply(asmgen_regular_env("transl_store_correct"), [tr, addr, store])
  } else {
    let safe = @tactics.prove(@common.tm("!(Asm_X2 == Asm_X31)"), rw([@ind_types.distinctness("asm_ireg")]))
    rtlgen_apply(asmgen_regular_env("storeind_correct"), [tr, asmgen_regular_stack_ptr(h[2], store), safe])
  }
  let destroyed = if address is None { "destroyed_by_setstack" } else { "destroyed_by_store" }
  asmgen_ireg_choose("out", run, a => {
    let agree = asmgen_regular_keep(h[2], a[1])
    let keep = @bool.spec(@common.tm("Asm_IR(Asm_X30)"), a[1])
    let cached = @simp.rewrite_rule(@list.List([
      @ind_types.distinctness("asm_preg"), @ind_types.injectivity("asm_preg"),
      @ind_types.distinctness("asm_ireg"),
    ]))(keep)
    seq([
      rw([after, thm(destroyed), thm("mach_undef_regs")]),
      asmgen_regular_result(a[0], agree, ext, seq([rw([cached]), @tactics.accept_tac(h[4])])),
    ])
  })
}

///|
fn asmgen_regular_parent(
  same : @kernel.Thm, different : @kernel.Thm, parent : @kernel.Thm,
) -> @tactics.Tactic raise {
  let other = cminorgen_apply("asmgen_preg_of_not_X30", [different])
  let kept = @simp.rewrite_rule(@list.List([
    @ind_types.distinctness("asm_preg"), @ind_types.injectivity("asm_preg"),
    @ind_types.distinctness("asm_ireg"), other,
  ]))(@bool.spec(@common.tm("Asm_IR(Asm_X30)"), same))
  @tactics.accept_tac(@kernel.trans(kept, parent))
}

///|
fn asmgen_regular_op(h : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  let lifted = asmgen_regular_eval(true, h[0], h[2], h[3], h[5])
  @tactics.choose_then(pair => {
    let (ev, ld) = @bool.conj_pair(pair)
    let result = rtlgen_apply(asmgen_regular_env("transl_op_result"), [asmgen_regular_step(h[7]), ev])
    let run = @simp.rewrite_rule(@list.List([thm("asmgen_op_result")]))(result)
    asmgen_ireg_choose("out", run, a => {
      let value = cminorgen_apply("lessdef_trans", [ld, a[1]])
      let set = cminorgen_apply("asmgen_agree_set_undef_mreg", [h[2], value])
      let agree = asmgen_regular_agree(@bool.spec(@common.tm("destroyed_by_op((op : Operation))"), set), a[2])
      let cached = @tactics.disch_then(valid =>
        asmgen_regular_parent(a[2], @bool.conjunct2(valid), @bool.mp(h[4], @bool.conjunct1(valid))))
      seq([rw([h[6]]), asmgen_regular_result(a[0], agree, h[3], cached)])
    })
  })(lifted)
}

///|
fn asmgen_regular_memory(load : Bool, h : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  let lifted = asmgen_regular_eval(false, h[0], h[2], h[3], h[5])
  @tactics.choose_then(pair => {
    let (addr, ld) = @bool.conj_pair(pair)
    if load {
      @tactics.choose_then(read => {
        let (value, relation) = @bool.conj_pair(read)
        let run = rtlgen_apply(asmgen_regular_env("transl_load_correct"), [asmgen_regular_step(h[8]), addr, value])
        asmgen_ireg_choose("out", run, a => seq([
          rw([h[7], thm("destroyed_by_load"), thm("mach_undef_regs")]),
          asmgen_regular_result(a[0], asmgen_regular_dest(h[2], relation, a[1], a[2]), h[3], @tactics.all_tac),
        ]))
      })(cminorgen_apply("mem_loadv_extends", [h[3], h[6], ld]))
    } else {
      let src = @bool.spec(@common.tm("(src : Mreg)"), cminorgen_apply("asmgen_preg_val", [h[2]]))
      let store = cminorgen_apply("mem_storev_extends", [h[3], h[6], ld, src])
      @tactics.choose_then(write => asmgen_regular_store(h, write, Some(addr)))(store)
    }
  })(lifted)
}

///|
/// Mach invalidates R30 even if the parent pointer is already cached.
/// The target can therefore keep its current X30 or reload the link.
fn asmgen_regular_getparam(h : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  let tm = @common.tm
  let safe = (base : String) => @tactics.prove(tm("!(\{base} == Asm_X31)"), rw([@ind_types.distinctness("asm_ireg")]))
  let undef = @bool.conjunct2(thm("val_lessdef_rules"))
  let x30 = @simp.rewrite_conv(@list.List([thm("asm_preg_of")]))(tm("asm_preg_of(R30)"))
  let read = asmgen_regular_stack(true, h[7], h[3], h[2])
  cminorgen_binds(1, asmgen_regular_step(h[9]), (first, last) => {
    let param = first[0]
    let code = @kernel.rand(@equal.rhs(@kernel.concl(param)))
    @tactics.x_choose_then(tm("(argument_value : Val)"))(pair => {
      let (loaded, ld) = @bool.conj_pair(pair)
      let finish = (flag : @kernel.Thm, parent : @kernel.Thm, prefix : Array[@kernel.Thm]) => {
        let translated = @simp.rewrite_rule(@list.List([flag, @ind_types.injectivity("res")]))(last)
        let rs = @kernel.rator(@equal.lhs(@kernel.concl(parent)))
        let v = @kernel.mk_comb(rs, @equal.lhs(@kernel.concl(x30)))
        let set = cminorgen_apply("asmgen_agree_set_mreg", [h[2], @bool.spec(v, undef)])
        let cleared = if prefix.is_empty() {
          @bool.mp(set, @tactics.prove(@basics.dest_imp(@kernel.concl(set)).0, rw([])))
        } else {
          asmgen_regular_agree(set, @equal.subs(@list.List([@equal.sym(x30)]), prefix[2]))
        }
        let arg = @equal.subs(@list.List([@equal.sym(parent)]), loaded)
        let run = rtlgen_apply(asmgen_regular_env("loadind_correct"), [param, arg, safe("Asm_X30")])
        asmgen_ireg_choose("out", run, a => {
          let steps = if prefix.is_empty() { a[0] } else {
            cminorgen_apply("asmgen_exec_straight_trans", [prefix[0], a[0]])
          }
          let agree = asmgen_regular_dest(cleared, ld, a[1], a[2])
          let cache = @tactics.disch_then(different => asmgen_regular_parent(a[2], different, parent))
          seq([
            rw([h[8], thm("temp_for_parent_frame"), @equal.sym(translated)]),
            asmgen_regular_result(steps, agree, h[3], cache),
          ])
        })
      }
      @tactics.thenl(@class.asm_cases_tac(tm("(ep : Bool)")), @list.List([
        @tactics.pop_assum(flag => finish(flag, @bool.mp(h[4], flag), [])),
        @tactics.pop_assum(flag => @tactics.x_choose_then(tm("(link_value : Val)"))(link => {
          let (load, relation) = @bool.conj_pair(link)
          let exact = cminorgen_apply("asmgen_lessdef_parent_sp", [h[1], relation])
          let ptr = @simp.rewrite_rule(@list.List([exact, thm("chunk_of_Tptr")]))(asmgen_regular_stack_ptr(h[2], load))
          let rule = @bool.specl(@list.List([
            tm("Asm_X2"), tm("mach_fn_link_ofs((f : Mach_function))"), tm("Asm_X30"), code,
          ]), asmgen_regular_env("loadind_ptr_correct"))
          let fetch = rtlgen_apply(rule, [ptr, safe("Asm_X2")])
          asmgen_ireg_choose("mid", fetch, a => finish(flag, a[1], a))
        })(asmgen_regular_stack(true, h[6], h[3], h[2]))),
      ]))
    })(read)
  })
}

///|
fn prove_asmgen_regular() -> Unit raise {
  prove_asmgen_parent_register()
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  prove_asmgen_case(0, seq([
    gens, cminorgen_intros(6, h => {
      let code = @simp.rewrite_rule(@list.List([@ind_types.injectivity("res")]))(asmgen_regular_step(h[5]))
      let agree = cminorgen_apply("asmgen_agree_nextinstr", [h[2]])
      seq([
        @tactics.exists_tac(tm("asm_nextinstr((rs : Asm_regset))")), @tactics.exists_tac(tm("(t0 : Mem)")),
        rw([@equal.sym(code), agree, h[3], thm("asmgen_it1_is_parent")]),
        @tactics.match_mp_tac(@bool.conjunct1(thm("asmgen_exec_straight_rules"))),
        rw([thm("asmgen_nextinstr_pc")] + asmgen_exec_instr_rules()),
      ])
    }),
  ]))
  prove_asmgen_case(1, seq([
    gens, cminorgen_intros(7, h => {
      let read = asmgen_regular_stack(true, h[5], h[3], h[2])
      let safe = @tactics.prove(tm("!(Asm_X2 == Asm_X31)"), rw([@ind_types.distinctness("asm_ireg")]))
      @tactics.choose_then(pair => {
        let (loaded, ld) = @bool.conj_pair(pair)
        let run = rtlgen_apply(asmgen_regular_env("loadind_correct"),
          [asmgen_regular_step(h[6]), asmgen_regular_stack_ptr(h[2], loaded), safe])
        asmgen_ireg_choose("out", run, a =>
          asmgen_regular_result(a[0], asmgen_regular_dest(h[2], ld, a[1], a[2]), h[3], @tactics.all_tac))
      })(read)
    }),
  ]))
  prove_asmgen_case(2, seq([
    gens, cminorgen_intros(8, h => @tactics.choose_then(write => asmgen_regular_store(h, write, None))(
      asmgen_regular_stack(false, h[5], h[3], h[2]))),
  ]))
  prove_asmgen_case(3, seq([gens, cminorgen_intros(10, asmgen_regular_getparam)]))
  prove_asmgen_case(4, seq([gens, cminorgen_intros(8, asmgen_regular_op)]))
  for i in [5, 6] {
    prove_asmgen_case(i, seq([gens, cminorgen_intros(9, h => asmgen_regular_memory(i == 5, h))]))
  }
  prove_asmgen_case(12, seq([
    gens, cminorgen_intros(8, h => {
      let run = rtlgen_apply(asmgen_regular_env("transl_cbranch_correct_false"),
        [asmgen_regular_step(h[7]), h[5], h[2], h[3]])
      asmgen_ireg_choose("out", run, a => seq([
        rw([h[6], thm("destroyed_by_cond"), thm("mach_undef_regs")]),
        asmgen_regular_result(a[0], asmgen_regular_keep(h[2], a[1]), h[3], @tactics.all_tac),
      ]))
    }),
  ]))
}

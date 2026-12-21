// One unfold, one packed store and (for copy) one packed load per byte.
// The three immediate operands of the recursive call are already values.

///|
fn prove_bulk_termination() -> Unit raise {
  let lists = bulk_norm() + [@lists.thm("APPEND_NIL")]
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let done = seq([
    @tactics.match_mp_tac(thm("bounded_values")),
    term_rw([@wasm.thm("all_vals_map"),@lists.thm("APPEND_NIL")]),
  ])
  let trap_top = @tactics.prove(
    tm("∀ vs : List[Value], trap_top(APPEND(MAP(v_to_e,vs),[Trap]))"),
    seq([
      term_rw([thm("abort_trap_drop_values"), @wasm.thm("trap_top")]),
      @tactics.exists_tac(tm("(NIL : List[Value])")),
      @tactics.exists_tac(tm("(NIL : List[Einstr])")),
      term_rw(lists),
    ]),
  )
  let trap = seq([
    term_take(thm("no_trap_top")),
    @tactics.first_x_assum(t => @tactics.contr_tac(@simp.rewrite_rule(ths([trap_top]))(t))),
  ])
  for copy in [false,true] {
    let op = bulk_op(copy)
    let name = op.to_lower()
    let c = if copy { 3 } else { 2 }
    let code = bulk_code(copy,"d","x","k")
    let byte = bulk_byte(copy,"u","y")
    let rec_ = bulk_code(copy,"d","x","word(i)")
    let ih = "(∀ d : Word[32], ∀ x : Word[32], ∀ k : Word[32], val(k) <= n → step_bound(\{code},\{c}*n+1))"
    let next = "APPEND(MAP(v_to_e,vs),MAP(Basic,APPEND(\{byte},\{rec_})))"
    let byte_bound = step_bound(tm(byte))
    let recursive_step = lemma(
      name + "_recur_bound",
      "∀ n : Num, ∀ s : Wstore, ∀ f : Wframe, ∀ vs : List[Value], ∀ u : Word[32], ∀ y : Word[32], ∀ d : Word[32], ∀ x : Word[32], ∀ i : Num, \{ih} && i <= n && no_trap_run((s,f,\{next})) → bounded(\{c}*SUC(n),(s,f,\{next}))",
      seq([
        term_intro(),
        have(
          "step_bound(\{rec_},\{c}*(n : Num)+1)",
          seq([term_use(),@tactics.match_mp_tac(@words.thm("VAL_WORD_LE")),term_asm([])]),
        ),
        @tactics.first_assum(t => {
          let joined = @drule.match_mp(thm("step_bound_seq"))(@bool.conj(byte_bound,t))
          @tactics.mp_tac(@simp.rewrite_rule(ths([thm("step_bound")]))(joined))
        }),
        term_rw([arith("∀ n : Num, \{c}*SUC(n) == \{c-1}+(\{c}*n+1)")]),
        @tactics.disch_then(t => @tactics.match_mp_tac(t)),
        term_asm([]),
      ]),
    )
    let apply = (th : @kernel.Thm) => {
      seq([
        @tactics.match_mp_tac(@simp.rewrite_rule(ths(lists))(th)),
        term_asm([]),
        @int.asm_arith_tac,
      ])
    }
    let es = "[Basic(\{bulk_const("(d : Word[32])")}),Basic(\{bulk_const("(x : Word[32])")}),Basic(\{bulk_const("(k : Word[32])")}),Basic(\{op})]"
    let cases = step_cases_of(tm("(s : Wstore)"),tm("(f : Wframe)"),es)
    let invert = seq([
      forward2(thm("no_trap_step")),
      @tactics.disch_tac,
      term_take(@bool.gen_all(thm("prefix_" + name))),
      subst_vars(),
      term_take(cases),
      subst_vars(),
      @tactics.first(@list.List([
        solve(done), solve(trap), solve(@int.asm_arith_tac), apply(recursive_step),
      ])),
    ])
    let bound = lemma(
      name + "_bound",
      "∀ n : Num, \{bulk_vars}val(k) <= n → step_bound(\{code},\{c}*n+1)",
      seq([
        @nums.induct_tac,
        bulk_strip(),
        term_rw([thm("step_bound"), arith("∀ b : Num, b+1 == SUC(b)")] + lists),
        bulk_strip(),
        @tactics.conv_tac(@simp.pure_once_rewrite_conv(ths([thm("bounded_suc")]))),
        gen,
        @tactics.disch_tac,
        invert,
      ]),
    )
    // Fragments with a hidden operand stack may conservatively use the
    // largest unsigned i32 length. An exact stack gets the linear bound below.
    let max = "4294967294"
    let _ = lemma(
      "step_bound_" + name,
      "step_bound([\{op}],\{c}*SUC(\{max})+1)",
      seq([
        term_rw([thm("step_bound"), arith("∀ b : Num, b+1 == SUC(b)")] + lists),
        bulk_strip(),
        @tactics.conv_tac(@simp.pure_once_rewrite_conv(ths([thm("bounded_suc")]))),
        gen,
        @tactics.disch_tac,
        invert_basic_step(),
        @tactics.try_tac(solve(done)),
        @tactics.assume_tac(@bool.spec(tm(max),bound)),
        @tactics.assume_tac(@bool.spec(tm("(n : Word[32])"),thm("bulk_limit"))),
        apply(@bool.spec(tm(max),recursive_step)),
      ]),
    )
    let stack = bulk_stack(["d","x","k"])
    let cost = "\{c}*val(k)+1"
    let pushed = "st(\{stack},l,R)"
    let vars = bulk_vars + bulk_state + "∀ q : \{sassn}, "
    let safe = "sl_triple(\{pushed},[\{op}],q)"
    let const_term = lemma(
      "sl_term_" + name + "_const",
      term_mod + vars + "\{safe} → sl_term(fs,tabs,inst,st(v,l,R),\{code},\{cost})",
      seq([
        term_rw([thm("st_" + name + "_const")]),
        bulk_strip(),
        @tactics.match_mp_tac(thm("sl_term_of_bound")),
        @tactics.exists_tac(tm("(a : Num) => (P : \{fprop}) => (Q : \{fprop}) => false")),
        @tactics.exists_tac(tm(sa_false)),
        @tactics.exists_tac(tm("(q : \{sassn})")),
        @tactics.exists_tac(tm("(NIL : List[\{sassn}])")),
        term_split([
          term_rw([thm("specs_ok")]),
          seq([
            @tactics.match_mp_tac(thm("sl_triple_g_of")),
            term_split([call_free_tac(),seq([
              @tactics.match_mp_tac(thm("sl_triple_l_of")),
              term_asm([]),
            ])]),
          ]),
          seq([@tactics.match_mp_tac(bound),term_rw([@arith.thm("LE_REFL")])]),
        ]),
      ]),
    )
    let linear = lemma(
      "sl_term_" + name,
      term_mod + vars + "\{safe} → sl_term(fs,tabs,inst,\{pushed},[\{op}],\{cost})",
      seq([
        term_intro(),
        @tactics.mp_tac(@bool.spec_all(const_term)),
        term_asm([thm("sl_term"), thm("keep"), thm("lift"), thm("star"), thm("st")]),
        bulk_strip(),
        subst_only("vs"),
        term_rw(lists),
        @tactics.first_assum(t => {
          @tactics.mp_tac(term_at(t,["(fr : \{hprop})","(s : Wstore)","(f : Wframe)","(v : List[Value])"]))
        }),
        term_rw(lists),
        @tactics.disch_then(t => @tactics.match_mp_tac(t)),
        term_asm([]),
        @tactics.exists_tac(tm("(j : Num)")),
        term_asm([]),
        @tactics.exists_tac(tm("(h1 : \{heap})")),
        @tactics.exists_tac(tm("(h2 : \{heap})")),
        term_asm([]),
      ]),
    )
    let _ = lemma(
      "sl_total_" + name,
      env_vars() + "∀ ls : List[\{sassn}], " + vars +
      "\{safe} → sl_total_g(G,fs,tabs,inst,rp,\{pushed},[\{op}],q,ls,\{cost})",
      seq([
        term_rw([thm("sl_total_g")]),
        term_intro(),
        term_split([
          seq([
            @tactics.match_mp_tac(thm("sl_triple_g_of")),
            term_split([call_free_tac(),seq([
              @tactics.match_mp_tac(thm("sl_triple_l_of")),term_asm([]),
            ])]),
          ]),
          seq([
            @tactics.match_mp_tac(linear),
            @tactics.exists_tac(tm("(q : \{sassn})")),
            term_asm([]),
          ]),
        ]),
      ]),
    )
  }
}

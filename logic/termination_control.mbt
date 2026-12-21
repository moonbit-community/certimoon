// Context lemmas. Follow the inner reduction until the surrounding code
// can act. Only a normal exit enables a suffix. Only a branch caught by
// this label can enable its continuation.

///|
fn term_intro() -> @tactics.Tactic {
  seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
  ])
}

///|
fn term_take(rule : @kernel.Thm) -> @tactics.Tactic {
  @tactics.first_assum(th => {
    @tactics.strip_assume_tac(@drule.match_mp(rule)(th))
  })
}

///|
fn term_use() -> @tactics.Tactic {
  @tactics.first_assum(th => @tactics.match_mp_tac(th))
}

///|
fn prove_bound_contexts() -> Unit raise {
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let trans = @wasm.thm("reduce_trans_rules")
  let refl = @bool.conjunct1(trans)
  let cons_run = @bool.conjunct2(trans)
  let rt = @wasm.thm("reduce_trans_induct")
  let nt = thm("no_trap_run")
  let cases = [
    thm("bounded_zero"),
    thm("bounded_suc"),
    @arith.thm("ADD_CLAUSES"),
  ]
  let pairs = [@pair.thm("FST"), @pair.thm("SND")]
  let _ = lemma(
    "reduce_trans_chain",
    "∀ c : \{cfg_ty}, ∀ d : \{cfg_ty}, reduce_trans(c,d) → (∀ e : \{cfg_ty}, reduce_trans(d,e) → reduce_trans(c,e))",
    seq([
      @tactics.match_mp_tac(rt),
      beta_goal(),
      @meson.meson_tac(ths([cons_run])),
    ]),
  )
  let _ = lemma(
    "no_trap_step",
    "\{term_state}\{term_next}no_trap_run((s,f,es)) && reduce(s,f,es,s2,f2,es2) → no_trap_run((s2,f2,es2))",
    seq([term_rw([nt]), @meson.meson_tac(ths([cons_run]))]),
  )
  let _ = lemma(
    "no_trap_top",
    "\{term_state}no_trap_run((s,f,es)) → !trap_top(es)",
    seq([
      term_rw([nt]),
      strip,
      @class.asm_cases_tac(tm("(es : List[Einstr]) == [Trap]")),
      subst_vars(),
      @meson.asm_meson_tac(ths([thm("trap_step"), cons_run, refl])),
    ]),
  )
  let _ = lemma(
    "bounded_values",
    "∀ b : Num, ∀ s : Wstore, ∀ f : Wframe, ∀ es : List[Einstr], ALL(is_val,es) → bounded(b,(s,f,es))",
    seq([
      strip,
      @tactics.match_mp_tac(thm("bounded_mono")),
      @tactics.exists_tac(tm("0")),
      term_rw([thm("bounded_zero"), @arith.thm("LE_0")]),
      @meson.asm_meson_tac(ths([@wasm.thm("reduce_ok")])),
    ]),
  )
  let _ = lemma(
    "run_append",
    "∀ c : \{cfg_ty}, ∀ d : \{cfg_ty}, reduce_trans(c,d) → (∀ rest : List[Einstr], reduce_trans((FST(c),FST(SND(c)),APPEND(SND(SND(c)),rest)),(FST(d),FST(SND(d)),APPEND(SND(SND(d)),rest))))",
    seq([
      @tactics.match_mp_tac(rt),
      beta_goal(),
      term_rw(pairs),
      strip,
      @meson.asm_meson_tac(ths([thm("reduce_app"), refl, cons_run])),
    ]),
  )
  let _ = lemma(
    "no_trap_prefix",
    "\{term_state}∀ rest : List[Einstr], no_trap_run((s,f,APPEND(es,rest))) → no_trap_run((s,f,es))",
    seq([
      gen,
      @tactics.disch_tac,
      term_rw([nt]),
      strip,
      @tactics.first_assum(th => {
        @tactics.mp_tac(
          @bool.spec(
            tm("(rest : List[Einstr])"),
            @drule.match_mp(thm("run_append"))(th),
          ),
        )
      }),
      term_rw(pairs + [@lists.thm("APPEND")]),
      @tactics.disch_tac,
      have(
        "no_trap_run(((s2 : Wstore),(f2 : Wframe),CONS(Trap,(rest : List[Einstr]))))",
        seq([
          @tactics.rule_assum_tac(@simp.rewrite_rule(ths([nt]))),
          term_rw([nt]),
          @meson.asm_meson_tac(ths([thm("reduce_trans_chain")])),
        ]),
      ),
      @tactics.first_assum(th => {
        @tactics.assume_tac(@drule.match_mp(thm("no_trap_top"))(th))
      }),
      @tactics.first_x_assum(th => @tactics.mp_tac(th)),
      term_rw([@wasm.thm("trap_top")]),
      @tactics.exists_tac(tm("(NIL : List[Value])")),
      @tactics.exists_tac(tm("(rest : List[Einstr])")),
      term_rw([@lists.thm("MAP"), @lists.thm("APPEND")]),
    ]),
  )
  let _ = lemma(
    "bounded_seq",
    "∀ b : Num, \{term_state}∀ rest : List[Einstr], ∀ k : Num, bounded(b,(s,f,es)) && no_trap_run((s,f,es)) && (∀ s2 : Wstore, ∀ f2 : Wframe, ∀ vs : List[Value], reduce_trans((s,f,es),(s2,f2,MAP(v_to_e,vs))) → bounded(k,(s2,f2,APPEND(MAP(v_to_e,vs),rest)))) → bounded(b + k,(s,f,APPEND(es,rest)))",
    seq([
      @nums.induct_tac,
      term_intro(),
      @tactics.thenl(
        @class.asm_cases_tac(tm("ALL(is_val,(es : List[Einstr]))")),
        @list.List([
          seq([
            @tactics.first_x_assum(th => {
              @tactics.strip_assume_tac(
                @simp.rewrite_rule(ths([@wasm.thm("vals_map")]))(th),
              )
            }),
            subst_vars(),
            @tactics.match_mp_tac(thm("bounded_mono")),
            @tactics.exists_tac(tm("(k : Num)")),
            term_split([
              @int.arith_tac,
              seq([term_use(), @tactics.match_accept_tac(refl)]),
            ]),
          ]),
          seq([
            term_take(thm("no_trap_top")),
            @tactics.rule_assum_tac(@simp.rewrite_rule(ths(cases))),
            term_rw(cases),
            @tactics.try_tac(
              seq([
                @tactics.match_mp_tac(thm("bounded_mono")),
                @tactics.exists_tac(tm("0")),
                term_rw([@arith.thm("LE_0")]),
              ]),
            ),
            term_rw(cases),
            strip,
            forward2(@wasm.thm("reduce_append")),
            term_asm([]),
            @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
            subst_vars(),
            @tactics.first(
              @list.List([
                solve(
                  seq([
                    term_use(),
                    term_split([
                      seq([term_use(), term_asm([])]),
                      @meson.asm_meson_tac(ths([thm("no_trap_step")])),
                      seq([
                        strip,
                        term_use(),
                        @meson.asm_meson_tac(ths([cons_run])),
                      ]),
                    ]),
                  ]),
                ),
                @meson.asm_meson_tac(ths([])),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
  )
}

///|
fn prove_bound_labels() -> Unit raise {
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let trans = @wasm.thm("reduce_trans_rules")
  let refl = @bool.conjunct1(trans)
  let cons_run = @bool.conjunct2(trans)
  let pairs = [@pair.thm("FST"), @pair.thm("SND")]
  let vals = [
    @lists.thm("ALL"),
    @lists.thm("ALL_APPEND"),
    @wasm.thm("all_vals_map"),
    @lists.thm("APPEND_NIL"),
  ]
  let bounded_vals = seq([
    @tactics.match_mp_tac(thm("bounded_values")),
    term_rw(vals),
  ])
  let _ = lemma(
    "no_trap_reached",
    "∀ c : \{cfg_ty}, ∀ d : \{cfg_ty}, no_trap_run(c) && reduce_trans(c,d) → no_trap_run(d)",
    seq([
      term_rw([thm("no_trap_run")]),
      @meson.meson_tac(ths([thm("reduce_trans_chain")])),
    ]),
  )
  let _ = lemma(
    "run_label",
    "∀ c : \{cfg_ty}, ∀ d : \{cfg_ty}, reduce_trans(c,d) → (∀ vs0 : List[Value], ∀ m : Num, ∀ e0 : List[Einstr], reduce_trans((FST(c),FST(SND(c)),APPEND(MAP(v_to_e,vs0),[Label(m,e0,SND(SND(c)))])),(FST(d),FST(SND(d)),APPEND(MAP(v_to_e,vs0),[Label(m,e0,SND(SND(d)))]))))",
    seq([
      @tactics.match_mp_tac(@wasm.thm("reduce_trans_induct")),
      beta_goal(),
      term_rw(pairs),
      strip,
      @meson.asm_meson_tac(ths([thm("reduce_label"), refl, cons_run])),
    ]),
  )
  let trap = @tactics.prove(
    tm("trap_top([Trap])"),
    seq([
      term_rw([@wasm.thm("trap_top")]),
      @tactics.exists_tac(tm("(NIL : List[Value])")),
      @tactics.exists_tac(tm("(NIL : List[Einstr])")),
      term_rw([@lists.thm("MAP"), @lists.thm("APPEND")]),
    ]),
  )
  let _ = lemma(
    "no_trap_label_body",
    "\{term_state}∀ vs0 : List[Value], ∀ m : Num, ∀ e0 : List[Einstr], no_trap_run((s,f,APPEND(MAP(v_to_e,vs0),[Label(m,e0,es)]))) → no_trap_run((s,f,es))",
    seq([
      term_intro(),
      term_rw([thm("no_trap_run")]),
      strip,
      @tactics.first_assum(th => {
        @tactics.mp_tac(
          term_at(@drule.match_mp(thm("run_label"))(th), [
            "(vs0 : List[Value])", "(m : Num)", "(e0 : List[Einstr])",
          ]),
        )
      }),
      term_rw(pairs),
      @tactics.disch_tac,
      forward2(thm("no_trap_reached")),
      @tactics.disch_tac,
      have(
        "reduce((s2 : Wstore),(f2 : Wframe),APPEND(MAP(v_to_e,(vs0 : List[Value])),[Label((m : Num),(e0 : List[Einstr]),[Trap])]),s2,f2,APPEND(MAP(v_to_e,vs0),[Trap]))",
        seq([
          @tactics.match_mp_tac(thm("reduce_after_vals")),
          @tactics.match_mp_tac(@bool.conjunct1(@wasm.thm("reduce_base_rules"))),
          @tactics.match_accept_tac(
            @bool.conjuncts_rule(@wasm.thm("reduce_simple_rules")).to_array()[28],
          ),
        ]),
      ),
      forward2(thm("no_trap_step")),
      @tactics.disch_then(th => {
        @tactics.mp_tac(@drule.match_mp(thm("no_trap_top"))(th))
      }),
      term_rw([thm("abort_trap_drop_values"), trap]),
    ]),
  )
  let open_step = @tactics.conv_tac(
    @simp.pure_once_rewrite_conv(ths([thm("bounded_suc")])),
  )
  let inside = (more : Array[@tactics.Tactic]) => {
    seq([
      @tactics.first_x_assum(th => {
        if head_name(@kernel.concl(th)) == "bounded" {
          @tactics.assume_tac(
            @simp.rewrite_rule(ths([thm("bounded_zero"), thm("bounded_suc")]))(
              th,
            ),
          )
        } else {
          @tactics.no_tac
        }
      }),
      @tactics.first(
        @list.List([
          solve(
            seq([
              term_use(),
              term_split([seq([term_use(), term_asm([])])] + more),
            ]),
          ),
          @meson.asm_meson_tac(ths([])),
        ]),
      ),
    ])
  }
  let _ = lemma(
    "bounded_label",
    "∀ b : Num, \{term_state}∀ vs0 : List[Value], ∀ m : Num, ∀ e0 : List[Einstr], ∀ k : Num, bounded(b,(s,f,es)) && no_trap_run((s,f,es)) && (∀ s2 : Wstore, ∀ f2 : Wframe, ∀ vs : List[Value], ∀ i : Num, ∀ lh : Lholed, ∀ li : List[Einstr], reduce_trans((s,f,es),(s2,f2,li)) && LENGTH(vs) == m && Lfilled(i,lh,APPEND(MAP(v_to_e,vs),[Basic(Br(i))]),li) → bounded(k,(s2,f2,APPEND(MAP(v_to_e,vs0),APPEND(MAP(v_to_e,vs),e0))))) → bounded(SUC(b+k),(s,f,APPEND(MAP(v_to_e,vs0),[Label(m,e0,es)])))",
    seq([
      @nums.induct_tac,
      term_intro(),
      open_step,
      @tactics.thenl(
        seq([
          @tactics.repeat_tac(@tactics.gen_tac),
          @tactics.disch_then(th => {
            @tactics.strip_assume_tac(@drule.match_mp(thm("label_steps"))(th))
          }),
          subst_vars(),
        ]),
        @list.List([
          seq([
            term_rw([@arith.thm("ADD_CLAUSES")]),
            inside([
              @meson.asm_meson_tac(ths([thm("no_trap_step")])),
              seq([strip, term_use(), @meson.asm_meson_tac(ths([cons_run]))]),
            ]),
          ]),
          bounded_vals,
          @meson.asm_meson_tac(ths([thm("no_trap_top"), trap])),
          seq([
            @tactics.match_mp_tac(thm("bounded_mono")),
            @tactics.exists_tac(tm("(k : Num)")),
            term_split([
              @int.arith_tac,
              seq([term_use(), @meson.asm_meson_tac(ths([refl]))]),
            ]),
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "bounded_block_label",
    "∀ b : Num, \{term_state}∀ vs0 : List[Value], ∀ m : Num, bounded(b,(s,f,es)) && no_trap_run((s,f,es)) → bounded(SUC(b),(s,f,APPEND(MAP(v_to_e,vs0),[Label(m,NIL,es)])))",
    seq([
      term_intro(),
      @tactics.mp_tac(
        term_at(thm("bounded_label"), [
          "(b : Num)", "(s : Wstore)", "(f : Wframe)", "(es : List[Einstr])", "(vs0 : List[Value])",
          "(m : Num)", "(NIL : List[Einstr])", "0",
        ]),
      ),
      term_asm([@arith.thm("ADD_CLAUSES")]),
      @tactics.disch_then(th => @tactics.match_mp_tac(th)),
      strip,
      bounded_vals,
    ]),
  )
  let frame = "APPEND(MAP(v_to_e,vs0),[Frame(m,f,es)])"
  let _ = lemma(
    "bounded_frame",
    "∀ b : Num, \{term_state}∀ vs0 : List[Value], ∀ m : Num, ∀ caller : Wframe, bounded(b,(s,f,es)) && no_trap_run((s,caller,\{frame})) → bounded(SUC(b),(s,caller,\{frame}))",
    seq([
      @nums.induct_tac,
      term_intro(),
      open_step,
      strip,
      forward2(thm("no_trap_step")),
      @tactics.disch_tac,
      @tactics.thenl(
        seq([term_take(thm("frame_steps")), subst_vars()]),
        @list.List([
          inside([term_asm([])]),
          bounded_vals,
          seq([
            @tactics.first_assum(th => {
              if head_name(@kernel.concl(th)) == "no_trap_run" {
                @tactics.mp_tac(@drule.match_mp(thm("no_trap_top"))(th))
              } else {
                @tactics.no_tac
              }
            }),
            term_rw([thm("abort_trap_drop_values"), trap]),
          ]),
          bounded_vals,
        ]),
      ),
    ]),
  )
}

///|
/// A uniform bound needs no information about operands. A trap under a
/// nonempty prefix could cost an extra propagation step, so exclude it
/// here, once, using the independently proved safety triple at the use site.
fn prove_step_bounds() -> Unit raise {
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let lists = [
    @lists.thm("MAP"),
    @lists.thm("APPEND"),
    @lists.thm("APPEND_NIL"),
  ]
  let vals = [
    @lists.thm("ALL"),
    @lists.thm("ALL_APPEND"),
    @wasm.thm("all_vals_map"),
    @wasm.thm("is_val_clauses"),
  ]
  def(
    "step_bound",
    "step_bound((bs : List[B_e]),(b : Num)) == (∀ s : Wstore, ∀ f : Wframe, ∀ vs : List[Value], no_trap_run((s,f,\{term_start})) → bounded(b,(s,f,\{term_start})))",
    doc="An operand-independent bound on runs that cannot reach a trap. Safety supplies this premise. A trap with a stack prefix would otherwise require an extra propagation step.",
  )
  let sb = thm("step_bound")
  let _ = lemma(
    "step_bound_seq",
    "∀ bs : List[B_e], ∀ rest : List[B_e], ∀ b : Num, ∀ k : Num, step_bound(bs,b) && step_bound(rest,k) → step_bound(APPEND(bs,rest),b+k)",
    seq([
      term_rw([sb, @lists.thm("MAP_APPEND"), @lists.thm("APPEND_ASSOC")]),
      strip,
      term_take(thm("no_trap_prefix")),
      @tactics.match_mp_tac(thm("bounded_seq")),
      term_split([
        seq([term_use(), term_asm([])]),
        term_asm([]),
        seq([
          strip,
          term_use(),
          @tactics.first_assum(th => {
            @tactics.mp_tac(
              @bool.spec(
                tm("MAP(Basic,(rest : List[B_e]))"),
                @drule.match_mp(thm("run_append"))(th),
              ),
            )
          }),
          term_rw([@pair.thm("FST"), @pair.thm("SND")]),
          @meson.asm_meson_tac(ths([thm("no_trap_reached")])),
        ]),
      ]),
    ]),
  )
  let _ = lemma(
    "step_bound_nil",
    "step_bound(NIL,0)",
    seq([
      term_rw([sb] + lists),
      strip,
      @tactics.match_mp_tac(thm("bounded_values")),
      term_rw(vals),
    ]),
  )
  let _ = lemma(
    "step_bound_const",
    "∀ c : V_num, step_bound([EConstNum(c)],0)",
    seq([
      term_rw([sb] + lists),
      strip,
      @tactics.match_mp_tac(thm("bounded_values")),
      term_rw(vals),
    ]),
  )
  let _ = lemma(
    "step_bound_econstvec",
    "∀ c : V_vec, step_bound([EConstVec(c)],0)",
    seq([
      term_rw([sb] + lists),
      strip,
      @tactics.match_mp_tac(thm("bounded_values")),
      term_rw(vals),
    ]),
  )
  for
    (name, op, rule) in [
      ("br", "Br((i : Num))", "br_no_step"),
      ("return", "Return", "ret_no_step"),
    ] {
    let goal = tm("step_bound([\{op}],0)")
    let _ = lemma_term(
      "step_bound_" + name,
      @bool.list_mk_forall(@kernel.frees(goal), goal),
      seq([
        term_rw([sb, thm("bounded_zero")] + lists),
        @meson.meson_tac(ths([thm(rule), @wasm.thm("all_vals_map")])),
      ]),
    )
  }
  let _ = lemma(
    "bound_basic_cases",
    "∀ s : Wstore, ∀ f : Wframe, ∀ vs : List[Value], ∀ x : B_e, \{term_next}no_trap_run((s,f,APPEND(MAP(v_to_e,vs),[Basic(x)]))) && reduce(s,f,APPEND(MAP(v_to_e,vs),[Basic(x)]),s2,f2,es2) → (∃ pre : List[Value], ∃ suf : List[Einstr], ∃ out : List[Einstr], ALL(is_val,suf) && reduce_base(s,f,APPEND(suf,[Basic(x)]),s2,f2,out) && es2 == APPEND(MAP(v_to_e,pre),out) && !(out == [Trap]) && no_trap_run((s2,f2,es2)))",
    seq([
      term_intro(),
      forward2(thm("no_trap_step")),
      @tactics.disch_tac,
      @tactics.mp_tac(
        term_at(@wasm.thm("step_basic"), [
          "(s : Wstore)", "(f : Wframe)", "MAP(v_to_e,(vs : List[Value]))", "Basic((x : B_e))",
          "(s2 : Wstore)", "(f2 : Wframe)", "(es2 : List[Einstr])",
        ]),
      ),
      term_asm([@wasm.thm("all_vals_map"), @ind_types.distinctness("einstr")]),
      strip,
      @tactics.mp_tac(
        @bool.spec(tm("(vs : List[Value])"), @wasm.thm("all_vals_map")),
      ),
      term_asm([@lists.thm("ALL_APPEND")]),
      strip,
      @tactics.first_assum(th => {
        if @basics.aconv(
            @kernel.concl(th),
            tm("ALL(is_val,(pre : List[Einstr]))"),
          ) {
          @tactics.strip_assume_tac(
            @simp.rewrite_rule(ths([@wasm.thm("vals_map")]))(th),
          )
        } else {
          @tactics.no_tac
        }
      }),
      subst_vars(),
      @tactics.exists_tac(tm("(vs' : List[Value])")),
      @tactics.exists_tac(tm("(suf : List[Einstr])")),
      @tactics.exists_tac(tm("(e' : List[Einstr])")),
      term_asm([]),
      @tactics.disch_tac,
      subst_vars(),
      @tactics.first_assum(th => {
        if head_name(@kernel.concl(th)) == "no_trap_run" {
          @tactics.mp_tac(@drule.match_mp(thm("no_trap_top"))(th))
        } else {
          @tactics.no_tac
        }
      }),
      term_rw([thm("abort_trap_drop_values"), @wasm.thm("trap_top")]),
      @tactics.exists_tac(tm("(NIL : List[Value])")),
      @tactics.exists_tac(tm("(NIL : List[Einstr])")),
      term_rw(lists),
    ]),
  )
  let invert_step = invert_basic_step()
  let one = arith("1 == SUC(0)")
  let enter = seq([
    term_rw([sb, one] + lists),
    strip,
    @tactics.conv_tac(@simp.pure_once_rewrite_conv(ths([thm("bounded_suc")]))),
    gen,
    @tactics.disch_tac,
    invert_step,
  ])
  for
    (name, op) in [
      ("local_get", "Local_get((i : Num))"),
      ("local_set", "Local_set((i : Num))"),
      ("global_get", "Global_get((i : Num))"),
      ("global_set", "Global_set((i : Num))"),
      ("binop_vec", "Binop_vec((op : Binop_vec))"),
      ("unop_vec", "Unop_vec((op : Unop_vec))"),
      ("splat_vec", "Splat_vec((sv : Shape_vec))"),
      ("extract_vec", "Extract_vec((sv : Shape_vec),(sx : Sx),(i : Num))"),
      ("load_vec", "Load_vec((op : Loadop_vec),(a : Num),(off : Num))"),
      ("store_vec", "Store_vec((op : Storeop_vec),(a : Num),(off : Num))"),
      ("binop", "Binop((t : T_num),(op : Binop))"),
      ("unop", "Unop((t : T_num),(op : Unop))"),
      ("testop", "Testop((t : T_num),(op : Testop))"),
      ("relop", "Relop((t : T_num),(op : Relop))"),
      (
        "cvtop", "Cvtop((t : T_num),(op : Cvtop),(u : T_num),(sat : Option[(Sat,Sx)]))",
      ),
      (
        "load", "Load((t : T_num),(w : Option[(Tp_num,Sx)]),(a : Num),(off : Num))",
      ),
      ("store", "Store((t : T_num),(w : Option[Tp_num]),(a : Num),(off : Num))"),
      ("nop", "Nop"),
      ("drop", "Drop"),
      ("select", "Select((ot : Option[Valtype]))"),
      ("memory_size", "Memory_size"),
      ("memory_grow", "Memory_grow"),
    ] {
    let goal = tm("step_bound([\{op}],1)")
    let _ = lemma_term(
      "step_bound_" + name,
      @bool.list_mk_forall(@kernel.frees(goal), goal),
      seq([enter, @tactics.match_mp_tac(thm("bounded_values")), term_rw(vals)]),
    )
  }
  let _ = lemma(
    "step_bound_br_if",
    "∀ i : Num, step_bound([Br_if(i)],1)",
    seq([
      enter,
      term_rw([
        thm("bounded_zero"),
        @wasm.thm("reduce_not_vals"),
        @lists.thm("APPEND_NIL"),
      ]),
      @meson.meson_tac(ths([thm("br_no_step"), @wasm.thm("all_vals_map")])),
    ]),
  )
  let _ = lemma(
    "step_bound_local_tee",
    "∀ i : Num, step_bound([Local_tee(i)],2)",
    seq([
      term_rw([arith("2 == SUC(1)")]),
      enter,
      @tactics.mp_tac(
        term_at(
          @simp.rewrite_rule(ths([sb]))(
            @bool.spec_all(thm("step_bound_local_set")),
          ),
          [
            "(s : Wstore)", "(f : Wframe)", "APPEND((pre : List[Value]),[(v : Value),v])",
          ],
        ),
      ),
      term_asm(
        [one, @lists.thm("MAP_APPEND"), @equal.gsym(@lists.thm("APPEND_ASSOC"))] +
        lists,
      ),
    ]),
  )
  let _ = lemma(
    "step_bound_block",
    "∀ tb : Tb, ∀ bs : List[B_e], ∀ b : Num, step_bound(bs,b) → step_bound([Block(tb,bs)],2+b)",
    seq([
      term_rw([arith("∀ b : Num, 2 + b == SUC(SUC(b))")]),
      enter,
      @tactics.match_mp_tac(thm("bounded_block_label")),
      term_take(thm("no_trap_label_body")),
      term_asm([]),
      term_use(),
      term_asm([]),
    ]),
  )
  let arm = (bs : String, b : String) => {
    let block = term_at(thm("step_bound_block"), [
      "(tb : Tb)",
      "(\{bs} : List[B_e])",
      "(\{b} : Num)",
    ])
    seq([
      @tactics.match_mp_tac(thm("bounded_mono")),
      @tactics.exists_tac(tm("2+(\{b} : Num)")),
      term_split([
        seq([
          term_rw([@arith.thm("MAX")]),
          @class.cond_cases_tac,
          @int.asm_arith_tac,
        ]),
        seq([
          @tactics.mp_tac(block),
          term_asm([]),
          term_rw([sb] + lists),
          @tactics.disch_then(th => @tactics.match_mp_tac(th)),
          term_asm([]),
        ]),
      ]),
    ])
  }
  let _ = lemma(
    "step_bound_if",
    "∀ tb : Tb, ∀ bs1 : List[B_e], ∀ bs2 : List[B_e], ∀ b1 : Num, ∀ b2 : Num, step_bound(bs1,b1) && step_bound(bs2,b2) → step_bound([If(tb,bs1,bs2)],3+MAX(b1,b2))",
    seq([
      term_intro(),
      term_rw([arith("∀ b : Num, 3 + b == SUC(2+b)")]),
      enter,
      @tactics.first(@list.List([solve(arm("bs1", "b1")), arm("bs2", "b2")])),
    ]),
  )
}

///|
fn prove_term_composition() -> Unit raise {
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let env = env_vars()
  let triple_vars = "∀ p : \{sassn}, ∀ bs : List[B_e], ∀ q : \{sassn}, ∀ ls : List[\{sassn}], "
  let args = triple_vars + "∀ b : Num, "
  let safe = triple_g("p", "bs", "q", "ls")
  let total = "sl_total_g(G,fs,tabs,inst,rp,p,bs,q,ls,b)"
  let bound = "sl_term(fs,tabs,inst,p,bs,b)"
  let _ = lemma(
    "sl_open_no_trap",
    "\{env}\{triple_vars}\{term_fr}\{term_specs} && \{safe} && \{term_pre} → no_trap_run((s,f,\{term_start}))",
    seq([
      term_intro(),
      forward2_3(thm("sl_open_safe")),
      @tactics.disch_then(th => {
        @tactics.accept_tac(@drule.match_mp(thm("safer_no_trap"))(th))
      }),
    ]),
  )
  let _ = lemma(
    "sl_total_entry",
    "\{env}\{args}\{term_fr}\{term_specs} && \{total} && \{term_pre} → no_trap_run((s,f,\{term_start})) && bounded(b,(s,f,\{term_start}))",
    seq([
      term_rw([thm("sl_total_g"), thm("sl_term")]),
      term_intro(),
      term_split([
        seq([forward2_3(thm("sl_open_no_trap")), term_asm([])]),
        seq([
          term_use(),
          @tactics.exists_tac(tm("(fr : \{hprop})")),
          term_asm([]),
        ]),
      ]),
    ]),
  )
  let _ = lemma(
    "sl_term_of_bound",
    "\{env}\{args}\{term_specs} && \{safe} && step_bound(bs,b) → \{bound}",
    seq([
      term_intro(),
      term_rw([thm("sl_term")]),
      strip,
      forward2_3(thm("sl_open_no_trap")),
      @tactics.disch_tac,
      @tactics.first_assum(th => {
        @tactics.match_mp_tac(@simp.rewrite_rule(ths([thm("step_bound")]))(th))
      }),
      term_asm([]),
    ]),
  )
  let _ = lemma(
    "sl_term_pre",
    "\{term_mod}∀ p : \{sassn}, ∀ p2 : \{sassn}, ∀ bs : List[B_e], ∀ b : Num, (∀ vs : List[Value], ∀ lc : List[Value], ∀ gs : List[Value], ∀ ms : Num, ∀ h : \{heap}, p2(vs,lc,gs,ms,h) → p(vs,lc,gs,ms,h)) && \{bound} → sl_term(fs,tabs,inst,p2,bs,b)",
    seq([
      term_rw([thm("sl_term"), thm("keep")]),
      strip,
      term_use(),
      @tactics.exists_tac(tm("(fr : \{hprop})")),
      term_asm([]),
      @tactics.match_mp_tac(thm("lift_mono")),
      @tactics.exists_tac(tm("(p2 : \{sassn})")),
      @tactics.exists_tac(tm("(vs : List[Value])")),
      term_asm([]),
      @meson.asm_meson_tac(ths([])),
    ]),
  )
  let _ = lemma(
    "sl_term_seq",
    "\{env}\{args}∀ rest : List[B_e], ∀ k : Num, \{term_specs} && \{safe} && \{bound} && sl_term(fs,tabs,inst,q,rest,k) → sl_term(fs,tabs,inst,p,APPEND(bs,rest),b+k)",
    seq([
      term_rw([
        thm("sl_term"),
        @lists.thm("MAP_APPEND"),
        @lists.thm("APPEND_ASSOC"),
      ]),
      strip,
      forward2_3(thm("sl_open_safe")),
      @tactics.disch_tac,
      @tactics.match_mp_tac(thm("bounded_seq")),
      term_split([
        seq([
          term_use(),
          @tactics.exists_tac(tm("(fr : \{hprop})")),
          term_asm([]),
        ]),
        @tactics.first_assum(th => {
          @tactics.accept_tac(@drule.match_mp(thm("safer_no_trap"))(th))
        }),
        seq([
          strip,
          forward2(thm("safer_values")),
          @tactics.disch_tac,
          term_use(),
          @tactics.exists_tac(tm("(fr : \{hprop})")),
          term_asm([]),
        ]),
      ]),
    ]),
  )
  let _ = lemma(
    "sl_total_seq",
    "\{env}\{args}∀ rest : List[B_e], ∀ r : \{sassn}, ∀ k : Num, \{term_specs} && \{total} && sl_total_g(G,fs,tabs,inst,rp,q,rest,r,ls,k) → sl_total_g(G,fs,tabs,inst,rp,p,APPEND(bs,rest),r,ls,b+k)",
    seq([
      term_rw([thm("sl_total_g")]),
      term_intro(),
      term_split([
        seq([
          @tactics.match_mp_tac(thm("sl_seq_g")),
          @tactics.exists_tac(tm("(q : \{sassn})")),
          term_asm([]),
        ]),
        seq([forward2_3(thm("sl_term_seq")), term_asm([])]),
      ]),
    ]),
  )
}

///|
/// Call -> Invoke -> Frame(Label(body)) -> Frame(values) -> values.
/// A return may skip the label exit. Charging four steps covers both.
fn prove_call_term() -> Unit raise {
  let args = "∀ s : Wstore, ∀ f : Wframe, ∀ vs0 : List[Value], ∀ args : List[Value], ∀ j : Num, ∀ inst : Inst, ∀ t1s : List[Valtype], ∀ t2s : List[Valtype], ∀ ts : List[Valtype], ∀ bs : List[B_e], ∀ zs : List[Value], ∀ b : Num, "
  let call = "APPEND(MAP(v_to_e,APPEND(vs0,args)),[Basic(Call(j))])"
  let callee = "Wframe(APPEND(args,zs),inst)"
  let native = "EL(sfunc_ind(f_inst(f),j),s_funcs(s)) == Func_native(inst,Tf(t1s,t2s),ts,bs) && n_zeros(ts) == SOME(zs) && LENGTH(args) == LENGTH(t1s)"
  let base = "(s,\{callee},MAP(Basic,bs))"
  let step = @tactics.conv_tac(
    @simp.pure_once_rewrite_conv(ths([thm("bounded_suc")])),
  )
  let advance = seq([
    step,
    term_intro(),
    forward2(thm("no_trap_step")),
    @tactics.disch_tac,
  ])
  let lists = [@lists.thm("MAP"), @lists.thm("APPEND")]
  let _ = lemma(
    "bounded_call",
    "\{args}\{native} && no_trap_run((s,f,\{call})) && no_trap_run(\{base}) && bounded(b,\{base}) → bounded(4+b,(s,f,\{call}))",
    seq([
      term_intro(),
      term_rw([arith("∀ b : Num, 4+b == SUC(SUC(SUC(SUC(b))))")]),
      advance,
      term_take(thm("call_step")),
      subst_vars(),
      advance,
      forward2_3(thm("invoke_step")),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      subst_vars(),
      @tactics.match_mp_tac(thm("bounded_frame")),
      term_asm([]),
      @tactics.match_mp_tac(
        @simp.rewrite_rule(ths(lists))(
          term_at(thm("bounded_block_label"), [
            "(b : Num)", "(s : Wstore)", "Wframe(APPEND((args : List[Value]),(zs : List[Value])),(inst : Inst))",
            "MAP(Basic,(bs : List[B_e]))", "(NIL : List[Value])", "LENGTH((t2s : List[Valtype]))",
          ]),
        ),
      ),
      term_asm([]),
    ]),
  )
  let p = call_pre("P", "vs0", "lc0")
  let bp = body_pre("P", "args", "zs")
  let post = body_post("Q")
  let body = "sl_total_g(G,fs,tabs,inst,\{post},\{bp},bs,\{post},[\{post}],b)"
  let vars = "∀ G : \{specs_ty}, \{term_mod}∀ j : Num, ∀ P : \{fprop}, ∀ Q : \{fprop}, ∀ vs0 : List[Value], ∀ lc0 : List[Value], ∀ t1s : List[Valtype], ∀ t2s : List[Valtype], ∀ ts : List[Valtype], ∀ bs : List[B_e], ∀ zs : List[Value], ∀ b : Num, "
  let body_pre_at = "keep((fs : List[Cl]),(tabs : List[(Tab_t,List[V_ref])]),(inst : Inst),lift(\{bp},(fr : \{hprop})),(s : Wstore),\{callee},NIL)"
  let spec = "G(sfunc_ind(inst,j),P,Q)"
  let _ = lemma(
    "sl_call_term",
    "\{vars}\{term_specs} && \{spec} && EL(sfunc_ind(inst,j),fs) == Func_native(inst,Tf(t1s,t2s),ts,bs) && n_zeros(ts) == SOME(zs) && (∀ args : List[Value], ∀ gs : List[Value], ∀ ms : Num, ∀ h : \{heap}, P(args,gs,ms,h) → LENGTH(args) == LENGTH(t1s)) && (∀ args : List[Value], \{body}) → sl_term(fs,tabs,inst,\{p},[Call(j)],4+b)",
    seq([
      term_intro(),
      term_rw([thm("sl_term")] + lists),
      term_intro(),
      @tactics.mp_tac(
        term_at(thm("sl_call_g"), [
          "(G : \{specs_ty})",
          "(fs : List[Cl])",
          "(tabs : List[(Tab_t,List[V_ref])])",
          "(inst : Inst)",
          sa_false,
          "(j : Num)",
          "(P : \{fprop})",
          "(Q : \{fprop})",
          "(vs0 : List[Value])",
          "(lc0 : List[Value])",
          "(NIL : List[\{sassn}])",
        ]),
      ),
      term_asm([]),
      @tactics.disch_tac,
      forward2_3(thm("sl_open_no_trap")),
      term_rw(lists),
      @tactics.disch_tac,
      @tactics.first_x_assum(th => {
        if head_name(@kernel.concl(th)) == "keep" {
          @tactics.mp_tac(th)
        } else {
          @tactics.no_tac
        }
      }),
      term_rw([thm("keep")] + lift_facts()),
      term_intro(),
      subst_only("vs"),
      @tactics.rule_assum_tac(
        @simp.rewrite_rule(ths([thm("gvals"), thm("globs_ok")])),
      ),
      rw_inst("f"),
      have(
        body_pre_at,
        seq([
          term_rw(
            [
              thm("keep"),
              thm("globs_ok"),
              thm("gvals"),
              @wasm.thm("f_inst"),
              @wasm.thm("f_locs"),
            ] +
            lift_facts(),
          ),
          term_asm([]),
          @tactics.exists_tac(tm("(j' : Num)")),
          term_asm([]),
        ]),
      ),
      @tactics.first_assum(th => {
        if head_name(@basics.strip_forall(@kernel.concl(th)).1) == "sl_total_g" {
          @tactics.assume_tac(@bool.spec(tm("(args : List[Value])"), th))
        } else {
          @tactics.no_tac
        }
      }),
      forward2_3(thm("sl_total_entry")),
      term_rw(lists),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.match_mp_tac(
        term_at(thm("bounded_call"), [
          "(s : Wstore)", "(f : Wframe)", "(vs0 : List[Value])", "(args : List[Value])",
          "(j : Num)", "(inst : Inst)", "(t1s : List[Valtype])", "(t2s : List[Valtype])",
          "(ts : List[Valtype])", "(bs : List[B_e])", "(zs : List[Value])", "(b : Num)",
        ]),
      ),
      term_asm([]),
      term_take(thm("star_some")),
      term_use(),
      @meson.asm_meson_tac(ths([])),
    ]),
    doc="Use a total body proof for the callee. The four extra steps cover Call, Invoke, label exit and frame exit. An explicit return can exit sooner.",
  )
}

///|
let term_loop = "APPEND(MAP(v_to_e,vs0),[Basic(Loop(Tbv(NONE),bs))])"

///|
let term_edge = "∀ s2 : Wstore, ∀ f2 : Wframe, ∀ hole : Lholed, reduce_trans((s,f,MAP(Basic,bs)),(s2,f2,lfill(hole,APPEND(MAP(v_to_e,NIL),[Basic(Br(lh_depth(hole)))]))))"

///|
/// Each iteration spends one reduction entering the loop, at most b in
/// the body, and at most one leaving or restarting the label. The caller's
/// stack below the loop never becomes part of the body.
fn prove_ranked_loop() -> Unit raise {
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let nil = "(NIL : List[Value])"
  let lists = [
    @lists.thm("LENGTH"),
    @lists.thm("MAP"),
    @lists.thm("APPEND"),
    @lists.thm("APPEND_NIL"),
  ]
  let loop_cases = @bool.gen_all(
    @simp.rewrite_rule(ths(lists + [thm("tb_tf_tbv"), thm("tbv_results")]))(
      term_at(thm("loop_p_cases"), [
        "(s : Wstore)", "(f : Wframe)", "(vs0 : List[Value])", nil, "Tbv(NONE)",
        "(bs : List[B_e])", "(NIL : List[Valtype])", "(NIL : List[Valtype])",
      ]),
    ),
  )
  let body = "bounded(b,(s,f,MAP(Basic,bs))) && no_trap_run((s,f,MAP(Basic,bs)))"
  let _ = lemma(
    "bounded_loop_step",
    "∀ b : Num, ∀ k : Num, ∀ bs : List[B_e], ∀ vs0 : List[Value], ∀ s : Wstore, ∀ f : Wframe, \{body} && (\{term_edge} → bounded(k,(s2,f2,\{term_loop}))) → bounded((b+2)+k,(s,f,\{term_loop}))",
    seq([
      term_intro(),
      term_rw([arith("∀ b : Num, ∀ k : Num, (b+2)+k == SUC(SUC(b+k))")]),
      @tactics.conv_tac(@simp.pure_once_rewrite_conv(ths([thm("bounded_suc")]))),
      term_intro(),
      term_take(loop_cases),
      subst_vars(),
      @tactics.match_mp_tac(thm("bounded_label")),
      term_asm([]),
      strip,
      @tactics.rule_assum_tac(
        @simp.rewrite_rule(
          ths([@lists.thm("LENGTH_EQ_NIL"), @wasm.thm("lfilled_eq")]),
        ),
      ),
      split_conjs(),
      subst_vars(),
      term_rw(lists),
      term_use(),
      @tactics.exists_tac(tm("(lh : Lholed)")),
      term_asm([]),
    ]),
  )
  let variant = "(Num,Wstore,Wframe) -> Bool"
  let dec = "∀ r : Num, ∀ s : Wstore, ∀ f : Wframe, r < n && ranked(r,s,f) → \{body} && (\{term_edge} → (∃ t : Num, t < r && ranked(t,s2,f2)))"
  let _ = lemma(
    "bounded_loop_rank",
    "∀ n : Num, ∀ ranked : \{variant}, ∀ b : Num, ∀ bs : List[B_e], ∀ vs0 : List[Value], ∀ r : Num, ∀ s : Wstore, ∀ f : Wframe, (\{dec}) && r < n && ranked(r,s,f) → bounded(n*(b+2),(s,f,\{term_loop}))",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        term_rw([@bool.conjunct1(@arith.thm("LT"))]),
        seq([
          term_intro(),
          @tactics.first_assum(th => {
            @tactics.mp_tac(
              term_at(th, ["(r : Num)", "(s : Wstore)", "(f : Wframe)"]),
            )
          }),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              term_asm([]),
              @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
            ]),
          ),
          term_rw([arith("∀ n : Num, ∀ b : Num, SUC(n)*b == b+n*b")]),
          @tactics.match_mp_tac(thm("bounded_loop_step")),
          term_asm([]),
          strip,
          @tactics.first_assum(th => {
            @tactics.first_assum(h => {
              @tactics.strip_assume_tac(@drule.match_mp(th)(h))
            })
          }),
          @tactics.first_assum(th => {
            @tactics.match_mp_tac(@bool.spec(tm("(ranked : \{variant})"), th))
          }),
          @tactics.exists_tac(tm("(t : Num)")),
          term_asm([]),
          term_split([
            seq([term_intro(), term_use(), term_asm([]), @int.asm_arith_tac]),
            @int.asm_arith_tac,
          ]),
        ]),
      ]),
    ),
  )
}

///|
/// The family ranked(r) freezes the rank. The head label smaller(r) may
/// present the strictly smaller rank in whatever form is most convenient
/// for sym_prove, including a disjunction or a hidden local.
fn prove_sl_loop_term() -> Unit raise {
  let family = "(Num) -> \{sassn}"
  let all = "∀ vs : List[Value], ∀ lc : List[Value], ∀ gs : List[Value], ∀ ms : Num, ∀ h : \{heap}, "
  let point = (p : String, n : String) => {
    "(\{all}\{p}(vs,lc,gs,ms,h) → (∃ t : Num, t < \{n} && ranked(t,NIL,lc,gs,ms,h)))"
  }
  let keep = "keep(fs,tabs,inst,lift(ranked(t),fr),s,f,NIL)"
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let _ = lemma(
    "keep_rank",
    "\{term_mod}∀ ranked : \{family}, ∀ n : Num, ∀ p : \{sassn}, \{term_fr}\{point("p","n")} && \{term_pre} → (∃ t : Num, t < n && \{keep})",
    seq([
      term_rw([thm("keep"), thm("lift"), thm("star")]),
      strip,
      @tactics.first_assum(th => {
        @tactics.first_assum(h => {
          @tactics.strip_assume_tac(@drule.match_mp(th)(h))
        })
      }),
      @tactics.exists_tac(tm("(t : Num)")),
      term_asm([]),
      @tactics.exists_tac(tm("(j : Num)")),
      term_asm([]),
      @meson.asm_meson_tac(ths([])),
    ]),
  )
  let env = env_vars()
  let total = "sl_total_g(G,fs,tabs,inst,rp,ranked(r),bs,q,CONS(smaller(r),ls),b)"
  let hyps = "(\{term_specs} && (∀ r : Num, r <= limit → \{total}) && (∀ r : Num, \{point("smaller(r)","r")}))"
  let vars = "\{env}∀ ranked : \{family}, ∀ smaller : \{family}, ∀ bs : List[B_e], ∀ q : \{sassn}, ∀ ls : List[\{sassn}], ∀ limit : Num, ∀ b : Num, "
  let s_inv = "(t : Num) => (u : Wstore) => (w : Wframe) => keep((fs : List[Cl]),(tabs : List[(Tab_t,List[V_ref])]),(inst : Inst),lift((ranked : \{family})(t),(fr : \{hprop})),u,w,NIL)"
  let run = term_at(thm("bounded_loop_rank"), [
    "(limit : Num)+1", s_inv, "(b : Num)", "(bs : List[B_e])", "(vs : List[Value])",
  ])
  let lists = [@lists.thm("MAP"), @lists.thm("APPEND")]
  let _ = lemma(
    "sl_loop_term",
    "\{vars}∀ p : \{sassn}, \{hyps} && \{point("p","(limit+1)")} → sl_term(fs,tabs,inst,p,[Loop(Tbv(NONE),bs)],(limit+1)*(b+2))",
    seq([
      term_intro(),
      term_rw([thm("sl_term")] + lists),
      term_intro(),
      forward2_3(thm("keep_rank")),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.mp_tac(run),
      beta_goal(),
      @tactics.disch_then(th => @tactics.match_mp_tac(th)),
      @tactics.exists_tac(tm("(t : Num)")),
      term_asm([]),
      term_intro(),
      have("(r : Num) <= (limit : Num)", @int.asm_arith_tac),
      @tactics.first_assum(th => {
        @tactics.first_assum(h => @tactics.assume_tac(@drule.match_mp(th)(h)))
      }),
      forward2_3(thm("sl_total_entry")),
      term_rw(lists),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      term_asm([]),
      @tactics.first_assum(th => {
        if head_name(@kernel.concl(th)) == "sl_total_g" {
          @tactics.assume_tac(
            @bool.conjunct1(@simp.rewrite_rule(ths([thm("sl_total_g")]))(th)),
          )
        } else {
          @tactics.no_tac
        }
      }),
      forward2_3(thm("sl_open_safe")),
      term_rw(lists),
      @tactics.disch_tac,
      strip,
      forward2(@simp.rewrite_rule(ths(lists))(thm("safer_back_edge"))),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.match_mp_tac(thm("keep_rank")),
      @tactics.exists_tac(tm("(smaller : \{family})((r : Num))")),
      @tactics.exists_tac(tm("(vs' : List[Value])")),
      term_asm([]),
      term_use(),
    ]),
    doc="Freeze the rank at entry to each iteration. The head label must recover the invariant at a strictly smaller rank. Each iteration pays for the body, entering the loop, and leaving or restarting its label.",
  )
}

///|
/// State-dependent versions for blocks and arms containing calls or
/// ranked loops. An untaken arm has no proof obligation.
fn prove_term_arms() -> Unit raise {
  let vars = "∀ vs0 : List[Value], ∀ lc0 : List[Value], ∀ R : \{rty}, "
  let pre = "st(vs0,lc0,R)"
  let lists = [
    @lists.thm("MAP"),
    @lists.thm("APPEND"),
    @lists.thm("APPEND_NIL"),
  ]
  let facts = [thm("keep_in_mod"), thm("abort_st_heap")] + lift_facts()
  let state = seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    term_rw(facts),
    @tactics.repeat_tac(@tactics.strip_tac),
    subst_only("vs"),
  ])
  let s = tm("(s : Wstore)")
  let f = tm("(f : Wframe)")
  let block = "[Basic(Block(Tbv((ot : Option[Valtype])),(bs : List[B_e])))]"
  let block_cases = step_cases_of(s, f, block)
  let _ = lemma(
    "sl_term_block",
    "\{env_vars()}\{vars}∀ bs : List[B_e], ∀ ot : Option[Valtype], ∀ q : \{sassn}, ∀ ls : List[\{sassn}], ∀ b : Num, \{term_specs} && sl_total_g(G,fs,tabs,inst,rp,st(NIL,lc0,R),bs,q,ls,b) → sl_term(fs,tabs,inst,\{pre},[Block(Tbv(ot),bs)],2+b)",
    seq([
      term_intro(),
      term_rw([thm("sl_term")]),
      state,
      have(
        "keep((fs : List[Cl]),(tabs : List[(Tab_t,List[V_ref])]),(inst : Inst),lift(st(NIL,(lc0 : List[Value]),(R : \{rty})),(fr : \{hprop})),(s : Wstore),(f : Wframe),NIL)",
        seq([
          term_asm(facts),
          @tactics.exists_tac(tm("(j : Num)")),
          term_asm([]),
        ]),
      ),
      forward2_3(thm("sl_total_entry")),
      term_rw(lists),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      term_rw([arith("∀ b : Num, 2+b == SUC(SUC(b))")]),
      @tactics.conv_tac(@simp.pure_once_rewrite_conv(ths([thm("bounded_suc")]))),
      term_intro(),
      term_take(@bool.gen_all(thm("prefix_block"))),
      @tactics.first_assum(th => {
        @tactics.mp_tac(@drule.match_mp(block_cases)(th))
      }),
      term_rw([thm("tb_tf_tbv"), @ind_types.injectivity("tf")] + lists),
      @tactics.repeat_tac(@tactics.strip_tac),
      subst_vars(),
      @tactics.match_mp_tac(thm("bounded_block_label")),
      term_asm([]),
    ]),
  )
  let if_cases = step_cases_of(
    s,
    f,
    "[Basic(EConstNum(ConstInt32((c : \{w32})))),Basic(If((tb : Tb),(bs1 : List[B_e]),(bs2 : List[B_e])))]",
  )
  let arm = (b : String) => {
    seq([
      @tactics.match_mp_tac(thm("bounded_mono")),
      @tactics.exists_tac(tm("2+(\{b} : Num)")),
      term_split([
        seq([
          term_rw([@arith.thm("MAX")]),
          @class.cond_cases_tac,
          @int.asm_arith_tac,
        ]),
        seq([
          @tactics.first_assum(th => {
            @tactics.first_assum(h => {
              @tactics.match_mp_tac(
                @simp.rewrite_rule(ths([thm("sl_term")] + lists + facts))(
                  @drule.match_mp(th)(h),
                ),
              )
            })
          }),
          @tactics.exists_tac(tm("(fr : \{hprop})")),
          term_asm([]),
          @tactics.exists_tac(tm("(j : Num)")),
          term_asm([]),
        ]),
      ]),
    ])
  }
  let _ = lemma(
    "sl_term_if",
    "\{term_mod}\{vars}∀ c : \{w32}, ∀ tb : Tb, ∀ bs1 : List[B_e], ∀ bs2 : List[B_e], ∀ b1 : Num, ∀ b2 : Num, (!(c == word(0)) → sl_term(fs,tabs,inst,\{pre},[Block(tb,bs1)],2+b1)) && (c == word(0) → sl_term(fs,tabs,inst,\{pre},[Block(tb,bs2)],2+b2)) → sl_term(fs,tabs,inst,st(APPEND(vs0,[V_num(ConstInt32(c))]),lc0,R),[If(tb,bs1,bs2)],3+MAX(b1,b2))",
    seq([
      term_intro(),
      term_rw([thm("sl_term")]),
      state,
      term_rw(
        [
          arith("∀ b : Num, 3+b == SUC(2+b)"),
          @lists.thm("MAP_APPEND"),
          @wasm.thm("v_to_e"),
          @equal.gsym(@lists.thm("APPEND_ASSOC")),
        ] +
        lists,
      ),
      @tactics.conv_tac(@simp.pure_once_rewrite_conv(ths([thm("bounded_suc")]))),
      term_intro(),
      term_take(@bool.gen_all(thm("prefix_if"))),
      @tactics.first_assum(th => @tactics.mp_tac(@drule.match_mp(if_cases)(th))),
      @tactics.conv_tac(@equal.top_depth_conv(@ind_types.unwind_conv)),
      @tactics.repeat_tac(@tactics.strip_tac),
      subst_only("es2"),
      subst_only("s2"),
      subst_only("f2"),
      @tactics.try_tac(subst_only("e")),
      @tactics.first(@list.List([solve(arm("b1")), arm("b2")])),
    ]),
  )
}

///|
fn invert_basic_step() -> @tactics.Tactic raise {
  let invert = (rel : String) => {
    @tactics.first_x_assum(th => {
      if head_name(@kernel.concl(th)) == rel {
        @tactics.strip_assume_tac(
          @equal.conv_rule(
            @equal.thenc(
              @simp.pure_once_rewrite_conv(ths([@wasm.thm(rel + "_cases")])),
              arity_conv,
            ),
            th,
          ),
        )
      } else {
        @tactics.no_tac
      }
    })
  }
  seq([
    forward2(thm("bound_basic_cases")),
    @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
    invert("reduce_base"),
    @tactics.try_tac(invert("reduce_simple")),
    subst_vars(),
    @tactics.try_tac(
      @tactics.first_assum(th => {
        @tactics.contr_tac(@simp.rewrite_rule(ths([]))(th))
      }),
    ),
    @tactics.try_tac(solve(seq([forward2(thm("no_trap")), term_rw([])]))),
  ])
}

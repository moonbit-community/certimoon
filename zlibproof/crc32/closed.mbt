///|
/// Specialize whole-store adequacy to the actual export. Every reachable
/// configuration is either the specified final result or can step again.
/// Combine that progress theorem with the independently derived bound.
fn prove_closed(
  funcs : Array[FunctionSpec],
  call_th : @kernel.Thm,
  name : String,
) -> Unit raise {
  let init = name == "init"
  let root = "crc32_" + name
  let spec = funcs[role(name).ordinal]
  let fr = abi_frame(init)
  let output = if init { written } else { "(buf : \{bs})" }
  let result = if init { init_result } else { update_result }
  let limits = if init { init_limits } else { update_limits+" && "+table_pre }
  let abi = spec.vars.map(v => "∀ \{typed(v)}, ").join("") +
    (if init { "" } else { "∀ buf : \{bs}, " }) + "∀ outside : \{heap}, "
  let framed = thm("crc_frame")
  let m2 = "EL((j : Num),s_mems((s2 : Wstore)))"
  let m0 = "EL((j : Num), s_mems((s : Wstore)))"
  let fp = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (gs == gvals((s : Wstore),(f : Wframe)) && ms == mem_length(\{m0})) && \{fr}(h)"
  let env = ["(fs : List[Cl])", "s_tabs((s : Wstore))", "(inst : Inst)"]
  let beta = @equal.try_conv(@equal.redepth_conv(@equal.beta_conv))
  let call_args = env +
    spec.vars.map(v => "(" + typed(v) + ")") +
    [fp, "(vs0 : List[Value])", "f_locs((f : Wframe))"]
  let call = @equal.conv_rule(beta, specialize(call_th, call_args))
  let a = @basics.strip_comb(@basics.dest_imp(@kernel.concl(call)).1).1.to_array()
  let args = values(spec.params)
  let stack = "APPEND((vs0 : List[Value]),\{args})"
  let adequate = @equal.conv_rule(
    beta,
    @bool.ispecl(
      @list.List(
        env.map(tm) +
        [a[3], a[4], a[5]] +
        [
          "(j : Num)", "(s : Wstore)", "(f : Wframe)", stack, "(s2 : Wstore)", "(f2 : Wframe)",
          "(es2 : List[Einstr])",
        ].map(tm),
      ),
      thm("sl_triple_m_adequate_whole"),
    ),
  )
  let mem_eq = (data : String) => {
    let mem = if init { init_mem(data, fr) } else { update_mem(fr) }
    let layout = if init {
      @tactics.match_accept_tac(thm("crc_init_layout"))
    } else {
      seq([@tactics.match_mp_tac(thm("crc_update_layout")), arw([])])
    }
    have(
      "∀ m : \{mem_type}, \{mem}(heap_of(m)) == \{image(init,data,"m")}",
      seq([gen(), layout]),
    )
  }
  let original = "(buf : \{bs})"
  let equal_bytes = "SND(\{m2}) == SND(\{m0})"
  let observation = if init {
    "(if \{short} { \{equal_bytes} } else { crc_table_ok(take(8192,\{written})) })"
  } else {
    equal_bytes
  }
  let regions = @basics.strip_comb(tm(image(init, original, m0))).1.to_array()[0]
  let same = seq([
    @tactics.match_mp_tac(thm("crc_same_bytes")),
    @tactics.exists_tac(regions),
    @tactics.exists_tac(tm("(outside : \{heap})")),
    arw([]),
  ])
  let observe = if init {
    @tactics.thenl(@class.asm_cases_tac(tm(short)),@list.List([
      seq([both([@kernel.assume_rule(tm(short))]),arw([]),same]),
      seq([@tactics.mp_tac(at("crc_written_ok",[original])),arw([])]),
    ]))
  } else { same }
  let pre = seq([
    @tactics.exists_tac(tm(args)),
    @simp.rewrite_tac(ths([framed, @class.thm("ETA_AX")])),
    @simp.asm_rewrite_tac(ths([])),
  ])
  let store_rule = at(root+"_store", [
    "(fs : List[Cl])", "(inst : Inst)", "(s : Wstore)", "(f : Wframe)", stack,
    "(s2 : Wstore)", "(f2 : Wframe)", "(es2 : List[Einstr])",
  ])
  let store_effect = seq([
    @tactics.match_mp_tac(store_rule),
    @tactics.repeat_tac(@tactics.conj_tac),
    @tactics.first_assum(th => @tactics.accept_tac(th)),
  ])
  let done = seq([
    @tactics.rule_assum_tac(
      @simp.rewrite_rule(ths([framed, @class.thm("ETA_AX")])),
    ),
    @logic.split_conjs(),
    @tactics.disj1_tac,
    mem_eq(output),
    take_star(),
    arw([]),
    @tactics.disch_tac,
    arw([]),
    @tactics.thenl(@tactics.conj_tac, @list.List([observe,store_effect])),
  ])
  let step = seq([
    @tactics.disj2_tac,
    @tactics.exists_tac(tm("(s3 : Wstore)")),
    @tactics.exists_tac(tm("(f3 : Wframe)")),
    @tactics.exists_tac(tm("(es3 : List[Einstr])")),
    @tactics.first_assum(th => @tactics.accept_tac(th)),
  ])
  let initial = "∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num, \{abi}∀ vs0 : List[Value], "
  let vars = initial +
    "∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr], "
  let store = "s_funcs(s) == fs && f_inst(f) == inst && smem_ind(inst) == SOME(j) && j < LENGTH(s_mems(s)) && globs_ok(s,f)"
  let start = "(s,f,APPEND(MAP(v_to_e,\{stack}),[Basic(Call(\{role(name).index}))]))"
  let stop = "es2 == MAP(v_to_e,APPEND(vs0,[\{i32(result)}])) && s_funcs(s2) == fs && s_tabs(s2) == s_tabs(s) && f_inst(f2) == inst && f_locs(f2) == f_locs(f) && j < LENGTH(s_mems(s2)) && globs_ok(s2,f2) && gvals(s2,f2) == gvals(s,f) && mem_length(EL(j,s_mems(s2))) == mem_length(\{m0}) && \{image(init,output,m2)} && (\{observation}) && \{effect_statement(name)}"
  let more = "∃ s3 : Wstore, ∃ f3 : Wframe, ∃ es3 : List[Einstr], reduce(s2,f2,es2,s3,f3,es3)"
  let assumptions = "\{natives(funcs)} && \{store} && (\{limits}) && \{image(init,original,m0)}"
  let closed = lemma(
    root + "_closed",
    "\{vars}\{assumptions} && reduce_trans(\{start},(s2,f2,es2)) → (\{stop}) || (\{more})",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      mem_eq(original),
      @tactics.mp_tac(call),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@simp.asm_rewrite_tac(ths([])), @tactics.disch_tac]),
      ),
      @tactics.mp_tac(adequate),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.first(
              @list.List([
                solve(@simp.asm_rewrite_tac(ths([@lists.thm("MAP")]))),
                solve(pre),
              ]),
            ),
          ]),
          @tactics.thenl(
            @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
            @list.List([done, step]),
          ),
        ]),
      ),
    ]),
    kind="theorem",
    doc="Every reachable state can step or has the specified result and exact whole memory.",
  )
  let budget_name = root+"_step_bound"
  let budget = if init {
    def(budget_name,"\{budget_name} == 72836",
      doc="All calls, the guard, 256 bitwise entries and seven rows of 256 recurrences.")
    tm(budget_name)
  } else {
    def(budget_name,"\{budget_name}(len) == 39386+116*len",
      doc="Both loops decrease the unread byte count. Charge at most len+1 iterations of each, including the exit tests.")
    tm("\{budget_name}(val((n : Word[32])))")
  }
  let call_bound = @equal.conv_rule(beta,specialize(thm(root+"_call_term"),call_args))
  let cost = @kernel.rand(@basics.dest_imp(@kernel.concl(call_bound)).1)
  let normalized = @tactics.prove(@basics.mk_eq(cost,budget),
    seq([rw([thm(budget_name)]),@int.arith_tac]))
  let call_bound = @simp.pure_rewrite_rule(ths([normalized]))(call_bound)
  let term = @basics.strip_comb(@basics.dest_imp(@kernel.concl(call_bound)).1).1.to_array()
  let b = @logic.show(term[5])
  let initial_args = ["(j : Num)", "(s : Wstore)", "(f : Wframe)", stack]
  let whole = @equal.conv_rule(
    beta,
    @bool.ispecl(@list.List(term + initial_args.map(tm)), thm("sl_term_whole")),
  )
  let bound = lemma(
    root+"_bound",
    "\{initial}\{assumptions} → bounded(\{b},\{start})",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      mem_eq(original),
      @tactics.mp_tac(call_bound),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@simp.asm_rewrite_tac(ths([])), @tactics.disch_tac]),
      ),
      @tactics.match_mp_tac(
        @simp.pure_rewrite_rule(ths([@lists.thm("MAP")]))(whole),
      ),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([solve(@simp.asm_rewrite_tac(ths([]))), solve(pre)]),
      ),
    ]),
  )
  let ok = "(s2 : Wstore) => (f2 : Wframe) => (es2 : List[Einstr]) => \{stop}"
  let start_tm = @kernel.rand(
    @basics.dest_imp(@kernel.concl(@bool.spec_all(bound))).1,
  )
  let progress = @equal.conv_rule(
    beta,
    @bool.ispecl(
      @list.List([term[5], start_tm, tm(ok)]),
      thm("bounded_progress"),
    ),
  )
  let ends = "∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr], "
  let reached = "reduce_trans(\{start},(s2,f2,es2))"
  let _ = lemma(
    root+"_total",
    "\{initial}\{assumptions} → bounded(\{b},\{start}) && (∀ k : Num, ∀ out : (Wstore,Wframe,List[Einstr]), run_k(\{start},k,out) → k <= \{b}) && (∃ s2 : Wstore, ∃ f2 : Wframe, ∃ es2 : List[Einstr], \{reached} && (\{stop})) && (\{ends}\{reached} && irreducible((s2,f2,es2)) → (\{stop}))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_tac,
      @tactics.thenl(@tactics.conj_tac,@list.List([
        seq([@tactics.match_mp_tac(@bool.spec_all(bound)),@tactics.first_assum(th => @tactics.accept_tac(th))]),
        @tactics.match_mp_tac(progress),
      ])),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            @tactics.match_mp_tac(@bool.spec_all(bound)),
            @tactics.first_assum(th => @tactics.accept_tac(th)),
          ]),
          seq([
            @tactics.repeat_tac(@tactics.gen_tac),
            @tactics.disch_tac,
            @tactics.match_mp_tac(@bool.spec_all(closed)),
            @logic.split_conjs(),
            @simp.asm_rewrite_tac(ths([])),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
    doc=if init {
      "The exported initializer terminates for every dirty table. A short table returns -4 with all bytes unchanged. Success writes exactly the 8192-byte table prefix, preserving the suffix, header and outside heap."
    } else {
      "For every public seed and valid slice, the exported update terminates with the reflected IEEE result. The complete Wasm store is identical at every reachable state, including the final result."
    },
  )
}

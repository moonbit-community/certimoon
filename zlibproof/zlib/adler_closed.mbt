///|
/// Specialize whole-store adequacy to the actual export. Every reachable
/// configuration is either the specified final result or can step again.
/// Combine that progress theorem with the independently derived bound.
fn prove_adler_closed(
  funcs : Array[FunctionSpec],
  call_th : @kernel.Thm,
) -> Unit raise {
  let root = "adler32_update"
  let src = as_word("src")
  let off = as_word("off")
  let n = as_word("n")
  let start_at = "val(\{src})+val(\{off})"
  let dst = "word_add(\{src},\{off})"
  let xs = "(input : \{bs})"
  let mid = "take(val(\{n}),drop(val(\{off}),\{xs}))"
  let sides = "star(pts(val(\{src}),take(val(\{off}),\{xs})),pts(\{start_at}+val(\{n}),drop(val(\{n}),drop(val(\{off}),\{xs}))))"
  let fr = "star(\{sides},zoutside((outside : \{heap})))"
  let result = "word(adler32_seed_update(val((adler : Word[32])),\{mid}))"
  let limits = "LENGTH(input) < 2147483648 && val(src)+LENGTH(input) <= 4294967296 && val(off)+val(n) <= LENGTH(input)"
  let abi = "∀ adler : Word[32], ∀ src : Word[32], ∀ off : Word[32], ∀ n : Word[32], ∀ input : \{bs}, ∀ outside : \{heap}, "
  let framed = thm("star_pure_r")
  let m0 = "EL((j : Num), s_mems((s : Wstore)))"
  let fp = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (gs == gvals((s : Wstore),(f : Wframe)) && ms == mem_length(\{m0})) && \{fr}(h)"
  let env = ["(fs : List[Cl])", "s_tabs((s : Wstore))", "(inst : Inst)"]
  let beta = @equal.try_conv(@equal.redepth_conv(@equal.beta_conv))
  let call_args = env +
    [as_word("adler"),src,off,dst,mid,"val(\{n})","true"] +
    [fp, "(vs0 : List[Value])", "f_locs((f : Wframe))"]
  let call = @equal.conv_rule(beta, specialize(call_th, call_args))
  let a = @basics.strip_comb(@basics.dest_imp(@kernel.concl(call)).1).1.to_array()
  let args = values(["adler","src","off","n"])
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
  let mem = "star(pts(val(\{src}),\{xs}),zoutside((outside : \{heap})),heap_of(\{m0}))"
  let ready = seq([
    @inflateproof.get_fact("bulk_slice_length",[xs,"val(\{off})","val(\{n})"]),
    have("val(\{dst}) + LENGTH(\{mid}) <= 4294967296 && pts(val(\{dst}),\{mid}) == pts(\{start_at},\{mid})",
      @tactics.thenl(@class.asm_cases_tac(tm("\{start_at} < 4294967296")),@list.List([
        seq([asimp([thm("val_add_nowrap")]),@int.asm_arith_tac]),
        seq([
          have("\{mid} == NIL",seq([rw([@equal.gsym(@lists.thm("LENGTH_EQ_NIL"))]),@int.asm_arith_tac])),
          arw([thm("pts_nil"),@lists.thm("LENGTH")]),@tactics.mp_tac(at("zempty_address",[dst])),@int.asm_arith_tac,
        ]),
      ]))),
    @logic.split_conjs(),
    @tactics.mp_tac(at("bulk_focus",["val(\{src})",xs,"val(\{off})","val(\{n})"])),
    arw([]),@tactics.disch_then(t=>@tactics.rule_assum_tac(@simp.rewrite_rule(ths([t,thm("star_assoc")])))),
  ])
  let pre = seq([
    @tactics.exists_tac(tm(args)),
    rw([framed,@class.thm("ETA_AX")]),
    arw([@words.thm("WORD_VAL"),thm("star_assoc")]),
    @int.asm_arith_tac,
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
    arw([]),
    store_effect,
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
  let start = "(s,f,APPEND(MAP(v_to_e,\{stack}),[Basic(Call(\{role(root).index}))]))"
  let stop = "es2 == MAP(v_to_e,APPEND(vs0,[\{i32(result)}])) && f_inst(f2) == inst && f_locs(f2) == f_locs(f) && s2 == s"
  let more = "∃ s3 : Wstore, ∃ f3 : Wframe, ∃ es3 : List[Einstr], reduce(s2,f2,es2,s3,f3,es3)"
  let assumptions = "\{natives(funcs)} && \{store} && (\{limits}) && \{mem}"
  let closed = lemma(
    root + "_closed",
    "\{vars}\{assumptions} && reduce_trans(\{start},(s2,f2,es2)) → (\{stop}) || (\{more})",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      ready,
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
  let call_bound = @equal.conv_rule(beta,specialize(thm("zlib_"+root+"_call_term"),call_args))
  let cost = @kernel.rand(@basics.dest_imp(@kernel.concl(call_bound)).1)
  let body = @basics.subst(@list.List([(tm("(len : Num)"),tm("val(\{n})"))]),cost)
  def(budget_name,"\{budget_name}((len : Num)) == \{@logic.show(body)}",
    doc="Linear in slice length. Each outer back edge consumes input, with at most 173 SIMD rows and 5552 scalar iterations per chunk.")
  let budget = tm("\{budget_name}(val(\{n}))")
  let normalized = @tactics.prove(@basics.mk_eq(cost,budget),rw([thm(budget_name)]))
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
      ready,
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
    doc="For every seed and in-bounds slice the extracted SIMD update terminates with the normalized Adler result. The complete Wasm store is unchanged.",
  )
}

///|
priv struct Closure {
  args : Array[String]
  statement : String
  stop : String
  layout : String
  result : @kernel.Thm
}

///|
/// First derive whole-memory progress and termination parametrically in
/// the call budget. The linker supplies both call premises below.
fn adequacy(funcs : Array[FunctionSpec],f : FunctionSpec) -> Closure raise {
  let fast = f.native_name()!=f.name
  let standard = f.name.has_prefix("std_")
  let kind = format(f.native_name())
  let mem = "EL((j : Num),s_mems((s : Wstore)))"
  let fp = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (gs == gvals((s : Wstore),(f : Wframe)) && ms == mem_length(\{mem})) && \{outside}(h)"
  let env = ["(fs : List[Cl])","s_tabs((s : Wstore))",inst]
  let locs = "f_locs((f : Wframe))"
  let base = "(vs0 : List[Value])"
  let args = env+f.vars.map(v=>"(\{typed(v)})")+[fp,base,locs]
  let call = "([Call(\{f.index})] : List[B_e])"
  let pre = @logic.call_pre("(\{f.pre})",base,locs).replace_all(old="(fp : \{rty})",new="(\{fp})")
  let post = @logic.call_post("(\{f.post})",base,locs).replace_all(old="(fp : \{rty})",new="(\{fp})")
  let a = env+[pre,call]
  let b = "(budget : Num)"
  let stack = "APPEND(\{base},\{values(f.params.map(as_word))})"
  let start = "((s : Wstore),(f : Wframe),APPEND(MAP(v_to_e,\{stack}),[Basic(Call(\{f.index}))]))"
  let init = ["(j : Num)", "(s : Wstore)", "(f : Wframe)", stack]
  let final_vars = ["(s2 : Wstore)","(f2 : Wframe)","(es2 : List[Einstr])"]
  let beta = beta()
  let apply = (name : String,xs : Array[String]) => @equal.conv_rule(beta,specialize(thm(name),xs))
  let whole = apply("sl_term_whole",a+[b]+init)
  let adequate = apply("sl_triple_m_adequate_whole",a+[post]+init+final_vars)
  let store = "s_funcs(s) == fs && f_inst(f) == inst && smem_ind(inst) == SOME(j) && j < LENGTH(s_mems(s)) && globs_ok(s,f)"
  let before = if standard {std_image(nil,dirty,fast_tape0,fast_heads0,std_links0,std_scratch0,mem)} else if fast {fast_image(nil,dirty,fast_tape0,fast_heads0,mem)} else {image(nil,dirty,mem)}
  let valid = if standard {kind.std_valid()} else if fast {kind.fast_valid()} else {kind.valid}
  let layout = "(\{valid}) && \{before}"
  let precond = "\{natives(funcs)} && \{store} && \{layout}"
  let res = kind.result
  let view = kind.memory("EL(j,s_mems(s2))")
  let outcome = kind.guarantee()
  let stop = if fast {active_terminal(kind,mem,standard)} else {"es2 == MAP(v_to_e,APPEND(\{base},[\{i32(res)}])) && s_funcs(s2) == (fs : List[Cl]) && s_tabs(s2) == s_tabs(s) && f_inst(f2) == \{inst} && f_locs(f2) == \{locs} && j < LENGTH(s_mems(s2)) && globs_ok(s2,f2) && gvals(s2,f2) == gvals(s,f) && mem_length(EL(j,s_mems(s2))) == mem_length(\{mem}) && (\{view}) && \{outcome}"}
  let ok = "(s2 : Wstore) => (f2 : Wframe) => (es2 : List[Einstr]) => \{stop}"
  let progress = apply("bounded_progress",[b,start,ok])
  let initial = "∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num, "+
    f.vars.map(v=>"∀ \{typed(v)}, ").join("")+"∀ outside : \{heap}, ∀ vs0 : List[Value], "
  let ends = "∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr], "
  let reached = "reduce_trans(\{start},(s2,f2,es2))"
  let total = "\{precond} → (∀ k : Num, ∀ out : (Wstore,Wframe,List[Einstr]), run_k(\{start},k,out) → k <= \{b}) && (∃ s2 : Wstore, ∃ f2 : Wframe, ∃ es2 : List[Einstr], \{reached} && (\{stop})) && (\{ends}\{reached} && irreducible((s2,f2,es2)) → (\{stop}))"
  let premises = "sl_triple_m(\{a.join(",")},\{post},NIL) && sl_term(\{a.join(",")},\{b})"
  let frame_rules = [thm(if standard {"enc_frame_std"} else if fast {"enc_frame_fast"} else {"enc_frame"}),@class.thm("ETA_AX")]
  let entry = if fast {
    seq([exs([values(f.params.map(as_word))]),rw(frame_rules),@tactics.first_x_assum(t=>if @logic.head_name(@kernel.concl(t))=="region_image" {@tactics.mp_tac(t)} else {@tactics.no_tac}),asimp([thm(if standard {"enc_std_layout"} else {"enc_fast_layout"})])])
  } else {seq([exs([values(f.params.map(as_word))]),rw(frame_rules),@tactics.rule_assum_tac(@simp.pure_rewrite_rule(ths([thm("enc_layout")]))),arw([])])}
  let start_ok = seq([@tactics.repeat_tac(@tactics.conj_tac),@tactics.first(@list.List([
    solve(arw([@lists.thm("MAP")])),solve(entry),@logic.show_goal("entry")]))])
  let step = seq([@tactics.disj2_tac,exs(["(s3 : Wstore)","(f3 : Wframe)","(es3 : List[Einstr])"]),
    @tactics.first_assum(t=>@tactics.accept_tac(t))])
  let done = if fast {active_done(kind,frame_rules,standard)} else {
  let guarantee = @bool.gen_all(@bool.eqt_intro(@bool.spec_all(thm("enc_"+f.name+"_guarantee"))))
  let v = "(m : \{mem_type})"
  let ret = lemma("enc_"+f.name+"_return",
    f.vars.map(x=>"∀ \{typed(x)}, ").join("")+"∀ outside : \{heap}, ∀ m : \{mem_type}, "+
    "\{kind.memory(v)} == \{kind.post.replace_all(old=frame,new=outside)}(heap_of(m))",
    seq([gen(),@class.bool_cases_tac(tm(kind.enabled)),rw([thm("enc_layout")])]))
  seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths(frame_rules))),@logic.split_conjs(),
    @tactics.disj1_tac,@tactics.conv_tac(@simp.pure_once_rewrite_conv(ths([guarantee,ret]))),arw([])])}
  let result = @tactics.prove(tm(initial+"∀ budget : Num, (\{premises}) → \{total}"),
    seq([gen(),@logic.beta_goal(),@simp.pure_rewrite_tac(ths([])),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),@tactics.match_mp_tac(progress),
      @tactics.thenl(@tactics.conj_tac,@list.List([
        seq([@tactics.match_mp_tac(@simp.pure_rewrite_rule(ths([@lists.thm("MAP")]))(whole)),start_ok]),
        seq([strip(),@tactics.mp_tac(adequate),@tactics.thenl(@tactics.ants_tac,@list.List([
          start_ok,seq([@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),@tactics.first(@list.List([solve(step),done]))]),
        ]))]),
      ])),@logic.show_goal("encoder adequacy")]))
  {args,statement:initial+total,result,stop,layout}
}

///|
/// One Wasm memory.copy instruction has a conservative 32-bit worst-case
/// cost in the core logic. Each nonfinal iteration consumes 32 KiB.
/// Both checksum scans and the number of iterations are bounded linearly.
fn close_export(f : FunctionSpec,proof : Closure,call : @kernel.Thm) -> Unit raise {
  let fast = f.native_name()!=f.name
  let root = format(f.native_name()).entry
  let name = root+"_step_bound"
  let preset = f.native_name() == "zlib"
  let vars = if preset { "(n : Num),(d : Num)" } else {"(n : Num)"}
  let extra = if preset { " + 200000*(d+1)" } else {""}
  if !fast {def(name,"\{name}(\{vars}) == 2000000000000*(n+1)\{extra}",
    doc="A linear reduction budget, including all calls and the core Wasm memory.copy bound.")}
  let size = if preset {"\{name}(\{source_len},\{table_len})"} else {"\{name}(\{source_len})"}
  let budget = tm(size)
  let apply = (t : @kernel.Thm)=>@equal.conv_rule(beta(),specialize(t,proof.args))
  let bound = apply(thm(f.scope+"_"+f.name+"_call_term"))
  let args = @basics.strip_comb(@basics.dest_imp(@kernel.concl(bound)).1).1.to_array()
  let mono = @bool.ispecl(@list.List(args+[budget]),thm("enc_term_mono"))
  let le = @tactics.prove(@basics.dest_imp(@kernel.concl(mono)).0,
    seq([rw([thm(name)]),
      have("val((word(\{source_len}) : Word[32])) <= \{source_len}",
        seq([@tactics.match_mp_tac(@words.thm("VAL_WORD_LE")),@int.arith_tac])),
      @int.asm_arith_tac]))
  let term = @bool.mp(@bool.mp(mono,le),@bool.undisch(bound))
  let rule = @kernel.inst_rule(@list.List([(budget,tm("(budget : Num)"))]),@bool.spec_all(proof.result))
  let triple = apply(call)
  let native = @basics.dest_imp(@kernel.concl(triple)).0
  let closed = @bool.mp(@equal.conv_rule(beta(),rule),@bool.conj(@bool.undisch(triple),term))
  let ready = @basics.dest_imp(@kernel.concl(closed)).0
  let terminal = @bool.mp(closed,@kernel.assume_rule(ready))
  let claim = proof.statement.replace_all(old="(budget : Num)",new=size)
  let standard = f.scope=="dyn"
  let _ = lemma(root+(if standard {"_standard_total"} else if fast {"_active_total"} else {"_store_total"}),
    claim,
    seq([gen(),@tactics.disch_tac,@tactics.match_mp_tac(@bool.disch(native,terminal)),@logic.split_conjs(),arw([])]),
    kind="theorem",
    doc=if standard {"Standard validates each candidate before emission. Its dynamic and fallback paths share the release bound and preserve the outside heap."} else if fast {"The active Fast export preserves the outside heap, fits at the stored bound and inverts for any suffix."} else {"The Store export and early rejections preserve the outside heap. Every Store success inverts for any suffix."})
}

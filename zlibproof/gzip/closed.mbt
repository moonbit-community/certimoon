// The outside heap includes every gap, any unused workspace suffix and,
// on either short-buffer path, the entire workspace.

///|
let outside = "zoutside((outside : \{heap}))"

///|
fn placement() -> Unit raise {
  let pure = "(h1 : \{heap}) => (c : Bool) && (fr : \{hprop})(h1)"
  let vars = ["a","b","d","e","u","v"].map(v=>"\{v} : \{hprop}")
  let view = (tail : String) => stars(vars.map(v=>"(\{v})"),tail)
  let _ = lemma("gzip_frame",
    vars.map(v=>"∀ \{v}, ").join("")+"∀ c : Bool, ∀ fr : \{hprop}, ∀ h : \{heap}, "+
    "\{view(pure)}(h) == (c && \{view("fr")}(h))",
    seq([gen(),rw([@equal.gsym(thm("star_assoc")),thm("star_pure_r"),@class.thm("ETA_AX")])]))
  let m = "(m : \{mem_type})"
  let ps = public_vars.map(v=>"(\{typed(v)})").join(",")
  let tail = "(outside : \{heap}),\{m}"
  def("gzip_placed","gzip_placed(\{ps},\{tail}) == \{image(remaining,remaining,before_work,outside)}(heap_of(m))",
    doc="The four disjoint byte regions, distinct length headers and exact outside heap in any address order. Scratch words are arbitrary.")
  let post = initial(range_post.replace_all(old=frame,new=outside))
  def("gzip_member_return","gzip_member_return(\{ps},\{tail}) == (\{initial(active_fits)} && \{post}(heap_of(m)))",
    doc="The output prefix and its unchanged suffix, source, table and outside heap. Complete trailers publish consumed, CRC, ISIZE and the payload offset even on a checksum error.")
  let qs = concat_vars[:6].to_owned()+["t","tab"]
  def("gzip_concat_return","gzip_concat_return(\{qs.map(v=>"(\{typed(v)})").join(",")},\{tail}) == \{last_member(outside)}(heap_of(m))",
    doc="The last member starts after the committed output prefix. Its remaining source, capacity and cumulative output are related to the public concatenation specification by gpath.")
}

///|
priv struct Closure {
  args : Array[String]
  statement : String
  result : @kernel.Thm
}

///|
/// First derive whole-memory progress and termination parametrically in
/// the call budget. The linker supplies both call premises below.
fn adequacy(funcs : Array[FunctionSpec],f : FunctionSpec) -> Closure raise {
  let many = f.name == "inflate"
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
  let beta = @inflateproof.beta()
  let apply = (name : String,xs : Array[String]) => @equal.conv_rule(beta,specialize(thm(name),xs))
  let whole = apply("sl_term_whole",a+[b]+init)
  let adequate = apply("sl_triple_m_adequate_whole",a+[post]+init+final_vars)
  let store = "s_funcs(s) == fs && f_inst(f) == inst && smem_ind(inst) == SOME(j) && j < LENGTH(s_mems(s)) && globs_ok(s,f)"
  let bound = if many {concat_req} else {constraints(remaining)}
  let abi = f.vars.join(",")
  let before = "gzip_placed(\{abi},outside,\{mem})"
  let precond = "\{@inflateproof.natives(funcs)} && \{store} && (\{bound}) && \{before}"
  let res = if many {total_status} else {first_status}
  let image = if many { "gzip_concat_return(src,dst,work,nw,input,dict,t,tab" } else { "gzip_member_return(\{abi}" }
  let stop = "es2 == MAP(v_to_e,APPEND(\{base},[\{i32(res)}])) && s_funcs(s2) == (fs : List[Cl]) && s_tabs(s2) == s_tabs(s) && f_inst(f2) == \{inst} && f_locs(f2) == \{locs} && j < LENGTH(s_mems(s2)) && globs_ok(s2,f2) && gvals(s2,f2) == gvals(s,f) && mem_length(EL(j,s_mems(s2))) == mem_length(\{mem}) && \{image},(outside : \{heap}),EL(j,s_mems(s2)))"
  let ok = "(s2 : Wstore) => (f2 : Wframe) => (es2 : List[Einstr]) => \{stop}"
  let progress = apply("bounded_progress",[b,start,ok])
  let initial = "∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num, "+
    f.vars.map(v=>"∀ \{typed(v)}, ").join("")+"∀ outside : \{heap}, ∀ vs0 : List[Value], "
  let ends = "∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr], "
  let reached = "reduce_trans(\{start},(s2,f2,es2))"
  let total = "\{precond} → (∀ k : Num, ∀ out : (Wstore,Wframe,List[Einstr]), run_k(\{start},k,out) → k <= \{b}) && (∃ s2 : Wstore, ∃ f2 : Wframe, ∃ es2 : List[Einstr], \{reached} && (\{stop})) && (\{ends}\{reached} && irreducible((s2,f2,es2)) → (\{stop}))"
  let premises = "sl_triple_m(\{a.join(",")},\{post},NIL) && sl_term(\{a.join(",")},\{b})"
  let frame_rules = [thm("gzip_frame"),@class.thm("ETA_AX")]
  let entry = seq([exs([values(f.params.map(as_word))]),rw(frame_rules),arw([])])
  let start_ok = seq([@tactics.repeat_tac(@tactics.conj_tac),@tactics.first(@list.List([
    solve(arw([@lists.thm("MAP")])),solve(entry),@logic.show_goal("entry")]))])
  let step = seq([@tactics.disj2_tac,exs(["(s3 : Wstore)","(f3 : Wframe)","(es3 : List[Einstr])"]),
    @tactics.first_assum(t=>@tactics.accept_tac(t))])
  let done = seq([@tactics.rule_assum_tac(@simp.rewrite_rule(ths(frame_rules))),@logic.split_conjs(),
    @tactics.disj1_tac,arw([thm(if many {"gzip_concat_return"} else {"gzip_member_return"})])]+
    (if many { [exs(normal_fields),@tactics.undisch_then(tm(path),t=>@tactics.mp_tac(t)),
      @tactics.undisch_then(tm(active_fits),t=>@tactics.mp_tac(t)),take_star(),arw([]),strip(),arw([]),@tactics.first_assum(@tactics.match_mp_tac),arw([])] } else { [] }))
  let result = @tactics.prove(tm(initial+"∀ budget : Num, (\{premises}) → \{total}"),
    seq([gen(),@logic.beta_goal(),@simp.pure_rewrite_tac(ths([thm("gzip_placed")])),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      @tactics.disch_then(t=>@tactics.strip_assume_tac(t)),@tactics.match_mp_tac(progress),
      @tactics.thenl(@tactics.conj_tac,@list.List([
        seq([@tactics.match_mp_tac(@simp.pure_rewrite_rule(ths([@lists.thm("MAP")]))(whole)),start_ok]),
        seq([strip(),@tactics.mp_tac(adequate),@tactics.thenl(@tactics.ants_tac,@list.List([
          start_ok,seq([@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),@tactics.first(@list.List([solve(step),done]))]),
        ]))]),
      ])),@logic.show_goal("gzip adequacy")]))
  {args,statement:initial+total,result}
}

///|
/// Use the very same native equations for safety and the numeric bound.
/// The only free size in either concrete budget is the source length.
fn close_export(f : FunctionSpec,proof : Closure,call : @kernel.Thm) -> Unit raise {
  let root = "gzip_"+f.name
  let name = root+"_step_bound"
  let apply = (t : @kernel.Thm)=>@equal.conv_rule(@inflateproof.beta(),specialize(t,proof.args))
  let bound = apply(thm(root+"_call_term"))
  let cost = @kernel.rand(@basics.dest_imp(@kernel.concl(bound)).1)
  let formula = @basics.subst(@list.List([(tm("(n : Num)"),tm(source_len))]),cost)
  def(name,"\{name}((n : Num)) == \{@logic.show(formula)}",
    doc="A concrete reduction budget derived from the extracted instructions. The raw decoder charges at most one command per input bit plus the final attempt.")
  let size = "\{name}(\{source_len})"
  let budget = tm(size)
  let same = @tactics.prove(@basics.mk_eq(cost,budget),rw([thm(name)]))
  let term = @simp.pure_rewrite_rule(ths([same]))(bound)
  let rule = @kernel.inst_rule(@list.List([(budget,tm("(budget : Num)"))]),@bool.spec_all(proof.result))
  let triple = apply(call)
  let native = @basics.dest_imp(@kernel.concl(triple)).0
  let closed = @bool.mp(@equal.conv_rule(@inflateproof.beta(),rule),
    @bool.conj(@bool.undisch(triple),@bool.undisch(term)))
  let ready = @basics.dest_imp(@kernel.concl(closed)).0
  let terminal = @bool.mp(closed,@kernel.assume_rule(ready))
  let _ = lemma(root+"_total",proof.statement.replace_all(old="(budget : Num)",new=size),
    seq([gen(),@tactics.disch_tac,
      @tactics.match_mp_tac(@bool.disch(native,terminal)),
      @logic.split_conjs(),arw([])]),
    kind="theorem",
    doc="Every execution has a finite step bound and a final state. Every irreducible state reports the specified gzip result and preserves the outside heap. A short work buffer or CRC table returns -4 without writing.")
}

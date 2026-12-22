// The separation logic observes all memory bytes and the globals visible
// through the caller's instance. A separate induction over Wasm reduction
// tracks the underlying store itself, including the memory's limits.
// w selects the initializer's closure (writes permitted) or the read-only
// update closure. A call can enter only a native function of that closure.

///|
/// Record the kernel-generated rules, induction and cases of each relation.
#callsite(autofill(loc))
fn forbidden(name : String, ty : String, rules : Array[String], loc~ : SourceLoc) -> Unit raise {
  let clauses = rules.map(r => {
    let (vars, body) = @basics.strip_abs(tm("(\{name} : (\{ty}) -> Bool) => (\{r})"))
    let free = @kernel.frees(body).filter(v => !vars.iter().any(x => x == v))
    @bool.list_mk_forall(free, body)
  })
  let (intro,ind,cases) = @ind_defs.new_inductive_definition(@bool.list_mk_conj(@list.List(clauses)))
  @logic.record(name+"_rules",intro,kind="definition",loc~)
  @logic.record(name+"_induct",ind,loc~)
  @logic.record(name+"_cases",cases,loc~)
}

///|
/// Unfold one constructor at a time, leaving variables and unknown lists
/// alone. In particular the proof never needs to unroll any Wasm loop.
fn effect_conv() -> @equal.Conv raise {
  let facts = []
  for ty in ["b_e","einstr","option"] {
    let d = @ind_types.distinctness(ty)
    facts.push(d)
    facts.push(@equal.gsym(d))
    facts.push(@ind_types.injectivity(ty))
  }
  let compare = @simp.rewrite_conv(ths(facts))
  let unwind = @equal.try_conv(@equal.top_depth_conv(@ind_types.unwind_conv))
  let step = (t : @kernel.Term) => {
    let (head, xs) = @basics.strip_comb(t)
    guard head is Const(name, _) &&
      ((name == "crc_bad_b" && xs.length() == 2) || (name == "crc_bad" && xs.length() == 3)) &&
      @basics.strip_comb(@kernel.rand(t)).0 is Const(c, _) &&
      c.length() > 0 && c[0] >= 'A' && c[0] <= 'Z' else {
      raise Failure("not a concrete instruction")
    }
    @equal.thenc(@simp.rewr_conv(thm(name+"_cases")), @equal.thenc(compare,unwind))(t)
  }
  @equal.top_depth_conv(step)
}

///|
let eff_params = "∀ w : Bool, ∀ i : Inst, "

///|
fn effects(funcs : Array[FunctionSpec]) -> Unit raise {
  let indices = (names : Array[String]) => names.map(n => "k == \{role(n).index}").join(" || ")
  def("crc_permit",
    "crc_permit((w : Bool),(k : Num)) == (if w { \{indices(["init","prepare","length","fill"])} } else { \{indices(["update","stream","fold"])} })")
  def("crc_target",
    "crc_target(w,i,a) == (∃ k : Num, crc_permit(w,k) && sfunc_ind(i,k) == a)")
  let denied = [
    "Call_indirect(t,j)", "Table_set(t)", "Table_grow(t)", "Table_init(t,e)",
    "Table_copy(t,u)", "Table_fill(t)", "Elem_drop(t)", "Data_drop(t)",
    "Memory_init(t)", "Memory_grow", "Memory_copy", "Memory_fill",
    "Global_set(j)", "Store_vec(sv,a,off)", "Store(t,SOME(tp),a,off)",
  ]
  forbidden("crc_bad_b","Bool,B_e",denied.map(op => "crc_bad_b(w,\{op})") + [
    "!w → crc_bad_b(w,Store(t,NONE,a,off))",
    "!crc_permit(w,k) → crc_bad_b(w,Call(k))",
    "crc_bad_b(w,b) && MEM(b,bs) → crc_bad_b(w,Block(tb,bs))",
    "crc_bad_b(w,b) && MEM(b,bs) → crc_bad_b(w,Loop(tb,bs))",
    "crc_bad_b(w,b) && MEM(b,xs) → crc_bad_b(w,If(tb,xs,ys))",
    "crc_bad_b(w,b) && MEM(b,ys) → crc_bad_b(w,If(tb,xs,ys))",
  ])
  forbidden("crc_bad","Bool,Inst,Einstr",[
    "crc_bad_b(w,b) → crc_bad(w,i,Basic(b))",
    "!crc_target(w,i,a) → crc_bad(w,i,Invoke(a))",
    "!(f_inst(f) == i) → crc_bad(w,i,Frame(n,f,es))",
    "crc_bad(w,i,e) && MEM(e,es) → crc_bad(w,i,Frame(n,f,es))",
    "crc_bad(w,i,e) && MEM(e,es) → crc_bad(w,i,Label(n,es,ls))",
    "crc_bad(w,i,e) && MEM(e,ls) → crc_bad(w,i,Label(n,es,ls))",
  ])
  def("crc_clean", "crc_clean(w,i,es) == ALL((e : Einstr) => !crc_bad(w,i,e),es)")
  def("crc_body", "crc_body(w,bs) == ALL((b : B_e) => !crc_bad_b(w,b),bs)")
  let decide = @tactics.conv_tac(effect_conv())
  let clean = thm("crc_clean")
  let body = thm("crc_body")
  let rules = [
    clean, body, @lists.thm("ALL"), @lists.thm("ALL_APPEND"),
    @lists.thm("MAP"), @lists.thm("APPEND"), @lists.thm("APPEND_NIL"),
    @lists.thm("EX_MEM"), @lists.thm("NOT_EX"), @class.thm("DE_MORGAN_THM"),
  ]
  let val_ok = lemma("crc_value_clean",
    eff_params+"∀ v : Value, !crc_bad(w,i,v_to_e(v))",
    seq([gen(),@tactics.struct_cases_tac(@bool.ispec(tm("(v : Value)"),@ind_types.cases("value"))),
      rw([@wasm.thm("v_to_e")]),decide,rw(rules)]))
  let vals = lemma("crc_values_clean",
    eff_params+"∀ vs : List[Value], crc_clean(w,i,MAP(v_to_e,vs))",
    seq([@tactics.gen_tac,@tactics.gen_tac,rw([clean]),@lists.list_induct_tac,arw(rules+[val_ok])]))
  let basic = lemma("crc_basic_clean",
    eff_params+"∀ bs : List[B_e], crc_clean(w,i,MAP(Basic,bs)) == crc_body(w,bs)",
    seq([@tactics.gen_tac,@tactics.gen_tac,rw([clean,body]),@lists.list_induct_tac,
      rw(rules),decide,arw(rules)]))
  let unfold = @simp.rewrite_rule(ths([clean,body]))
  let rules = rules + [val_ok,unfold(vals),unfold(basic)]
  let ctx = lemma("crc_context_clean",
    eff_params+"∀ lh : Lholed, ∀ es : List[Einstr], crc_clean(w,i,lfill(lh,es)) == (crc_clean(w,i,lfill(lh,NIL)) && crc_clean(w,i,es))",
    seq([@tactics.gen_tac,@tactics.gen_tac,@tactics.match_mp_tac(@wasm.thm("lholed_induct")),
      rw([@wasm.thm("lfill")]+rules),decide,rw(rules),strip(),
      @tactics.try_tac(@tactics.first_x_assum(th => @simp.once_rewrite_tac(ths([th])))),
      rw(rules),@meson.meson_tac(ths([]))]))
  def("crc_ctx","crc_ctx(w,i,lh) == crc_clean(w,i,lfill(lh,NIL))")
  let context = lemma("crc_lfill_clean",
    eff_params+"∀ lh : Lholed, ∀ es : List[Einstr], crc_clean(w,i,lfill(lh,es)) == (crc_ctx(w,i,lh) && crc_clean(w,i,es))",
    seq([rw([thm("crc_ctx")]),@tactics.match_accept_tac(ctx)]))
  let rules = rules + [unfold(context),@wasm.thm("lfilled_eq"),@wasm.thm("f_inst")]
  let finish = seq([gen(),rw(rules),decide,rw(rules),decide,rw(rules),strip(),subst_vars(),arw(rules)])
  let simple = lemma("crc_simple_clean",
    eff_params+"∀ es : List[Einstr], ∀ es2 : List[Einstr], reduce_simple(es,es2) → crc_clean(w,i,es) → crc_clean(w,i,es2)",
    seq([@tactics.gen_tac,@tactics.gen_tac,@tactics.match_mp_tac(@wasm.thm("reduce_simple_induct")),
      finish,@meson.asm_meson_tac(ths([]))]))
  let direct = lemma("crc_direct",
    eff_params+"∀ n : Num, crc_permit(w,n) → crc_target(w,i,sfunc_ind(i,n))",
    seq([rw([thm("crc_target")]),strip(),exs(["(n : Num)"]),arw([])]))
  def("crc_link",
    "crc_link(w,i,(fs : List[Cl])) == (∀ a : Num, crc_target(w,i,a) → (∀ t : Tf, ∀ h : Host, !(EL(a,fs) == Func_host(t,h))) && (∀ j : Inst, ∀ t : Tf, ∀ ts : List[Valtype], ∀ bs : List[B_e], EL(a,fs) == Func_native(j,t,ts,bs) → j == i && crc_body(w,bs)))")
  let nohost = lemma("crc_no_host",
    eff_params+"∀ fs : List[Cl], ∀ a : Num, ∀ t : Tf, ∀ h : Host, crc_link(w,i,fs) && crc_target(w,i,a) → !(EL(a,fs) == Func_host(t,h))",
    seq([rw([thm("crc_link")]),@meson.meson_tac(ths([]))]))
  let invokes = lemma("crc_invoke",
    eff_params+"∀ fs : List[Cl], ∀ a : Num, ∀ j : Inst, ∀ t : Tf, ∀ ts : List[Valtype], ∀ bs : List[B_e], crc_link(w,i,fs) && crc_target(w,i,a) && EL(a,fs) == Func_native(j,t,ts,bs) → j == i && crc_body(w,bs)",
    seq([rw([thm("crc_link")]),@meson.meson_tac(ths([]))]))
  let globs = lemma("crc_store_globals",
    "s_globs(s_mems_update(ms,(s : Wstore))) == s_globs(s)",
    seq([@tactics.struct_cases_tac(@bool.ispec(tm("(s : Wstore)"),@ind_types.cases("wstore"))),
      rw([@wasm.thm("s_globs"),@wasm.thm("s_mems_update")])]))
  def("crc_invariant",
    "crc_invariant(w,i,(origin : Wstore),(c : (Wstore,Wframe,List[Einstr]))) == (crc_link(w,i,s_funcs(FST(c))) && f_inst(FST(SND(c))) == i && crc_clean(w,i,SND(SND(c))) && s_globs(FST(c)) == s_globs(origin) && (!w → FST(c) == origin))")
  let params = eff_params + "∀ origin : Wstore, "
  let rules = [thm("crc_invariant"),@pair.thm("FST"),@pair.thm("SND"),globs,thm("s_funcs_updates")]
  // Induct over the WasmCert rules, including steps inside labels and frames.
  let step = lemma("crc_effect_step",
    params+"∀ s : Wstore, ∀ f : Wframe, ∀ es : List[Einstr], ∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr], reduce(s,f,es,s2,f2,es2) → crc_invariant(w,i,origin,(s,f,es)) → crc_invariant(w,i,origin,(s2,f2,es2))",
    seq([@tactics.gen_tac,@tactics.gen_tac,@tactics.gen_tac,
      @tactics.match_mp_tac(@wasm.thm("reduce_induct")),
      rw(rules),finish,both([@equal.gsym(clean),@equal.gsym(body),context]),
      @meson.asm_meson_tac(ths([simple,direct,nohost,invokes]))]))
  let _ = lemma("crc_effect_run",
    params+"∀ c : (Wstore,Wframe,List[Einstr]), ∀ d : (Wstore,Wframe,List[Einstr]), reduce_trans(c,d) → crc_invariant(w,i,origin,c) → crc_invariant(w,i,origin,d)",
    seq([@tactics.gen_tac,@tactics.gen_tac,@tactics.gen_tac,
      @tactics.match_mp_tac(@wasm.thm("reduce_trans_induct")),
      @meson.meson_tac(ths([step]))]))
  let cl = @ind_types.distinctness("cl")
  let expand = @simp.rewrite_conv(ths([
    body, thm("crc_permit"), @lists.thm("EX_MEM"), @lists.thm("EX"), @lists.thm("ALL"),
  ]))
  let check = @tactics.conv_tac(@equal.repeatc(@equal.changed_conv(
    @equal.thenc(expand, effect_conv()),
  )))
  // Check the complete instruction trees of all permitted native callees.
  for name in ["init","update"] {
    let w = if name == "init" { "true" } else { "false" }
    let _ = lemma("crc_link_"+name,
      "∀ fs : List[Cl], ∀ inst : Inst, \{natives(funcs)} → crc_link(\{w},inst,fs)",
      seq([gen(),@tactics.disch_tac,@logic.split_conjs(),
        rw([thm("crc_link"),thm("crc_target"),thm("crc_permit")]),
        @tactics.gen_tac,@tactics.disch_then(th => @tactics.strip_assume_tac(th)),
        subst_vars(),arw([cl,@equal.gsym(cl),@ind_types.injectivity("cl")]+funcs.map(f => thm(f.code()))),
        strip(),subst_vars(),check]))
    export_effect(funcs,name,w)
  }
}

///|
fn effect_statement(name : String) -> String {
  let globals = "s_globs(s2) == s_globs(s)"
  if name == "init" { globals } else { globals+" && s2 == s" }
}

///|
fn export_effect(funcs : Array[FunctionSpec], name : String, w : String) -> Unit raise {
  let call = "APPEND(MAP(v_to_e,(vs : List[Value])),[Basic(Call(\{role(name).index}))])"
  let start = "((s : Wstore),(f : Wframe),\{call})"
  let end = "((s2 : Wstore),(f2 : Wframe),(es2 : List[Einstr]))"
  let run = at("crc_effect_run",[w,"(inst : Inst)","(s : Wstore)",start,end])
  let link = at("crc_link_"+name,["(fs : List[Cl])","(inst : Inst)"])
  let _ = lemma("crc32_"+name+"_store",
    "∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ vs : List[Value], ∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr], \{natives(funcs)} && s_funcs(s) == fs && f_inst(f) == inst && reduce_trans(\{start},\{end}) → \{effect_statement(name)}",
    seq([strip(),@tactics.mp_tac(run),
      arw([thm("crc_invariant"),@pair.thm("FST"),@pair.thm("SND")]),
      @tactics.thenl(@tactics.ants_tac,@list.List([
        seq([@tactics.mp_tac(link),arw([]),@tactics.disch_tac,
          arw([thm("crc_clean"),@lists.thm("ALL_APPEND"),@lists.thm("ALL"),
            @simp.rewrite_rule(ths([thm("crc_clean")]))(thm("crc_values_clean"))]),
          @tactics.conv_tac(effect_conv()),rw([thm("crc_permit")])]),
        seq([strip(),arw([])]),
      ])),
    ]))
}

// Read-only closure of the Adler export. Following the WasmCert reduction
// induction used by crc32proof, reject every kind of mutation, including
// changes to limits, tables and globals outside the separation-logic view.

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
      ((name == "adler_bad_b" && xs.length() == 1) || (name == "adler_bad" && xs.length() == 2)) &&
      @basics.strip_comb(@kernel.rand(t)).0 is Const(c, _) &&
      c.length() > 0 && c[0] >= 'A' && c[0] <= 'Z' else {
      raise Failure("not a concrete instruction")
    }
    @equal.thenc(@simp.rewr_conv(thm(name+"_cases")), @equal.thenc(compare,unwind))(t)
  }
  @equal.top_depth_conv(step)
}

///|
let eff_params = "∀ i : Inst, "

///|
fn effects(funcs : Array[FunctionSpec]) -> Unit raise {
  let indices = (names : Array[String]) => names.map(n => "k == \{role(n).index}").join(" || ")
  def("adler_permit",
    "adler_permit((k : Num)) == (\{indices(["adler32_update","update"])})")
  def("adler_target",
    "adler_target(i,a) == (∃ k : Num, adler_permit(k) && sfunc_ind(i,k) == a)")
  let denied = [
    "Call_indirect(t,j)", "Table_set(t)", "Table_grow(t)", "Table_init(t,e)",
    "Table_copy(t,u)", "Table_fill(t)", "Elem_drop(t)", "Data_drop(t)",
    "Memory_init(t)", "Memory_grow", "Memory_copy", "Memory_fill",
    "Global_set(j)", "Store_vec(sv,a,off)", "Store(t,SOME(tp),a,off)",
  ]
  forbidden("adler_bad_b","B_e",denied.map(op => "adler_bad_b(\{op})") + [
    "adler_bad_b(Store(t,NONE,a,off))",
    "!adler_permit(k) → adler_bad_b(Call(k))",
    "adler_bad_b(b) && MEM(b,bs) → adler_bad_b(Block(tb,bs))",
    "adler_bad_b(b) && MEM(b,bs) → adler_bad_b(Loop(tb,bs))",
    "adler_bad_b(b) && MEM(b,xs) → adler_bad_b(If(tb,xs,ys))",
    "adler_bad_b(b) && MEM(b,ys) → adler_bad_b(If(tb,xs,ys))",
  ])
  forbidden("adler_bad","Inst,Einstr",[
    "adler_bad_b(b) → adler_bad(i,Basic(b))",
    "!adler_target(i,a) → adler_bad(i,Invoke(a))",
    "!(f_inst(f) == i) → adler_bad(i,Frame(n,f,es))",
    "adler_bad(i,e) && MEM(e,es) → adler_bad(i,Frame(n,f,es))",
    "adler_bad(i,e) && MEM(e,es) → adler_bad(i,Label(n,es,ls))",
    "adler_bad(i,e) && MEM(e,ls) → adler_bad(i,Label(n,es,ls))",
  ])
  def("adler_clean", "adler_clean(i,es) == ALL((e : Einstr) => !adler_bad(i,e),es)")
  def("adler_body", "adler_body(bs) == ALL((b : B_e) => !adler_bad_b(b),bs)")
  let decide = @tactics.conv_tac(effect_conv())
  let clean = thm("adler_clean")
  let body = thm("adler_body")
  let rules = [
    clean, body, @lists.thm("ALL"), @lists.thm("ALL_APPEND"),
    @lists.thm("MAP"), @lists.thm("APPEND"), @lists.thm("APPEND_NIL"),
    @lists.thm("EX_MEM"), @lists.thm("NOT_EX"), @class.thm("DE_MORGAN_THM"),
  ]
  let val_ok = lemma("adler_value_clean",
    eff_params+"∀ v : Value, !adler_bad(i,v_to_e(v))",
    seq([gen(),@tactics.struct_cases_tac(@bool.ispec(tm("(v : Value)"),@ind_types.cases("value"))),
      rw([@wasm.thm("v_to_e")]),decide,rw(rules)]))
  let vals = lemma("adler_values_clean",
    eff_params+"∀ vs : List[Value], adler_clean(i,MAP(v_to_e,vs))",
    seq([@tactics.gen_tac,rw([clean]),@lists.list_induct_tac,arw(rules+[val_ok])]))
  let basic = lemma("adler_basic_clean",
    eff_params+"∀ bs : List[B_e], adler_clean(i,MAP(Basic,bs)) == adler_body(bs)",
    seq([@tactics.gen_tac,rw([clean,body]),@lists.list_induct_tac,
      rw(rules),decide,arw(rules)]))
  let unfold = @simp.rewrite_rule(ths([clean,body]))
  let rules = rules + [val_ok,unfold(vals),unfold(basic)]
  let ctx = lemma("adler_context_clean",
    eff_params+"∀ lh : Lholed, ∀ es : List[Einstr], adler_clean(i,lfill(lh,es)) == (adler_clean(i,lfill(lh,NIL)) && adler_clean(i,es))",
    seq([@tactics.gen_tac,@tactics.match_mp_tac(@wasm.thm("lholed_induct")),
      rw([@wasm.thm("lfill")]+rules),decide,rw(rules),strip(),
      @tactics.try_tac(@tactics.first_x_assum(th => @simp.once_rewrite_tac(ths([th])))),
      rw(rules),@meson.meson_tac(ths([]))]))
  def("adler_ctx","adler_ctx(i,lh) == adler_clean(i,lfill(lh,NIL))")
  let context = lemma("adler_lfill_clean",
    eff_params+"∀ lh : Lholed, ∀ es : List[Einstr], adler_clean(i,lfill(lh,es)) == (adler_ctx(i,lh) && adler_clean(i,es))",
    seq([rw([thm("adler_ctx")]),@tactics.match_accept_tac(ctx)]))
  let rules = rules + [unfold(context),@wasm.thm("lfilled_eq"),@wasm.thm("f_inst")]
  let finish = seq([gen(),rw(rules),decide,rw(rules),decide,rw(rules),strip(),subst_vars(),arw(rules)])
  let simple = lemma("adler_simple_clean",
    eff_params+"∀ es : List[Einstr], ∀ es2 : List[Einstr], reduce_simple(es,es2) → adler_clean(i,es) → adler_clean(i,es2)",
    seq([@tactics.gen_tac,@tactics.match_mp_tac(@wasm.thm("reduce_simple_induct")),
      finish,@meson.asm_meson_tac(ths([]))]))
  let direct = lemma("adler_direct",
    eff_params+"∀ n : Num, adler_permit(n) → adler_target(i,sfunc_ind(i,n))",
    seq([rw([thm("adler_target")]),strip(),exs(["(n : Num)"]),arw([])]))
  def("adler_link",
    "adler_link(i,(fs : List[Cl])) == (∀ a : Num, adler_target(i,a) → (∀ t : Tf, ∀ h : Host, !(EL(a,fs) == Func_host(t,h))) && (∀ j : Inst, ∀ t : Tf, ∀ ts : List[Valtype], ∀ bs : List[B_e], EL(a,fs) == Func_native(j,t,ts,bs) → j == i && adler_body(bs)))")
  let nohost = lemma("adler_no_host",
    eff_params+"∀ fs : List[Cl], ∀ a : Num, ∀ t : Tf, ∀ h : Host, adler_link(i,fs) && adler_target(i,a) → !(EL(a,fs) == Func_host(t,h))",
    seq([rw([thm("adler_link")]),@meson.meson_tac(ths([]))]))
  let invokes = lemma("adler_invoke",
    eff_params+"∀ fs : List[Cl], ∀ a : Num, ∀ j : Inst, ∀ t : Tf, ∀ ts : List[Valtype], ∀ bs : List[B_e], adler_link(i,fs) && adler_target(i,a) && EL(a,fs) == Func_native(j,t,ts,bs) → j == i && adler_body(bs)",
    seq([rw([thm("adler_link")]),@meson.meson_tac(ths([]))]))
  let globs = lemma("adler_store_globals",
    "s_globs(s_mems_update(ms,(s : Wstore))) == s_globs(s)",
    seq([@tactics.struct_cases_tac(@bool.ispec(tm("(s : Wstore)"),@ind_types.cases("wstore"))),
      rw([@wasm.thm("s_globs"),@wasm.thm("s_mems_update")])]))
  def("adler_invariant",
    "adler_invariant(i,(origin : Wstore),(c : (Wstore,Wframe,List[Einstr]))) == (adler_link(i,s_funcs(FST(c))) && f_inst(FST(SND(c))) == i && adler_clean(i,SND(SND(c))) && s_globs(FST(c)) == s_globs(origin) && FST(c) == origin)")
  let params = eff_params + "∀ origin : Wstore, "
  let rules = [thm("adler_invariant"),@pair.thm("FST"),@pair.thm("SND"),globs,thm("s_funcs_updates")]
  // Induct over the WasmCert rules, including steps inside labels and frames.
  let step = lemma("adler_effect_step",
    params+"∀ s : Wstore, ∀ f : Wframe, ∀ es : List[Einstr], ∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr], reduce(s,f,es,s2,f2,es2) → adler_invariant(i,origin,(s,f,es)) → adler_invariant(i,origin,(s2,f2,es2))",
    seq([@tactics.gen_tac,@tactics.gen_tac,
      @tactics.match_mp_tac(@wasm.thm("reduce_induct")),
      rw(rules),finish,both([@equal.gsym(clean),@equal.gsym(body),context]),
      @meson.asm_meson_tac(ths([simple,direct,nohost,invokes]))]))
  let _ = lemma("adler_effect_run",
    params+"∀ c : (Wstore,Wframe,List[Einstr]), ∀ d : (Wstore,Wframe,List[Einstr]), reduce_trans(c,d) → adler_invariant(i,origin,c) → adler_invariant(i,origin,d)",
    seq([@tactics.gen_tac,@tactics.gen_tac,
      @tactics.match_mp_tac(@wasm.thm("reduce_trans_induct")),
      @meson.meson_tac(ths([step]))]))
  let cl = @ind_types.distinctness("cl")
  let expand = @simp.rewrite_conv(ths([
    body, thm("adler_permit"), @lists.thm("EX_MEM"), @lists.thm("EX"), @lists.thm("ALL"),
  ]))
  let check = @tactics.conv_tac(@equal.repeatc(@equal.changed_conv(
    @equal.thenc(expand, effect_conv()),
  )))
  // Check the complete instruction trees of all permitted native callees.
  let name = "adler32_update"
    let _ = lemma("adler_link_"+name,
      "∀ fs : List[Cl], ∀ inst : Inst, \{natives(funcs)} → adler_link(inst,fs)",
      seq([gen(),@tactics.disch_tac,@logic.split_conjs(),
        rw([thm("adler_link"),thm("adler_target"),thm("adler_permit")]),
        @tactics.gen_tac,@tactics.disch_then(th => @tactics.strip_assume_tac(th)),
        subst_vars(),arw([cl,@equal.gsym(cl),@ind_types.injectivity("cl")]+funcs.map(f => thm(f.code()))),
        strip(),subst_vars(),check]))
  export_effect(funcs,name)
}

///|
fn export_effect(funcs : Array[FunctionSpec], name : String) -> Unit raise {
  let call = "APPEND(MAP(v_to_e,(vs : List[Value])),[Basic(Call(\{role(name).index}))])"
  let start = "((s : Wstore),(f : Wframe),\{call})"
  let end = "((s2 : Wstore),(f2 : Wframe),(es2 : List[Einstr]))"
  let run = at("adler_effect_run",["(inst : Inst)","(s : Wstore)",start,end])
  let link = at("adler_link_"+name,["(fs : List[Cl])","(inst : Inst)"])
  let _ = lemma(name+"_store",
    "∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ vs : List[Value], ∀ s2 : Wstore, ∀ f2 : Wframe, ∀ es2 : List[Einstr], \{natives(funcs)} && s_funcs(s) == fs && f_inst(f) == inst && reduce_trans(\{start},\{end}) → s2 == s",
    seq([strip(),@tactics.mp_tac(run),
      arw([thm("adler_invariant"),@pair.thm("FST"),@pair.thm("SND")]),
      @tactics.thenl(@tactics.ants_tac,@list.List([
        seq([@tactics.mp_tac(link),arw([]),@tactics.disch_tac,
          arw([thm("adler_clean"),@lists.thm("ALL_APPEND"),@lists.thm("ALL"),
            @simp.rewrite_rule(ths([thm("adler_clean")]))(thm("adler_values_clean"))]),
          @tactics.conv_tac(effect_conv()),rw([thm("adler_permit")])]),
        seq([strip(),arw([])]),
      ])),
    ]))
}

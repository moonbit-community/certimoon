// Keep contracts folded while selecting a native function. Unfold only
// the selected pair, so neither the disjunction nor nested existential
// introductions duplicate a complete ABI memory assertion.

///|
fn FunctionSpec::abbrev(f : FunctionSpec,tag : String) -> String {
  f.contract_name()+"_"+tag+"("+f.terms().join(",")+")"
}

///|
fn FunctionSpec::unfold(f : FunctionSpec) -> Array[@kernel.Thm] {
  [thm(f.contract_name()+"_pre"),thm(f.contract_name()+"_post")]
}

///|
/// Keep clause selection logarithmic in the number of native contracts.
/// The leaves and the proof branches have the same left-to-right order.
fn spec_cases(
  clauses : Array[String], paths : Array[Array[@tactics.Tactic]], lo : Int, hi : Int,
) -> String {
  if hi == lo+1 { return clauses[lo] }
  let mid = (lo+hi)/2
  for i in lo..<mid { paths[i].push(@tactics.disj1_tac) }
  for i in mid..<hi { paths[i].push(@tactics.disj2_tac) }
  "("+spec_cases(clauses,paths,lo,mid)+" || "+spec_cases(clauses,paths,mid,hi)+")"
}

///|
fn define_specs(funcs : Array[FunctionSpec],parent? : String) -> Array[@kernel.Thm] raise {
  let scope = funcs[0].scope
  let disj = funcs.map(f => {
    def(f.contract_name()+"_pre",f.abbrev("pre")+" == ("+f.pre+")")
    def(f.contract_name()+"_post",f.abbrev("post")+" == ("+f.post+")")
    let vars = f.binders().map(v => "∃ \{v}, ").join("")
    "(a == sfunc_ind(inst,\{f.index}) && (\{vars}P == \{f.abbrev("pre")} && Q == \{f.abbrev("post")}))"
  })
  let paths : Array[Array[@tactics.Tactic]] = funcs.map(_=>[])
  let inherited = if parent is Some(base) {
    for path in paths { path.push(@tactics.disj2_tac) }
    base+"_spec(inst,a,P,Q) || "
  } else { "" }
  let cases = spec_cases(disj,paths,0,funcs.length())
  def(
    "\{scope}_spec",
    "\{scope}_spec((inst : Inst), (a : Num), (P : \{fprop}), (Q : \{fprop})) == (\{inherited}\{cases})",
  )
  funcs.mapi((idx, f) => {
    let fresh = f.binders().map(v=>tm("(arg_"+v+")"))
    let vars = f.binders().map(v => "∀ \{v}, ").join("")
    let named = lemma(
      "\{scope}_\{f.name}_spec",
      "∀ inst : Inst, \{vars}\{scope}_spec(inst,sfunc_ind(inst,\{f.index}),\{f.abbrev("pre")},\{f.abbrev("post")})",
      seq(
        // Use distinct names for the witnesses so substituting P and Q
        // never captures a variable under the nested clause binders.
        [@tactics.gen_tac]+fresh.map(v=>@tactics.x_gen_tac(v))+
        [@tactics.conv_tac(@simp.rewr_conv(thm("\{scope}_spec")))]+
        paths[idx] +
        [@tactics.thenl(@tactics.conj_tac,@list.List([@tactics.refl_tac,@tactics.all_tac]))] +
        fresh.map(v => @tactics.exists_tac(v)) +
        [@tactics.conj_tac,@tactics.refl_tac],
      ),
    )
    @simp.pure_rewrite_rule(ths(f.unfold()))(named)
  })
}

///|
fn prove_export(
  funcs : Array[FunctionSpec],
  specs : Array[@kernel.Thm],
  name~ : String = "inflate",
  target~ : String = "dispatch",
) -> @kernel.Thm raise {
  let f = pick(funcs,name)
  let scope = f.scope
  sym_prove(
    "\{scope}_\{name}_body",
    f.body(),
    [],
    if f.native_name()==f.name {[]} else {[seq([exs(if f.name.has_prefix("std_") {std_fields} else {active_fields}),arw([]),
      @tactics.first_x_assum(t=>if @logic.head_name(@kernel.concl(t))=="COND" {@tactics.mp_tac(t)} else {@tactics.no_tac}),
      @class.cond_cases_tac,rw([@lists.thm("APPEND_NIL"),@lists.thm("APPEND_ASSOC")]),
      strip(),arw([]),exs([fast_wire_out]),arw([@lists.thm("APPEND_ASSOC")])])]},
    specs~,
    calls=[(pick(funcs,target).ordinal, ["(inst : Inst)"] + f.terms())],
    kind="lemma",
  )
}

///|
fn types(n : Int32) -> String {
  hol_list(Array::make(n, "T_num(T_i32)"))
}

///|
fn FunctionSpec::local_types(self : FunctionSpec) -> String {
  hol_list(Array::make(self.locals, "T_num(T_i32)") + Array::make(self.vectors, "T_vec(T_v128)"))
}

///|
fn natives(funcs : Array[FunctionSpec]) -> String {
  let roles = try! deflate_manifest.roles()
  native_closure(funcs).map(g=>{
    let key = roles.keys().collect().filter(n=>roles[n].index==g.index)[0]
    let sig = "Tf(\{types(g.params.length())},\{types(g.results.length())})"
    let locals = hol_list(g.locals.map(t=>if t=="v128" {"T_vec(T_v128)"} else {"T_num(T_i32)"}))
    "EL(sfunc_ind(inst,\{g.index}),fs) == Func_native(inst,\{sig},\{locals},enc_\{key}_code)"
  }).join(" && ")
}

///|
fn zeros_tac() -> @tactics.Tactic raise {
  let zeros = ths([
    @wasm.thm("n_zeros"),
    @lists.thm("MAP"),
    @wasm.thm("bitzero"),
    @wasm.thm("bitzero_num"),
    @wasm.thm("bitzero_vec"),
    @wasm.thm("zero_v128"),
    @wasm.thm("those"),
    @wasm.thm("map_option"),
  ])

  seq([
    @simp.rewrite_tac(zeros),
    @tactics.repeat_tac(
      seq([
        @tactics.conv_tac(
          @equal.changed_conv(
            @equal.top_depth_conv(x => @ind_types.match_conv(x)),
          ),
        ),
        @simp.rewrite_tac(zeros),
      ]),
    ),
  ])
}

///|
fn arity_tac() -> @tactics.Tactic raise {
  seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    @simp.rewrite_tac(ths([])),
    @tactics.repeat_tac(@tactics.strip_tac),
    @simp.asm_rewrite_tac(ths([@lists.thm("LENGTH")])),
  ])
}

///|
fn prove_native(f : FunctionSpec, body : @kernel.Thm) -> @tactics.Tactic raise {
  let args = "(args : List[Value])"
  let actual = specialize(
    body,
    ["(fs : List[Cl])", "(tabs : List[(Tab_t,List[V_ref])])", "(inst : Inst)"] +
    f.terms() +
    [args],
  )
  let witness = [
    types(f.params.length()),
    types(1),
    "(\{f.local_types()} : List[Valtype])",
    f.code(),
    "(\{f.zeros()} : List[Value])",
  ]
  seq(
    [subst_vars(),@simp.pure_rewrite_tac(ths(f.unfold()))] +
    witness.map(t => @tactics.exists_tac(tm(t))) +
    [
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          solve(@tactics.first_assum(th => @tactics.accept_tac(th))),
          solve(
            seq([@tactics.x_gen_tac(tm(args)), @logic.beta_goal(), @tactics.accept_tac(@equal.conv_rule(beta(),actual))]),
          ),
          solve(zeros_tac()),
          solve(arity_tac()),
        ]),
      ),
    ],
  )
}

///|
fn prove_module(
  funcs : Array[FunctionSpec],
  bodies : Array[@kernel.Thm],
  parent? : String,
) -> @kernel.Thm raise {
  let scope = funcs[funcs.length()-1].scope
  let open_ = [thm(scope+"_spec")]+(if parent is Some(base) {[thm(base+"_spec")]} else {[]})
  lemma(
    "\{scope}_module_specs",
    "\{module_vars}\{natives(funcs)} → (∀ n : Num, specs_ok(n,\{scope}_spec(inst),fs,tabs,inst))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.match_mp_tac(thm("sl_funs_g")),
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.pure_rewrite_tac(ths(open_)),
      @tactics.thenl(
        @tactics.repeat_tac(@tactics.strip_tac),
        @list.List(funcs.mapi((k, f) => prove_native(f, bodies[k]))),
      ),
    ]),
  )
}

///|
fn prove_call(
  funcs : Array[FunctionSpec],
  module_th : @kernel.Thm,
  export_spec : @kernel.Thm,
  name~ : String = "inflate",
) -> @kernel.Thm raise {
  let entry = pick(funcs,name)
  let scope = entry.scope
  let zvars = entry.binders().map(v => "∀ \{v}, ").join("")
  let f = funcs[entry.ordinal]
  let p = call_pre("(\{f.pre})", "vs0", "lc0")
  let q = call_post("(\{f.post})", "vs0", "lc0")
  lemma(
    "\{scope}_\{name}_call",
    "\{module_vars}\{zvars}∀ vs0 : List[Value], ∀ lc0 : List[Value], \{natives(funcs)} → sl_triple_m(fs,tabs,inst,\{p},[Call(\{entry.index})],\{q},NIL)",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_tac,
      @tactics.match_mp_tac(thm("sl_triple_m_of_g")),
      @tactics.exists_tac(tm("\{scope}_spec((inst : Inst))")),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            @tactics.match_mp_tac(module_th),
            @tactics.first_assum(th => @tactics.accept_tac(th)),
          ]),
          seq([
            @tactics.match_mp_tac(thm("sl_call_g")),
            @tactics.match_accept_tac(export_spec),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

///|
fn prove_leaf(
  f : FunctionSpec,
  proof : Fragment,
) -> (@kernel.Thm, Fragment) raise {
  let scope = f.scope
  let replace = @list.List([
    (tm("\{scope}_spec((inst : Inst))"), tm("(G : \{@logic.specs_ty})")),
    (tm(body_post("(\{f.post})")), tm("(rp : \{sassn})")),
  ])
  let safe = @kernel.inst_rule(replace, proof.safe)
  let term = @kernel.inst_rule(replace, proof.term)
  let named = lemma(
    "\{scope}_\{f.name}_body",
    f.body(),
    seq([
      gen(),
      rw([thm(f.code())]),
      @logic.beta_goal(),
      @tactics.accept_tac(@equal.conv_rule(beta(), safe)),
    ]),
  )
  (named, { safe, term, })
}

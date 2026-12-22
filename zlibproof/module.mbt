///|
fn define_specs(funcs : Array[FunctionSpec]) -> Array[@kernel.Thm] raise {
  let disj = funcs.map(f => {
    let vars = f.binders().map(v => "∃ \{v}, ").join("")
    "(a == sfunc_ind(inst,\{role(f.name).index}) && (\{vars}P == (\{f.pre}) && Q == (\{f.post})))"
  })
  def(
    "zlib_spec",
    "zlib_spec((inst : Inst), (a : Num), (P : \{fprop}), (Q : \{fprop})) == (\{disj.join(" || ")})",
  )
  funcs.mapi((idx, f) => {
    let pick = Array::make(idx, @tactics.disj2_tac)
    if idx + 1 < funcs.length() {
      pick.push(@tactics.disj1_tac)
    }
    let vars = f.binders().map(v => "∀ \{v}, ").join("")
    lemma(
      "zlib_\{f.name}_spec",
      "∀ inst : Inst, \{vars}zlib_spec(inst,sfunc_ind(inst,\{role(f.name).index}),\{f.pre},\{f.post})",
      seq(
        [
          @tactics.repeat_tac(@tactics.gen_tac),
          @simp.rewrite_tac(ths([thm("zlib_spec")])),
        ] +
        pick +
        f.terms().map(v => @tactics.exists_tac(tm(v))) +
        [@simp.rewrite_tac(ths([]))],
      ),
    )
  })
}

///|
fn prove_export(
  f : FunctionSpec,
  specs : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  sym_prove(
    "zlib_inflate_body",
    f.body(),
    [],
    [],
    specs~,
    calls=[(role("dispatch").ordinal, ["(inst : Inst)"] + f.terms())],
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
fn FunctionSpec::native(
  self : FunctionSpec,
  inst : String,
  code : String,
) -> String {
  "Func_native(\{inst},Tf(\{types(self.params.length())},\{types(1)}),\{self.local_types()},\{code})"
}

///|
fn natives(funcs : Array[FunctionSpec]) -> String raise {
  funcs
  .map(f => "EL(sfunc_ind(inst,\{role(f.name).index}),fs) == \{f.native("inst",f.code())}")
  .join(" && ")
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
    [subst_vars()] +
    witness.map(t => @tactics.exists_tac(tm(t))) +
    [
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          solve(@tactics.first_assum(th => @tactics.accept_tac(th))),
          solve(
            seq([@tactics.x_gen_tac(tm(args)), @tactics.accept_tac(actual)]),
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
) -> @kernel.Thm raise {
  lemma(
    "zlib_module_specs",
    "\{module_vars}\{natives(funcs)} → (∀ n : Num, specs_ok(n,zlib_spec(inst),fs,tabs,inst))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      @tactics.match_mp_tac(thm("sl_funs_g")),
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(ths([thm("zlib_spec")])),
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
) -> @kernel.Thm raise {
  let entry = role("inflate")
  let f = funcs[entry.ordinal]
  let p = call_pre("(\{f.pre})", "vs0", "lc0")
  let q = call_post("(\{f.post})", "vs0", "lc0")
  lemma(
    "zlib_inflate_call",
    "\{module_vars}\{zvars}∀ vs0 : List[Value], ∀ lc0 : List[Value], \{natives(funcs)} → sl_triple_m(fs,tabs,inst,\{p},[Call(\{entry.index})],\{q},NIL)",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_tac,
      @tactics.match_mp_tac(thm("sl_triple_m_of_g")),
      @tactics.exists_tac(tm("zlib_spec((inst : Inst))")),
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
  let replace = @list.List([
    (tm("zlib_spec((inst : Inst))"), tm("(G : \{@logic.specs_ty})")),
    (tm(body_post("(\{f.post})")), tm("(rp : \{sassn})")),
  ])
  let safe = @kernel.inst_rule(replace, proof.safe)
  let term = @kernel.inst_rule(replace, proof.term)
  let named = lemma(
    "zlib_\{f.name}_body",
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

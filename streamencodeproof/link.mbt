// A shared body can be used here only after replaying it against the
// closed subgraph of the encoder. In particular the one-shot functions
// at indices 1..6 and 24..30 are not assumptions of this linker.

///|
let mod_vars = "∀ fs : List[Cl], ∀ tabs : List[(Tab_t,List[V_ref])], ∀ inst : Inst, "

///|
let mod_args : Array[String] = [
  "(fs : List[Cl])", "(tabs : List[(Tab_t,List[V_ref])])", "(inst : Inst)",
]

///|
let inst = "(inst : Inst)"

///|
let native_fact = "se_natives(\{inst},(fs : List[Cl]))"

///|
fn shared_calls() -> Unit raise {
  let table = @kernel.assume_rule(tm(native_fact))
  let nat = @simp.pure_rewrite_rule(
    ths([thm("se_natives"), thm("se_shared_code")]),
  )(table)
  let rows = @bool.conjuncts_rule(nat).to_array()
  let shared = rows
    .mapi((i, t) => (i, t))
    .filter(p => p.0 == 0 || (p.0 >= 7 && p.0 <= 23) || p.0 >= 31)
  assert_eq(shared.length(), 22)
  let mut witness = shared[21].1
  for i = 20; i >= 0; i = i - 1 {
    witness = @bool.conj(shared[i].1, witness)
  }
  let transport = (name : String, label : String) => {
    let t = thm(name)
    let (vs, _) = @basics.strip_forall(@kernel.concl(t))
    let proof = @bool.mp(@bool.specl(vs, t), witness)
    @logic.record(
      label,
      @bool.genl(vs, @bool.disch(@kernel.concl(table), proof)),
      kind="theorem",
    )
  }
  transport("se_blocks_module_specs", "se_shared_specs")
  for
    f in [
      "length", "pointer", "update", "fold", "crc", "encode_block", "fast_encode_block",
      "std_encode_block",
    ] {
    let scope = if f == "std_encode_block" { "se_blocks" } else { "se_base" }
    transport(scope + "_" + f + "_call_term", "se_" + f + "_call_term")
  }
}

///|
priv struct Contract {
  name : String
  index : Int32
  vars : Array[String]
  pre : String
  post : String
}

///|
fn Contract::bind(f : Contract) -> String {
  f.vars.map(v => "∀ \{v}, ").join("")
}

///|
fn Contract::terms(f : Contract) -> Array[String] {
  f.vars.map(v => "(\{v})")
}

///|
fn Contract::zeros(f : Contract) -> String {
  values(
    Array::make(stream_manifest.functions[f.index].locals.length(), "word(0)"),
  )
}

///|
fn Contract::goal(f : Contract) -> String {
  let pre = @logic.body_pre("(\{f.pre})", "args", f.zeros())
  let post = @logic.body_post("(\{f.post})")
  mod_vars +
  f.bind() +
  "∀ args : List[Value], sl_triple_g(se_spec(inst),fs,tabs,inst,\{post},\{pre}," +
  code(roles[f.index]) +
  ",\{post},[\{post}])"
}

///|
fn exact_contract(
  index : Int32,
  words : Array[String],
  extra : Array[String],
  params : Array[String],
  ret : Array[String],
  pre : String,
  post : String,
  req~ : String = "true",
  name~ : String = roles[index],
) -> Contract {
  let assertion = (args : Array[String], fact : String, mem : String) => {
    "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "args == \{values(args)} && (\{fact}) && (\{mem})(gs,ms,h)"
  }
  let vars = words.map(v => v + " : Word[32]") + extra + ["fp : " + rty]
  {
    name,
    index,
    vars,
    pre: assertion(params, req, pre),
    post: assertion(ret, "true", post),
  }
}

///|
fn io_contracts() -> Array[Contract] {
  let addr = "val(word_add((p : Word[32]),(j : Word[32])))"
  let other = "val(word_add((src : Word[32]),(i : Word[32])))"
  let packed = (x : String) => "serialise_i32((\{x} : Word[32]))"
  let mem = (s : String) => region(["pts(\{addr},\{s})"])
  let old = "(old : \{bs})"
  let data = "(data : \{bs})"
  let params = ["p", "j", "x"]
  let wr = ["p", "j", "x", "old"]
  let write = exact_contract(
    5,
    wr,
    [],
    params,
    [],
    mem(packed("old")),
    mem(packed("x")),
  )
  let read = exact_contract(
    6,
    ["p", "j", "old"],
    [],
    ["p", "j"],
    ["old"],
    mem(packed("old")),
    mem(packed("old")),
  )
  let half = exact_contract(
    1,
    params,
    ["old : " + bs],
    params,
    [],
    mem(old),
    mem("store_le16(val(x))"),
    req="LENGTH(old) == 2",
  )
  let pair = (s : String) => {
    region(["pts(\{addr},\{s})", "pts(\{other},\{data})"])
  }
  let size = "val((k : Word[32]))"
  let inside = "\{addr}+\{size} <= ms && \{other}+\{size} <= ms"
  let guarded = "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => (\{inside}) && (\{pair(old)})(gs,ms,h)"
  let cp = ["p", "j", "src", "i", "k"]
  let copy = exact_contract(
    2,
    cp,
    ["old : " + bs, "data : " + bs],
    cp,
    [],
    guarded,
    pair(data),
    req="LENGTH(old) == \{size} && LENGTH(data) == \{size} && \{addr}+\{size} <= 4294967296 && \{other}+\{size} <= 4294967296",
  )
  let h = "val((p : Word[32]))"
  let w = "val(word_add((p : Word[32]),word(98592)))"
  let clear_mem = (a : String, b : String) => {
    region(["pts(\{h},\{a})", "pts(\{w},\{b})"])
  }
  let zero = (n : Int32) => {
    "REPLICATE(val((word(\{n}) : Word[32])),(word_zx((word(0) : Word[32])) : Word[8]))"
  }
  let clear = exact_contract(
    3,
    ["p"],
    ["header : " + bs, "work : " + bs],
    ["p"],
    [],
    clear_mem("header", "work"),
    clear_mem(zero(256), zero(24)),
    req="LENGTH(header) == 256 && LENGTH(work) == 24 && \{h}+256 <= 4294967296 && \{w}+24 <= 4294967296",
  )
  let full = (s : String) => region(["pts(\{h},\{s})"])
  let mut out = old
  for i, n in [24, 16, 8, 0] {
    let b = if n == 0 { "x" } else { "word_jushr(x,word(\{n}))" }
    let off = if i == 0 { "val(j)" } else { "val(j)+\{i}" }
    out = "list_update(\{out},\{off},word_zx(\{b}))"
  }
  let be = exact_contract(
    4,
    params,
    ["old : " + bs],
    params,
    [],
    full(old),
    full(out),
    req="\{h}+LENGTH(old) <= 4294967296 && val(j)+3 < LENGTH(old)",
  )
  [half, copy, clear, be, write, read]
}

///|
fn Contract::abbrev(f : Contract, which : String) -> String {
  "se_" + f.name + "_" + which + "(" + f.terms().join(",") + ")"
}

///|
fn Contract::open_(f : Contract) -> Array[@kernel.Thm] {
  [thm("se_" + f.name + "_pre"), thm("se_" + f.name + "_post")]
}

///|
fn define_table(fs : Array[Contract]) -> Map[String, @kernel.Thm] raise {
  let props = "(inst : Inst),(a : Num),(P : \{@logic.fprop}),(Q : \{@logic.fprop})"
  let clauses = fs.map(f => {
    def("se_" + f.name + "_pre", f.abbrev("pre") + " == (" + f.pre + ")")
    def("se_" + f.name + "_post", f.abbrev("post") + " == (" + f.post + ")")
    let vars = f.vars.map(v => "∃ \{v}, ").join("")
    "(a == sfunc_ind(inst,\{f.index}) && (\{vars}P == \{f.abbrev("pre")} && Q == \{f.abbrev("post")}))"
  })
  def(
    "se_extra_spec",
    "se_extra_spec(\{props}) == (" + clauses.join(" || ") + ")",
  )
  def(
    "se_spec",
    "se_spec(\{props}) == (se_blocks_spec(inst,a,P,Q) || se_extra_spec(inst,a,P,Q))",
  )
  let specs = Map([])
  for k, f in fs {
    let vars = f.vars.map(v => tm("(arg_" + v + ")"))
    let goal = "∀ inst : Inst, " +
      f.bind() +
      "se_spec(inst,sfunc_ind(inst,\{f.index}),\{f.abbrev("pre")},\{f.abbrev("post")})"
    let named = lemma(
      "se_" + f.name + "_member",
      goal,
      seq(
        [@tactics.gen_tac] +
        vars.map(v => @tactics.x_gen_tac(v)) +
        [
          @tactics.conv_tac(@simp.rewr_conv(thm("se_spec"))),
          @tactics.disj2_tac,
          @tactics.conv_tac(@simp.rewr_conv(thm("se_extra_spec"))),
        ] +
        Array::make(k, @tactics.disj2_tac) +
        (if k + 1 == fs.length() { [] } else { [@tactics.disj1_tac] }) +
        [
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([@tactics.refl_tac, @tactics.all_tac]),
          ),
        ] +
        vars.map(@tactics.exists_tac) +
        [@tactics.conj_tac, @tactics.refl_tac],
      ),
    )
    specs[f.name] = @simp.pure_rewrite_rule(ths(f.open_()))(named)
  }
  let inclusion = lemma(
    "se_include_blocks",
    "∀ inst : Inst, ∀ a : Num, ∀ P : \{@logic.fprop}, ∀ Q : \{@logic.fprop}, " +
    "se_blocks_spec(inst,a,P,Q) → se_spec(inst,a,P,Q)",
    seq([strip, arw([thm("se_spec")])]),
  )
  let lift = (rule : @kernel.Thm, proof : @kernel.Thm) => {
    let (vs, _) = @basics.strip_forall(@kernel.concl(proof))
    @bool.genl(vs, @drule.match_mp(rule)(@bool.specl(vs, proof)))
  }
  for
    name in [
      "length", "pointer", "fold", "update", "crc", "encode_block", "fast_encode_block",
      "std_encode_block",
    ] {
    let orig = if name == "std_encode_block" {
      thm("se_blocks_" + name + "_spec")
    } else {
      lift(thm("enc_std_inherit"), thm("se_base_" + name + "_spec"))
    }
    let accepted = lift(inclusion, orig)
    @logic.record("se_" + name + "_member", accepted)
    let base = if name == "encode_block" {
      "se_store_" + name
    } else {
      "enc_" + name
    }
    specs[name] = @simp.pure_rewrite_rule(
      ths([thm(base + "_pre"), thm(base + "_post")]),
    )(accepted)
  }
  specs
}

///|
fn io_body(f : Contract) -> @kernel.Thm raise {
  let check = seq([arw([thm("length_list_update")]), @int.asm_arith_tac])
  if f.index == 2 {
    let assoc = @class.taut(tm("((a && b) && c) == (a && b && c)"))
    @logic.record(
      "se_copy_range",
      @simp.pure_rewrite_rule(ths([assoc]))(thm("st_memory_copy")),
    )
  }
  let rules = (if f.name == "be_cell" { ["se_store_at_base"] } else { [] }) +
    @logic.step_rules +
    ["se_store16", "se_clear_work"] +
    (if f.index == 2 { ["se_copy_range"] } else { [] })
  let test_ = seq([
    @tactics.conv_tac(@words.word_reduce_conv),
    arw([]),
    @int.asm_arith_tac,
  ])
  let vcs = match f.index {
    3 => [test_, test_]
    4 => Array::make(4, check)
    _ => []
  }
  @logic.sym_prove(
    "se_" + f.name + "_native",
    f.goal(),
    [],
    vcs,
    rules~,
    kind="theorem",
  )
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
fn se_beta() -> @equal.Conv {
  @equal.try_conv(@equal.redepth_conv(@equal.beta_conv))
}

///|
fn native_proof(
  f : Contract,
  body : @kernel.Thm,
  restrict : @kernel.Thm,
) -> @tactics.Tactic raise {
  let args = "(args : List[Value])"
  let actual = @bool.ispecl(
    @list.List((mod_args + f.terms() + [args]).map(tm)),
    body,
  )
  let native = stream_manifest.functions[f.index]
  let types = (n : Int32) => {
    if n == 0 {
      "(NIL : List[Valtype])"
    } else {
      "[" + Array::make(n, "T_num(T_i32)").join(",") + "]"
    }
  }
  let witnesses = [
    types(native.params.length()),
    types(native.results.length()),
    types(native.locals.length()),
    code(f.name_of_native()),
    "(\{f.zeros()} : List[Value])",
  ]
  seq(
    [@logic.subst_vars(), @simp.pure_rewrite_tac(ths(f.open_()))] +
    witnesses.map(s => @tactics.exists_tac(tm(s))) +
    [
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
          @logic.solve(
            seq([
              @tactics.x_gen_tac(tm(args)),
              @logic.beta_goal(),
              @tactics.match_mp_tac(restrict),
              @tactics.conj_tac,
              @tactics.first(
                @list.List([
                  @tactics.first_assum(t => @tactics.accept_tac(t)),
                  @tactics.accept_tac(@equal.conv_rule(se_beta(), actual)),
                ]),
              ),
            ]),
          ),
          @logic.solve(zeros_tac()),
          @logic.solve(arity_tac()),
        ]),
      ),
    ],
  )
}

///|
fn Contract::name_of_native(f : Contract) -> String {
  roles[f.index]
}

///|
fn link_table(
  fs : Array[Contract],
  bodies : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let su = "∀ n : Num, specs_ok(n,se_spec(inst),fs,tabs,inst)"
  let child = "specs_ok(n,se_extra_spec(inst),fs,tabs,inst)"
  let join = lemma(
    "se_join_specs",
    mod_vars +
    "∀ n : Num, se_natives(inst,fs) && " +
    child +
    " → specs_ok(n,se_spec(inst),fs,tabs,inst)",
    seq([
      gen,
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      @tactics.mp_tac(at("se_shared_specs", mod_args)),
      arw([thm("specs_ok"), thm("se_spec")]),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("specs_ok")]))),
      strip,
      @tactics.first_assum(t => {
        @logic.solve(seq([@tactics.match_mp_tac(t), arw([])]))
      }),
    ]),
  )
  let ty = @logic.sassn
  let tail = "(inst),fs,tabs,inst,rp,p,ops,q,labs)"
  let restrict = lemma(
    "se_body_restrict",
    mod_vars +
    "∀ rp : \{ty}, ∀ p : \{ty}, ∀ ops : List[B_e], ∀ q : \{ty}, ∀ labs : List[\{ty}], " +
    "se_natives(inst,fs) && sl_triple_g(se_spec" +
    tail +
    " → sl_triple_g(se_extra_spec" +
    tail,
    seq([
      rw([thm("sl_triple_g")]),
      strip,
      @tactics.first_assum(@tactics.match_mp_tac),
      @tactics.conj_tac,
      @tactics.try_tac(@tactics.match_mp_tac(join)),
      arw([]),
    ]),
  )
  let valid = lemma(
    "se_extra_specs",
    mod_vars + "se_natives(inst,fs) → (∀ n : Num, " + child + ")",
    seq([
      gen,
      @tactics.disch_then(t => {
        seq([
          @tactics.assume_tac(t),
          @tactics.strip_assume_tac(
            @simp.pure_rewrite_rule(ths([thm("se_natives")]))(t),
          ),
        ])
      }),
      @tactics.match_mp_tac(thm("sl_funs_g")),
      gen,
      @simp.pure_rewrite_tac(ths([thm("se_extra_spec")])),
      @tactics.thenl(
        strip,
        @list.List(fs.mapi((k, f) => native_proof(f, bodies[k], restrict))),
      ),
    ]),
  )
  lemma(
    "se_module_specs",
    mod_vars + "se_natives(inst,fs) → (" + su + ")",
    seq([
      strip,
      @tactics.match_mp_tac(join),
      arw([]),
      @tactics.mp_tac(@bool.ispecl(@list.List(mod_args.map(tm)), valid)),
      arw([]),
      @tactics.disch_then(t => @tactics.match_accept_tac(t)),
    ]),
    kind="theorem",
  )
}

///|
fn link_stream() -> Unit raise {
  shared_calls()
  guard_rules()
  init_cell_rules()
  dictionary_rules()
  id_rule()
  sum_four()
  tail_rules()
  sync_tail_rules()
  validation_rules()
  let ios = io_contracts() + [be_cell_contract()]
  let report = report_contract()
  let aliases = [
    "fold", "encode_block", "fast_encode_block", "std_encode_block",
  ]
  let guards = [
    short_contract(29),
    short_contract(26),
    rejected_init(),
    validation_contract(),
  ]
  let framing : Array[Framing] = [
    { fmt: 1, dict: true, },
    { fmt: 0, dict: true, },
    { fmt: 0, dict: false, },
    { fmt: 1, dict: false, },
    { fmt: 2, dict: false, },
  ]
  let active = framing.map(s => s.active())
  let idle : Array[FirstExit] = [
    { phase: 0, pending: true, fill: None, },
    { phase: 1, pending: true, fill: None, },
    { phase: 2, pending: true, fill: None, },
    { phase: 1, pending: false, fill: None, },
    { phase: 2, pending: false, fill: None, },
    { phase: 3, pending: false, fill: None, },
  ]
  fill_rules()
  for fmt in [0, 1, 2] {
    idle.push({ phase: 1, pending: false, fill: Some(fmt), })
  }
  let emissions : Array[Emission] = []
  for mode in [1, 2, 0] {
    emissions.push({ last: true, format: 0, mode, committed: false, })
    emissions.push({ last: false, format: 0, mode, committed: false, })
    for format in [1, 2] {
      emissions.push({ last: true, format, mode, committed: false, })
    }
  }
  let exits = idle.map(i => i.contract())
  let sync_emits = [
    sync_empty_contract(),
    sync_block_contract(0),
    sync_block_contract(1),
    sync_block_contract(2),
  ]
  let fs = ios +
    [report] +
    aliases.map(adapter_contract) +
    guards +
    guards.map(as_export) +
    active +
    active.map(as_export) +
    exits +
    exits.map(as_export) +
    emissions.map(e => e.contract()) +
    sync_emits
  let ctx : Calls = { specs: define_table(fs), bounds: {}, }
  let bodies = ios.map(io_body)
  for i, f in ios {
    ctx.add(
      f,
      bodies[i],
      @logic.term_of_bound(module_ok(), @bool.spec_all(bodies[i])),
    )
  }
  bodies.push(report_body(ctx, report))
  let pass = validated_prefix(ctx)
  for target in aliases {
    bodies.push(adapter_body(ctx, fs[bodies.length()], target))
  }
  for f in guards {
    bodies.push(
      match f.name {
        "init_entry_reject" => reject_init_body(ctx, f)
        "step_entry_reject" => validation_body(ctx, f)
        _ => short_body(ctx, f)
      },
    )
  }
  for f in guards {
    bodies.push(export_body(ctx, f))
  }
  for s in framing {
    bodies.push(init_body(ctx, s))
  }
  for s in framing {
    bodies.push(export_body(ctx, s.active(), args=s.params()))
  }
  for i in idle {
    bodies.push(exit_body(ctx, i, pass))
  }
  for i in idle {
    bodies.push(export_body(ctx, i.contract(), args=i.params()))
  }
  for e in emissions {
    bodies.push(emit_body(ctx, e))
  }
  bodies.push(sync_empty_body(ctx))
  for mode in [0, 1, 2] {
    bodies.push(sync_block_body(ctx, mode))
  }
  ctx.close(link_table(fs, bodies))
  image_rules()
  for f in guards {
    whole_call(ctx, f)
  }
  for s in framing {
    whole_call(ctx, s.active(), framing=s)
  }
  for i in idle {
    whole_call(ctx, i.contract(), idle=i)
  }
}

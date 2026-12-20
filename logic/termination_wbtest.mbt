///|
fn empty_stack_vc() -> @tactics.Tactic raise {
  let nil = @tactics.prove(
    tm("∃ vs : List[Value], (NIL : List[Value]) == vs"),
    seq([@tactics.exists_tac(tm("(NIL : List[Value])")), term_rw([])]),
  )
  @tactics.accept_tac(@equal.conv_rule(norm_conv(), nil))
}

///|
/// The closed instance uses one empty memory. The proof of divergence
/// works for every store and frame, by exhibiting the two-step cycle.
test "loop br 0 is safe and unbounded" {
  load()
  let op = "Loop(Tbv(NONE),[Br(0)])"
  let code = "[Basic(\{op})]"
  let label = "[Label(0,\{code},[Basic(Br(0))])]"
  let inv = "(lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => lc == NIL && (R : \{rty})(gs,ms,h)"
  let safe = sym_prove(
    "forever_safe",
    "∀ R : \{rty}, sl_triple(st(NIL,NIL,R),[\{op}],st(NIL,NIL,R))",
    [inv],
    [empty_stack_vc()],
  )
  assert_true(@kernel.hyp(safe).is_empty())
  let sf = ["(s : Wstore)", "(f : Wframe)"]
  let lists = [@lists.thm("MAP"), @lists.thm("APPEND"), @lists.thm("LENGTH")]
  let enter = @bool.gen_all(
    @simp.rewrite_rule(ths(lists))(
      term_at(
        thm("loop_step"),
        sf + ["(NIL : List[Value])", "(NONE : Option[Valtype])", "[Br(0)]"],
      ),
    ),
  )
  let rs = @bool.conjuncts_rule(@wasm.thm("reduce_simple_rules")).to_array()
  let back = @tactics.prove(
    tm("∀ s : Wstore, ∀ f : Wframe, reduce(s,f,\{label},s,f,\{code})"),
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.match_mp_tac(thm("abort_reduce_simple")),
      @tactics.mp_tac(
        term_at(rs[29], [
          "LBase(NIL,NIL)", "0", "0", "[Basic(Br(0))]", "(NIL : List[Value])", code,
        ]),
      ),
      term_rw(
        [@wasm.thm("lfilled_eq"), @wasm.thm("lh_depth"), @wasm.thm("lfill")] +
        lists,
      ),
    ]),
  )
  let cycle = @tactics.prove(
    tm(
      "∀ b : Num, ∀ s : Wstore, ∀ f : Wframe, !bounded(b,(s,f,\{code})) && !bounded(b,(s,f,\{label}))",
    ),
    seq([
      @nums.induct_tac,
      term_rw([thm("bounded_zero"), thm("bounded_suc")]),
      @meson.asm_meson_tac(ths([enter, back])),
    ]),
  )
  let s = "Wstore(NIL,NIL,[(Limit_t(0,NONE),NIL)],NIL,NIL,NIL)"
  let f = "Wframe(NIL,Inst(NIL,NIL,NIL,[0],NIL,NIL,NIL))"
  let never = @bool.gen(
    tm("(b : Num)"),
    @bool.conjunct1(term_at(cycle, ["(b : Num)", s, f])),
  )
  assert_true(@kernel.hyp(never).is_empty())
  assert_true(
    @basics.aconv(
      @kernel.concl(never),
      tm("∀ b : Num, !bounded(b,(\{s},\{f},\{code}))"),
    ),
  )
  @testkit.check_axioms()
}

///|
fn counter(n : String) -> String {
  "V_num(ConstInt32(word(\{n})))"
}

///|
fn count_locals(
  index : Int32,
  n : String,
  outer~ : String = "(v : Value)",
) -> String {
  if index == 1 {
    "[\{outer},\{counter(n)}]"
  } else {
    "[\{counter(n)},\{counter("0")}]"
  }
}

///|
fn countdown(index : Int32) -> String {
  "[Local_get(\{index}),EConstNum(ConstInt32(word(1))),Binop(T_i32,Binop_i(Sub)),Local_tee(\{index}),Br_if(0)]"
}

///|
fn count_inv(index : Int32, outer~ : String = "(v : Value)") -> String {
  "(lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => (lc == \{count_locals(index,"2",outer~)} || lc == \{count_locals(index,"1",outer~)}) && emp(h)"
}

///|
fn count_vcs(
  generic~ : Bool = false,
  discard_locals~ : Bool = false,
) -> Array[@tactics.Tactic] raise {
  let impossible = (fact : String) => {
    seq([
      @tactics.undisch_tac(tm(fact)),
      @tactics.conv_tac(@words.word_reduce_conv),
      term_rw([]),
    ])
  }
  let first = impossible("(word_sub(word(2),word(1)) : \{w32}) == word(0)")
  let last = impossible("!((word_sub(word(1),word(1)) : \{w32}) == word(0))")
  let stack = empty_stack_vc()
  if discard_locals {
    return [stack, last]
  }
  if generic {
    [@int.arith_tac, stack, first, @int.arith_tac, last]
  } else {
    [stack, first, last]
  }
}

///|
let count_mem = "(gs : List[Value]) => (ms : Num) => emp"

///|
fn count_state(index : Int32, n : String) -> String {
  "st(NIL,\{count_locals(index,n)},\{count_mem})"
}

///|
/// Freeze the counter at r+1. The only possible re-entry has counter 1
/// and comes from r=1. The same proof works at either nesting level.
fn count_body(index : Int32, ok : @kernel.Thm) -> @kernel.Thm raise {
  let vars = if index == 1 { "∀ v : Value, " } else { "" }
  let pre = count_state(index, "r+1")
  let post = count_state(index, "0")
  let back = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => vs == NIL && lc == \{count_locals(index,"1")} && r == 1 && emp(h)"
  let cases = arith("∀ r : Num, r <= 1 → r == 0 || r == 1")
  let vc = seq([
    @tactics.first_assum(th => {
      @tactics.strip_assume_tac(@drule.match_mp(cases)(th))
    }),
    subst_only("r"),
    @tactics.repeat_tac(@tactics.pop_assum(th => @tactics.mp_tac(th))),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
    @tactics.conv_tac(@words.word_reduce_conv),
    term_rw([]),
  ])
  let name = "count_dec_\{index}"
  // The same open body theorem is used by both total-correctness tests.
  let safe = if thms.contains(name) {
    thm(name)
  } else {
    sym_prove(
      name,
      "∀ G : \{specs_ty}, \{term_mod}\{vars}∀ r : Num, r <= 1 → sl_triple_g(G,fs,tabs,inst,\{sa_false},\{pre},\{countdown(index)},\{post},[\{back}])",
      [],
      [vc],
      kind="lemma",
    )
  }
  let dec = @bool.undisch(@bool.spec_all(safe))
  total_g(dec, term_of_bound(ok, dec))
}

///|
fn count_loop(
  ok : @kernel.Thm,
  body : @kernel.Thm,
  index : Int32,
) -> @kernel.Thm raise {
  let enter = (n : String) => {
    seq([
      term_rw([thm("st")]),
      @tactics.repeat_tac(@tactics.strip_tac),
      @tactics.exists_tac(tm(n)),
      term_asm([]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      term_rw([]),
    ])
  }
  loop_term(
    ok,
    body,
    tm("(r : Num)"),
    tm("1"),
    tm(count_state(index, "2")),
    enter("0"),
    enter("1"),
  )
}

///|
fn count_rules() -> Array[@kernel.Thm] raise {
  [
    @words.word_rule(tm("(word_sub(word(2),word(1)) : \{w32}) == word(1)")),
    @words.word_rule(tm("(word_sub(word(1),word(1)) : \{w32}) == word(0)")),
  ]
}

///|
fn inner_safe() -> @kernel.Thm raise {
  sym_prove(
    "count_inner",
    "\{env_vars()}∀ ls : List[\{sassn}], ∀ v : Value, sl_triple_g(G,fs,tabs,inst,rp,\{count_state(1,"2")},[Loop(Tbv(NONE),\{countdown(1)})],\{count_state(1,"0")},ls)",
    [count_inv(1)],
    count_vcs(generic=true),
    rws=count_rules(),
    kind="lemma",
  )
}

///|
test "two nested countdowns have a closed total triple" {
  load()
  let specs = tm(
    "∀ n : Num, specs_ok(n,(G : \{specs_ty}),(fs : List[Cl]),(tabs : List[(Tab_t,List[V_ref])]),(inst : Inst))",
  )
  let ok = @kernel.assume_rule(specs)
  let inner = inner_safe()
  let term = count_loop(ok, count_body(1, ok), 1)
  let dec = count_body(0, ok)
  let a = @basics.strip_comb(@kernel.concl(dec)).1.to_array()
  let v = tm(counter("(r : Num)+1"))
  let use_inner = @bool.ispecl(@list.List(a[:5].to_owned() + [a[8], v]), inner)
  let inner_term = @bool.spec(v, @bool.gen(tm("(v : Value)"), term))
  let inside = total_g(use_inner, inner_term)
  let init = "[EConstNum(ConstInt32(word(2))),Local_set(1)]"
  let args = a[:6].to_owned() +
    [tm(init), triple_l_terms(@kernel.concl(use_inner)).0, a[8]]
  let prefix = @basics.list_mk_icomb("sl_triple_g", @list.List(args))
  let set = @bool.spec_all(
    sym_prove_term(
      "count_reset",
      @bool.list_mk_forall(@kernel.frees(prefix), prefix),
      [],
      [],
      kind="lemma",
    ),
  )
  let body = total_seq(
    ok,
    total_g(set, term_of_bound(ok, set)),
    total_seq(ok, inside, dec),
  )
  let outer = count_loop(ok, body, 0)
  let bs = @basics.strip_comb(@kernel.concl(outer)).1.to_array()[4]
  let inner_code = "[Loop(Tbv(NONE),\{countdown(1)})]"
  let expected = tm(
    "[Loop(Tbv(NONE),APPEND(\{init},APPEND(\{inner_code},\{countdown(0)})))]",
  )
  assert_true(
    @basics.aconv(bs, @equal.rhs(@kernel.concl(norm_conv()(expected)))),
  )
  let safe = sym_prove(
    "count_nested_safe",
    "∀ G : \{specs_ty}, \{term_mod}sl_triple_g(G,fs,tabs,inst,\{sa_false},\{count_state(0,"2")},\{show(bs)},\{count_state(0,"0")},NIL)",
    [count_inv(0)],
    count_vcs(),
    chunks=[inner],
    rws=count_rules(),
    kind="lemma",
  )
  let total = total_g(@bool.spec_all(safe), outer)
  let none = tm("(a : Num) => (P : \{fprop}) => (Q : \{fprop}) => false")
  let conditional = @bool.spec(
    none,
    @bool.gen(tm("(G : \{specs_ty})"), @bool.disch(specs, total)),
  )
  let valid = @tactics.prove(
    @basics.dest_imp(@kernel.concl(conditional)).0,
    term_rw([thm("specs_ok")]),
  )
  let closed = @bool.gen_all(@bool.mp(conditional, valid))
  assert_true(@kernel.frees(@kernel.concl(closed)).is_empty())
  assert_true(@kernel.hyp(closed).is_empty())
  assert_true(@basics.aconv(@kernel.rand(@kernel.concl(total)), tm("44")))
  @testkit.check_axioms()
}

///|
/// The caller supplies two i32 arguments to a native function whose
/// second argument counts down to zero. Instantiate whole adequacy on
/// the literal module, stack and empty memory, with no external specs.
test "a native call to a countdown is totally adequate" {
  load()
  let vs = "[\{counter("7")},\{counter("2")}]"
  let prop = (args : String) => {
    "((xs : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => xs == \{args} && emp(h))"
  }
  let p = prop(vs)
  let q = prop("NIL")
  let inst = "Inst(NIL,[0],NIL,[0],NIL,NIL,NIL)"
  let code = "[Loop(Tbv(NONE),\{countdown(1)})]"
  let types = "[T_num(T_i32),T_num(T_i32)]"
  let fn0 = "Func_native(\{inst},Tf(\{types},NIL),NIL,\{code})"
  let fs = "[\{fn0}]"
  let tabs = "(NIL : List[(Tab_t,List[V_ref])])"
  let g = "count_spec"
  def(
    g,
    "count_spec((a : Num),(P : \{fprop}),(Q : \{fprop})) == (a == sfunc_ind(\{inst},0) && P == \{p} && Q == \{q})",
  )
  let env = [g, fs, tabs, inst]
  let post = body_post(q)
  let pre = body_pre(p, "args", "NIL")
  let safe = sym_prove(
    "count_callee",
    "∀ args : List[Value], sl_triple_g(\{env.join(",")},\{post},\{pre},\{code},\{post},[\{post}])",
    [count_inv(1, outer=counter("7"))],
    count_vcs(discard_locals=true),
    rws=count_rules(),
    kind="lemma",
  )
  let calc = @wasm.compute_conv([
    thm("emp"),
    thm("heap_of"),
    thm("globs_ok"),
    @pair.thm("SND"),
    @bool.conjunct1(@arith.thm("LT")),
  ])
  let compute = seq([@tactics.conv_tac(calc), term_rw([])])
  let native = @tactics.prove(
    tm("EL(sfunc_ind(\{inst},0),\{fs}) == \{fn0}"),
    compute,
  )
  let init = term_rw([
    @wasm.thm("n_zeros"),
    @lists.thm("MAP"),
    @wasm.thm("those"),
  ])
  let arity = seq([
    @tactics.repeat_tac(@tactics.gen_tac),
    beta_goal(),
    @tactics.repeat_tac(@tactics.strip_tac),
    term_asm([@lists.thm("LENGTH")]),
  ])
  let witness = [
    types, "(NIL : List[Valtype])", "(NIL : List[Valtype])", code, "(NIL : List[Value])",
  ]
  let ok = lemma(
    "count_specs_ok",
    "∀ n : Num, specs_ok(n,\{env.join(",")})",
    seq(
      [
        @tactics.match_mp_tac(thm("sl_funs_g")),
        @tactics.repeat_tac(@tactics.gen_tac),
        term_rw([thm(g)]),
        @tactics.repeat_tac(@tactics.strip_tac),
        subst_vars(),
      ] +
      witness.map(t => @tactics.exists_tac(tm(t))) +
      [
        term_split([
          @tactics.accept_tac(native),
          init,
          arity,
          arity,
          @tactics.accept_tac(safe),
        ]),
      ],
    ),
  )
  let generic = tm(
    "∀ n : Num, specs_ok(n,(G : \{specs_ty}),(fs : List[Cl]),(tabs : List[(Tab_t,List[V_ref])]),(inst : Inst))",
  )
  let context = @kernel.assume_rule(generic)
  let ranked = count_loop(context, count_body(1, context), 1)
  let params = [
    "(G : \{specs_ty})",
    "(fs : List[Cl])",
    "(tabs : List[(Tab_t,List[V_ref])])",
    "(inst : Inst)",
    "(v : Value)",
  ]
  let bound = @bool.mp(
    term_at(
      @bool.genl(@list.List(params.map(tm)), @bool.disch(generic, ranked)),
      env + [counter("7")],
    ),
    ok,
  )
  let base = @basics.strip_comb(@kernel.concl(bound)).1.to_array()
  let actual = triple_l_terms(@kernel.concl(@bool.spec_all(safe))).0
  let strengthen = @bool.ispecl(
    @list.List(base[:4].to_owned() + [actual, base[4], base[5]]),
    thm("sl_term_pre"),
  )
  let entail = @tactics.prove(
    @basics.dest_conj(@basics.dest_imp(@kernel.concl(strengthen)).0).0,
    seq([
      term_rw([thm("st")]),
      @tactics.repeat_tac(@tactics.strip_tac),
      subst_vars(),
      term_asm([@lists.thm("APPEND")]),
    ]),
  )
  let total = @bool.gen(
    tm("(args : List[Value])"),
    total_g(
      @bool.spec_all(safe),
      @bool.mp(strengthen, @bool.conj(entail, bound)),
    ),
  )
  let spec = @tactics.prove(
    tm("count_spec(sfunc_ind(\{inst},0),\{p},\{q})"),
    term_rw([thm(g)]),
  )
  let nil = "(NIL : List[Value])"
  let call = call_term(
    ok,
    spec,
    native,
    total,
    tm(nil),
    tm(nil),
    tm(nil),
    init,
    arity,
  )
  let partial = @bool.mp(
    term_at(
      thm("sl_call_g"),
      env + [sa_false, "0", p, q, nil, nil, "(NIL : List[\{sassn}])"],
    ),
    spec,
  )
  let safe_call = @drule.match_mp(thm("sl_triple_m_of_g"))(
    @bool.conj(ok, partial),
  )
  let a = @basics.strip_comb(@kernel.concl(call)).1.to_array()
  let start = [
    "0",
    "Wstore(\{fs},NIL,[(Limit_t(0,NONE),NIL)],NIL,NIL,NIL)",
    "Wframe(NIL,\{inst})",
    vs,
  ].map(tm)
  let rule = @bool.ispecl(@list.List(a + start), thm("sl_term_whole"))
  let initial = @tactics.prove(
    @basics.dest_conj(@basics.dest_imp(@kernel.concl(rule)).0).1,
    seq([
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          solve(compute),
          seq([beta_goal(), @tactics.exists_tac(tm(vs)), compute]),
        ]),
      ),
    ]),
  )
  let fuel = @bool.mp(rule, @bool.conj(call, initial))
  let adequacy = @bool.ispecl(
    @list.List(a + start + [triple_l_terms(@kernel.concl(partial)).2]),
    thm("sl_total_adequate_whole"),
  )
  // Whole adequacy appends the bound to the initial-state facts.
  fn join(h : @kernel.Thm, last : @kernel.Thm) -> @kernel.Thm raise {
    if @basics.is_conj(@kernel.concl(h)) {
      @bool.conj(@bool.conjunct1(h), join(@bool.conjunct2(h), last))
    } else {
      @bool.conj(h, last)
    }
  }
  let closed = @bool.mp(adequacy, @bool.conj(safe_call, join(initial, fuel)))
  assert_true(@kernel.hyp(closed).is_empty())
  assert_true(@kernel.frees(@kernel.concl(closed)).is_empty())
  assert_true(@basics.aconv(a[5], tm("18")))
  @testkit.check_axioms()
}

///|
/// Exercise the structural prover independently of the symbolic executor.
/// The longer arm costs four steps, then add three for if and two for block.
test "the termination interface is closed and scalar bounds compose" {
  load()
  let mut found = false
  for e in entries {
    if e.loc.has_prefix("logic/termination") && e.th is Some(th) {
      found = true
      assert_true(@kernel.hyp(th).is_empty(), msg=e.name)
      // Definitions use schematic parameters in the HOL interface.
      if e.kind != "definition" {
        assert_true(@kernel.frees(@kernel.concl(th)).is_empty(), msg=e.name)
      }
    }
  }
  assert_true(found)
  let code = @wasm.code_of_wat(
    (
      #|block
      #|  i32.const 1
      #|  if
      #|    local.get 0
      #|    local.tee 0
      #|    drop
      #|  else
      #|    nop
      #|  end
      #|end
    ),
  )
  let bound = step_bound(code)
  assert_true(@kernel.hyp(bound).is_empty())
  assert_true(
    @basics.aconv(@kernel.concl(bound), tm("step_bound(\{show(code)},9)")),
  )
  @testkit.check_axioms()
}

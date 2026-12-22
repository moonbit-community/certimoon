///|
/// A cut in the extracted body. Keep the same module, return assertion
/// and labels as its safety proof, including the early error returns.
fn segment(
  name : String,
  body : @kernel.Thm,
  p : @kernel.Term,
  ops : Array[@kernel.Term],
  q : @kernel.Term,
  afters~ : Array[String] = [],
  vcs~ : Array[@tactics.Tactic] = [],
  rws~ : Array[@kernel.Thm] = [],
  condition~ : @kernel.Term? = None,
) -> @kernel.Thm raise {
  let (vars, triple) = @basics.strip_forall(@kernel.concl(body))
  let a = @basics.strip_comb(triple).1.to_array()
  let bs = @lists.mk_list(@list.List(ops), @kernel.type_of(tm("Drop")))
  let goal = @basics.list_mk_icomb(
    "sl_triple_g",
    @list.List(a[:5].to_owned() + [p, bs, q, a[8]]),
  )
  let goal = match condition {
    Some(t) => @bool.mk_imp(t, goal)
    None => goal
  }
  @bool.spec_all(
    @logic.sym_prove_term(
      "zlib_" + name,
      @bool.list_mk_forall(vars, goal),
      [],
      vcs,
      afters~,
      rws~,
      kind="lemma",
    ),
  )
}

///|
/// At each cut only normal completion reaches the remainder. For a
/// return the safety proof for the prefix already handles the exit.
fn prepend_bounds(
  ok : @kernel.Thm,
  steps : Array[(@kernel.Thm, @kernel.Thm)],
  tail : @kernel.Thm,
) -> @kernel.Thm raise {
  let mut result = tail
  for i = steps.length() - 1; i >= 0; i = i - 1 {
    result = @logic.term_seq(ok, steps[i].0, steps[i].1, result)
  }
  result
}

///|
/// Prove termination bottom up. The hypothesis discharged at each call
/// is the same five native equations used to establish module safety.
fn module_bounds(
  funcs : Array[FunctionSpec],
  bodies : Array[@kernel.Term],
  safety : Array[@kernel.Thm],
  specs : Array[@kernel.Thm],
  module_th : @kernel.Thm,
  finish : Fragment,
  inflate : Fragment,
) -> Unit raise {
  let mod_th = @bool.spec_all(module_th)
  let table = @kernel.assume_rule(@basics.dest_imp(@kernel.concl(mod_th)).0)
  let ok = @bool.mp(mod_th, table)
  let ns = @bool.conjuncts_rule(table).to_array()
  let vs = tm("(vs0 : List[Value])")
  let lc = tm("(lc0 : List[Value])")
  for entry in zlib_manifest.bottom_up() {
    let i = entry.ordinal
    let f = funcs[i]
    let safe = @bool.spec_all(safety[i])
    let term = if f.name == "length" {
      @logic.term_of_bound(ok, safe)
    } else {
      let raw = if f.name == "finish" || f.name == "member" {
        @bool.prove_hyp(ok, (if f.name == "finish" { finish } else { inflate }).term)
      } else {
        caller_bound(table, ok, safety[i], bodies[i], specs, f)
      }
      // sl_term has the body as its penultimate argument. Fold just
      // that occurrence, avoiding a rewrite net over the full Wasm AST.
      let code = @equal.sym(thm(f.code()))
      @equal.conv_rule(@equal.rator_conv(@equal.rand_conv(_ => code)), raw)
    }
    let total = @bool.gen(
      tm("(args : List[Value])"),
      @logic.total_g(safe, term),
    )
    let call = @logic.call_term(
      ok,
      @bool.spec_all(specs[i]),
      ns[i],
      total,
      vs,
      lc,
      tm("(\{f.zeros()} : List[Value])"),
      zeros_tac(),
      arity_tac(),
    )
    let vars = @basics.strip_forall(@kernel.concl(safety[i])).0.to_array()
    let closed = @bool.genl(
      @list.List(vars[:vars.length() - 1].to_owned() + [vs, lc]),
      @bool.disch(@kernel.concl(table), call),
    )
    @logic.record("zlib_" + f.name + "_call_term", closed)
  }
}

///|
/// The optimizer keeps the earlier arguments on the stack during length calls.
fn bounded_call(
  table : @kernel.Thm,
  body : @kernel.Thm,
  specs : Array[@kernel.Thm],
  call : (Int32, Array[String]),
  locals : Array[String],
  prefix~ : Array[String] = [],
) -> (@kernel.Thm, @kernel.Thm) raise {
  let a = @basics.strip_comb(@kernel.concl(@bool.spec_all(body))).1.to_array()
  let (j, args) = call
  let spec = specialize(specs[j], args)
  let pq = @basics.strip_comb(@kernel.concl(spec)).1.to_array()
  let stack = tm("(\{values(prefix)} : List[Value])")
  let lc = tm(values(locals))
  let inst = a[1:4].to_owned() + args[1:].to_owned().map(tm) + [stack, lc]
  let term = @bool.mp(
    @bool.ispecl(
      @list.List(inst),
      thm("zlib_" + functions()[j].name + "_call_term"),
    ),
    table,
  )
  let rule = @bool.ispecl(
    @list.List(
      a[:5].to_owned() + [tm(zlib_manifest.functions[j].index.to_string()), pq[2], pq[3], stack, lc, a[8]],
    ),
    thm("sl_call_g"),
  )
  (@bool.mp(rule, spec), term)
}

///|
/// On the negative path the dispatcher simply returns the member error.
/// Only the other path owns the cells required by the finish call.
fn dispatch_if(
  table : @kernel.Thm,
  ok : @kernel.Thm,
  body : @kernel.Thm,
  op : @kernel.Term,
  specs : Array[@kernel.Thm],
  finish : (Int32, Array[String]),
  locals : Array[String],
) -> @kernel.Thm raise {
  let ins = @basics.strip_comb(op).1.to_array()
  let ot = @kernel.rand(ins[0])
  let nil = tm("(NIL : List[Value])")
  let lc = values(locals)
  let mem = region(
    "(h : \{heap}) => (\{post_facts}) && \{memory(written,frame)}(h)",
  )
  let p = tm("st(NIL,\{lc},\{mem})")
  let c = "wasm_bool(word_ilt(\{member_result},word(0)))"
  let cond = tm("\{c} == word(0)")
  let yes = segment(
    "dispatch_error",
    body,
    p,
    @basics.dest_list(ins[1]).to_array(),
    tm("st(\{values([member_result])},\{lc},\{mem})"),
  )
  let yes = @logic.block_term(
    ok,
    @logic.total_g(yes, @logic.term_of_bound(ok, yes)),
    nil,
    ot,
  )
  let (safe, term) = bounded_call(table, body, specs, finish, locals)
  let ops = @basics.dest_list(ins[2]).to_array()
  let pre = @logic.triple_l_terms(@kernel.concl(safe)).0
  let no = @bool.undisch(
    segment(
      "dispatch_finish",
      body,
      p,
      ops[:ops.length() - 1].to_owned(),
      pre,
      condition=Some(cond),
      vcs=[finish_pre()],
      rws=star_rules(),
    ),
  )
  let arm = @logic.total_seq(
    ok,
    @logic.total_g(no, @logic.term_of_bound(ok, no)),
    @logic.total_g(safe, term),
  )
  let no = @logic.block_term(ok, arm, nil, ot)
  let bound = @logic.if_term(
    @bool.disch(@bool.mk_neg(cond), yes),
    @bool.disch(cond, no),
  )
  @simp.pure_rewrite_rule(ths([@lists.thm("APPEND")]))(bound)
}

///|
/// Both MoonBit-generated functions consist of scalar prefixes and
/// direct calls. The dispatcher ends in a conditional with one more call.
fn caller_bound(
  table : @kernel.Thm,
  ok : @kernel.Thm,
  body : @kernel.Thm,
  code : @kernel.Term,
  specs : Array[@kernel.Thm],
  f : FunctionSpec,
) -> @kernel.Thm raise {
  let dispatch = f.name == "dispatch"
  let calls = if dispatch {
    dispatch_calls(f)
  } else {
    [(role("dispatch").ordinal, ["(inst : Inst)"] + f.terms())]
  }
  let locals = ["src", "dst", "work"] + Array::make(f.locals, zero)
  let ops = @basics.dest_list(code).to_array()
  let mut pre = @logic.triple_l_terms(@kernel.concl(@bool.spec_all(body))).0
  let steps = []
  let mut start = 0
  let mut k = 0
  for i, op in ops {
    if @logic.head_name(op) != "Call" {
      continue
    }
    let prefix = if dispatch && k < 3 {
      reg_vars[:2 * k + 1].to_owned()
    } else {
      []
    }
    let (safe, term) = bounded_call(
      table,
      body,
      specs,
      calls[k],
      locals,
      prefix~,
    )
    let (entry, _, exit, _) = @logic.triple_l_terms(@kernel.concl(safe))
    let prefix = segment(
      f.name + "_args_\{k}",
      body,
      pre,
      ops[start:i].to_owned(),
      entry,
      rws=borrow_rules() + star_rules(),
    )
    steps.push((prefix, @logic.term_of_bound(ok, prefix)))
    steps.push((safe, term))
    pre = exit
    start = i + 1
    k += 1
  }
  let tail = if dispatch {
    locals[3] = member_result
    let at = ops.length() - 1
    let arm = dispatch_if(table, ok, body, ops[at], specs, calls[k], locals)
    let entry = @basics.strip_comb(@kernel.concl(arm)).1.to_array()[3]
    let sign = segment(
      "dispatch_sign",
      body,
      pre,
      ops[start:at].to_owned(),
      entry,
      rws=star_rules(),
    )
    steps.push((sign, @logic.term_of_bound(ok, sign)))
    arm
  } else {
    steps.pop().unwrap().1
  }
  prepend_bounds(ok, steps, tail)
}

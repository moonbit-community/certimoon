///|
/// A cut in the extracted body. Keep the same module, return assertion
/// and labels as its safety proof, including the short-buffer return.
fn segment(
  name : String,
  body : @kernel.Thm,
  p : @kernel.Term,
  ops : Array[@kernel.Term],
  q : @kernel.Term,
) -> @kernel.Thm raise {
  let (vars, triple) = @basics.strip_forall(@kernel.concl(body))
  let a = @basics.strip_comb(triple).1.to_array()
  let bs = @lists.mk_list(@list.List(ops), @kernel.type_of(tm("Drop")))
  let goal = @basics.list_mk_icomb(
    "sl_triple_g",
    @list.List(a[:5].to_owned() + [p, bs, q, a[8]]),
  )
  @bool.spec_all(
    @logic.sym_prove_term(
      "crc32_" + name,
      @bool.list_mk_forall(vars, goal),
      [],
      [],
      rws=star_rules(),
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
/// is the same seven native equations used to establish module safety.
fn module_bounds(
  funcs : Array[FunctionSpec],
  bodies : Array[@kernel.Term],
  safety : Array[@kernel.Thm],
  specs : Array[@kernel.Thm],
  module_th : @kernel.Thm,
  fold : Fragment,
  fill : Fragment,
) -> Unit raise {
  let mod_th = @bool.spec_all(module_th)
  let table = @kernel.assume_rule(@basics.dest_imp(@kernel.concl(mod_th)).0)
  let ok = @bool.mp(mod_th, table)
  let ns = @bool.conjuncts_rule(table).to_array()
  let vs = tm("(vs0 : List[Value])")
  let lc = tm("(lc0 : List[Value])")
  for entry in crc32_manifest.bottom_up() {
    let i = entry.ordinal
    let f = funcs[i]
    let safe = @bool.spec_all(safety[i])
    let term = if f.name == "length" {
      @logic.term_of_bound(ok, safe)
    } else {
      let raw = if f.name == "fold" || f.name == "fill" {
        @bool.prove_hyp(ok, (if f.name == "fold" { fold } else { fill }).term)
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
    @logic.record("crc32_" + f.name + "_call_term", closed)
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
      thm("crc32_" + functions()[j].name + "_call_term"),
    ),
    table,
  )
  let rule = @bool.ispecl(
    @list.List(
      a[:5].to_owned() + [tm(crc32_manifest.functions[j].index.to_string()), pq[2], pq[3], stack, lc, a[8]],
    ),
    thm("sl_call_g"),
  )
  (@bool.mp(rule, spec), term)
}

///|
/// The same instantiations feed symbolic execution and the call bounds.
/// During the length call, the caller retains the table payload.
fn calls(f : FunctionSpec) -> Array[(Int, Array[String])] raise {
  let inst = "(inst : Inst)"
  let direct = (target : String) => (role(target).ordinal,[inst]+f.terms())
  match f.name {
    "init" => [direct("prepare")]
    "update" => [direct("stream")]
    "stream" => [direct("fold")]
    "prepare" => {
      let rest = region("star(pts(val((t : Word[32])),(buf : \{bs})),\{frame})")
      [(role("length").ordinal,[inst,as_word("t"),as_word(init_len),init_limits,rest]),direct("fill")]
    }
    _ => raise Failure("unexpected wrapper " + f.name)
  }
}

///|
fn caller_bound(
  table : @kernel.Thm,
  ok : @kernel.Thm,
  body : @kernel.Thm,
  code : @kernel.Term,
  specs : Array[@kernel.Thm],
  f : FunctionSpec,
) -> @kernel.Thm raise {
  let schedule = calls(f)
  let ops = @basics.dest_list(code).to_array()
  let mut pre = @logic.triple_l_terms(@kernel.concl(@bool.spec_all(body))).0
  let steps = []
  let mut start = 0
  let mut k = 0
  for i, op in ops {
    if @logic.head_name(op) != "Call" {
      continue
    }
    let (safe,term) = bounded_call(table,body,specs,schedule[k],f.params,
      prefix=if f.name == "prepare" && k == 0 { ["t"] } else { [] })
    let (entry,_,exit,_) = @logic.triple_l_terms(@kernel.concl(safe))
    let prefix = segment(f.name+"_args_\{k}",body,pre,ops[start:i].to_owned(),entry)
    steps.push((prefix,@logic.term_of_bound(ok,prefix)))
    steps.push((safe,term))
    pre = exit
    start = i+1
    k += 1
  }
  assert_eq(k,schedule.length())
  assert_eq(start,ops.length())
  let tail = steps.pop().unwrap().1
  prepend_bounds(ok,steps,tail)
}

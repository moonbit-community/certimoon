// Evaluation with a large store or deeply nested labels. Derive the
// context rules once with variables for the untouched parts of a step.
// INST fills those variables without rewriting the program at each step.
// All cache entries are HOL theorems derived from the ordinary step rules.

///|
priv struct StepCache {
  contexts : Map[String, (@kernel.Thm, Array[@kernel.Term])]
  basic : Map[(@kernel.Term, @kernel.Term), @kernel.Thm]
  store : @kernel.Term
  frame : @kernel.Term
  access : (@kernel.Term, @kernel.Term, @kernel.Term, Array[@kernel.Term]) -> @kernel.Thm raise
}

///|
fn StepCache::new(
  access : (@kernel.Term, @kernel.Term, @kernel.Term, Array[@kernel.Term]) -> @kernel.Thm raise,
) -> StepCache raise {
  {
    contexts: Map([]),
    basic: Map([]),
    store: tm("(eval_s : Wstore)"),
    frame: tm("(eval_f : Wframe)"),
    access,
  }
}

///|
fn StepCache::instance(
  self : StepCache,
  key : String,
  args : Array[@kernel.Term],
  build : (Array[@kernel.Term]) -> @kernel.Thm raise,
) -> @kernel.Thm raise {
  let (rule, vars) = match self.contexts.get(key) {
    Some(entry) => entry
    None => {
      let vars = args.mapi((i, t) => {
        @kernel.mk_var("eval_arg_\{i}", @kernel.type_of(t))
      })
      let entry = (build(vars), vars)
      self.contexts[key] = entry
      entry
    }
  }
  @kernel.inst_rule(@list.List(vars.mapi((i, v) => (args[i], v))), rule)
}

///|
fn StepCache::wrap(
  self : StepCache,
  step : @kernel.Thm,
  args : Array[@kernel.Term],
  frame : Bool,
) -> @kernel.Thm raise {
  let a = head_args(@kernel.concl(step)).1
  let rule = self.instance(if frame { "frame" } else { "label" }, a + args, v => {
    let premise = call("reduce", v[:6].to_owned())
    let inner = @kernel.assume_rule(premise)
    let result = if frame {
      apply_rule(
        "frame_context",
        [
          ("s", v[0]),
          ("f", v[1]),
          ("es", v[2]),
          ("s'", v[3]),
          ("f'", v[4]),
          ("es'", v[5]),
          ("n", v[6]),
          ("f0", v[7]),
        ],
        given=[inner],
      )
    } else {
      @simp.pure_rewrite_rule(ths([@lists.thm("APPEND_NIL")]))(
        in_label(inner, v[6], v[7]),
      )
    }
    @bool.disch(premise, result)
  })
  @bool.mp(rule, step)
}

///|
fn StepCache::prefix(
  self : StepCache,
  step : @kernel.Thm,
  pre : Array[@kernel.Term],
  rest : ArrayView[@kernel.Term],
) -> @kernel.Thm raise {
  if pre.is_empty() && rest.is_empty() {
    return step
  }
  let a = head_args(@kernel.concl(step)).1
  let before = @basics.dest_list(a[2]).to_array()
  let after = @basics.dest_list(a[5]).to_array()
  let k = 4 + before.length()
  let j = k + after.length()
  let values = pre.map(v => @kernel.rand(v))
  let shape = pre.map(v => head_args(v).0)
  let key = "prefix/\{k}/\{j}/" + shape.join("/")
  let rule = self.instance(
    key,
    [a[0], a[1], a[3], a[4]] + before + after + values + [einstr_list(rest)],
    v => {
      let premise = call("reduce", [
        v[0],
        v[1],
        einstr_list(v[4:k]),
        v[2],
        v[3],
        einstr_list(v[k:j]),
      ])
      let vals = v[j:v.length() - 1].to_owned().mapi((i, t) => call(shape[i], [t]))
      @bool.disch(
        premise,
        in_context(@kernel.assume_rule(premise), es => {
          lfilled_base(vals, v.last().unwrap(), es)
        }),
      )
    },
  )
  @bool.mp(rule, step)
}

///|
fn StepCache::instruction(
  self : StepCache,
  s : @kernel.Term,
  f : @kernel.Term,
  b : @kernel.Term,
  vals : Array[@kernel.Term],
) -> (Int32, @kernel.Thm)? raise {
  let (op, args) = head_args(b)
  let arity = match op {
    "Load" | "Load_vec" => 1
    "Store" | "Store_vec" => 2
    "Memory_copy" | "Memory_fill" => 3
    _ => 0
  }
  if arity != 0 {
    let step = (self.access)(s, f, b, vals)
    guard @kernel.hyp(step).is_empty() &&
      head_args(@kernel.concl(step)).0 == "reduce" else {
      raise Stuck("memory_step must prove an unconditional reduction")
    }
    return Some((arity, step))
  }
  if op == "Local_get" || op == "Local_set" {
    guard head_args(f).1 is [ls, i] else {
      raise Stuck("expected a written-out frame")
    }
    let locs = @basics.dest_list(ls).to_array()
    let write = op == "Local_set"
    let n = locs.length()
    let shape = locs.map(v => head_args(v).0)
    if write {
      shape.push(head_args(vals.last().unwrap()).0)
    }
    let key = "\{op}/\{n}/\{@nums.dest_small_numeral(args[0])}/" + shape.join("/")
    let args = [s, i] +
      locs.map(v => @kernel.rand(v)) +
      (if write { [@kernel.rand(vals.last().unwrap())] } else { [] })
    let th = self.instance(key, args, v => {
      let nums = v[2:].to_owned().mapi((i, t) => call(shape[i], [t]))
      let f = call("Wframe", [value_list(nums[:n]), v[1]])
      let (_, step) = basic_step(v[0], f, b, nums[n:].to_owned()).unwrap()
      as_reduce(step, v[0], f)
    })
    return Some((if write { 1 } else { 0 }, th))
  }
  let k = match op {
    "Binop" | "Binop_vec" | "Relop" => 2
    "Unop_vec" | "Extract_vec" | "Splat_vec" => 1
    "Unop" | "Testop" | "Br_if" | "If" | "Local_tee" | "Drop" => 1
    "Select" => 3
    "Block" | "Loop" | "Call" | "Nop" => 0
    "Br" | "Return" => return None
    _ => raise Stuck("uncached instruction " + op)
  }
  let vs = owned(vals[vals.length() - k:])
  let key = (b, value_list(vs[:]))
  let fixed_frame = op == "Call" || op == "Block" || op == "Loop"
  let th = match self.basic.get(key) {
    Some(th) => th
    None => {
      let g = if fixed_frame {
        call("Wframe", [tm("(eval_l : List[Value])"), @kernel.rand(f)])
      } else {
        self.frame
      }
      let (_, step) = basic_step(self.store, g, b, vs).unwrap()
      let th = as_reduce(step, self.store, g)
      self.basic[key] = th
      th
    }
  }
  let frame = if fixed_frame {
    (head_args(f).1[0], tm("(eval_l : List[Value])"))
  } else {
    (f, self.frame)
  }
  Some((k, @kernel.inst_rule(@list.List([(s, self.store), frame]), th)))
}

///|
fn StepCache::invoke(
  self : StepCache,
  s : @kernel.Term,
  f : @kernel.Term,
  i : @kernel.Term,
  vals : Array[@kernel.Term],
) -> (Int32, @kernel.Thm) raise {
  let a = head_args(s).1
  let mem = a[2]
  let placeholder = @kernel.mk_var("eval_mem", @kernel.type_of(mem))
  a[2] = placeholder
  let small = call("Wstore", a)
  let (k, th) = invoke_step(small, self.frame, i, vals)
  let proof = as_reduce(th, small, self.frame)
  (
    k,
    @kernel.inst_rule(@list.List([(mem, placeholder), (f, self.frame)]), proof),
  )
}

///|
fn lift_step(
  cache : StepCache?,
  step : @kernel.Thm,
  s : @kernel.Term,
  f : @kernel.Term,
) -> @kernel.Thm raise {
  match cache {
    None => as_reduce(step, s, f)
    Some(c) =>
      @kernel.inst_rule(
        @list.List([(s, c.store), (f, c.frame)]),
        as_reduce(step, c.store, c.frame),
      )
  }
}

// Package a concrete path as a predicate on the three destination
// assertions. Its witnesses are the original path's words and regions.
// The predicate is defined by the kernel from the actual precondition.

///|
fn sd_path_name(
  name : String,
  total : @kernel.Thm,
  args : Array[@kernel.Term],
) -> @kernel.Thm raise {
  let rhs = parts(@kernel.concl(total))[5]
  let vars = @list.List(args)
  let ty = @kernel.type_of(@basics.list_mk_abs(vars, rhs))
  let lhs = @basics.list_mk_comb(@kernel.mk_var(name, ty), vars)
  let eq = @drule.new_definition(@basics.mk_eq(lhs, rhs))
  @logic.record(name, eq, kind="definition")
  let fold = @equal.sym(@bool.specl(vars, eq))
  let at_pre = @equal.rator_conv(
    @equal.rator_conv(
      @equal.rator_conv(@equal.rator_conv(@equal.rand_conv(_ => fold))),
    ),
  )
  @equal.conv_rule(at_pre, total)
}

///|
fn sd_path_hide(
  total : @kernel.Thm,
  args : Array[@kernel.Term],
) -> @kernel.Thm raise {
  let original = parts(@kernel.concl(total))
  let free = @kernel.frees(original[5])
    .to_array()
    .filter(x => !args.contains(x))
  let mut proof = total
  for x in free {
    let a = parts(@kernel.concl(proof))
    let pp = @kernel.mk_abs(x, a[5])
    let clause = @bool.ispecl(
      @list.List(a[:5].to_owned() + [pp] + a[6:].to_owned()),
      thm("sd_total_hide"),
    )
    proof = @bool.mp(normal(clause), @bool.gen(x, proof))
  }
  // Give each existential the name of the original native witness.
  // Without alpha conversion the repeated general rule calls them all x.
  let (params, pred) = @basics.strip_abs(original[5])
  original[5] = @basics.list_mk_abs(
    params,
    @bool.list_mk_exists(@list.List(free.rev()), pred),
  )
  let named = @basics.list_mk_icomb("sl_total_g", @list.List(original))
  @kernel.eq_mp(@equal.alpha_rule(@kernel.concl(proof), named), proof)
}

///|
fn sd_case_total(
  name : String,
  loop_ : Bool,
  args : Array[@kernel.Term],
) -> @kernel.Thm raise {
  let raw = @bool.undisch(@bool.spec_all(thm("sd_" + name + "_total")))
  let fields = parts(@kernel.concl(raw))
  let outer = tm("[(ret : \{@logic.sassn})]")
  let dead = tm(@logic.sa_false)
  let subs = []
  if @kernel.is_var(fields[4]) {
    subs.push((dead, fields[4]))
  }
  if @kernel.is_var(fields[8]) {
    let ls = if loop_ {
      @basics.list_mk_icomb("CONS", @list.List([dead, outer]))
    } else {
      outer
    }
    subs.push((ls, fields[8]))
  } else {
    subs.push((outer, parts(fields[8])[1]))
  }
  let path = @kernel.inst_rule(@list.List(subs), raw)
  let total = if @basics.aconv(fields[9], tm(sd_pass_fuel)) {
    path
  } else {
    let (safe, term) = @bool.conj_pair(
      @simp.pure_once_rewrite_rule(ths([thm("sl_total_g")]))(path),
    )
    let p = Piece::{ safe, term, }.uniform()
    @logic.total_g(p.safe, p.term)
  }
  let a = parts(@kernel.concl(total))
  let inputs = a[:8].to_owned() + [outer, a[9], args[0], args[1]]
  if loop_ {
    inputs.push(parts(a[8])[0])
    inputs.push(args[2])
  }
  let law = thm(if loop_ { "sd_total_pass" } else { "sd_total_path" })
  let ruled = normal(@bool.mp(@bool.ispecl(@list.List(inputs), law), total))
  sd_path_name("sd_case_" + name, sd_path_hide(ruled, args), args)
}

///|
fn sd_path_group(
  name : String,
  cases : Array[String],
  loop_ : Bool,
) -> Unit raise {
  let args = ["ret", "post"].map(x => tm("(\{x} : \{@logic.sassn})"))
  if loop_ {
    args.push(tm("(jump : \{@logic.sassn})"))
  }
  let paths = cases.map(x => {
    sd_case_total(x, loop_, args) catch {
      e => raise Failure("decoder path " + x + ": " + e.to_string())
    }
  })
  let proof = paths[:paths.length() - 1]
    .to_owned()
    .rev_fold(init=paths[paths.length() - 1], (b, a) => {
      let x = parts(@kernel.concl(a))
      let y = parts(@kernel.concl(b))
      let clause = @bool.ispecl(
        @list.List(x[:6].to_owned() + [y[5]] + x[6:].to_owned()),
        thm("sd_total_choice"),
      )
      @bool.mp(clause, @bool.conj(a, b))
    })
  let result = sd_path_name(name, proof, args)
  let closed = @bool.gen_all(@bool.disch(tm(native_fact), result))
  assert_true(@kernel.hyp(closed).is_empty(), msg=name)
  @logic.record(name + "_total", closed, kind="theorem")
}

///|
fn sd_join_passes() -> Unit raise {
  let cases = [
    "loop_done", "loop_failed", "pending_full", "stored_full", "stored_exhausted",
    "stored_copy_pass", "match_emit_pass", "literal_emit_pass",
  ]
  for name in ["token"] + sd_hdr_phases.map(sd_hdr_name) {
    cases.push("parse_" + name + "_pass")
    cases.push("parse_" + name + "_starved")
  }
  sd_path_group("sd_dispatch_cases", cases, true)
  sd_path_group(
    "sd_entry_cases",
    ["entry_empty", "entry_seeded", "entry_resume"],
    false,
  )
  sd_path_group("sd_suffix_cases", ["starved"], false)
}

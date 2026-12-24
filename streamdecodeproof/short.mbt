///|
let sd_short = "word_ilt((len : Word[32]),word(40960))"

///|
fn short_body() -> Unit raise {
  let g = "(G : \{@logic.specs_ty})"
  let env = "∀ G : \{@logic.specs_ty}, " + mod_vars
  let extras = "∀ len : Word[32], ∀ fp : \{rty}, ∀ args : List[Value], "
  let inp = (vs : Array[String]) => {
    "(" +
    sd_fpre +
    "args == \{values(vs)} && " +
    "\{sd_short} && (\{region([sd_len])})(gs,ms,h))"
  }
  let output = "(" +
    sd_fpre +
    "args == \{values(["word(4294967288)"])} && (\{region([sd_len])})(gs,ms,h))"
  let triple = (p : String, q : String, index : Int32) => {
    let zeros = values(
      Array::make(decoder_manifest.functions[index].locals.length(), "word(0)"),
    )
    let start = @logic.body_pre(p, "args", zeros)
    let end = @logic.body_post(q)
    "sl_triple_g(G,fs,tabs,inst,\{end},\{start},\{code(roles[index])},\{end},[\{end}])"
  }
  let args = "(args : List[Value])"
  let len_in = inp(["p"])
  let len_out = inp(["len"])
  let length = @logic.sym_prove(
    "sd_short_length",
    env + "∀ p : Word[32], " + extras + triple(len_in, len_out, 0),
    [],
    [],
  )
  let specs = @kernel.assume_rule(
    tm("∀ n : Num, specs_ok(n,\{g},\{mod_args.join(",")})"),
  )
  let table = @kernel.assume_rule(tm("sd_natives(\{inst},(fs : List[Cl]))"))
  let row = sd_fields(@simp.pure_rewrite_rule(ths([thm("sd_natives")]))(table))[0]
  let safe = normal(@bool.spec_all(length))
  let native = @bool.gen(
    tm(args),
    @logic.total_g(safe, @logic.term_of_bound(specs, safe)),
  )
  let rhs = parts(@equal.rhs(@kernel.concl(row)))
  let params = ([g] + mod_args + ["0", len_in, len_out]).map(tm) +
    parts(rhs[1]) +
    [
      rhs[2],
      rhs[3],
      tm("(NIL : List[Value])"),
      @kernel.rand(@basics.dest_forall(@kernel.concl(native)).1),
    ]
  let rule = @bool.ispecl(@list.List(params), thm("sd_invoke_total"))
  let need = sd_fields(
    @kernel.assume_rule(@basics.dest_imp(@kernel.concl(rule)).0),
  )
  let arity = (i : Int32) => {
    @tactics.prove(
      @kernel.concl(need[i]),
      seq([@logic.beta_goal(), arity_tac()]),
    )
  }
  let invoke = sd_accept(normal(rule), [
    specs,
    row,
    @tactics.prove(@kernel.concl(need[2]), zeros_tac()),
    normal(arity(3)),
    normal(arity(4)),
    native,
  ])
  let xs = sd_regs.filter(x => x != "table")
  let regs = xs.map(x => "∀ \{x} : Word[32], ").join("")
  let body = tm(env + regs + extras + triple(inp(xs), output, 13))
  let (vars, goal) = @basics.strip_forall(body)
  let a = parts(goal)
  let locals = values(
    xs + Array::make(decoder_manifest.functions[13].locals.length(), "word(0)"),
  )
  let loaded = normal(
    @bool.ispecl(
      @list.List([a[4], a[8], tm("(NIL : List[Value])"), tm(locals)]),
      invoke,
    ),
  )
  let (safe, term) = @bool.conj_pair(
    @simp.pure_rewrite_rule(ths([thm("sl_total_g")]))(loaded),
  )
  let callee = Piece::{ safe, term, }
  let ops = @basics.dest_list(
    @equal.rhs(@kernel.concl(thm("sd_step_body_code"))),
  ).to_array()
  let instrs = (es : Array[@kernel.Term]) => {
    @lists.mk_list(@list.List(es), @kernel.type_of(tm("Drop")))
  }
  let tail = instrs(ops[5:].to_owned())
  let dead = normal(
    @bool.ispecl(
      @list.List(a[:5].to_owned() + [tail, a[7], a[8]]),
      thm("sl_false_g"),
    ),
  )
  let impossible = parts(@kernel.concl(dead))[5]
  let stop = @basics.list_mk_icomb(
    "sl_term",
    @list.List(a[1:4].to_owned() + [impossible, tail, tm("0")]),
  )
  let suffix = Piece::{
    safe: dead,
    term: @tactics.prove(stop, rw(["sl_term", "keep", "lift", "star"].map(thm))),
  }
  let piece = (
    name : String,
    from : @kernel.Term,
    code : @kernel.Term,
    to : @kernel.Term,
    vcs : Array[@tactics.Tactic],
  ) => {
    let target = @basics.list_mk_icomb(
      "sl_triple_g",
      @list.List(a[:5].to_owned() + [from, code, to, a[8]]),
    )
    let proof = @logic.sym_prove_term(
      "sd_short_" + name,
      @bool.list_mk_forall(vars, target),
      [],
      vcs,
      rws=[thm("wasm_bool_zero")],
    )
    let safe = normal(@bool.specl(vars, proof))
    Piece::{ safe, term: @logic.term_of_bound(specs, safe), }
  }
  let slots = parts(@kernel.concl(callee.safe))
  let first = piece("load", a[5], instrs(ops[:1].to_owned()), slots[5], [])
  let early = seq([
    @tactics.exists_tac(tm("(NIL : List[Value])")),
    rw([@lists.thm("APPEND")]),
  ])
  let gate = piece("gate", slots[7], instrs(ops[2:5].to_owned()), impossible, [
    early,
  ])
  let run = first.join_with(
    callee.join_with(gate.join_with(suffix, specs), specs),
    specs,
  )
  let total = @logic.total_g(run.safe, run.term)
  let folded = @simp.pure_rewrite_rule(
    ths([@equal.sym(thm("sd_step_body_code"))]),
  )(total)
  let closed = @bool.genl(
    vars,
    @bool.disch(@kernel.concl(specs), @bool.disch(@kernel.concl(table), folded)),
  )
  @logic.record(
    "sd_step_short_native",
    closed,
    kind="theorem",
    doc="Only the length cell is read. The return makes the rest of the extracted native body unreachable, with zero cost for the suffix.",
  )
}

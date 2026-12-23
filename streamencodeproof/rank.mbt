// The top label of instruction 59 at index 26 has two sources. The
// slide path can have a zero-byte fill. It still pays for a full block
// by reducing the sum of remaining and previously buffered bytes.

///|
let se_family : String = "(Num,List[Value],List[Value],List[Value],Num," +
  heap +
  ") -> Bool"

///|
fn step_loop_rule() -> Unit raise {
  let types = "(vs : List[Value]),(lc : List[Value]),(gs : List[Value]),(ms : Num),(h : " +
    heap +
    ")"
  let family = "(head_at : " + se_family + ")"
  let head = (i : String) => "head_at(" + i + ",NIL,lc,gs,ms,h)"
  let taken = "se_min(left,32768-pos)"
  let last = "se_rank(0,0,false)"
  let slide = "se_rank(left-" + taken + ",0,true)"
  def(
    "se_step_start",
    "se_step_start(" +
    family +
    ",(n : Num)," +
    types +
    ") == " +
    "(vs == NIL && (∃ pos : Num, ∃ running : Bool, pos <= 32768 && " +
    head("se_rank(n,pos,running)") +
    "))",
  )
  def(
    "se_step_back",
    "se_step_back(" +
    family +
    ",(r : Num)," +
    types +
    ") == " +
    "(vs == NIL && (∃ left : Num, ∃ pos : Num, pos <= 32768 && r == se_rank(left,pos,true) && " +
    "(" +
    head(last) +
    " || (" +
    taken +
    " < left && " +
    head(slide) +
    "))))",
  )
  let step = ops(validation_contract())[59]
  let code = @kernel.rand(step)
  let inv = tm(family)
  let n = tm("(n : Num)")
  let limit = tm("(n : Num)+32769")
  let start = tm("se_step_start(" + family + ",(n : Num))")
  let smaller = tm("se_step_back(" + family + ")")
  let env = [tm("(G : " + @logic.specs_ty + ")")] +
    mod_args.map(tm) +
    [tm("(rp : " + @logic.sassn + ")")]
  let post = tm("(q : " + @logic.sassn + ")")
  let labels = tm("(labels : List[" + @logic.sassn + "])")
  let args = env + [inv, smaller, code, post, labels, limit]
  let rule = @bool.ispecl(@list.List(args + [start]), thm("crc_loop_safe"))
  let (body, checks) = @basics.dest_conj(
    @basics.dest_imp(@kernel.concl(rule)).0,
  )
  let (dec, enter) = @basics.dest_conj(checks)
  let p = "(pos : Num)"
  let left = "(left : Num)"
  let descend = @tactics.thenl(
    seq([rw([thm("se_step_back")]), strip, arw([])]),
    @list.List(
      [
        last,
        slide.replace_all(old="left", new=left).replace_all(old="pos", new=p),
      ].map(x => {
        seq([
          @tactics.exists_tac(tm(x)),
          arw([]),
          @tactics.mp_tac(at("se_loop_descent", [p, left])),
          @int.asm_arith_tac,
        ])
      }),
    ),
  )
  let base = seq([
    rw([thm("se_step_start")]),
    strip,
    arw([]),
    @tactics.exists_tac(tm("se_rank((n : Num)," + p + ",(running : Bool))")),
    arw([thm("se_rank")]),
    @class.cond_cases_tac,
    arw([]),
    @int.asm_arith_tac,
  ])
  let smaller_th = @tactics.prove(dec, descend)
  let first = @tactics.prove(enter, base)
  let cost = tm("(b : Num)")
  let term = @bool.ispecl(@list.List(args + [cost, start]), thm("sl_loop_term"))
  let (r, safe) = @basics.dest_forall(body)
  let all = @bool.mk_forall(
    r,
    @basics.list_mk_icomb("sl_total_g", @list.List(parts(safe) + [cost])),
  )
  let tick = @kernel.assume_rule(all)
  let proof = @simp.pure_rewrite_rule(ths([thm("sl_total_g")]))(
    @bool.spec(r, tick),
  )
  let safe = se_accept(rule, [
    @bool.gen(r, @bool.conjunct1(proof)),
    smaller_th,
    first,
  ])
  let ok = @kernel.assume_rule(
    @basics.dest_conj(
      @basics.dest_conj(@basics.dest_imp(@kernel.concl(term)).0).0,
    ).0,
  )
  let bounded = @bool.gen(
    r,
    @bool.disch(
      tm("(" + @term_syntax.print_term(r) + " : Num) <= (n : Num)+32769"),
      @bool.spec(r, tick),
    ),
  )
  let project = (t : @kernel.Thm) => {
    let (vs, _) = @basics.strip_forall(@kernel.concl(t))
    let prem = @bool.undisch(@bool.specl(vs, t))
    @bool.genl(vs, @bool.disch_all(@bool.conjunct2(prem)))
  }
  let termination = @bool.mp(
    term,
    @bool.conj(se_pack([ok, bounded, project(smaller_th)]), project(first)),
  )
  let total = @logic.total_g(safe, termination)
  assert_true(
    @basics.aconv(
      @basics.dest_list(parts(@kernel.concl(total))[6]).to_array()[0],
      step,
    ),
  )
  let out = @bool.disch(@kernel.concl(ok), @bool.disch(all, total))
  let vars = env + [inv, post, labels, n, cost]
  @logic.record(
    "se_step_loop_total",
    @bool.genl(@list.List(vars), out),
    kind="theorem",
    doc="For the actual Loop in step_entry, a uniform body cost b with a slide or final back-edge yields a Wasm reduction budget of (n + 32770) times (b + 2).",
  )
}

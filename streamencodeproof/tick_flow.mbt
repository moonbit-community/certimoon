// Local symbolic steps over an explicit loop register file. The table
// and environment are shared by every fragment.

///|
let tf_rp : String = "(rp : " + @logic.sassn + ")"

///|
let tf_labs : String = "(labs : List[" + @logic.sassn + "])"

///|
let tf_env : Array[String] = ["se_spec(" + inst + ")"] + mod_args + [tf_rp]

///|
let tf_status = "(status : Num)"

///|
fn tf_code(ops : Array[@kernel.Term]) -> @kernel.Term raise {
  @lists.mk_list(@list.List(ops), @kernel.type_of(tm("Drop")))
}

///|
fn tf_apply(f : @kernel.Term, xs : Array[@kernel.Term]) -> @kernel.Term raise {
  xs.fold(init=f, (a, x) => @kernel.mk_comb(a, x))
}

///|
fn tf_st(
  top : Array[String],
  lc : @kernel.Term,
  mem : @kernel.Term,
) -> @kernel.Term raise {
  @basics.list_mk_icomb(
    "st",
    @list.List([tm("(" + values(top) + " : List[Value])"), lc, mem]),
  )
}

///|
fn Turn::frame(
  t : Turn,
  omit : Array[Int32],
  suffix~ : Array[String] = [],
) -> @kernel.Term raise {
  let cells = tv_cells()
    .mapi((i, x) => (i, x))
    .filter(x => !omit.contains(x.0))
    .map(x => x.1)
  let lam = tv_desk_args.map(x => x + " => ").join("")
  let fn_ = tm(lam + tv_frame(cells + suffix))
  let actual = parts(tm(t.contents()))
  @equal.rhs(@kernel.concl(se_beta()(tf_apply(fn_, actual))))
}

///|
fn tf_tac(goal : @kernel.Term, tac : @tactics.Tactic) -> @kernel.Thm raise {
  @tactics.tac_proof(
    (@list.List([]), goal),
    seq([tac, @logic.show_goal("local transfer")]),
  )
}

///|
fn Piece::switch_view(
  f : Piece,
  before : @kernel.Term,
  after : @kernel.Term,
  enter : @tactics.Tactic,
  leave : @tactics.Tactic,
) -> Piece raise {
  let a = parts(@kernel.concl(f.safe))
  let rule = @bool.ispecl(
    @list.List(a[:6].to_owned() + [before, a[6], a[7], after, a[8], a[8]]),
    thm("sl_conseq_g"),
  )
  let prem = @basics.dest_imp(@kernel.concl(rule)).0
  let (init, tail) = @basics.dest_conj(prem)
  let (out, lab) = @basics.dest_conj(@basics.dest_conj(tail).1)
  let p = tf_tac(init, enter)
  let q = tf_tac(out, leave)
  let labels = tf_tac(lab, seq([rw([]), strip, arw([])]))
  let safe = @bool.mp(rule, se_pack([p, f.safe, q, labels]))
  let term = @bool.ispecl(
    @list.List(
      a[1:4].to_owned() +
      [a[5], before, a[6], @kernel.rand(@kernel.concl(f.term))],
    ),
    thm("sl_term_pre"),
  )
  { safe, term: se_accept(term, [p, f.term]), }
}

///|
fn tf_call(
  name : String,
  args : Array[@kernel.Term],
  lc : @kernel.Term,
  prefix~ : Array[String] = [],
) -> Piece raise {
  let spec = @bool.ispecl(
    @list.List([tm(inst)] + args),
    thm("se_" + name + "_member"),
  )
  let a = parts(@kernel.concl(spec))
  let stack = tm("(" + values(prefix) + " : List[Value])")
  let rule = @bool.ispecl(
    @list.List(
      tf_env.map(tm) + [@kernel.rand(a[1]), a[2], a[3], stack, lc, tm(tf_labs)],
    ),
    thm("sl_call_g"),
  )
  let cost = @bool.undisch(
    @bool.ispecl(
      @list.List(mod_args.map(tm) + args + [stack, lc]),
      thm("se_" + name + "_call_term"),
    ),
  )
  let base = if name == "update" { "enc_update" } else { "se_" + name }
  let r = ths([thm(base + "_pre"), thm(base + "_post")])
  let unfold = (t : @kernel.Thm) => normal(@simp.pure_rewrite_rule(r)(t))
  { safe: unfold(@bool.mp(rule, spec)), term: unfold(cost), }
}

///|
fn tf_pre(
  top : Array[String],
  rws~ : Array[@kernel.Thm] = [],
  extra~ : @tactics.Tactic = @tactics.all_tac,
) -> @tactics.Tactic raise {
  seq([
    gen,
    @logic.beta_goal(),
    rw([thm("st")]),
    strip,
    se_witness(["(" + values(top) + " : List[Value])"]),
    rw([thm("se_contents"), @lists.thm("APPEND")]),
    @logic.beta_goal(),
    extra,
    @tactics.first_x_assum(h => {
      if @logic.head_name(@kernel.concl(h)) == "se_contents" {
        seq([
          @tactics.mp_tac(h),
          rw([thm("se_contents")]),
          @logic.beta_goal(),
          arw(se_stars() + rws),
        ])
      } else {
        @tactics.no_tac
      }
    }),
  ])
}

///|
fn tf_post(
  extra~ : @tactics.Tactic = @tactics.all_tac,
) -> @tactics.Tactic raise {
  seq([
    gen,
    @logic.beta_goal(),
    rw([thm("st"), @lists.thm("APPEND")]),
    strip,
    rw([thm("se_contents")]),
    @logic.beta_goal(),
    extra,
    @tactics.first_x_assum(h => {
      if @logic.head_name(@kernel.concl(h)) == "star" {
        seq([@tactics.mp_tac(h), arw(se_stars())])
      } else {
        @tactics.no_tac
      }
    }),
  ])
}

///|
fn Turn::report(t : Turn, code : String) -> Turn {
  let u = { ..t, fields: t.fields.copy(), }
  u.fields[0] = t.took
  u.fields[1] = "LENGTH(" + t.sent + ")"
  u.fields[2] = code
  u
}

///|
fn tf_record(name : String, vars : Array[String], p : Piece) -> Unit raise {
  let proof = @logic.total_g(p.safe, p.term)
  let closed = @bool.genl(
    @list.List(vars.map(tm)),
    @bool.disch(tm(native_fact), proof),
  )
  assert_true(@kernel.hyp(closed).is_empty())
  for v in @kernel.frees(@kernel.concl(closed)) {
    raise Failure("free variable in " + name + " " + @logic.show(v))
  }
  @logic.record(name, closed, kind="theorem")
}

///|
let tf_bind : Array[String] = mod_args +
  [tf_rp, tf_labs] +
  se_cursor_args() +
  ti_vars +
  [tp_l]

///|
fn tf_report() -> Unit raise {
  let t = ti_first()
  let u = t.report(tf_status)
  let params = [
    word("p"),
    word("word(" + ti_take + ")"),
    word("word(LENGTH(" + ti_out + "))"),
    word("word(" + tf_status + ")"),
  ]
  let args = params + tv_parts[:3].to_owned().map(x => word("word(" + x + ")"))
  let lc = tm(tp_l)
  let call = tf_call("report", args.map(tm) + [t.frame([0, 1, 8])], lc)
  let before = tf_st(params, lc, tm(t.contents()))
  let after = tf_st([params[3]], lc, tm(u.contents()))
  let p = call.switch_view(before, after, tf_pre(params), tf_post())
  tf_record("se_turn_report", tf_bind + [tf_status], p)
}

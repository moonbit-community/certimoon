// One common conclusion for the helper postconditions. A zero result
// exits through the starvation suffix with the caller's entire slice.
// Every other result proves the exact comparison used by the back edge.

///|
fn sd_move_args() -> Array[String] {
  sd_point_args() + ["(next : \{bs})", word("rc")]
}

///|
fn sd_move_progress() -> Unit raise {
  let args = sd_move_args()
  let view = args[2]
  let next = args[11]
  let rc = args[12]
  let now = args[:11].to_owned()
  now[2] = next
  now[7] = "(more : \{bs})"
  now[9] = "(s1 : StreamDecState)"
  now[10] = sd_point_work(next)
  let small = "8*LENGTH(\{args[7]})+sd_at(\{next},52)"
  let large = "8*LENGTH(\{now[7]})+sd_at(\{view},52)"
  let priority = (s : String) => "sd_priority(sd_at(\{s},12),sd_at(\{s},108))"
  let decrease = "LENGTH(x) <= LENGTH(more) && \{small} <= \{large} && (\{small} < \{large} || \{priority(next)} < \{priority(view)})"
  def(
    "sd_read_move",
    "sd_read_move(\{args.join(",")}) == (∃ more : \{bs}, ∃ s1 : StreamDecState, sd_point(\{now.join(",")}) && " +
    "(if \{rc} == word(0) { LENGTH(more) == val(n) && dec_reject(s1,NIL) } else { \{decrease} }))",
  )
}

///|
fn sd_move_premise(path : String) -> String {
  let args = sd_move_args()
  let view = args[2]
  let next = args[11]
  let rc = args[12]
  let seed = "(seed : \{bs})"
  let base = "(base : \{bs})"
  let x = args[7]
  let input = args[3]
  let out = "(out : \{bs})"
  let p = "(p : Num)"
  let q = "(q : Num)"
  let ph = "(phase : Phase)"
  let b = "dec_bits(\{args[9]})"
  let u = word("u")
  let r = word("r")
  let w = word("w")
  let c = "APPEND(\{base},\{x})"
  let ca = "APPEND(\{base},take(val(\{u}),\{input}))"
  let progress = "(\{b} < \{q} || sd_priority(sd_at(\{next},12),sd_at(next,108)) < sd_priority(sd_at(\{view},12),sd_at(view,108)))"
  let frame = "sd_point(\{args[:11].to_owned().join(",")}) && sd_account(\{view},v,x,y,t,\{seed},\{c},\{out}) && sd_boundary(t,seed,sd_at(view,44),\{c},out,out,\{p},\{ph}) && " +
    "sd_read_span(\{base},\{input},\{x},n,\{b},\{q},\{u},\{r},\{w}) && LENGTH(\{next}) == LENGTH(\{view}) && drop(40960,next) == drop(40960,view) && " +
    [20, 40, 4, 56, 60, 44]
    .map(i => "sd_at(next,\{i}) == sd_at(view,\{i})")
    .join(" && ") +
    " && sd_ring(next) == sd_ring(view) && " +
    "sd_at(next,0) == val(u) && sd_at(next,48) == val(r) && sd_at(next,52) == val(w) && "
  let tail_frame = " && " +
    [8, 24, 28, 36]
    .map(i => "sd_at(next,\{i}) == sd_at(view,\{i})")
    .join(" && ")
  if path == "saved" {
    return frame +
      "sd_running(next) && sd_command(next,seed,\{ca},out,NIL,p,q,phase) && sd_read_ahead(seed,sd_at(view,44),\{ca},out,p,phase,q) && " +
      "(if \{rc} == word(0) { \{u} == n && w == word(0) && sd_read_ahead(seed,sd_at(view,44),\{ca},out,p,phase,q+1) } else { \{progress} })" +
      tail_frame
  }
  let done = path == "done"
  let bad = path == "reject"
  let target = if done { "Header" } else { "(ph1 : Phase)" }
  let cmd = if bad {
    "bad_command"
  } else {
    "(\{if done {"true"} else {"false"}},ZState(\{q},REVERSE(\{out}),\{target}))"
  }
  let result = "(∀ z : \{bs}, seed_command(\{seed},sd_at(view,44),APPEND(\{ca},z),ZState(\{p},REVERSE(\{out}),\{ph})) == \{cmd})"
  frame +
  "!(\{rc} == word(0)) && \{progress} && \{result} && " +
  (if !bad && !done {
    "p < q && sd_running(next) && sd_command(next,seed,\{ca},out,NIL,q,q,\{target})"
  } else {
    (if bad { "" } else { "p < q && " }) +
    "40960 <= LENGTH(next) && sd_common(next) && sd_private(next) && sd_at(next,12) == \{if done {10} else {11}}"
  }) +
  tail_frame
}

///|
fn sd_move_rule(path : String) -> Unit raise {
  let args = sd_move_args()
  let base = "(base : \{bs})"
  let q = "(q : Num)"
  let upper = "val(\{word("w")})"
  let pre = tm(sd_move_premise(path))
  let given = sd_fields(@kernel.assume_rule(pre))
  let old = sd_unfold("sd_point", given[0])
  let account = sd_unfold("sd_residual", sd_unfold("sd_account", given[1])[1])
  let entry = sd_unfold("dec_exact", account[0])
  let boundary = sd_unfold("sd_boundary", given[2])
  let span = sd_unfold("sd_read_span", given[3])
  let bytes = sd_apply(
    sd_instance("sd_read_bytes", [
      ("(c : \{bs})", base),
      ("(input : \{bs})", args[3]),
      (word("len"), args[4]),
      ("(b : Num)", q),
      (q, "dec_bits(\{args[9]})"),
    ]),
    given,
  )
  let rule = sd_instance("sd_point_read_" + path, [("(width : Num)", upper)])
  let goal = tm("sd_read_move(\{args.join(",")})")
  let proof = sd_recover(bytes, h => {
    let add = sd_fields(h)
    let facts = (given + add + span).map(u_ => @equal.subs(ths([add[2]]), u_))
    let amount = [
        old[3],
        span[2],
        span[3],
        span[4],
        span[5],
        add[1],
        account[3],
        boundary[0],
      ] +
      entry
    let check = (g : @kernel.Term) => {
      sd_under(
        g,
        amount,
        seq([
          @tactics.try_tac(@logic.solve(rw([given[14], add[4]]))),
          @tactics.try_tac(@logic.solve(rw([given[13], old[3], add[1]]))),
          @tactics.try_tac(@logic.solve(rw([given[11], given[2]]))),
          @tactics.try_tac(
            @logic.solve(rw([@lists.thm("LENGTH_APPEND"), add[1], add[0]])),
          ),
          @int.asm_arith_tac,
        ]),
      )
    }
    let point = sd_apply(rule, facts, solve=g => {
      if @logic.head_name(g) != "sd_read_frame" {
        return check(g)
      }
      let eq = @simp.pure_once_rewrite_conv(ths([thm("sd_read_frame")]))(g)
      let fields = sd_fill(@equal.rhs(@kernel.concl(eq)), facts, check)
      @kernel.eq_mp(@equal.sym(eq), fields)
    })
    let result = if path == "saved" { @bool.conjunct1(point) } else { point }
    let data = parts(@kernel.concl(result))
    let diff = [
      @simp.pure_rewrite_rule(ths([@lists.thm("LENGTH_APPEND")]))(entry[2]),
      account[3],
      span[4],
      span[5],
      span[3],
      given[15],
      add[1],
    ]
    let jump = (limit : @kernel.Thm) => {
      seq([
        seq((diff + [limit]).map(t => @tactics.assume_tac(t))),
        rw([@lists.thm("LENGTH_APPEND")]),
        @int.asm_arith_tac,
      ])
    }
    let progress = if path == "saved" {
      let cond = facts[19]
      @tactics.thenl(
        @class.cond_cases_tac,
        @list.List(
          [true, false].map(wait => {
            @tactics.pop_assum(test_ => {
              let evidence = @simp.rewrite_rule(ths([test_]))(cond)
              if !wait {
                return jump(evidence)
              }
              let stop = sd_fields(evidence)
              let fail = sd_apply(@bool.conjunct2(point), stop, solve=g => {
                sd_under(
                  g,
                  [],
                  seq([
                    @tactics.mp_tac(add[3]),
                    rw([
                      stop[1],
                      @words.thm("VAL_WORD_0"),
                      @arith.thm("ADD_CLAUSES"),
                    ]),
                    @int.arith_tac,
                  ]),
                )
              })
              rw([@lists.thm("LENGTH_APPEND"), add[1], stop[0], fail])
            })
          }),
        ),
      )
    } else {
      seq([rw([given[16]]), jump(given[17])])
    }
    sd_under(
      goal,
      [],
      seq([
        rw([thm("sd_read_move")]),
        @tactics.exists_tac(data[7]),
        @tactics.exists_tac(data[9]),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([@tactics.accept_tac(result), progress]),
        ),
      ]),
    )
  })
  let result = @bool.gen_all(@bool.disch(pre, proof))
  assert_true(@kernel.hyp(result).is_empty())
  @logic.record("sd_move_" + path, result, kind="theorem")
}

///|
fn sd_move_saved() -> Unit raise {
  sd_move_rule("saved")
}

///|
fn sd_move_done() -> Unit raise {
  sd_move_rule("done")
}

///|
fn sd_move_reject() -> Unit raise {
  sd_move_rule("reject")
}

///|
fn sd_move_commit() -> Unit raise {
  sd_move_rule("commit")
}

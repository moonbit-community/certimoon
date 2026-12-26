// The parser only changes the cursor, header and scratch. The same
// byte prefix and ring witness survive a partial field or a saved token.

///|
fn sd_read_frame() -> Unit raise {
  let args = sd_point_args()
  let view = args[2]
  let next = "(next : \{bs})"
  let a = "(a : \{bs})"
  let base = "(base : \{bs})"
  let c = "APPEND(\{base},\{args[7]})"
  let q = "(q : Num)"
  let w = "(width : Num)"
  let old = ["view", "next", "base", "chunk", "x", "a"].map(x => {
    "(\{x} : \{bs})"
  })
  def(
    "sd_read_frame",
    "sd_read_frame(\{old.join(",")},\{args[4]},\{q},\{w}) == (" +
    "LENGTH(\{next}) == LENGTH(\{view}) && drop(40960,next) == drop(40960,view) && sd_at(next,20) == sd_at(view,20) && " +
    "sd_at(next,40) == sd_at(view,40) && sd_at(next,4) == sd_at(view,4) && sd_at(next,56) == sd_at(view,56) && sd_at(next,60) == sd_at(view,60) && sd_ring(next) == sd_ring(view) && " +
    "sd_at(next,0) == sd_at(view,0)+LENGTH(\{a}) && LENGTH(x)+LENGTH(a) <= val(n) && APPEND(x,a) == take(LENGTH(APPEND(x,a)),chunk) && " +
    "q+width == 8*LENGTH(APPEND(\{c},a)) && width < 8 && sd_at(next,48) == le_bits(APPEND(\{c},a),q,width) && sd_at(next,52) == width && sd_at(next,44) == sd_at(view,44) && " +
    "sd_at(next,8) == sd_at(view,8) && sd_at(next,24) == sd_at(view,24) && sd_at(next,28) == sd_at(view,28) && sd_at(next,36) == sd_at(view,36))",
  )
}

///|
fn sd_parse_point_rule(path : String) -> Unit raise {
  let saved = path == "saved"
  let commit = path == "commit"
  let bad = path == "reject"
  let done = path == "done"
  let live = saved || commit
  let args = sd_point_args()
  let view = args[2]
  let next = "(next : \{bs})"
  let a = "(a : \{bs})"
  let nil = "(NIL : \{bs})"
  let seed = "(seed : \{bs})"
  let out = "(out : \{bs})"
  let base = "(base : \{bs})"
  let c = "APPEND(\{base},\{args[7]})"
  let ca = "APPEND(\{c},\{a})"
  let t = args[9]
  let p = "(p : Num)"
  let ph = "(phase : Phase)"
  let target = if done { "Header" } else { "(ph1 : Phase)" }
  let q = "(q : Num)"
  let w = "(width : Num)"
  let u = "sd_checkpoint(\{t},\{c},\{out},\{a},\{nil},\{q},\{w})"
  let cmd = if bad {
    "bad_command"
  } else {
    "(\{if done {"true"} else {"false"}},ZState(\{q},REVERSE(\{out}),\{target}))"
  }
  let action = if saved {
    "sd_read_ahead(\{seed},sd_at(\{view},44),\{ca},\{out},\{p},\{ph},\{q})"
  } else {
    "(∀ z : \{bs}, seed_command(\{seed},sd_at(\{view},44),APPEND(\{ca},z),ZState(\{p},REVERSE(\{out}),\{ph})) == \{cmd})"
  }
  let post = if live {
    "sd_running(next) && sd_command(\{next},\{seed},\{ca},\{out},NIL,\{if saved {p} else {q}},\{q},\{if saved {ph} else {target}})"
  } else {
    "40960 <= LENGTH(\{next}) && sd_common(next) && sd_private(next) && sd_at(next,12) == \{if done {10} else {11}}"
  }
  let pre = tm(
    "sd_point(\{args.join(",")}) && sd_account(\{view},v,x,y,t,\{seed},\{c},\{out}) && sd_boundary(t,seed,sd_at(\{view},44),\{c},out,out,\{p},\{ph}) && " +
    "sd_read_frame(\{view},\{next},\{base},chunk,x,\{a},n,\{q},\{w}) && p \{if commit || done {"<"} else {"<="}} q && \{action} && \{post}",
  )
  let f = sd_fields(@kernel.assume_rule(pre))
  let point = sd_unfold("sd_point", f[0])
  let account = sd_unfold("sd_account", f[1])
  let residual = sd_unfold("sd_residual", account[1])
  let bound = sd_unfold("sd_boundary", f[2])
  let frame = sd_unfold("sd_read_frame", f[3])
  let facts = f + frame + [point[7], account[0], residual[0], residual[4]]
  let normalize = [
    @lists.thm("APPEND_NIL"),
    @lists.thm("LENGTH"),
    @arith.thm("ADD_CLAUSES"),
  ]
  let by_num = g => {
    sd_under(
      g,
      [bound[1], f[4], frame[11], frame[12]],
      seq([rw(normalize), @int.asm_arith_tac]),
    )
  }
  let history = sd_under(
    tm("sd_history(\{next},\{seed},\{out})"),
    [],
    rw(
      [frame[5], frame[6], frame[7], thm("sd_history")] +
      sd_unfold("sd_history", residual[6]),
    ),
  )
  let hold = "le_bits(\{ca},\{q},\{w})"
  let credit = "2064*LENGTH(\{ca})-LENGTH(\{out})"
  let step = if saved {
    let rule = sd_instance("sd_read_account", [("(c : \{bs})", c)])
    let rewin = t => @equal.subs(ths([@equal.sym(frame[15])]), t)
    [sd_apply(rule, facts + [history, rewin(f[2]), rewin(f[5])])]
  } else {
    let call = [
      seed,
      "sd_at(\{view},44)",
      c,
      out,
      out,
      p,
      ph,
      t,
      a,
      nil,
      q,
      hold,
      w,
      credit,
    ]
    let done_ = if bad {
      at("sd_command_invalid", call)
    } else {
      at(
        "sd_command_commit",
        call + [target, if done { "true" } else { "false" }],
      )
    }
    let law = @simp.rewrite_rule(ths(normalize))(done_)
    let answer = sd_fields(sd_apply(law, facts, solve=by_num))
    let join = @simp.rewrite_rule(ths([thm("sd_checkpoint")] + normalize))
    if commit {
      let reader = sd_fields(
        sd_apply(
          at("sd_account_reader", [
            view,
            args[1],
            seed,
            c,
            out,
            args[7],
            args[8],
            t,
          ]),
          facts,
        ),
      )
      let extension = at("sd_account_extend", [
        view,
        args[1],
        seed,
        c,
        out,
        args[7],
        args[8],
        t,
        a,
        nil,
        q,
        w,
        next,
        out,
        nil,
        q,
        target,
      ])
      let rewin_ans = @equal.subs(ths([@equal.sym(frame[15])]), answer[1])
      let hyps = sd_fill(
        @basics.dest_imp(@kernel.concl(extension)).0,
        facts + [history, rewin_ans] + answer,
        g => {
          sd_under(
            g,
            [],
            seq([
              rw(normalize + [thm("sd_checkpoint"), frame[3], reader[3]]),
              @tactics.first(
                @list.List(
                  (facts + answer + [history, rewin_ans]).map(v => {
                    @tactics.accept_tac(join(v))
                  }),
                ),
              ),
            ]),
          )
        },
      )
      [@bool.mp(extension, hyps)]
    } else {
      let update = sd_apply(
        at("sd_checkpoint_update", [t, c, out, a, nil, q, w]),
        facts + answer,
        solve=by_num,
      )
      let compose = sd_apply(
        at("sd_update_compose", [args[1], args[7], args[8], t, a, nil, u]),
        facts + sd_fields(update),
      )
      let valid = sd_apply(
        at("sd_final_header", [
          next,
          word(if done { "word(0)" } else { "word(4294967295)" }),
        ]),
        facts,
        solve=g => {
          sd_under(
            g,
            [f[9]],
            seq([@tactics.conv_tac(@words.word_reduce_conv), @int.asm_arith_tac]),
          )
        },
      )
      [compose, valid, answer[1]]
    }
  }
  let more = args +
    [next, a, nil, u] +
    (if live { [seed, base, out] } else { [] })
  let advance = at(
    if live {
      "sd_point_continue"
    } else {
      "sd_point_finish"
    },
    more,
  )
  let mod = @drule.match_mp(@arith.thm("MOD_LT"))(
    at("sd_at_bound", [view, "40"]),
  )
  let result = sd_apply(
    @simp.rewrite_rule(ths(normalize))(advance),
    facts + step.map(@simp.rewrite_rule(ths(normalize))),
    solve=g => {
      sd_under(
        g,
        [],
        seq([
          @tactics.try_tac(
            @logic.solve(rw(normalize + [frame[3], frame[4], point[7], mod])),
          ),
          rw(
            [
              thm("sd_checkpoint"),
              thm("sd_frame_same"),
              thm("dec_next"),
              thm("dec_hold"),
              thm("dec_width"),
            ] +
            normalize +
            frame +
            step +
            f[6:].to_owned(),
          ),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          rw(step.map(@simp.rewrite_rule(ths([thm("dec_next")] + normalize)))),
        ]),
      )
    },
  )
  let claim = if saved {
    let extra = tm(
      "\{q} == 8*LENGTH(\{ca}) && sd_read_ahead(\{seed},sd_at(\{view},44),\{ca},\{out},\{p},\{ph},\{q}+1)",
    )
    let support = sd_fields(@kernel.assume_rule(extra))
    let pair = sd_fields(
      sd_apply(
        sd_instance("sd_read_checkpoint", [
          ("(c : \{bs})", c),
          ("(win : Num)", "sd_at(\{view},44)"),
        ]),
        facts,
      ),
    )
    let reject = sd_apply(
      sd_instance("sd_read_eof", [
        ("(c : \{bs})", ca),
        ("(win : Num)", "sd_at(\{view},44)"),
        (t, u),
      ]),
      pair + [@equal.subs(ths([support[0]]), support[1])],
    )
    @bool.conj(result, @bool.disch(extra, reject))
  } else {
    result
  }
  let proof = @bool.gen_all(@bool.disch(pre, claim))
  assert_true(@kernel.hyp(proof).is_empty())
  @logic.record("sd_point_read_" + path, proof, kind="theorem")
}

///|
fn sd_point_read_saved() -> Unit raise {
  sd_parse_point_rule("saved")
}

///|
fn sd_point_read_commit() -> Unit raise {
  sd_parse_point_rule("commit")
}

///|
fn sd_point_read_done() -> Unit raise {
  sd_parse_point_rule("done")
}

///|
fn sd_point_read_reject() -> Unit raise {
  sd_parse_point_rule("reject")
}

// Rebuild the point at the next dispatch. Keep the original input and
// dictionary witnesses local to this lemma, including across the last
// byte of a stored block.

///|
fn sd_point_output(path : String) -> Unit raise {
  let stored = path.has_prefix("stored")
  let lit = path == "literal"
  let more = path.has_suffix("_part")
  let done = path == "stored_done"
  let mode = if stored { "stored" } else if lit { "literal" } else { "match" }
  let args = sd_point_args()
  let view = args[2]
  let next = "(next : \{bs})"
  let seed = "(seed : \{bs})"
  let out = "(out : \{bs})"
  let base = "(base : \{bs})"
  let c = "APPEND(\{base},\{args[7]})"
  let nil = "(NIL : \{bs})"
  let b = if lit {
    "[(word(sd_at(\{view},112)) : Word[8])]"
  } else {
    "(b : \{bs})"
  }
  let a = if stored { b } else { nil }
  let u = "(u : StreamDecState)"
  let ph = if done {
    10
  } else if more {
    if stored {
      4
    } else {
      9
    }
  } else if stored {
    2
  } else {
    8
  }
  let copy = if lit {
    "sd_at(next,80) == sd_at(view,80)"
  } else {
    "sd_at(next,80)+LENGTH(\{b}) == sd_at(view,80) && " +
    (if more { "0 < sd_at(next,80)" } else { "sd_at(next,80) == 0" }) +
    (if stored {
      if more {
        ""
      } else if done {
        " && sd_at(view,16) == 1"
      } else {
        " && !(sd_at(view,16) == 1)"
      }
    } else {
      " && seed_copy(LENGTH(b),sd_at(view,84),REVERSE(\{out}),\{seed}) == REVERSE(APPEND(out,b))"
    })
  }
  let pre = tm(
    "sd_point(\{args.join(",")}) && sd_running(\{view}) && sd_account(view,v,x,y,t,\{seed},\{c},\{out}) && " +
    "\{sd_output_mode(mode,view)} && 40960 <= LENGTH(view) && LENGTH(\{next}) == LENGTH(view) && drop(40960,next) == drop(40960,view) && " +
    "take(8072,drop(120,view)) == take(8072,drop(120,next)) && \{sd_preserved_header(view,next,[0,4,12,40,56,60,80,108])} && " +
    "sd_output_view(view,next,seed,out,\{a},\{b}) && sd_at(next,56) == ring_len(sd_at(view,56)+LENGTH(\{b})) && sd_at(next,60) == MOD(sd_at(view,60)+LENGTH(\{b}),32768) && " +
    "sd_at(next,108) == 0 && sd_at(next,12) == \{ph} && \{copy} && " +
    "LENGTH(x)+LENGTH(\{a}) <= val(n) && APPEND(x,\{a}) == take(LENGTH(APPEND(x,\{a})),chunk) && LENGTH(y)+LENGTH(\{b}) <= val(cap)",
  )
  let params = args + [next, seed, base, out] + (if lit { [] } else { [b] })
  let now = args.copy()
  now[2] = next
  now[7] = "APPEND(\{args[7]},\{a})"
  now[8] = "APPEND(\{args[8]},\{b})"
  now[9] = u
  now[10] = sd_point_work(next)
  let goal = @bool.mk_exists(tm(u), tm("sd_point(\{now.join(",")})"))
  let given = sd_fields(@kernel.assume_rule(pre))
  let residual = sd_unfold("sd_account", given[2])[1]
  let source = sd_apply(
    at("sd_output_command_" + mode, [view, args[9], seed, c, out]),
    given + [residual],
  )
  let (clean, ex) = @bool.conj_pair(source)
  let bounds = sd_fields(
    sd_apply(at("sd_output_bounds", [view]), [given[1]] + sd_fields(clean)),
  )
  let common = given +
    sd_fields(clean) +
    bounds[:4].to_owned() +
    (if lit {
      []
    } else {
      sd_fields(@bool.mp(bounds[if stored { 5 } else { 6 }], given[3]))
    })
  let frame = common +
    sd_unfold(
      "sd_output_view",
      given.filter(t => @logic.head_name(@kernel.concl(t)) == "sd_output_view")[0],
    )
  let numeric = common.filter(t => {
    let tag = @logic.head_name(@kernel.concl(t))
    tag == "<=" ||
    tag == "<" ||
    (tag == "=" && @logic.head_name(@equal.lhs(@kernel.concl(t))) != "APPEND")
  })
  let by_num = g => sd_arithmetic(numeric, g)
  let header = sd_fields(
    sd_apply(
      at("sd_emit_header", [view, next, "LENGTH(\{b})"]),
      frame,
      solve=by_num,
    ),
  )
  let valid = if done {
    let rule = at("sd_final_header", [next, word("word(0)")])
    sd_apply(rule, frame + header, solve=g => {
      sd_under(
        g,
        numeric,
        seq([@tactics.conv_tac(@words.word_reduce_conv), @int.asm_arith_tac]),
      )
    })
  } else {
    sd_apply(at("sd_output_running", [next]), frame + header, solve=g => {
      sd_under(
        g,
        numeric,
        seq([
          arw([thm("ring_len")]),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          rw([]),
          @tactics.repeat_tac(@class.cond_cases_tac),
          @int.asm_arith_tac,
        ]),
      )
    })
  }
  let prf = sd_recover(ex, cmd => {
    let facts = sd_fields(cmd)
    let alpha = if stored {
      []
    } else {
      [
        sd_apply(
          at("sd_preserve_alphabets", [
            view,
            next,
            "(ll : \{sd_ns})",
            "(dd : \{sd_ns})",
          ]),
          frame + facts,
          solve=by_num,
        ),
      ]
    }
    let account = sd_instance("sd_account_" + path, [
      (sd_state, view),
      ("(c : \{bs})", c),
    ])
    let data = (frame + facts + alpha).map(
      @simp.pure_rewrite_rule(ths([facts[2]])),
    )
    let answer = sd_apply(account, data, solve=by_num)
    let result = @simp.pure_rewrite_rule(ths([@equal.sym(facts[2])]))(answer)
    let obs = sd_fields(result)
    let t1 = parts(@kernel.concl(obs[0]))[if done { 3 } else { 4 }]
    let next_args = (args + [next, a, b]).map(tm) +
      [t1] +
      (if done { [] } else { [seed, base, "APPEND(\{out},\{b})"].map(tm) })
    let advance = @bool.specl(
      @list.List(next_args),
      thm(if done { "sd_point_finish" } else { "sd_point_continue" }),
    )
    let point = sd_apply(advance, frame + obs + [valid], solve=g => {
      sd_under(
        g,
        [],
        seq([
          @tactics.try_tac(
            @logic.solve(rw(obs + numeric + [@lists.thm("APPEND_NIL")])),
          ),
          rw(
            [
              @lists.thm("APPEND_NIL"),
              thm("sd_checkpoint"),
              thm("sd_frame_same"),
              thm("dec_next"),
              thm("dec_hold"),
              thm("dec_width"),
              thm("le_bits"),
            ] +
            numeric +
            [valid],
          ),
          @tactics.try_tac(@logic.solve(rw(obs))),
          @tactics.try_tac(@logic.solve(@int.arith_tac)),
        ]),
      )
    })
    @bool.exists_rule(goal, t1, point)
  })
  let vs = @list.List(params.map(tm))
  sd_closed(
    "sd_point_" + path,
    @bool.list_mk_forall(vs, @bool.mk_imp(pre, goal)),
    @bool.genl(vs, @bool.disch(pre, prf)),
  )
}

///|
fn sd_point_literal() -> Unit raise {
  sd_point_output("literal")
}

///|
fn sd_point_match() -> Unit raise {
  sd_point_output("match")
}

///|
fn sd_point_match_part() -> Unit raise {
  sd_point_output("match_part")
}

///|
fn sd_point_stored_part() -> Unit raise {
  sd_point_output("stored_part")
}

///|
fn sd_point_stored_block() -> Unit raise {
  sd_point_output("stored_block")
}

///|
fn sd_point_stored_done() -> Unit raise {
  sd_point_output("stored_done")
}

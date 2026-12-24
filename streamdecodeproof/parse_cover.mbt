// A parser returns either to the next ranked point or to the common
// starvation suffix. Both continuations borrow the identical heap.

///|
fn sd_parse_resume(
  goal : @kernel.Term,
  starved : Bool,
  old : @kernel.Thm,
  transition : @kernel.Thm,
  raw : String,
  facts : Array[@kernel.Thm],
  phase : @kernel.Thm,
  room : @kernel.Thm,
) -> @kernel.Thm raise {
  let (point, change) = @bool.conj_pair(transition)
  if !starved {
    let jump = sd_jump_output(
      goal,
      old,
      point,
      raw,
      sd_fields(change).map(@simp.rewrite_rule(ths([thm("sd_payload_cells")]))),
    )
    return normal(
      @kernel.inst_rule(
        @list.List([(tm(sd_heap_frame), tm("(fp : \{rty})"))]),
        jump,
      ),
    )
  }
  let regs = @basics.dest_list(parts(parts(goal)[0])[1]).to_array()
  let args = parts(@kernel.concl(point))
  let subst = sd_dispatch_locals().mapi((i, name) => {
      (@kernel.rand(@kernel.rand(regs[10 + i])), tm(word(name)))
    }) +
    [
      (tm(raw), tm(sd_xs)),
      (args[7], tm("(x : \{bs})")),
      (args[9], tm("(t : StreamDecState)")),
      (args[10], tm("(rank : Num)")),
    ]
  let suffix = @kernel.inst_rule(
    @list.List(subst),
    @bool.spec_all(thm("sd_cover_suffix")),
  )
  let rule = @simp.pure_rewrite_rule(ths([thm("sd_payload_phase")]))(suffix)
  let (consumed, bad) = @bool.conj_pair(change)
  let reject = @bool.disch(tm("(last : Bool)"), bad)
  sd_apply(rule, facts + [point, room, consumed, reject], solve=g => {
    sd_arithmetic([phase], g)
  })
}

///|
fn sd_parse_jump(
  starved : Bool,
  old : @kernel.Thm,
  transition : @kernel.Thm,
  raw : String,
  facts : Array[@kernel.Thm],
  phase : @kernel.Thm,
  room : @kernel.Thm,
  rules : Array[@kernel.Thm],
) -> @tactics.Tactic {
  g => {
    let back = sd_parse_resume(
      g.1,
      starved,
      old,
      transition,
      raw,
      facts,
      phase,
      room,
    )
    let open_ = @simp.pure_once_rewrite_rule(ths([thm("sd_entails")]))(back)
    let deduce = @simp.rewrite_rule(ths([room] + rules))(open_)
    seq([
      @simp.pure_once_rewrite_tac(ths([thm("sd_entails")])),
      gen,
      @tactics.disch_then(u => {
        let actual = @simp.rewrite_rule(ths(rules))(u)
        seq([
          @tactics.match_mp_tac(deduce),
          @tactics.repeat_tac(@tactics.conj_tac),
          @tactics.first(
            @list.List(sd_flat(actual).map(t => @tactics.accept_tac(t))),
          ),
        ])
      }),
    ])(g)
  }
}

///|
fn sd_parse_case(
  target : @kernel.Term,
  name : String,
  index : Int32,
  env : Array[(String, String)],
  before : Array[@kernel.Thm],
  tests : Array[@kernel.Thm],
  limits : Array[@kernel.Thm],
  result : @kernel.Thm,
  jump : @tactics.Tactic,
) -> @kernel.Thm raise {
  let choice = @basics.list_mk_icomb(name, @list.List(parts(parts(target)[1])))
  let claim = @basics.list_mk_icomb(
    "sd_entails",
    @list.List([parts(target)[0], choice]),
  )
  let witnesses = sd_case_witnesses(name, env)
  let actual = [result, @pair.thm("FST"), @pair.thm("SND")]
  let selected = sd_under(
    claim,
    [],
    seq([
      @simp.pure_once_rewrite_tac(ths([thm("sd_entails")])),
      gen,
      @tactics.disch_then(t => {
        let old = @simp.rewrite_rule(ths(before))(t)
        seq(sd_flat(old).map(u => @tactics.assume_tac(u)))
      }),
      rw([thm(name)]),
      witnesses,
      @logic.beta_goal(),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.try_tac(@logic.solve(rw([thm("sd_entails")]))),
            rw(actual),
            jump,
          ]),
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([
              seq([
                rw(actual + [thm("wasm_bool_zero")]),
                rw(tests),
                rw([@equal.gsym(@words.thm("VAL_EQ"))]),
                @tactics.conv_tac(@words.word_reduce_conv),
                rw(tests),
                @int.arith_tac,
              ]),
              seq([
                rw(before),
                @tactics.repeat_tac(@tactics.conj_tac),
                @tactics.try_tac(
                  @logic.solve(
                    @tactics.first_assum(t => @tactics.accept_tac(t)),
                  ),
                ),
                @tactics.conv_tac(@words.word_reduce_conv),
                rw([@equal.gsym(@words.thm("VAL_EQ"))]),
                @tactics.conv_tac(@words.word_reduce_conv),
                g => @tactics.accept_tac(sd_arithmetic(limits, g.1))(g),
              ]),
            ]),
          ),
        ]),
      ),
    ]),
  )
  sd_dispatch_path(target, selected, index)
}

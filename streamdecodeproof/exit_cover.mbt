// Lift both kinds of published answers through the continuation selected
// by the caller. No assumption is needed about the values of scratch
// locals on return.

///|
fn sd_from_fields(
  rule : @kernel.Thm,
  inputs : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let needs = @basics.conjuncts(@basics.dest_imp(@kernel.concl(rule)).0)
  sd_accept(
    rule,
    needs
    .to_array()
    .map(cond => {
      for u in inputs {
        if @basics.aconv(cond, @kernel.concl(u)) {
          return u
        }
      }
      raise Failure("missing dispatch fact " + @logic.show(cond))
    }),
  )
}

///|
fn sd_exit_return() -> Unit raise {
  let obligation = @basics.dest_imp(
      @kernel.concl(thm("sd_active_from_dispatch")),
    ).0
  let live = @basics.dest_imp(@basics.strip_forall(obligation).1).0
  let caller = @basics.dest_conj(live).1
  let post = @kernel.vsubst(
    @list.List([(tm("val(\{word("cap")})"), tm("(size : Num)"))]),
    caller,
  )
  let room = tm(
    "val(\{word("off")})+val(\{word("cap")}) <= LENGTH((dst0 : \{bs}))",
  )
  for kind in ["wait", "terminal", "truncated"] {
    let answer = @bool.spec_all(thm("sd_point_" + kind))
    let need = @basics.dest_imp(@kernel.concl(answer)).0
    let pre = @bool.mk_conj(post, @bool.mk_conj(room, need))
    let inputs = sd_fields(@kernel.assume_rule(pre))
    let answered = @bool.undisch(answer)
    let a = parts(@kernel.concl(answered))
    let apply = @bool.specl(@list.List(a[7:].to_owned()), inputs[0])
    let result = @bool.mp(apply, answered)
    let view = @simp.pure_once_rewrite_rule(ths([thm("sd_point")]))(inputs[2])
    let obs = @simp.pure_once_rewrite_rule(ths([thm("sd_answer")]))(answered)
    let frame = @kernel.inst_rule(
      @list.List([
        (a[8], tm("(next : \{bs})")),
        (@kernel.rand(a[7]), tm(word("code"))),
      ]),
      @bool.spec_all(thm("sd_return_frame")),
    )
    let step = sd_from_fields(
      frame,
      inputs + sd_fields(view) + sd_fields(obs) + [result],
    )
    let done = @bool.prove_hyp(
      @bool.conjunct2(@bool.conjunct2(@kernel.assume_rule(pre))),
      step,
    )
    let proof = @bool.gen_all(@bool.disch(pre, done))
    assert_true(@kernel.hyp(proof).is_empty())
    @logic.record("sd_return_" + kind, proof, kind="theorem")
  }
}

///|
/// Instantiate the native path's region variable by the other nine
/// regions and the outside heap. The only overwritten payload on a stop
/// is the state. The output already produced remains in place.
fn sd_cover_stop(name : String, phase : String, status : String) -> Unit raise {
  let rip = tm(word("r10"))
  let code = tm(word(status))
  let terminal = name.has_prefix("loop_")
  let exhausted = name == "stored_exhausted"
  let ph = if terminal { tm(word(phase)) } else { rip }
  let regs = sd_dispatch_regs()
  regs[10] = if terminal { word(phase) } else { word("r10") }
  let end_regs = if terminal { regs } else { sd_pass_regs() }
  let room = tm(sd_room_check)
  let frame = sd_live_cells(sd_xs, "(y : \{bs})")
  let image = (cells : Array[String]) => {
    region(cells).replace_all(
      old="(fp : \{rty})",
      new="(" + sd_heap_frame + ")",
    )
  }
  let keep = tm(image(frame[1:].to_owned()))
  let before = sd_exp_view(regs, [], image(frame))
  let returns = if exhausted {
    @kernel.inst_rule(
      @list.List([11, 12, 15].map(j => (tm(end_regs[j]), tm(regs[j])))),
      @bool.spec_all(thm("sd_cover_suffix")),
    )
  } else {
    @kernel.inst_rule(
      @list.List([
        (ph, tm(word("phase"))),
        (code, tm(word("status"))),
        (tm(values(end_regs)), tm("(locals : List[Value])")),
      ]),
      @bool.spec_all(
        thm(if terminal { "sd_return_terminal" } else { "sd_return_wait" }),
      ),
    )
  }
  let (pre, exit) = @basics.dest_imp(@kernel.concl(returns))
  let facts = @basics.conjuncts(pre).to_array()[:6].to_owned() + [room]
  if exhausted {
    facts.push(tm("val(\{word("r10")}) == 4"))
    facts.push(tm("LENGTH((x : \{bs})) == val(\{word("n")})"))
  } else if !terminal {
    let pending = if name == "stored_full" {
      "val(\{word("r10")}) == 4 && LENGTH((x : \{bs})) < val(\{word("n")})"
    } else {
      "val(\{word("r10")}) == 9 || (val(\{word("r10")}) == 8 && sd_at(\{sd_xs},108) == 1)"
    }
    facts.push(tm("LENGTH((y : \{bs})) == val(\{word("cap")})"))
    facts.push(tm(pending))
  }
  let sa = @logic.sassn
  let rule = thm("sd_case_" + name)
  let pred = @basics.strip_abs(
      @equal.rhs(@basics.strip_forall(@kernel.concl(rule)).1),
    ).1
  let witnesses = @basics.strip_exists(pred).0
    .to_array()
    .map(x => if x == tm("(fp : \{rty})") { keep } else { x })
  let ret = if exhausted { parts(parts(exit)[1])[0] } else { parts(exit)[1] }
  let after = if exhausted { parts(exit)[1] } else { tm("(after : \{sa})") }
  let target = @basics.list_mk_icomb(
    "sd_case_" + name,
    @list.List([ret, after, tm("(jump : \{sa})")]),
  )
  let entail = @basics.list_mk_icomb("sd_entails", @list.List([before, target]))
  let point = facts[2]
  let view = @simp.pure_once_rewrite_rule(ths([thm("sd_point")]))(
    @kernel.assume_rule(point),
  )
  let count = sd_fields(view)
  let extra = if terminal {
    @tactics.all_tac
  } else {
    seq(
      [0, 4].mapi((i, k) => {
        seq([
          sd_fact(
            "sd_write_other32",
            [sd_xs, "12", word("r10"), k.to_string()],
            @int.asm_arith_tac,
          ),
          @tactics.first_assum(u => {
            let changed = @simp.pure_once_rewrite_rule(ths([u]))(count[3 + i])
            if @basics.aconv(
                @kernel.concl(changed),
                @kernel.concl(count[3 + i]),
              ) {
              @tactics.no_tac
            } else {
              @tactics.assume_tac(changed)
            }
          }),
        ])
      }),
    )
  }
  let claim = @bool.mk_imp(@bool.list_mk_conj(@list.List(facts)), entail)
  let keep_fact = @tactics.first_assum(u => @tactics.accept_tac(u))
  let numeric = seq([
    rw([thm("sd_pending_choice")]),
    rw([
      thm("wasm_bool_zero"),
      @equal.gsym(@words.thm("VAL_EQ")),
      thm("sd_cell_val"),
    ]),
    @tactics.conv_tac(@words.word_reduce_conv),
    @int.asm_arith_tac,
  ])
  let eof = if exhausted {
    @logic.have(
      "(last : Bool) → dec_reject((t : StreamDecState),NIL)",
      seq([
        @tactics.disch_tac,
        sd_fact("sd_write_view", [sd_xs, "12", word("r10")], @int.asm_arith_tac),
        @tactics.undisch_tac(point),
        rw([thm("sd_point"), thm("sd_account")]),
        @tactics.disch_tac,
        @logic.split_conjs(),
        @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
        @tactics.match_mp_tac(
          at("sd_stored_rejection", [
            "sd_write(\{sd_xs},12,\{word("r10")})",
            "(t : StreamDecState)",
            "(seed' : \{bs})",
            "APPEND((base : \{bs}),(x : \{bs}))",
            "(out : \{bs})",
          ]),
        ),
        arw([]),
      ]),
    )
  } else {
    @tactics.all_tac
  }
  let _ = @logic.lemma_term(
    "sd_cover_" + name,
    @bool.list_mk_forall(@kernel.frees(claim), claim),
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      extra,
      eof,
      @simp.pure_once_rewrite_tac(ths([thm("sd_entails")])),
      gen,
      @tactics.disch_tac,
      rw([rule]),
      seq(witnesses.map(v => @tactics.exists_tac(v))),
      @logic.beta_goal(),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.try_tac(@logic.solve(rw([thm("sd_entails")]))),
            @tactics.match_mp_tac(normal(returns)),
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.try_tac(@logic.solve(keep_fact)),
            numeric,
          ]),
          seq([
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.try_tac(@logic.solve(keep_fact)),
            @tactics.first(
              @list.List([
                @logic.solve(
                  seq([
                    rw([thm("st")]),
                    @logic.beta_goal(),
                    @tactics.rule_assum_tac(
                      @simp.rewrite_rule(ths([thm("st")])),
                    ),
                    @logic.split_conjs(),
                    arw([]),
                  ]),
                ),
                numeric,
              ]),
            ),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

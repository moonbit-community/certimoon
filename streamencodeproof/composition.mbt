// The schedule proof uses a contiguous state array between invocations.
// The initialization image lemma must collect the individual ABI cells
// into this representation. No memory from a prior call is assumed live
// other than the bytes handed to the next call by the driver.

///|
let se_init_cost = "1000000000000000"

///|
let se_inv_type = "(\{bs},\{bs},\{bs},Num,Bool,Num,Num) -> Bool"

///|
fn se_open(
  names : Array[String],
  k : @tactics.ThmTactic,
) -> @tactics.ThmTactic raise {
  let xs = names.map(tm)
  th => {
    g => {
      let steps : Array[(@kernel.Term, @kernel.Thm)] = []
      let mut cur = th
      for x1 in xs {
        let (x, bod) = @basics.dest_exists(@kernel.concl(cur))
        let next = @kernel.assume_rule(
          @kernel.vsubst(@list.singleton((x1, x)), bod),
        )
        steps.push((x1, cur))
        cur = next
      }
      let (meta, gls, just) = k(cur)(g)
      (
        meta,
        gls,
        (i, ths) => {
          let mut res = just(i, ths)
          for j = steps.length() - 1; j >= 0; j = j - 1 {
            let (x1, prev) = steps[j]
            res = @bool.choose_rule(x1, @drule.instantiate_all(i, prev), res)
          }
          res
        },
      )
    }
  }
}

///|
fn se_spec_at(t : @kernel.Thm, args : Array[String]) -> @kernel.Thm raise {
  @bool.ispecl(@list.List(args.map(tm)), t)
}

///|
fn se_pack(ts : Array[@kernel.Thm]) -> @kernel.Thm raise {
  let last = ts.length() - 1
  ts[:last].to_owned().rev_fold(init=ts[last], (acc, t) => @bool.conj(t, acc))
}

///|
fn se_fields(t : @kernel.Thm) -> Array[@kernel.Thm] raise {
  @bool.conjuncts_rule(t).to_array()
}

///|
fn se_accept(t : @kernel.Thm, inputs : Array[@kernel.Thm]) -> @kernel.Thm raise {
  let facts = se_pack(inputs)
  guard @basics.aconv(
    @basics.dest_imp(@kernel.concl(t)).0,
    @kernel.concl(facts),
  ) else {
    raise Failure(
      "unexpected driver premise " +
      @logic.show(@basics.dest_imp(@kernel.concl(t)).0) +
      " given " +
      @logic.show(@kernel.concl(facts)),
    )
  }
  @bool.mp(t, facts)
}

///|
fn se_mono_call(
  t : @kernel.Thm,
  increase : @tactics.Tactic,
  post : @tactics.ThmTactic,
) -> @tactics.Tactic {
  g => {
    let a = parts(@kernel.concl(t))
    let b = parts(g.1)
    let law = @bool.ispecl(
      @list.List(a[:10].to_owned() + [b[9], a[10], b[10]]),
      thm("se_execution_mono"),
    )
    let budget = @bool.mp(law, t)
    let le = @tactics.prove(@basics.dest_imp(@kernel.concl(budget)).0, increase)
    let applied = @bool.mp(budget, le)
    seq([
      @tactics.match_mp_tac(applied),
      @logic.beta_goal(),
      gen,
      @tactics.disch_then(post),
    ])(g)
  }
}

///|
let se_cfg : Array[String] = [
  "(fmt : Num)",
  "(mode : Num)",
  "(preset : Option[\{bs}])",
]

///|
let se_env : Array[String] = [
  "(fs : List[Cl])",
  "(inst : Inst)",
  "(s : Wstore)",
  "(frame : Wframe)",
  "(memidx : Num)",
  "(outside : \{heap})",
  "(stack : List[Value])",
  "(p : Word[32])",
]

///|
let se_driver_args : Array[String] = [
  "(chunks : \{se_queue_ty})",
  "(queue : \{se_queue_ty})",
  "(finish_last : Bool)",
  "(t : Num)",
  "(seen : \{bs})",
  "(sent : \{bs})",
]

///|
let se_sample : Array[String] = ["(n : Num)", "(action : Num)", "(cap : Num)"]

///|
fn drive_base(boot : @kernel.Thm, base : @kernel.Thm) -> @tactics.Tactic raise {
  let dirty = "(dirty : \{bs})"
  let law = se_spec_at(
    boot,
    se_env + [dirty, "(dict : Word[32])", "(has : Word[32])"],
  )
  let first = "se_initial(\{dirty}," + se_cfg.join(",") + ")"
  seq([
    gen,
    @tactics.disch_then(h => {
      let hs = se_fields(h)
      let ready = se_accept(@bool.ispec(tm(dirty), base), [hs[6], hs[8]])
      se_mono_call(@bool.mp(law, h), @int.arith_tac, answer => {
        seq([
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([
              @tactics.accept_tac(@bool.conjunct1(answer)),
              seq([
                @tactics.exists_tac(tm(first)),
                rw([
                  @bool.conjunct2(answer),
                  @lists.thm("APPEND"),
                  @lists.thm("LENGTH"),
                  @arith.thm("ADD_CLAUSES"),
                  @arith.thm("LE_REFL"),
                ]),
                @tactics.exists_tac(tm("1")),
                @tactics.exists_tac(tm("0")),
                rw([thm("se_eligible"), ready]),
              ]),
            ]),
          ),
        ])
      })
    }),
  ])
}

///|
let drive_witness : String = "(t : Num) => (state : \{bs}) => (queue : \{se_queue_ty}) => (seen : \{bs}) => (sent : \{bs}) => " +
  "APPEND(seen,stream_flat(queue)) == stream_flat((chunks : \{se_queue_ty})) && " +
  "t+LENGTH(queue) <= LENGTH(chunks)+LENGTH(sent) && " +
  "(∃ phase : Num, ∃ debt : Num, se_eligible(queue,(finish_last : Bool),phase) && (debt == 0 || 0 < LENGTH(se_front(queue))) && (driver_inv : \{se_inv_type})(state,seen,sent,phase,true,debt,0))"

///|
fn drive_step(
  rule_ : @kernel.Thm,
  facts : Array[@kernel.Thm],
) -> @tactics.Tactic {
  let ph = "(phase : Num)"
  let v = se_driver_args
  let sizes = [
    v[0],
    v[1],
    v[4],
    v[5],
    v[3],
    "stream_overhead(" + se_cfg[0] + "," + se_cfg[2] + ")",
  ]
  seq([
    gen,
    @tactics.disch_then(h => {
      let (joined, more) = @bool.conj_pair(h)
      let (paid, some) = @bool.conj_pair(more)
      se_open([ph, "(debt : Num)"], entry => {
        let (eligible, hold) = @bool.conj_pair(entry)
        let (retry, inv) = @bool.conj_pair(hold)
        let state = se_fields(@drule.match_mp(rule_)(inv))
        let budget = se_accept(at("se_driver_budget", sizes), [
          joined,
          paid,
          @simp.rewrite_rule(ths([thm("sync_deflate_bound_zero")]))(state[7]),
        ])
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            @tactics.accept_tac(budget),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                @tactics.accept_tac(joined),
                seq([
                  gen,
                  @tactics.disch_then(req => {
                    let inputs = se_fields(req)
                    let ready = se_accept(
                      at("se_driver_ready", [
                        v[1],
                        v[2],
                        se_sample[0],
                        se_sample[1],
                        ph,
                      ]),
                      [inputs[0], inputs[2], eligible],
                    )
                    let export_call = se_spec_at(
                      state[9],
                      se_env +
                      [
                        "(src : Word[32])",
                        "(dst : Word[32])",
                        "(table : Word[32])",
                        "(input : \{bs})",
                        "(buf : \{bs})",
                        "(tab : \{bs})",
                        "(off : Num)",
                        "(pos : Num)",
                        se_sample[0],
                        se_sample[2],
                        se_sample[1],
                      ],
                    )
                    let run = se_accept(
                      export_call,
                      se_fields(ready) + inputs[4:].to_owned(),
                    )
                    let more_time = seq([
                      @tactics.match_mp_tac(@arith.thm("LE_MULT2")),
                      @int.arith_tac,
                    ])
                    let pos = @bool.conjunct1(@bool.ispec(tm(v[3]), facts[4]))
                    se_mono_call(run, more_time, answer => {
                      drive_returns(
                        rule_,
                        facts[0],
                        budget,
                        joined,
                        paid,
                        inputs,
                        pos,
                        retry,
                        answer,
                      )
                    })
                  }),
                ]),
              ]),
            ),
          ]),
        )
      })(some)
    }),
  ])
}

///|
fn drive_returns(
  rule_ : @kernel.Thm,
  fmt : @kernel.Thm,
  budget : @kernel.Thm,
  joined : @kernel.Thm,
  paid : @kernel.Thm,
  inputs : Array[@kernel.Thm],
  positive : @kernel.Thm,
  retry_input : @kernel.Thm,
  answer : @kernel.Thm,
) -> @tactics.Tactic raise {
  let names = [
    "(updated : \{bs})",
    "(used : Num)",
    "(part : \{bs})",
    "(status : Num)",
  ]
  let extra = [
    "(next_phase : Num)", "(filled : Num)", "(drained : Num)", "(pending_end : Num)",
  ]
  let v = se_driver_args
  let chunk = "se_front(" + v[1] + ")"
  se_open(names, observed => {
    let o = se_fields(observed)
    let same = o[:9].to_owned().map(h => @tactics.accept_tac(h))
    let next = se_open(extra, change => {
      let c = se_fields(change)
      let cap = @simp.pure_rewrite_rule(ths([@equal.sym(inputs[1])]))(positive)
      let status = se_accept(
        at(
          "se_driver_status",
          [v[1], v[2]] + se_sample + [names[1], names[3], extra[0], extra[1], names[2]],
        ),
        [inputs[0], inputs[2], cap, o[8], c[7]],
      )
      let slice = se_accept(
        at("se_driver_slice", [
          names[1],
          se_sample[0],
          "(off : Num)",
          "(input : \{bs})",
          chunk,
        ]),
        [o[1], inputs[3]],
      )
      let no_sync = tf_tac(
        tm("!(se_action(" + v[1] + "," + v[2] + ") == 2)"),
        seq([@tactics.mp_tac(at("se_action_valid", [v[1], v[2]])), @int.arith_tac]),
      )
      let keep = @simp.rewrite_rule(
        ths([slice, inputs[0], inputs[2], no_sync, retry_input]),
      )(c[6])
      let tick = se_accept(
        at("se_driver_tick", v + [names[2], names[1], names[3], extra[0]]),
        [joined, paid, status],
      )
      let result = @simp.rewrite_rule(ths([]))(
        se_fields(@drule.match_mp(rule_)(keep))[8],
      )
      let done = @tactics.disch_then(h => {
        let (all, phase) = @bool.conj_pair(h)
        let full = @simp.pure_rewrite_rule(ths([all]))(@bool.mp(result, phase))
        let proof = @simp.rewrite_rule(ths([thm("sync_deflate_bound_zero")]))(
          @drule.match_mp(thm("se_done_inverse"))(@bool.conj(fmt, full)),
        )
        seq([rw([all, proof]), @tactics.mp_tac(budget), @int.arith_tac])
      })
      let retry = @tactics.disch_then(h => {
        let now = se_fields(h)
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            @tactics.accept_tac(now[0]),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                @tactics.accept_tac(now[1]),
                seq([
                  @tactics.exists_tac(tm(extra[0])),
                  @tactics.exists_tac(tm("LENGTH(" + chunk + ")-(used : Num)")),
                  @tactics.accept_tac(se_pack([now[2], now[3], keep])),
                ]),
              ]),
            ),
          ]),
        )
      })
      @tactics.thenl(
        seq([@tactics.mp_tac(tick), @class.cond_cases_tac]),
        @list.List([done, seq([rw([]), retry])]),
      )
    })(o[9])
    seq([
      se_witness(names),
      @tactics.thenl(
        @tactics.repeat_tac(@tactics.conj_tac),
        @list.List(same + [next]),
      ),
    ])
  })(answer)
}

///|
fn driver_composition() -> Unit raise {
  let start = init_image_claim()
  let steps = expected_step_total()
  let finish = expected_roundtrip()
  let goal = @bool.mk_imp(start, @bool.mk_imp(steps, finish))
  let _ = @logic.lemma_term(
    "se_driver_from_exports",
    goal,
    @tactics.disch_then(boot => {
      @tactics.disch_then(step => {
        let bound = @bool.conjunct2(@bool.conjunct2(step))
        @tactics.x_choose_then(tm("(rate : Num)"))(r => {
          seq([
            gen,
            @tactics.disch_then(valid => {
              let facts = se_fields(valid)
              let cfg = facts[:4].to_owned()
              let begin = se_accept(se_spec_at(boot, se_cfg), cfg)
              let witness = se_accept(
                se_spec_at(@bool.conjunct2(r), se_cfg),
                cfg,
              )
              @tactics.x_choose_then(tm("(driver_inv : \{se_inv_type})"))(law => {
                let (base, iter) = @bool.conj_pair(law)
                let collapse = ["se_front", "se_retry", "se_action"].map(n => {
                  @equal.gsym(thm(n))
                })
                let enter = seq([
                  se_witness(["(rate : Num)+" + se_init_cost, drive_witness]),
                  @logic.beta_goal(),
                  @simp.pure_rewrite_tac(ths(collapse)),
                ])
                seq([
                  enter,
                  @tactics.thenl(
                    @tactics.conj_tac,
                    @list.List([
                      @int.arith_tac,
                      @tactics.thenl(
                        @tactics.conj_tac,
                        @list.List([
                          drive_base(begin, base),
                          drive_step(iter, facts),
                        ]),
                      ),
                    ]),
                  ),
                ])
              })(witness)
            }),
          ])
        })(bound)
      })
    }),
    kind="theorem",
    doc="Composition rule for contiguous initialization and step preservation. The driver permits a separate Finish or Finish on the last chunk and preserves the actual memory result at every call.",
  )
}

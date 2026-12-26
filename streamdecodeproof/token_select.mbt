// Eliminate the observed returned tuples. The selection is made on the
// decoded symbol, never on an assumed well-formed DEFLATE sequence.

///|
fn sd_disjoin(
  cases : @kernel.Thm,
  index : Int32,
  apply_ : (Int32, @kernel.Thm) -> @kernel.Thm raise,
) -> @kernel.Thm raise {
  if !@basics.is_disj(@kernel.concl(cases)) {
    return apply_(index, cases)
  }
  let (a, b) = @basics.dest_disj(@kernel.concl(cases))
  @bool.disj_cases(
    cases,
    apply_(index, @kernel.assume_rule(a)),
    sd_disjoin(@kernel.assume_rule(b), index + 1, apply_),
  )
}

///|
fn sd_token_select(
  sub : Int32,
  facts : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let code = sub == 0 || sub == 3
  let name = if code { "sd_symbol_span" } else { "sd_field_span" }
  let normalize = @simp.pure_rewrite_rule(ths([thm("sd_cell_val")]))
  let law = normalize(sd_instance(name, sd_token_read_env(sub)))
  let nums = sd_numbers(facts)
  let args = facts + sd_unfold("sd_alphabets", facts[5])
  let read = sd_apply(law, args, solve=g => {
    sd_under(
      g,
      nums,
      seq([
        @tactics.try_tac(
          @logic.solve(
            rw(
              facts.filter(t => {
                @logic.eq_of(@kernel.concl(t), "sd_at") ||
                @logic.head_name(@kernel.concl(t)) == "sd_field_prefix"
              }),
            ),
          ),
        ),
        @int.asm_arith_tac,
      ]),
    )
  })
  sd_recover(read, body => {
    let h = sd_fields(body)
    let data = args + h[:h.length() - 1].to_owned()
    let invoke = (
      path : String,
      env : Array[(String, String)],
      more : Array[@kernel.Thm],
    ) => {
      let inputs = data + more
      let rule = normalize(sd_instance("sd_token_move_\{sub}_\{path}", env))
      sd_apply(rule, inputs, solve=g => {
        sd_under(
          g,
          sd_numbers(inputs) +
          inputs.filter(t => @basics.is_disj(@kernel.concl(t))),
          seq([@tactics.try_tac(@logic.solve(rw([]))), @int.asm_arith_tac]),
        )
      })
    }
    sd_disjoin(h[h.length() - 1], 0, (i, branch_) => {
      let given = sd_fields(branch_)
      if !code {
        if i == 1 {
          return invoke("wait", [], given)
        }
        let size = @simp.rewrite_rule(
          ths([@equal.gsym(@words.thm("VAL_EQ")), thm("sd_cell_val")]),
        )(branch_)
        if sub == 2 {
          return invoke("count", [], [size])
        }
        let view = "(view : \{bs})"
        let dist = "sd_at(\{view},112)+val(\{word("a")})"
        return sd_decide(tm("\{dist} <= sd_at(\{view},56)"), (ok_h, test_h) => {
          if !ok_h {
            let far = sd_arithmetic(
              [test_h],
              tm("sd_at(\{view},56) < \{dist} || sd_at(\{view},44) < \{dist}"),
            )
            return invoke("far", [], [size, far])
          }
          sd_decide(tm("\{dist} <= sd_at(\{view},44)"), (ok_w, test_w) => {
            if ok_w {
              invoke("match", [], [size, test_h, test_w])
            } else {
              let far = sd_arithmetic(
                [test_w],
                tm("sd_at(\{view},56) < \{dist} || sd_at(\{view},44) < \{dist}"),
              )
              invoke("far", [], [size, far])
            }
          })
        })
      }
      if i == 0 {
        return invoke("invalid", [], given)
      }
      if i == 1 {
        let flag = @simp.rewrite_rule(ths([given[0], @pair.thm("SND")]))(h[3])
        return invoke("wait", [], given + [flag])
      }
      sd_recover(branch_, out => {
        let values = sd_fields(out)
        let sym = "(sym : Num)"
        let idx = "(idx : Num)"
        let pred_ = if sub == 0 { "literal" } else { "distance" }
        sd_decide(tm("\{sym} < \{if sub == 0 {256} else {30}}"), (low, small) => {
          if low {
            return invoke(
              pred_,
              if sub == 0 {
                []
              } else {
                [(idx, sym)]
              },
              values + [small],
            )
          }
          let reserved = (hi : @kernel.Thm) => {
            let bound = sd_arithmetic(
              [hi, values[1]] + sd_numbers(args),
              tm(
                "\{if sub == 0 {"285 <"} else {"30 <="}} \{sym} && sym < \{if sub == 0 {288} else {32}}",
              ),
            )
            invoke("reserved", [], values + sd_fields(bound))
          }
          if sub == 3 {
            return reserved(small)
          }
          sd_decide(tm("\{sym} == 256"), (is_end, same) => {
            if is_end {
              return invoke(
                "end",
                [],
                values.map(@simp.pure_rewrite_rule(ths([same]))),
              )
            }
            sd_decide(tm("285 < \{sym}"), (high, large) => {
              if high {
                return reserved(large)
              }
              let j = "(\{sym}-257)"
              let got = sd_fields(
                sd_arithmetic(
                  [same, small, large],
                  tm("\{sym} == 257+\{j} && \{j} < 29"),
                ),
              )
              invoke(
                "length",
                [(idx, j)],
                values.map(t => @equal.subs(ths([got[0]]), t)) + [got[1]],
              )
            })
          })
        })
      })
    })
  })
}

///|
fn sd_token_step_rule(sub : Int32) -> Unit raise {
  let args = sd_point_args()
  let view = args[2]
  let prefix_ = "sd_reader_input(\{view},(base : \{bs}),dec_bits(\{args[9]}),\{args[3]},\{args[4]}) && take(sd_at(view,0),chunk) == \{args[7]}"
  let pre = @bool.mk_conj(
    tm(sd_token_start_formula() + " && " + prefix_),
    sd_token_stage(sub),
  )
  let facts = sd_flat(@kernel.assume_rule(pre))
  let search = sd_fields(
    sd_apply(
      at("sd_token_search_tables", [view, "(ll : \{sd_ns})", "(dd : \{sd_ns})"]),
      facts,
    ),
  )
  let private_ = sd_unfold("sd_private", sd_unfold("sd_running", facts[2])[3])
  let step = sd_token_select(sub, facts + search + [private_[7]])
  let proof = @bool.gen_all(@bool.disch(pre, step))
  assert_true(@kernel.hyp(proof).is_empty())
  @logic.record("sd_token_step_\{sub}", proof, kind="theorem")
}

///|
fn sd_token_step_ll() -> Unit raise {
  sd_token_step_rule(0)
}

///|
fn sd_token_step_length() -> Unit raise {
  sd_token_step_rule(2)
}

///|
fn sd_token_step_distance() -> Unit raise {
  sd_token_step_rule(3)
}

///|
fn sd_token_step_extra() -> Unit raise {
  sd_token_step_rule(4)
}

///|
fn sd_token_point_step() -> Unit raise {
  let point = sd_instance("sd_point_read_token", [])
  let pre = @basics.dest_imp(@kernel.concl(point)).0
  let old = sd_fields(@kernel.assume_rule(pre))
  let args = sd_point_args()
  let view = args[2]
  let sub = "sd_at(\{view},108)"
  let proof = sd_recover(@bool.undisch(point), read => {
    let parts_ = sd_flat(read)
    let prefix_ = parts_.filter(t => {
        @logic.head_name(@kernel.concl(t)) == "sd_token_prefix"
      })[0]
    let tok = sd_unfold("sd_token_prefix", prefix_)
    let hidden = sd_unfold("sd_private", sd_unfold("sd_running", parts_[0])[3])
    let full = parts_ + old + [tok[0], tok[1]]
    let mode = sd_arithmetic(
      [hidden[6], old[4]],
      tm("\{sub} == 0 || \{sub} == 2 || \{sub} == 3 || \{sub} == 4"),
    )
    let result = sd_disjoin(mode, 0, (i, h) => {
      let k = [0, 2, 3, 4][i]
      let env = sd_token_prefix_env(k)
      let origin = sd_apply(
        sd_instance("sd_token_origin_\{k}", env),
        full + [h],
      )
      let apply_stage = (stage : @kernel.Thm) => {
        sd_apply(sd_instance("sd_token_step_\{k}", []), full + sd_fields(stage))
      }
      if k == 0 {
        apply_stage(origin)
      } else {
        sd_recover(origin, apply_stage)
      }
    })
    let head = sd_unfold("sd_point", old[0])
    let limits = sd_arithmetic(
      [head[3], head[5], hidden[2]],
      tm("sd_at(\{view},0) <= val(\{word("n")}) && sd_at(view,76) < 15"),
    )
    @bool.conj(limits, result)
  })
  let checked = @bool.gen_all(@bool.disch(pre, proof))
  assert_true(@kernel.hyp(checked).is_empty())
  assert_true(@kernel.frees(@kernel.concl(checked)).is_empty())
  @logic.record("sd_token_point_step", checked, kind="theorem")
}

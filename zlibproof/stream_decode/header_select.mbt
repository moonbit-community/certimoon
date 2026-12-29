// The phase and saved subphase decide which reader to resume. Field
// completion is selected from the proved read, including a short read.

///|
fn sd_header_field_select(
  mode : Int32,
  facts : Array[@kernel.Thm],
  finish : (Array[@kernel.Thm]) -> @kernel.Thm raise,
) -> @kernel.Thm raise {
  let view = "(view : \{bs})"
  let c = "APPEND((base : \{bs}),(x : \{bs}))"
  let env = [
    (sd_state, view),
    ("(c : \{bs})", c),
    ("(q : Num)", "dec_bits((t : StreamDecState))"),
  ]
  let stage = sd_apply(sd_instance("sd_header_stage_\{mode}", env), facts)
  let start = facts.filter(t => {
      @logic.head_name(@kernel.concl(t)) == "sd_header_prefix"
    })[0]
  let data = facts + sd_flat(@kernel.eq_mp(stage, start))
  let read = sd_apply(sd_header_read_law(mode), data, solve=g => {
    sd_under(g, [], @int.arith_tac)
  })
  sd_recover(read, body => {
    let h = sd_fields(body)
    let more = data + h[:3].to_owned()
    sd_disjoin(h[3], 0, (index, choice) => {
      if index == 1 {
        return sd_apply(
          sd_instance(
            if mode == 2 {
              "sd_tag_move_wait"
            } else {
              "sd_header_step_\{mode}_wait"
            },
            [],
          ),
          more + sd_fields(choice),
          solve=g => sd_under(g, [], rw([])),
        )
      }
      let size = @equal.conv_rule(
        @words.word_reduce_conv,
        @simp.pure_rewrite_rule(ths([@equal.gsym(@words.thm("VAL_EQ"))]))(
          choice,
        ),
      )
      finish(more + [size])
    })
  })
}

///|
fn sd_header_stored_select(facts : Array[@kernel.Thm]) -> @kernel.Thm raise {
  let run = facts.filter(t => @logic.head_name(@kernel.concl(t)) == "sd_running")[0]
  let bounds = sd_fields(
    @bool.mp(at("sd_header_limits", ["(view : \{bs})"]), run),
  )
  let sub = sd_apply(bounds[5], facts)
  sd_disjoin(sub, 0, (j, h) => {
    let mode = if j == 0 { 3 } else { 31 }
    sd_header_field_select(mode, facts + [h], data => {
      let select = (path : String, more : Array[@kernel.Thm]) => {
        sd_apply(
          sd_instance("sd_header_step_\{mode}_\{path}", []),
          data + more,
          solve=g => sd_under(g, [], rw([])),
        )
      }
      if mode == 3 {
        return select("first", [])
      }
      let count = "sd_at((view : \{bs}),80)"
      sd_decide(tm("\{count}+val(\{word("a")}) == 65535"), (ok, good) => {
        if !ok {
          return select("bad", [good])
        }
        sd_decide(tm("\{count} == 0"), (empty, len) => {
          if !empty {
            return select("copy", [
              good,
              sd_arithmetic([len], tm("0 < \{count}")),
            ])
          }
          sd_decide(tm("sd_at((view : \{bs}),16) == 1"), (last, flag) => {
            select(if last { "done" } else { "again" }, [good, len, flag])
          })
        })
      })
    })
  })
}

///|
fn sd_header_point_rule(
  phase : Int32,
  select : (Array[@kernel.Thm]) -> @kernel.Thm raise,
  extra~ : Array[@kernel.Term] = [],
) -> Unit raise {
  let view = "(view : \{bs})"
  let point = sd_instance("sd_point_read_header", [])
  let fields = @basics.conjuncts(@basics.dest_imp(@kernel.concl(point)).0).to_array()
  let test_ = tm("sd_at(\{view},12) == \{sd_header_phase(phase)}")
  let guard_ = if phase < 7 {
    test_
  } else {
    @bool.mk_conj(
      test_,
      tm((if phase == 7 { "" } else { "!" }) + "(sd_at(\{view},104) == 0)"),
    )
  }
  let pre = @bool.list_mk_conj(
    @list.List(fields[:3].to_owned() + [guard_] + extra),
  )
  let given = sd_flat(@kernel.assume_rule(pre))
  let body = sd_apply(point, given, solve=g => sd_arithmetic([given[3]], g))
  let proof = sd_recover(body, read => {
    let f = sd_fields(read)
    let point_data = sd_unfold("sd_point", given[0])
    let used = sd_arithmetic(
      [point_data[3], point_data[5]],
      tm("sd_at(\{view},0) <= val(\{word("n")})"),
    )
    @bool.conj(used, select(given + f[:6].to_owned()))
  })
  let result = @bool.gen_all(@bool.disch(pre, proof))
  sd_closed(
    if phase == 2 {
      "sd_tag_point_step"
    } else {
      "sd_" + sd_hdr_name(phase) + "_point"
    },
    @kernel.concl(result),
    result,
  )
}

///|
fn sd_header_stored_point() -> Unit raise {
  sd_header_point_rule(3, sd_header_stored_select)
}

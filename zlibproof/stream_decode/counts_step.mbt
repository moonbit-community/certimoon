// Counts may reject HLIT before touching scratch. Only an accepted
// triple resets the permutation index and clears all nineteen widths.

///|
fn sd_counts_initial() -> String {
  "take(19,drop(576,(view : \{bs})))"
}

///|
fn sd_counts_env() -> Array[(String, String)] {
  sd_header_env() + [("(cl0 : \{bs})", sd_counts_initial())]
}

///|
fn sd_counts_goal() -> @kernel.Term raise {
  let regs = sd_header_image_args()
  let filled = "(filled : \{bs})"
  let env = @list.List(sd_counts_env().map(p => (tm(p.1), tm(p.0))))
  let mem = region(sd_hdr_cells(5, sd_header_regs() + [filled]))
  let eq = @kernel.vsubst(
    env,
    tm("\{sd_hdr_output(5)} == (\{word("rc")},\{mem})"),
  )
  let progress = tm(
    "LENGTH(\{filled}) == 19 && (∀ next : \{bs}, sd_header_image(\{regs.join(",")}) && take(19,drop(576,next)) == filled → sd_read_move(\{sd_move_args().join(",")}))",
  )
  @bool.list_mk_exists(
    @list.List((regs[2:].to_owned() + [filled]).map(tm)),
    @bool.mk_conj(eq, progress),
  )
}

///|
fn sd_header_field_reply(
  mode : Int32,
  path : String,
  env : Array[(String, String)],
  data : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let name = "sd_field_result_\{mode}_" +
    (if path == "wait" { "partial" } else { "full" })
  let need = word("word(\{sd_header_width(mode)})")
  let scalar = @words.word_reduce_conv(tm("val(\{need})"))
  let law = @simp.pure_rewrite_rule(ths([scalar, thm("sd_cell_val")]))(
    sd_instance(name, env),
  )
  sd_apply(law, data, solve=g => sd_arithmetic(sd_numbers(data), g))
}

///|
fn sd_counts_test(path : String) -> String {
  let v = "val(\{sd_count_words()[0]})"
  if path == "wait" {
    "true"
  } else if path == "counts" {
    "\{v} <= 286"
  } else {
    "286 < \{v}"
  }
}

///|
fn sd_counts_step(path : String) -> Unit raise {
  let pre = sd_header_branch_pre(5, path, sd_counts_test(path))
  let given = sd_header_data(5, path, pre)
  let c = sd_token_slice()
  let p = "(p : Num)"
  let pos = sd_header_end(5)
  let counts = if path == "wait" {
    []
  } else {
    sd_fields(
      sd_apply(
        sd_instance("sd_counts_values", [("(c : \{bs})", c), (p, p + "+3")]),
        given,
      ),
    )
  }
  let data = given + counts
  let helper = sd_header_field_reply(5, path, sd_counts_env(), data)
  let actual = if path == "wait" {
    helper
  } else {
    let flag = "word_ugt(\{sd_count_words()[0]},word(286))"
    let test_ = sd_under(
      tm(if path == "bad" { flag } else { "!(\{flag})" }),
      sd_numbers(data),
      seq([
        rw([thm("val_ugt")]),
        @tactics.conv_tac(@words.word_reduce_conv),
        @int.asm_arith_tac,
      ]),
    )
    @simp.rewrite_rule(ths([test_]))(helper)
  }
  let regs = sd_header_pack(5, path)
  let image = sd_header_image_facts(regs, data, path != "bad")
  let filled = if path == "counts" {
    sd_cl_clear()
  } else {
    sd_counts_initial()
  }
  let len = if path == "counts" {
    sd_under(
      tm("LENGTH(\{filled}) == 19"),
      [],
      rw([@lists.thm("LENGTH_REPLICATE")]),
    )
  } else {
    sd_apply(at("bulk_slice_length", ["(view : \{bs})", "576", "19"]), data, solve=g => {
      sd_arithmetic([data[1]], g)
    })
  }
  let next = "(next : \{bs})"
  let slice = tm("take(19,drop(576,\{next})) == \{filled}")
  let facts = data + image
  let advance = if path == "bad" {
    let law = sd_instance("sd_counts_bad_command", [
      ("(win : Num)", "sd_at((view : \{bs}),44)"),
      ("(c : \{bs})", c),
    ])
    let cmd = sd_apply(law, facts, solve=g => {
      sd_arithmetic(sd_numbers(facts), g)
    })
    sd_header_finish(pos, path, "reject", facts + [cmd])
  } else {
    let more = if path == "counts" {
      [
        sd_apply(at("sd_cl_cleared", [next, c, "\{p}+3+14"]), [
          image[1],
          @kernel.assume_rule(slice),
        ]),
      ]
    } else {
      []
    }
    let support = sd_header_continue(
      if path == "wait" {
        5
      } else {
        6
      },
      pos,
      facts + more,
    )
    sd_header_finish(pos, path, "saved", facts + support)
  }
  let req = @bool.mk_conj(@kernel.concl(image[0]), slice)
  let progress = @bool.gen(
    tm(next),
    @bool.disch(
      req,
      sd_fields(@kernel.assume_rule(req)).fold(init=advance, (t, h) => {
        @bool.prove_hyp(h, t)
      }),
    ),
  )
  let claim = sd_under(
    sd_counts_goal(),
    [],
    seq([
      seq((regs + [tm(filled)]).map(t => @tactics.exists_tac(t))),
      @tactics.accept_tac(
        sd_pack([
          @equal.conv_rule(@words.word_reduce_conv, actual),
          len,
          progress,
        ]),
      ),
    ]),
  )
  let proof = @bool.gen_all(@bool.disch(pre, claim))
  sd_closed("sd_header_step_5_\{path}", @kernel.concl(proof), proof)
}

///|
fn sd_counts_steps() -> Unit raise {
  for path in ["wait", "bad", "counts"] {
    sd_counts_step(path) catch {
      e => raise Failure("counts " + path + " " + e.to_string())
    }
  }
}

///|
fn sd_counts_point() -> Unit raise {
  sd_header_point_rule(5, facts => {
    sd_header_field_select(5, facts, data => {
      sd_decide(tm(sd_counts_test("counts")), (ok, h) => {
        let path = if ok { "counts" } else { "bad" }
        let numeric = if ok {
          h
        } else {
          sd_arithmetic([h], tm(sd_counts_test("bad")))
        }
        sd_apply(sd_instance("sd_header_step_5_" + path, []), data + [numeric])
      })
    })
  })
}

///|
fn sd_cover_header_counts() -> Unit raise {
  sd_header_cover_rule(5, (target, old, inputs, guard_) => {
    let frame = sd_work_frame([576])
    let env = [("(cl0 : \{bs})", sd_work_parts()[3])]
    sd_recover(@bool.mp(at("sd_payload_unpack", [sd_xs]), inputs[0]), payload => {
      let info = sd_fields(payload)
      sd_recover(@bool.mp(@bool.spec_all(thm("sd_work_unpack")), info[0]), parts_ => {
        let data = info + sd_fields(parts_)
        let prior = sd_work_access(
          sd_phase_cells(word("r10"), sd_parts32()),
          sd_work_parts(),
          data,
        )
        let f = sd_header_open(5, frame, old, inputs, info, [guard_], [], [
          prior[3],
        ])
        sd_recover(f[2], helper => {
          let given = sd_fields(helper)
          let fresh = sd_work_parts()
          fresh[3] = "(filled : \{bs})"
          let scratch = sd_scratch_bytes(fresh)
          let after = sd_work_access(
            sd_header_return_cells(scratch),
            fresh,
            data + [given[1]],
          )
          sd_header_close(
            5,
            14,
            target,
            inputs,
            info,
            guard_,
            f[0],
            f[1],
            frame,
            env,
            scratch,
            [after[0], after[3], data[6]],
            [prior[1]],
            [after[1]],
            given[0],
            given[2],
          )
        })
      })
    })
  })
}

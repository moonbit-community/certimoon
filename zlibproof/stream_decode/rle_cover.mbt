// Both entry points have phase seven in the dispatch locals. The
// concrete word at 104 selects the parser contract before the call.

///|
fn sd_rle_input_vars() -> Array[(String, String)] {
  let parts_ = sd_work_parts()
  [(sd_cl_rows, parts_[5]), (sd_lrows, parts_[7]), (sd_drows, parts_[9])]
}

///|
fn sd_rle_tail_frame() -> String {
  let end_ = "val(\{word("p")})+256+val(\{word("c100")})+LENGTH(\{sd_old_run})"
  sd_work_frame([255, 256, 640, 4096, 5120], extra=[
    "pts(\{end_},(spare : \{bs}))",
  ])
}

///|
fn sd_rle_packet_close(
  phase : Int32,
  kind : Int32,
  target : @kernel.Term,
  inputs : Array[@kernel.Thm],
  info : Array[@kernel.Thm],
  guard_ : @kernel.Thm,
  data : Array[@kernel.Thm],
  bounds : Array[@kernel.Thm],
  prior : Array[@kernel.Thm],
  opened : Array[@kernel.Thm],
  padding : @kernel.Thm,
  flag : @kernel.Thm,
  given : Array[@kernel.Thm],
  pieces : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let frame = sd_rle_tail_frame()
  let p = word("p")
  let inner = region([put_cell(4, "c4"), put_cell(60, "c60")]).replace_all(
    old="(fp : \{rty})",
    new="(" + frame + ")",
  )
  let plain = kind == 0
  let built = kind == 2
  let env = sd_rle_input_vars() +
    [(sd_prior, sd_run_prior_bytes())] +
    (if plain {
      [
        (sd_ll, "(NIL : \{sd_ns})"),
        (sd_dd, "(NIL : \{sd_ns})"),
        (sd_lwidth, "(NIL : \{bs})"),
        (sd_dwidth, "(NIL : \{bs})"),
      ]
    } else {
      []
    })
  let actual = normal(
    if plain {
      @bool.specl(
        @list.List(
          [
            sd_run_prior_bytes(),
            sd_old_run,
            sd_padding,
            "(NIL : \{sd_ns})",
            "(NIL : \{sd_ns})",
            "(NIL : \{bs})",
            "(NIL : \{bs})",
            inner,
          ].map(tm),
        ),
        given[0],
      )
    } else {
      @bool.spec(tm(inner), given[0])
    },
  )
  let n = "val(\{word("c88")})"
  let i = "val(\{word("c100")})"
  let pre = "(pre : \{bs})"
  let rest = "(spare : \{bs})"
  let address = sd_apply(
    at("sd_run_address", [p, word("c100")]),
    inputs + bounds,
  )
  let second = sd_apply(at("sd_run_address", [p, word("c88")]), inputs, solve=g => {
    sd_arithmetic(bounds, g)
  })
  let cut = sd_apply(
    at("sd_rle_cut_heap", [p, sd_work_parts()[2], pre, sd_old_run, rest, i]),
    pieces,
  )
  let common = [address, second, thm("sd_rle_pad_heap"), padding]
  let before = [prior[1], cut] + common
  let sizes = sd_under(
    tm("LENGTH(\{sd_run_prior_bytes()}) == \{i}+1"),
    [pieces[0]],
    seq([
      rw([@lists.thm("LENGTH_APPEND"), @lists.thm("LENGTH")]),
      @int.asm_arith_tac,
    ]),
  )
  let checks = [sizes, flag, data[8], data[10], data[12]] + bounds
  let fresh = sd_work_parts()
  if !plain {
    fresh[2] = sd_run_post_bytes().replace_all(old="(rest : \{bs})", new=rest)
  }
  if built {
    fresh[7] = sd_made_rows()[0]
    fresh[9] = sd_made_rows()[1]
  }
  let scratch = sd_scratch_bytes(fresh)
  let shape = data +
    (if plain { [] } else { [given[4]] }) +
    (if built { sd_made_sizes() } else { [] })
  let after = sd_work_access(sd_header_return_cells(scratch), fresh, shape)
  let image = [after[0], after[2], after[3], after[4]]
  let right = if plain {
    [after[1], cut] + common
  } else if !built {
    let written = "(written : \{bs})"
    let law = sd_apply(
      at("sd_rle_cut_heap", [p, fresh[2], pre, written, rest, i]),
      [pieces[0], @kernel.refl(tm(fresh[2]))],
    )
    [after[1], law, given[3]] + common
  } else {
    let law = sd_apply(
      sd_instance("sd_rle_built_heap", [
        ("(i : Num)", i),
        ("(n : Num)", n),
        ("(rest : \{bs})", rest),
      ]),
      given,
    )
    [after[1], law] + common
  }
  let k = if phase == 7 { 18 } else { 20 }
  let progress = given.last().unwrap()
  if built {
    let rows = sd_made_rows()
    let claim = @kernel.assume_rule(
      tm(
        "(\{sd_table_good}) → sd_canonical(\{rows[0]},0,\{sd_ll},15) && sd_canonical(\{rows[1]},0,\{sd_dd},15)",
      ),
    )
    let canon = @equal.subs(
      ths([@equal.sym(after[5]), @equal.sym(after[6])]),
      claim,
    )
    return sd_header_close(
      phase,
      k,
      target,
      inputs,
      info,
      guard_,
      opened[0],
      opened[1],
      frame,
      env,
      scratch,
      image + [canon, given[7]],
      before,
      right,
      actual,
      progress,
      built=rows,
      checks~,
    )
  }
  sd_header_close(
    phase,
    k,
    target,
    inputs,
    info,
    guard_,
    opened[0],
    opened[1],
    frame,
    env,
    scratch,
    image + checks,
    before,
    right,
    actual,
    progress,
  )
}

///|
fn sd_rle_cover_point(
  target : @kernel.Term,
  old : @kernel.Thm,
  inputs : Array[@kernel.Thm],
  guard_ : @kernel.Thm,
) -> @kernel.Thm raise {
  sd_recover(@bool.mp(at("sd_payload_unpack", [sd_xs]), inputs[0]), payload => {
    let info = sd_fields(payload)
    let pair = sd_header_view_read(old, inputs, info)
    let chunk = "take(val(\{word("n")}),drop(val(\{word("i")}),(input : \{bs})))"
    let law = sd_instance("sd_rle_point_bounds", [
      ("(view : \{bs})", sd_header_view()),
      ("(chunk : \{bs})", chunk),
    ])
    let bounds = sd_fields(
      sd_apply(
        @simp.pure_rewrite_rule(ths([thm("sd_payload_cells")]))(law),
        pair + inputs + [guard_],
      ),
    )
    sd_recover(@bool.mp(@bool.spec_all(thm("sd_work_unpack")), info[0]), parts_ => {
      let data = info + sd_fields(parts_)
      let prior = sd_work_access(
        sd_phase_cells(word("r10"), sd_parts32()),
        sd_work_parts(),
        data,
      )
      let env = sd_rle_input_vars() + [("(buf : \{bs})", sd_work_parts()[2])]
      sd_recover(@bool.mp(@bool.spec_all(thm("sd_rle_pad")), data[4]), padding => {
        sd_decide(tm("val(\{word("c104")}) == 0"), (empty, flag) => {
          let phase = if empty { 7 } else { 8 }
          let f = sd_header_open(
            phase,
            sd_rle_tail_frame(),
            old,
            inputs,
            info,
            [
              guard_,
              flag,
              data[5],
              data[10],
              data[12],
              @kernel.refl(tm(sd_work_parts()[2])),
            ],
            env,
            prior[2:5].to_owned(),
          )
          sd_disjoin(f[2], 0, (kind, h) => {
            sd_choose_rows(
              h,
              sd_rle_packet_vars(kind).map(t => {
                if t == "(rest : \{bs})" {
                  "(spare : \{bs})"
                } else {
                  t
                }
              }),
              0,
              pack => {
                let given = sd_fields(pack)
                let close = (pieces : Array[@kernel.Thm]) => {
                  sd_rle_packet_close(
                    phase, kind, target, inputs, info, guard_, data, bounds, prior,
                    f, padding, flag, given, pieces,
                  ) catch {
                    e =>
                      raise Failure(
                        "rle phase \{phase} case \{kind} " + e.to_string(),
                      )
                  }
                }
                if kind != 0 {
                  return close([given[1], given[2]])
                }
                let rule = at("sd_run_buffer_split", [
                  sd_work_parts()[2],
                  "val(\{word("c100")})",
                  "0",
                ])
                let split = sd_apply(rule, [], solve=g => {
                  sd_arithmetic(bounds + [data[5]], g)
                })
                sd_choose_rows(
                  split,
                  ["(pre : \{bs})", sd_old_run, "(spare : \{bs})"],
                  0,
                  cut => close(sd_fields(cut)),
                )
              },
            )
          })
        })
      })
    })
  })
}

///|
fn sd_cover_header_rle() -> Unit raise {
  sd_header_cover_rule(7, sd_rle_cover_point)
}

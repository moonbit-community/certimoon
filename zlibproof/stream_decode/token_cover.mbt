// Rewrite the concrete words once, then use the actual helper result
// both for the path condition and for the next decoder point.

///|
fn sd_parse_premises(
  ready : @kernel.Term,
  old : @kernel.Thm,
) -> Array[@kernel.Thm] raise {
  let inputs = sd_fields(@kernel.assume_rule(ready))
  let chunk = tm("take(val(\{word("n")}),drop(val(\{word("i")}),(input : \{bs})))")
  let last = tm("val(\{word("eof")}) == 1")
  let chunk_eq = @kernel.refl(chunk)
  let last_eq = @kernel.refl(last)
  let slice = sd_fields(
    sd_apply(
      @kernel.inst_rule(
        @list.List([(chunk, tm("(chunk : \{bs})")), (last, tm("(last : Bool)"))]),
        @bool.spec_all(thm("sd_dispatch_slice")),
      ),
      inputs + [chunk_eq, last_eq],
    ),
  )
  let room = sd_fields(
    sd_apply(
      @bool.spec_all(thm("sd_dispatch_room")),
      inputs + sd_unfold("sd_point", old),
    ),
  )
  let bound = sd_arithmetic(
    [room[0]] + sd_unfold("sd_room", room[1]),
    tm("val(\{word("p")})+40960 <= 4294967296"),
  )
  [room[0], room[1], bound] + slice + [chunk_eq] + inputs
}

///|
fn sd_token_cover(
  guard_ : @kernel.Term,
  target : @kernel.Term,
  old : @kernel.Thm,
  inputs : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let fp = "(fp : \{rty})"
  let chunk = "take(val(\{word("n")}),drop(val(\{word("i")}),(input : \{bs})))"
  let view = sd_bytes32(sd_phase_cells(word("r10"), sd_parts32()))
  let raw = sd_bytes32(sd_token_new_cells())
  let guards = sd_fields(@kernel.assume_rule(guard_))
  let addrs = ["sd_parse_addresses", "sd_payload_addresses"].map(s => {
    @bool.mp(at(s, [word("p")]), inputs[2])
  })
  let input = sd_fields(
    sd_apply(
      sd_instance("sd_parse_slice", [("(chunk : \{bs})", chunk)]),
      inputs,
    ),
  )
  let keep = sd_payload_frame(sd_tok_offsets + [4, 60, 120], [0, 1], [
    sd_parse_sides(),
    sd_rows_frame(),
  ]).replace_all(old=fp, new="(" + sd_raw_frame + ")")
  let inner = region([put_cell(4, "c4"), put_cell(60, "c60")]).replace_all(
    old=fp,
    new="(" + keep + ")",
  )
  let image = sd_instance("sd_token_payload_image", [])
  let rows = sd_rows_data()
  let env = [
      (fp, keep),
      ("(input : \{bs})", chunk),
      (sd_lrows, rows[0]),
      (sd_drows, rows[1]),
    ] +
    sd_tok_initial.mapi((i, w) => (w, word("c\{sd_tok_offsets[i]}")))
  let result = sd_recover(
    @bool.mp(at("sd_payload_unpack", [sd_xs]), inputs[0]),
    payload => {
      let info = sd_fields(payload)
      let read = @simp.pure_rewrite_rule(
        ths([info[2], thm("sd_payload_phase"), thm("sd_payload_cells")]),
      )
      let opened = read(old)
      let phase = guards.map(read)
      let tables = sd_fields(sd_apply(sd_instance("sd_token_tables", []), info))
      let ranges = sd_fields(
        sd_apply(
          sd_instance("sd_payload_ranges", [(word("c12"), word("r10"))]),
          info,
        ),
      )
      let len = sd_arithmetic([ranges[0]], tm("40960 <= LENGTH(\{view})"))
      let slices = sd_apply(
        sd_instance("sd_token_table_view", [("(view : \{bs})", view)]),
        ranges + [len],
      )
      let rule = normal(
        sd_instance("sd_token_point_step", [
          ("(view : \{bs})", view),
          ("(chunk : \{bs})", chunk),
          (fp, inner),
        ]),
      )
      let inst = @simp.pure_rewrite_rule(
        ths([thm("sd_payload_cells"), @words.thm("WORD_VAL"), slices]),
      )(rule)
      let (limits, proof) = @bool.conj_pair(
        sd_apply(inst, [opened, len] + phase + inputs),
      )
      let fresh = sd_token_new_cells()
      let new_ranges = sd_fields(
        sd_apply(
          sd_instance(
            "sd_payload_ranges",
            sd_parts32().mapi((i, w) => (w, fresh[i])),
          ),
          info,
        ),
      )
      let original = sd_fields(
        sd_apply(sd_instance("sd_payload_ranges", []), info),
      )
      let room = @simp.pure_rewrite_rule(
        ths([info[2], original[0], @equal.sym(new_ranges[0])]),
      )
      let bytes = room(inputs[0])
      let fits = sd_under(
        tm("sd_room(\{word("p")},\{raw})"),
        [],
        seq([
          @tactics.mp_tac(inputs[1]),
          rw([thm("sd_room"), info[2], original[0], new_ranges[0]]),
        ]),
      )
      let common = [
          tables[2],
          input[1],
          thm("st"),
          thm("sd_star_frame_pure"),
          thm("star_pure_r"),
          @class.thm("ETA_AX"),
        ] +
        addrs +
        sd_stars()
      let before = [info[2], sd_split_payload(sd_parts32(), info)] + common
      let after = [sd_split_payload(fresh, info)] + common
      let nums = sd_fields(limits) + [inputs[3], input[0], tables[0], tables[1]]
      sd_recover(proof, helper => {
        let (actual, result) = @bool.conj_pair(helper)
        let snapshot = sd_apply(image, info)
        let next = parts(@kernel.concl(snapshot))[1]
        let update = @bool.mp(@bool.spec(next, result), snapshot)
        let ex = @simp.pure_once_rewrite_rule(ths([thm("sd_read_move")]))(
          update,
        )
        sd_recover(ex, moved => {
          sd_decide(tm("\{word("rc")} == word(0)"), (starved, test_) => {
            let transition = @simp.rewrite_rule(ths([test_]))(moved)
            let jump = sd_parse_jump(
              starved,
              opened,
              transition,
              raw,
              inputs + [bytes],
              phase[0],
              fits,
              after,
            )
            let name = "sd_case_parse_token_" +
              (if starved { "starved" } else { "pass" })
            sd_parse_case(
              target,
              name,
              if starved {
                9
              } else {
                8
              },
              env,
              before,
              phase + [test_],
              nums + [inputs[2]],
              actual,
              jump,
            )
          })
        })
      })
    },
  )
  @bool.disch(guard_, result)
}

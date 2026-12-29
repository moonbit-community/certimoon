// The local phase shadows the physical word at byte 12 throughout the
// parser call. The same split of the 30 words applies to every mode.

///|
fn sd_header_frame(sides : Array[String]) -> String {
  let omit = sd_hdr_offsets +
    [4, 60] +
    (if sides.is_empty() { [] } else { [120] })
  sd_payload_frame(omit, [0, 1], [sd_parse_sides()] + sides).replace_all(
    old="(fp : \{rty})",
    new="(" + sd_raw_frame + ")",
  )
}

///|
fn sd_header_witnesses(frame : String) -> Array[(String, String)] {
  let chunk = "take(val(\{word("n")}),drop(val(\{word("i")}),(input : \{bs})))"
  [("(fp : \{rty})", frame), ("(input : \{bs})", chunk)] +
  sd_hdr_words.mapi((i, k) => {
    (word(if k == "i" { "idx0" } else { k }), word("c\{sd_hdr_offsets[i]}"))
  })
}

///|
fn sd_header_view() -> String {
  sd_bytes32(sd_phase_cells(word("r10"), sd_parts32()))
}

///|
fn sd_header_open(
  phase : Int32,
  frame : String,
  old : @kernel.Thm,
  inputs : Array[@kernel.Thm],
  info : Array[@kernel.Thm],
  guards : Array[@kernel.Thm],
  extra : Array[(String, String)],
  slices : Array[@kernel.Thm],
) -> Array[@kernel.Thm] raise {
  let fp = "(fp : \{rty})"
  let inner = region([put_cell(4, "c4"), put_cell(60, "c60")]).replace_all(
    old=fp,
    new="(" + frame + ")",
  )
  let read = @simp.pure_rewrite_rule(
    ths([info[2], thm("sd_payload_phase"), thm("sd_payload_cells")]),
  )
  let pair = sd_header_view_read(old, inputs, info)
  let opened = pair[0]
  let size = pair[1]
  let chunk = "take(val(\{word("n")}),drop(val(\{word("i")}),(input : \{bs})))"
  let rule = normal(
    sd_instance(
      if phase == 2 {
        "sd_tag_point_step"
      } else if phase >= 7 {
        "sd_rle_dispatch_response_\{phase}"
      } else {
        "sd_" + sd_hdr_name(phase) + "_point"
      },
      [("(view : \{bs})", sd_header_view()), ("(chunk : \{bs})", chunk), (fp, inner)] + extra,
    ),
  )
  let inst = @simp.pure_rewrite_rule(
    ths([thm("sd_payload_cells"), @words.thm("WORD_VAL")] + slices),
  )(rule)
  let (bound, response) = @bool.conj_pair(
    sd_apply(inst, [opened, size] + guards.map(read) + inputs),
  )
  [opened, bound, response]
}

///|
fn sd_header_close(
  phase : Int32,
  index : Int32,
  target : @kernel.Term,
  inputs : Array[@kernel.Thm],
  info : Array[@kernel.Thm],
  guard_ : @kernel.Thm,
  opened : @kernel.Thm,
  bound : @kernel.Thm,
  frame : String,
  env : Array[(String, String)],
  scratch : String,
  facts : Array[@kernel.Thm],
  left : Array[@kernel.Thm],
  right : Array[@kernel.Thm],
  actual : @kernel.Thm,
  result : @kernel.Thm,
  built~ : Array[String] = [],
  checks~ : Array[@kernel.Thm] = [],
) -> @kernel.Thm raise {
  let chunk = "take(val(\{word("n")}),drop(val(\{word("i")}),(input : \{bs})))"
  let input = sd_fields(
    sd_apply(
      sd_instance("sd_parse_slice", [("(chunk : \{bs})", chunk)]),
      inputs,
    ),
  )
  let fresh = sd_header_new_cells(scratch)
  let raw = sd_bytes32(fresh)
  let all = info + facts
  let ranges = sd_fields(
    sd_apply(
      sd_instance(
        "sd_payload_ranges",
        sd_parts32().mapi((i, w) => (w, fresh[i])),
      ),
      all,
    ),
  )
  let original = sd_fields(sd_apply(sd_instance("sd_payload_ranges", []), info))
  let bytes = @simp.pure_rewrite_rule(
    ths([info[2], original[0], @equal.sym(ranges[0])]),
  )(inputs[0])
  let fits = sd_under(
    tm("sd_room(\{word("p")},\{raw})"),
    [],
    seq([
      @tactics.mp_tac(inputs[1]),
      rw([thm("sd_room"), info[2], original[0], ranges[0]]),
    ]),
  )
  let addrs = ["sd_parse_addresses", "sd_payload_addresses"].map(s => {
    @bool.mp(at(s, [word("p")]), inputs[2])
  })
  let common = [
      input[1],
      thm("st"),
      thm("sd_star_frame_pure"),
      thm("star_pure_r"),
      @class.thm("ETA_AX"),
    ] +
    addrs +
    sd_stars()
  let before = [info[2], sd_split_payload(sd_parts32(), info)] +
    left +
    (if phase >= 7 {
      [actual, @pair.thm("FST"), thm("wasm_bool_zero")]
    } else {
      []
    }) +
    common
  let after = [sd_split_payload(fresh, all)] + right + common
  let nums = sd_flat(bound) + [inputs[3], input[0], inputs[2]] + facts
  let snapshot = sd_apply(
    sd_instance("sd_header_payload_image", [("(fresh : \{bs})", scratch)]),
    all,
  )
  let next = parts(@kernel.concl(snapshot))[1]
  let update = sd_apply(@bool.spec(next, result), [snapshot] + facts)
  let ex = @simp.pure_once_rewrite_rule(ths([thm("sd_read_move")]))(update)
  if !built.is_empty() {
    let flag = facts.filter(t => {
        @basics.aconv(@kernel.concl(t), tm("!(\{word("rc")} == word(0))"))
      })[0]
    let jump = sd_built_jump(
      ex,
      opened,
      raw,
      inputs + [bytes],
      guard_,
      fits,
      after,
      built,
      checks,
      flag,
    )
    let limits = [inputs[3], input[0], inputs[2], guard_] +
      sd_flat(bound) +
      checks
    return sd_parse_case(
      target,
      "sd_case_parse_" + sd_hdr_name(phase) + "_pass",
      index,
      sd_header_witnesses(frame) + env,
      before,
      [guard_, flag],
      limits,
      actual,
      jump,
    )
  }
  sd_recover(ex, moved => {
    sd_decide(tm("\{word("rc")} == word(0)"), (starved, test_) => {
      let transition = @simp.rewrite_rule(ths([test_]))(moved)
      let jump = sd_parse_jump(
        starved,
        opened,
        transition,
        raw,
        inputs + [bytes],
        guard_,
        fits,
        after,
      )
      let name = "sd_case_parse_" +
        sd_hdr_name(phase) +
        (if starved { "_starved" } else { "_pass" })
      sd_parse_case(
        target,
        name,
        index + (if starved { 1 } else { 0 }),
        sd_header_witnesses(frame) + env,
        before,
        [guard_, test_],
        nums + [guard_],
        actual,
        jump,
      )
    })
  })
}

///|
fn sd_header_stored_cover(
  target : @kernel.Term,
  old : @kernel.Thm,
  inputs : Array[@kernel.Thm],
  guard_ : @kernel.Thm,
) -> @kernel.Thm raise {
  let frame = sd_header_frame([])
  sd_recover(@bool.mp(at("sd_payload_unpack", [sd_xs]), inputs[0]), payload => {
    let info = sd_fields(payload)
    let f = sd_header_open(3, frame, old, inputs, info, [guard_], [], [])
    sd_recover(f[2], helper => {
      let (actual, result) = @bool.conj_pair(helper)
      sd_header_close(
        3,
        12,
        target,
        inputs,
        info,
        guard_,
        f[0],
        f[1],
        frame,
        [],
        sd_parts32()[30],
        [],
        [],
        [],
        actual,
        result,
      )
    })
  })
}

///|
fn sd_header_cover_rule(
  phase : Int32,
  cover : (@kernel.Term, @kernel.Thm, Array[@kernel.Thm], @kernel.Thm) -> @kernel.Thm raise,
) -> Unit raise {
  let need = @basics.dest_imp(@kernel.concl(thm("sd_active_from_header"))).0
  let (ctx, outer) = @basics.strip_forall(need)
  let (ready, step) = @basics.dest_imp(outer)
  let (locals, transition) = @basics.strip_forall(step)
  let (point, branch_) = @basics.dest_imp(transition)
  let target = @basics.dest_imp(branch_).1
  let old = @kernel.assume_rule(point)
  let inputs = sd_parse_premises(ready, old)
  let mode = tm("val(\{word("r10")}) == \{phase}")
  let parsed = cover(target, old, inputs, @kernel.assume_rule(mode))
  let result = @bool.genl(
    ctx,
    @bool.disch(
      ready,
      @bool.genl(locals, @bool.disch(point, @bool.disch(mode, parsed))),
    ),
  )
  sd_closed("sd_cover_" + sd_hdr_name(phase), @kernel.concl(result), result)
}

///|
fn sd_cover_header_stored() -> Unit raise {
  sd_header_cover_rule(3, sd_header_stored_cover)
}

///|
fn sd_header_view_read(
  old : @kernel.Thm,
  inputs : Array[@kernel.Thm],
  info : Array[@kernel.Thm],
) -> Array[@kernel.Thm] raise {
  let read = @simp.pure_rewrite_rule(
    ths([info[2], thm("sd_payload_phase"), thm("sd_payload_cells")]),
  )
  let opened = read(old)
  let len = read(inputs[0])
  let size = @equal.subs(
    ths([
      @equal.sym(
        sd_fields(
          sd_apply(
            sd_instance("sd_payload_ranges", [(word("c12"), word("r10"))]),
            info,
          ),
        )[0],
      ),
    ]),
    @equal.subs(
      ths([sd_fields(sd_apply(sd_instance("sd_payload_ranges", []), info))[0]]),
      len,
    ),
  )
  [opened, size]
}

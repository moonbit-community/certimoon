// Unlike token extra fields, a pending header field always needs at
// least one more bit. This is also the EOF rejection certificate.

///|
fn sd_header_ahead_rule(mode : Int32) -> Unit raise {
  let s = sd_state
  let c = "(c : \{bs})"
  let z = "(z : \{bs})"
  let p = "(p : Num)"
  let q = "(q : Num)"
  let input = "APPEND(\{c},\{z})"
  let pre = tm("sd_running(\{s}) && \{sd_header_state(mode,s,c,q)}")
  let facts = sd_fields(@kernel.assume_rule(pre))
  let bounds = sd_fields(@bool.mp(at("sd_header_limits", [s]), facts[0]))
  let field = facts[facts.length() - 1]
  let limits = if mode == 7 {
    sd_fields(
      sd_apply(
        sd_instance("sd_rle_bounds", [
          (p, sd_header_pos(7, s)),
          ("(tree : \{sd_ns})", sd_header_tree(s, c)),
          ("(target : Num)", "sd_at(\{s},88)+sd_at(\{s},92)"),
        ]),
        [field],
      ),
    )
  } else {
    sd_unfold("sd_field_prefix", field)[:3].to_owned()
  }
  let nums = limits + sd_numbers(facts) + bounds
  let prove = (g : @kernel.Term) => sd_arithmetic(nums, g)
  let loc = "cursor(SND(\{sd_header_cmd(input)}))"
  let goal = tm("\{loc} == 0 || \{q} < \{loc}")
  let proof = if mode != 7 {
    let rule = sd_instance("sd_header_cursor", [(c, input)])
    let hist = if mode == 2 {
      []
    } else {
      let tag = [
        sd_apply(
          at("dec_prefix_bits", ["2", c, z, "\{p}+1"]),
          facts,
          solve=prove,
        ),
      ]
      if mode == 6 {
        tag +
        [sd_apply(at("sd_counts_prefix", [c, z, "\{p}+3"]), facts, solve=prove)]
      } else {
        tag
      }
    }
    let norm = @simp.pure_rewrite_rule(ths(hist))
    sd_arithmetic(nums + [norm(rule)], goal)
  } else {
    let cmd = sd_apply(
      sd_instance("sd_header_dynamic_command", []),
      facts + bounds,
      solve=prove,
    )
    let tree = sd_header_tree(s, c)
    let env = [
      (p, sd_header_pos(7, s)),
      ("(tree : \{sd_ns})", tree),
      ("(target : Num)", "sd_at(\{s},88)+sd_at(\{s},92)"),
    ]
    let cursor = sd_apply(sd_instance("sd_rle_cursor", env), facts, solve=prove)
    let valid = sd_unfold("sd_rle_prefix", field)[0]
    sd_under(
      goal,
      [cursor],
      seq([
        rw([cmd, valid, thm("dynamic_trees"), thm("dynamic_command")]),
        @tactics.repeat_tac(seq([@class.cond_cases_tac, arw(sd_bad_cursor())])),
        rw(sd_bad_cursor()),
        @int.asm_arith_tac,
      ]),
    )
  }
  let pos = "sd_read_ahead((seed : \{bs}),(win : Num),\{c},(out : \{bs}),\{p},Header,"
  let both = sd_under(
    tm("\{pos}\{q}) && \{pos}\{q}+1)"),
    [],
    seq([
      rw([thm("sd_read_ahead")]),
      @tactics.conj_tac,
      gen,
      @tactics.mp_tac(proof),
      @int.arith_tac,
    ]),
  )
  let answer = @bool.gen_all(@bool.disch(pre, both))
  sd_closed("sd_header_ahead_\{mode}", @kernel.concl(answer), answer)
}

///|
fn sd_header_ahead() -> Unit raise {
  for mode in [2, 3, 31, 5, 6, 7] {
    sd_header_ahead_rule(mode)
  }
}

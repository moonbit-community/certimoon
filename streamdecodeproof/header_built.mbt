// The table builders quantify over the bytes left in unused slots.
// Eliminate their row witnesses inside the continuation, so only the
// table lengths and the conditional canonicality facts are available.

///|
fn sd_choose_rows(
  ex : @kernel.Thm,
  names : Array[String],
  i : Int32,
  use_rows : (@kernel.Thm) -> @kernel.Thm raise,
) -> @kernel.Thm raise {
  if i == names.length() {
    return use_rows(ex)
  }
  let (x, body) = @basics.dest_exists(@kernel.concl(ex))
  let v = tm(names[i])
  let instance = @kernel.vsubst(@list.List([(v, x)]), body)
  let result = sd_choose_rows(
    @kernel.assume_rule(instance),
    names,
    i + 1,
    use_rows,
  )
  @bool.choose_rule(v, ex, result)
}

///|
fn sd_built_jump(
  ex : @kernel.Thm,
  opened : @kernel.Thm,
  raw : String,
  inputs : Array[@kernel.Thm],
  guard_ : @kernel.Thm,
  fits : @kernel.Thm,
  rules : Array[@kernel.Thm],
  names : Array[String],
  lengths : Array[@kernel.Thm],
  test_ : @kernel.Thm,
) -> @tactics.Tactic {
  g => {
    let back = sd_recover(ex, moved => {
      let transition = @simp.rewrite_rule(ths([test_]))(moved)
      sd_parse_resume(g.1, false, opened, transition, raw, inputs, guard_, fits)
    })
    let open_ = @simp.pure_once_rewrite_rule(ths([thm("sd_entails")]))(back)
    let deduce = @simp.rewrite_rule(ths(rules))(open_)
    seq([
      @simp.pure_once_rewrite_tac(ths([thm("sd_entails")])),
      gen,
      @tactics.disch_then(u => {
        let src = sd_flat(@simp.rewrite_rule(ths(rules))(u))
        let rows = src[src.length() - 1]
        h => {
          let proof = sd_choose_rows(rows, names, 0, body => {
            let extra = sd_flat(@simp.rewrite_rule(ths(lengths))(body))
            let land = extra.fold(init=deduce, (t, v) => @bool.prove_hyp(v, t))
            sd_under(
              h.1,
              [],
              seq([
                @tactics.match_mp_tac(land),
                @tactics.repeat_tac(@tactics.conj_tac),
                @tactics.first(
                  @list.List((src + extra).map(t => @tactics.accept_tac(t))),
                ),
              ]),
            )
          })
          @tactics.accept_tac(proof)(h)
        }
      }),
    ])(g)
  }
}

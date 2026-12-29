// Any successful expansion reaches at least the end of its first
// run. The bound is strict for a saved code or a partial repeat field.

///|
fn sd_run_cursor() -> Unit raise {
  let c = "(c : \{bs})"
  let a = "(a : Num)"
  let tree = "(tree : \{sd_ns})"
  let tok = "decode_symbol(\{c},\{a},\{tree},7)"
  let run = "read_run(\{c},(lens : \{sd_ns}),\{tok})"
  let pre = tm("0 < FST(SND(\{run}))")
  let rule = @simp.pure_rewrite_rule(ths([@pair.thm("PAIR")]))(
    sd_instance("sd_run_shape", [
      ("(sym : Num)", "FST(\{tok})"),
      ("(b : Num)", "SND(\{tok})"),
      ("(q : Num)", "FST(\{run})"),
      ("(num : Num)", "FST(SND(\{run}))"),
      ("(width : Num)", "SND(SND(\{run}))"),
    ]),
  )
  let shape = sd_fields(
    sd_apply(rule, [@kernel.assume_rule(pre)], solve=g => {
      sd_under(g, [], rw([]))
    }),
  )
  let advance = sd_under(
    tm("\{a} < SND(\{tok})"),
    [shape[0]],
    seq([
      @tactics.mp_tac(
        at("sd_probe_progress", ["7", c, "(NIL : \{bs})", a, tree, "1", "0"]),
      ),
      rw([@equal.gsym(thm("decode_symbol"))]),
      @int.asm_arith_tac,
    ]),
  )
  let result = @bool.gen_all(@bool.disch(pre, @bool.conj(advance, shape[1])))
  sd_closed("sd_run_cursor", @kernel.concl(result), result)
}

///|
fn sd_expand_cursor() -> Unit raise {
  let c = "(c : \{bs})"
  let a = "(a : Num)"
  let tree = "(tree : \{sd_ns})"
  let lens = "(lens : \{sd_ns})"
  let target = "(target : Num)"
  let tok = "decode_symbol(\{c},\{a},\{tree},7)"
  let run = "read_run(\{c},\{lens},\{tok})"
  let end_ = "FST(expand(n,target,tree,c,a,lens))"
  let _ = lemma(
    "sd_expand_cursor",
    "∀ n : Num, ∀ target : Num, ∀ tree : \{sd_ns}, ∀ c : \{bs}, ∀ a : Num, ∀ lens : \{sd_ns}, " +
    "\{end_} == 0 || (a <= \{end_} && (LENGTH(lens) == target || (0 < FST(SND(\{run})) && FST(\{run}) <= \{end_})))",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([
          gen,
          rw([thm("expand")]),
          @class.cond_cases_tac,
          arw([@pair.thm("FST")]),
          @int.asm_arith_tac,
        ]),
        seq([
          gen,
          rw([thm("expand")]),
          @tactics.repeat_tac(@class.cond_cases_tac),
          arw([@pair.thm("FST")]),
          @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
          g => {
            let pos = sd_arithmetic(
              g.0
              .to_array()
              .map(t => t.1)
              .filter(t => !@basics.is_forall(@kernel.concl(t))),
              tm("0 < FST(SND(\{run}))"),
            )
            let hit = @bool.mp(@bool.spec_all(thm("sd_run_cursor")), pos)
            let ih = g.0
              .to_array()
              .map(t => t.1)
              .filter(t => @basics.is_forall(@kernel.concl(t)))[0]
            let args = [
              target,
              tree,
              c,
              "FST(\{run})",
              "APPEND(\{lens},REPLICATE(FST(SND(\{run})),SND(SND(\{run}))))",
            ]
            let step = @bool.specl(@list.List(args.map(tm)), ih)
            @tactics.accept_tac(sd_arithmetic([step, hit, pos], g.1))(g)
          },
        ]),
      ]),
    ),
  )
}

///|
fn sd_runs_cursor() -> Unit raise {
  let c = "(c : \{bs})"
  let a = "(a : Num)"
  let tree = "(tree : \{sd_ns})"
  let lens = "(lens : \{sd_ns})"
  let target = "(target : Num)"
  let tok = "decode_symbol(\{c},\{a},\{tree},7)"
  let end_ = "FST(expand(\{target},target,\{tree},\{c},(p : Num),NIL))"
  let pre = tm(
    "sd_runs((k : Num),\{c},(p : Num),\{tree},\{target},\{a},\{lens}) && LENGTH(lens) < target",
  )
  let given = sd_fields(@kernel.assume_rule(pre))
  let replay = sd_apply(
    sd_instance("sd_expand_runs", [("(q : Num)", a)]),
    given,
  )
  let bound = @equal.subs(
    ths([@equal.sym(replay)]),
    at("sd_expand_cursor", ["\{target}-(k : Num)", target, tree, c, a, lens]),
  )
  let goal = tm(
    "\{end_} == 0 || (a < SND(\{tok}) && SND(\{tok})+sd_repeat_bits(FST(\{tok})) <= \{end_})",
  )
  let answer = sd_arithmetic(
    [given[1], bound, @bool.spec_all(thm("sd_run_cursor"))],
    goal,
  )
  let result = @bool.gen_all(@bool.disch(pre, answer))
  sd_closed("sd_runs_cursor", @kernel.concl(result), result)
}

///|
fn sd_pending_run() -> Unit raise {
  let c = "(c : \{bs})"
  let z = "(z : \{bs})"
  let s = sd_state
  let a = "(a : Num)"
  let tree = "(tree : \{sd_ns})"
  let q = "(q : Num)"
  let b = "(b : Num)"
  let r = "sd_at(\{s},104)"
  let tok = "decode_symbol(APPEND(\{c},\{z}),\{a},\{tree},7)"
  let pre = "(\{r} == 0 || 16 <= \{r}) && (if \{r} == 0 { sd_code_prefix(\{s},\{c},\{a},\{q},\{tree},7) } else { " +
    "∃ b : Num, decode_symbol(c,a,tree,7) == (\{r},b) && 0 < b && sd_field_prefix(state,c,b,q,if \{r} == 16 { 2 } else if \{r} == 17 { 3 } else { 7 }) })"
  sd_all(
    "sd_pending_run",
    "\{pre} && a < SND(\{tok}) → q < SND(\{tok})+sd_repeat_bits(FST(\{tok}))",
    seq([
      gen,
      @class.cond_cases_tac,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([
              @tactics.mp_tac(
                at("sd_symbol_progress", [
                  s,
                  c,
                  z,
                  a,
                  tree,
                  "7",
                  q,
                  "FST(\{tok})",
                  "SND(\{tok})",
                ]),
              ),
              arw([@pair.thm("PAIR")]),
              @int.asm_arith_tac,
            ]),
          ),
          seq([
            sd_fact("sd_symbol_extension", [c, z, a, tree, "7", r, b], arw([])),
            @logic.have("!(\{r} < 16)", @int.asm_arith_tac),
            arw([thm("sd_repeat_bits"), @pair.thm("FST"), @pair.thm("SND")]),
            @tactics.rule_assum_tac(
              @simp.rewrite_rule(ths([thm("sd_field_prefix")])),
            ),
            @tactics.repeat_tac(@class.cond_cases_tac),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
  )
}

///|
fn sd_rle_cursor() -> Unit raise {
  let c = "(c : \{bs})"
  let z = "(z : \{bs})"
  let s = sd_state
  let tree = "(tree : \{sd_ns})"
  let target = "(target : Num)"
  let end_ = "FST(expand(\{target},target,\{tree},APPEND(\{c},\{z}),(p : Num),NIL))"
  let pre = tm(
    "sd_rle_prefix(\{s},\{c},(p : Num),(q : Num),\{tree},\{target}) && (sd_at(state,104) == 0 || 16 <= sd_at(state,104))",
  )
  let (rle, mode) = @bool.conj_pair(@kernel.assume_rule(pre))
  let answer = sd_recover(sd_unfold("sd_rle_prefix", rle)[3], h => {
    let f = sd_fields(h)
    let ext = sd_fields(
      sd_apply(sd_instance("sd_runs_replay", [("(q : Num)", "(a : Num)")]), f),
    )
    let small = sd_arithmetic(
      [f[1], f[2]],
      tm("LENGTH((lens : \{sd_ns})) < \{target}"),
    )
    let bound = sd_apply(
      sd_instance("sd_runs_cursor", [(c, "APPEND(\{c},\{z})")]),
      [ext[2], small],
    )
    let partial = sd_instance("sd_pending_run", [])
    let test_ = @basics.dest_conj(
        @basics.dest_conj(@basics.dest_imp(@kernel.concl(partial)).0).1,
      ).1
    let next = sd_apply(partial, [mode, f[4], @kernel.assume_rule(test_)])
    sd_arithmetic(
      [bound, @bool.disch(test_, next)],
      tm("\{end_} == 0 || (q : Num) < \{end_}"),
    )
  })
  let checked = @bool.gen_all(@bool.disch(pre, answer))
  sd_closed("sd_rle_cursor", @kernel.concl(checked), checked)
}

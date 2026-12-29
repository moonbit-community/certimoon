// Replay the accepted runs before interpreting the current input.
// Failure in the current run and the terminal pair of tables are both
// stable under any extension of the bytes consumed by the reader.

///|
fn sd_runs_next() -> Unit raise {
  let lens = "(lens : \{sd_ns})"
  let _ = lemma(
    "sd_runs_next",
    "∀ k : Num, ∀ c : \{bs}, ∀ p : Num, ∀ tree : \{sd_ns}, ∀ target : Num, ∀ a : Num, ∀ lens : \{sd_ns}, ∀ q : Num, ∀ num : Num, ∀ width : Num, " +
    "sd_runs(k,c,p,tree,target,a,lens) && read_run(c,lens,decode_symbol(c,a,tree,7)) == (q,num,width) && 0 < num && LENGTH(lens)+num <= target → " +
    "sd_runs(SUC(k),c,p,tree,target,q,\{sd_run_filled_lens()})",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      rw([thm("sd_runs")]),
      sd_witness(["(a : Num)", lens, "(num : Num)", "(width : Num)"]),
      arw([]),
    ]),
  )
}

///|
fn sd_runs_reject() -> Unit raise {
  let c = "(c : \{bs})"
  let p = "(p : Num)"
  let a = "(a : Num)"
  let tree = "(tree : \{sd_ns})"
  let k = "(k : Num)"
  let target = "(target : Num)"
  let lens = "(lens : \{sd_ns})"
  let z = "(z : \{bs})"
  let args = [k, c, p, tree, target, a, lens]
  let input = "APPEND(\{c},\{z})"
  let pre = tm(
    "sd_runs(\{args.join(",")}) && LENGTH(\{lens}) < \{target} && " +
    "(∀ z : \{bs}, read_run(\{input},\{lens},decode_symbol(\{input},\{a},\{tree},7)) == ((q : Num),(num : Num),(width : Num))) && (num == 0 || target < LENGTH(lens)+num)",
  )
  let f = sd_fields(@kernel.assume_rule(pre))
  let replay = sd_fields(
    @bool.mp(at("sd_runs_replay", [k, c, z] + args[2:].to_owned()), f[0]),
  )
  let count = @bool.conjunct1(@bool.mp(at("sd_runs_bound", args), f[0]))
  let cursor = sd_arithmetic(
    [count, f[1]],
    tm("\{target}-\{k} == SUC(target-SUC(k))"),
  )
  let prefix_ = @bool.mp(
    at("sd_expand_runs", [k, input] + args[2:].to_owned()),
    replay[2],
  )
  let step = sd_apply(
    at("sd_expand_run", [
      "\{target}-SUC(\{k})",
      target,
      tree,
      input,
      a,
      lens,
      "(q : Num)",
      "(num : Num)",
      "(width : Num)",
    ]),
    [f[1], @bool.spec(tm(z), f[2])],
  )
  let result = sd_under(
    tm("expand(\{target},target,\{tree},\{input},\{p},NIL) == (0,NIL)"),
    [],
    seq([
      rw([prefix_, cursor, step]),
      @tactics.mp_tac(f[3]),
      @class.cond_cases_tac,
      arw([]),
    ]),
  )
  let proof = @bool.gen_all(@bool.disch(pre, @bool.gen(tm(z), result)))
  sd_closed("sd_runs_reject", @kernel.concl(proof), proof)
}

///|
fn sd_runs_complete() -> Unit raise {
  let c = "(c : \{bs})"
  let p = "(p : Num)"
  let tree = "(tree : \{sd_ns})"
  let k = "(k : Num)"
  let target = "(target : Num)"
  let q = "(q : Num)"
  let lens = "(lens : \{sd_ns})"
  let z = "(z : \{bs})"
  let args = [k, c, p, tree, target, q, lens]
  let input = "APPEND(\{c},\{z})"
  let done = lemma(
    "sd_expand_complete",
    "∀ n : Num, ∀ target : Num, ∀ tree : \{sd_ns}, ∀ c : \{bs}, ∀ q : Num, ∀ lens : \{sd_ns}, " +
    "LENGTH(lens) == target → expand(n,target,tree,c,q,lens) == (q,lens)",
    seq([@nums.induct_tac, gen, @tactics.disch_tac, arw([thm("expand")])]),
  )
  let pre = tm("sd_runs(\{args.join(",")}) && LENGTH(\{lens}) == \{target}")
  let f = sd_fields(@kernel.assume_rule(pre))
  let replay = sd_fields(
    @bool.mp(at("sd_runs_replay", [k, c, z] + args[2:].to_owned()), f[0]),
  )
  let prefix_ = @bool.mp(
    at("sd_expand_runs", [k, input] + args[2:].to_owned()),
    replay[2],
  )
  let result = @kernel.trans(
    prefix_,
    @bool.mp(
      @bool.ispecl(
        @list.List(["\{target}-\{k}", target, tree, input, q, lens].map(tm)),
        done,
      ),
      f[1],
    ),
  )
  let proof = @bool.gen_all(@bool.disch(pre, @bool.gen(tm(z), result)))
  sd_closed("sd_runs_complete", @kernel.concl(proof), proof)
}

///|
fn sd_rle_at(j : Int32) -> String {
  "sd_at((view : \{bs}),\{j})"
}

///|
fn sd_rle_target() -> String {
  "\{sd_rle_at(88)}+\{sd_rle_at(92)}"
}

///|
fn sd_rle_tree() -> String {
  sd_header_tree("(view : \{bs})", sd_token_slice())
}

///|
fn sd_rle_history(prior~ : Bool = false) -> String {
  let view = "(view : \{bs})"
  let c = if prior { sd_rle_prior() } else { sd_token_slice() }
  let end_ = "(q : Num)"
  let p = "(p : Num)"
  let tree = sd_header_tree(view, c)
  let target = sd_rle_target()
  let lens = "(lens : \{sd_ns})"
  let span = "sd_read_span((base : \{bs}),(chunk : \{bs}),(x : \{bs}),\{word("n")},dec_bits((t : StreamDecState)),\{end_},\{word("u")},\{word("r")},\{word("w")})"
  "\{sd_header_start_formula()} && \{span} && \{sd_rle_at(12)} == 7 && \{sd_rle_at(108)} == 0 && \{sd_rle_at(16)} == stream_bit(\{c},\{p}) && " +
  "le_bits(\{c},\{p}+1,2) == 2 && \{sd_counts_bits(view,c,p+"+3")} && \{sd_header_begin(7)} <= \{end_} && \{end_} <= 8*LENGTH(\{c}) && " +
  "valid_code_tree(\{tree}) && sd_widths(\{view},576,\{tree}) && sd_canonical(\{view},640,\{tree},7) && " +
  "sd_runs((k : Num),\{c},\{sd_header_begin(7)},\{tree},\{target},(a : Num),\{lens}) && LENGTH(\{lens}) == \{sd_rle_at(100)} && " +
  "\{sd_rle_at(100)} < \{target} && sd_widths(\{view},256,\{lens})"
}

///|
fn sd_rle_context(f : Array[@kernel.Thm]) -> Array[@kernel.Thm] raise {
  let run = sd_unfold("sd_running", f[2])
  let span = sd_unfold("sd_read_span", f[5])
  let live = sd_fields(
    @simp.rewrite_rule(ths([]))(
      @equal.conv_rule(
        @calc_num.num_reduce_conv,
        @simp.rewrite_rule(ths([f[6]]))(run[4]),
      ),
    ),
  )
  let replay = @bool.mp(
    at("sd_runs_replay", [
      "(k : Num)",
      sd_token_slice(),
      "(NIL : \{bs})",
      sd_header_begin(7),
      sd_rle_tree(),
      sd_rle_target(),
      "(a : Num)",
      "(lens : \{sd_ns})",
    ]),
    f[18],
  )
  let limits = sd_fields(
    sd_apply(sd_instance("sd_span_limit", sd_header_span_env("(q : Num)")), [
      f[5],
    ]),
  )
  f +
  span +
  sd_unfold("sd_common", run[2]) +
  sd_unfold("sd_private", run[3]) +
  live +
  limits +
  sd_fields(replay)[:2].to_owned()
}

///|
fn sd_rle_current_command(facts : Array[@kernel.Thm]) -> @kernel.Thm raise {
  let c = sd_token_slice()
  let env = [
    (sd_state, "(view : \{bs})"),
    ("(win : Num)", "sd_at((view : \{bs}),44)"),
    ("(c : \{bs})", c),
  ]
  let cmd = sd_apply(sd_instance("sd_header_dynamic_command", env), facts, solve=g => {
    sd_arithmetic(sd_numbers(facts), g)
  })
  @simp.rewrite_rule(ths([facts[15]]))(cmd)
}

///|
fn sd_rle_reject_command(
  facts : Array[@kernel.Thm],
  unread : @kernel.Thm,
  q : String,
  num : String,
  width : String,
) -> @kernel.Thm raise {
  let env = [
    ("(c : \{bs})", sd_token_slice()),
    ("(p : Num)", sd_header_begin(7)),
    ("(tree : \{sd_ns})", sd_rle_tree()),
    ("(target : Num)", sd_rle_target()),
    ("(q : Num)", q),
    ("(num : Num)", num),
    ("(width : Num)", width),
  ]
  let reject = sd_apply(sd_instance("sd_runs_reject", env), facts + [unread], solve=g => {
    sd_arithmetic(sd_numbers(facts), g)
  })
  let cmd = sd_rle_current_command(facts)
  let done = @simp.rewrite_rule(
    ths([
      reject,
      thm("dynamic_trees"),
      thm("dynamic_command"),
      @pair.thm("FST"),
      @pair.thm("SND"),
    ]),
  )(cmd)
  @bool.gen(tm("(z : \{bs})"), done)
}

///|
fn sd_rle_update_runs(facts : Array[@kernel.Thm]) -> @kernel.Thm raise {
  let c = sd_token_slice()
  let args = [
    "(k : Num)",
    c,
    sd_header_begin(7),
    sd_rle_tree(),
    sd_rle_target(),
    "(a : Num)",
    "(lens : \{sd_ns})",
    "(q : Num)",
    "(num : Num)",
    "(width : Num)",
  ]
  sd_apply(at("sd_runs_next", args), facts, solve=g => {
    sd_arithmetic(sd_numbers(facts), g)
  })
}

///|
fn sd_rle_final_command(
  facts : Array[@kernel.Thm],
  accepted : Bool,
) -> @kernel.Thm raise {
  let args = [
    "SUC((k : Num))",
    sd_token_slice(),
    sd_header_begin(7),
    sd_rle_tree(),
    sd_rle_target(),
    "(q : Num)",
    sd_run_filled_lens(),
  ]
  let sizes = sd_numbers(facts)
  let law = sd_apply(
    sd_instance(
      "sd_runs_complete",
      [
        "(k : Num)",
        "(c : \{bs})",
        "(p : Num)",
        "(tree : \{sd_ns})",
        "(target : Num)",
        "(q : Num)",
        "(lens : \{sd_ns})",
      ].mapi((i, w) => (w, args[i])),
    ),
    facts,
    solve=g => {
      sd_under(
        g,
        sizes,
        seq([
          rw([@lists.thm("LENGTH_APPEND"), @lists.thm("LENGTH_REPLICATE")]),
          @int.asm_arith_tac,
        ]),
      )
    },
  )
  let cmd = sd_rle_current_command(facts)
  let join = sd_fill(
    tm("\{sd_run_filled_lens()} == APPEND(\{sd_ll},\{sd_dd})"),
    facts,
    g => raise Failure(@logic.show(g)),
  )
  let nl = sd_arithmetic(sizes, tm("LENGTH(\{sd_ll}) == \{sd_rle_at(88)}"))
  let split = @equal.subs(ths([nl]), at("widths_split", [sd_ll, sd_dd]))
  let ok = tm("(valid_litlen_tree(\{sd_ll}) && valid_distance_tree(\{sd_dd}))")
  let condition = sd_fill(if accepted { ok } else { @bool.mk_neg(ok) }, facts, g => {
    raise Failure(@logic.show(g))
  })
  let nonzero = sd_arithmetic(sizes, tm("!((q : Num) == 0)"))
  let result = @simp.rewrite_rule(
    ths([
      law,
      join,
      split,
      thm("dynamic_trees"),
      thm("dynamic_command"),
      @pair.thm("FST"),
      @pair.thm("SND"),
      nonzero,
      condition,
    ]),
  )(cmd)
  @bool.gen(tm("(z : \{bs})"), result)
}

///|
fn sd_rle_read_run() -> String {
  let c = sd_token_slice()
  let q = "(q : Num)"
  let b = "(b : Num)"
  let s = "val(\{word("sym")})"
  let k = "sd_repeat_bits(\{s})"
  "dec_bits((t : StreamDecState)) < \{q} && decode_symbol(\{c},(a : Num),\{sd_rle_tree()},7) == (\{s},\{b}) && 0 < \{b} && " +
  "\{s} < 19 && (\{s} == 16 → !(\{sd_rle_at(100)} == 0)) && \{q} == \{b}+\{k} && val(\{word("extra")}) == le_bits(\{c},\{b},\{k})"
}

///|
fn sd_rle_command_rules() -> Unit raise {
  let c = sd_token_slice()
  let lens = "(lens : \{sd_ns})"
  let tree = sd_rle_tree()
  let a = "(a : Num)"
  let sym = "val(\{word("sym")})"
  let b = "(b : Num)"
  let q = "(q : Num)"
  let num = "(num : Num)"
  let width = "(width : Num)"
  let total = sd_rle_target()
  let read = "read_run(\{c},\{lens},(\{sym},\{b})) == (\{q},\{num},\{width})"
  let pre = tm(
    "\{sd_rle_history()} && \{sd_rle_read_run()} && \{read} && 0 < num",
  )
  let f = sd_rle_context(sd_fields(@kernel.assume_rule(pre)))
  let decode = sd_fill(
    tm("decode_symbol(\{c},\{a},\{tree},7) == (\{sym},\{b})"),
    f,
    g => raise Failure(@logic.show(g)),
  )
  let step = @equal.subs(
    ths([@equal.sym(decode)]),
    sd_fill(tm(read), f, g => raise Failure(@logic.show(g))),
  )
  let z = "(z : \{bs})"
  let live = sd_apply(
    sd_instance("sd_run_extend", [
      ("(c : \{bs})", c),
      ("(tree : \{sd_ns})", tree),
    ]),
    f + [step],
  )
  let stable = @bool.gen(tm(z), sd_fields(live)[3])
  let cmp = tm("\{total} < LENGTH(\{lens})+\{num}")
  let reject = sd_rle_reject_command(
    f + [@kernel.assume_rule(cmp)],
    stable,
    q,
    num,
    width,
  )
  let less = @bool.mk_neg(cmp)
  let accepted = @kernel.assume_rule(less)
  let bound = sd_arithmetic(
    [accepted],
    tm("LENGTH(\{lens})+\{num} <= \{total}"),
  )
  let run = sd_rle_update_runs(f + [bound, step])
  let proofs = [false, true].map(good => {
    let test_ = "(valid_litlen_tree(\{sd_ll}) && valid_distance_tree(\{sd_dd}))"
    let complete = tm(
      "LENGTH(\{lens})+\{num} == \{total} && \{sd_run_filled_lens()} == APPEND(\{sd_ll},\{sd_dd}) && LENGTH(\{sd_ll}) == \{sd_rle_at(88)} && " +
      (if good { test_ } else { "!\{test_}" }),
    )
    let result = sd_rle_final_command(
      f + [run] + sd_fields(@kernel.assume_rule(complete)),
      good,
    )
    @bool.disch(complete, result)
  })
  let branches = @bool.conj(
    @bool.disch(cmp, reject),
    @bool.disch(less, sd_pack([run] + proofs)),
  )
  let answer = @bool.gen_all(@bool.disch(pre, branches))
  sd_closed("sd_rle_command_rules", @kernel.concl(answer), answer)
}

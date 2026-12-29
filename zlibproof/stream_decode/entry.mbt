// Straight-line entry of raw_body (function 17): zero the two call counters,
// store the caller's EOF flag, and load the saved phase into local 8 (r10).

///|
fn sd_entry_context(proto : Contract) -> @kernel.Term raise {
  let (vars, t) = @basics.strip_forall(arbitrary_labels(tm(proto.goal())))
  let a = parts(t)
  let rp = tm("(rp : \{@logic.sassn})")
  a[4] = rp
  a[7] = rp
  @bool.list_mk_forall(
    vars,
    @bool.mk_forall(rp, @basics.list_mk_icomb("sl_triple_g", @list.List(a))),
  )
}

///|
fn sd_fragment_total(name : String, proof : Piece) -> Unit raise {
  let table = @kernel.assume_rule(tm(native_fact))
  let ok = @bool.mp(@bool.spec_all(thm("sd_module_specs")), table)
  let result = @bool.gen_all(
    @bool.disch(
      @kernel.concl(table),
      @bool.prove_hyp(ok, @logic.total_g(proof.safe, proof.term)),
    ),
  )
  assert_true(@kernel.hyp(result).is_empty(), msg=name)
  @logic.record(name, result, kind="theorem")
}

///|
fn Piece::specialize(
  self : Piece,
  pairs : Array[(String, String)],
) -> Piece raise {
  let subs = @list.List(pairs.map(pair => (tm(pair.0), tm(pair.1))))
  {
    safe: normal(@kernel.inst_rule(subs, self.safe)),
    term: normal(@kernel.inst_rule(subs, self.term)),
  }
}

///|
fn sd_raw_entry(ctx : Calls) -> Unit raise {
  let xs = sd_xs
  let eof = word("eof")
  let zero = word("word(0)")
  let xs1 = "sd_write(\{xs},0,\{zero})"
  let xs2 = sd_cleared(xs)
  let xs3 = "sd_write(\{xs2},20,\{eof})"
  let _ = lemma(
    "sd_raw_entry_phase",
    "∀ xs : \{bs}, ∀ eof : Word[32], 140 <= LENGTH(xs) → " +
    "LENGTH(\{xs1}) == LENGTH(xs) && LENGTH(\{xs2}) == LENGTH(xs) && LENGTH(\{xs3}) == LENGTH(xs) && " +
    "sd_at(\{xs3},12) == sd_at(xs,12)",
    seq([
      strip,
      sd_fact("sd_write_view", [xs, "0", zero], @int.asm_arith_tac),
      sd_fact("sd_write_view", [xs1, "4", zero], @int.asm_arith_tac),
      sd_fact("sd_write_view", [xs2, "20", eof], @int.asm_arith_tac),
      sd_fact("sd_write_other32", [xs, "0", zero, "12"], @int.asm_arith_tac),
      sd_fact("sd_write_other32", [xs1, "4", zero, "12"], @int.asm_arith_tac),
      sd_fact("sd_write_other32", [xs2, "20", eof, "12"], @int.asm_arith_tac),
      arw([]),
    ]),
  )
  let proto = exact_contract(
    17,
    sd_raw_regs,
    ["xs : " + bs],
    sd_raw_regs,
    [],
    "fp",
    "fp",
  )
  let body = sd_entry_context(proto)
  let ins = ops(proto)
  assert_eq(@logic.head_name(ins[16]), "Loop")
  let regs = sd_raw_regs.map(word) +
    Array::make(
      decoder_manifest.functions[17].locals.length(),
      word("word(0)"),
    )
  let frame = sd_keep_frame(sd_room_check, [])
  let hold = (buf : String) => {
    sd_keep_frame(sd_room_check, ["pts(val(\{word("p")}),\{buf})"])
  }
  let rules = sd_exp_rws() +
    [thm("sd_room")] +
    [0, 4, 12, 20].map(i => {
      @words.word_reduce_conv(tm("val(\{word("word(\{i})")})"))
    })
  let w0 = ctx.call(body, "write_at", [word("p"), word("word(0)"), zero, xs, frame], regs)
  let w4 = ctx.call(body, "write_at", [word("p"), word("word(4)"), zero, xs1, frame], regs)
  let w20 = ctx.call(body, "write_at", [word("p"), word("word(20)"), eof, xs2, frame], regs)
  let rd = ctx.call(body, "header_read", [word("p"), word("word(12)"), xs3, frame], regs)
  let room = seq([
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_room")]))),
    sd_fact("sd_raw_entry_phase", [xs, eof], @int.asm_arith_tac),
    @int.asm_arith_tac,
  ])
  let s0 = scalar_piece(
    "raw_entry_0",
    body,
    sd_exp_view(regs, [], hold(xs)),
    ins[:3].to_owned(),
    w0.entry(),
    rws=rules,
    vcs=[room],
  )
  let s4 = scalar_piece(
    "raw_entry_4",
    body,
    w0.exit_(),
    ins[4:7].to_owned(),
    w4.entry(),
    rws=rules,
    vcs=[room],
  )
  let s20 = scalar_piece(
    "raw_entry_20",
    body,
    w4.exit_(),
    ins[8:11].to_owned(),
    w20.entry(),
    rws=rules,
    vcs=[room],
  )
  let s12 = scalar_piece(
    "raw_entry_12",
    body,
    w20.exit_(),
    ins[12:14].to_owned(),
    rd.entry(),
    rws=rules,
    vcs=[room],
  )
  let regs1 = regs.copy()
  regs1[8] = word(sd_cell_value("12"))
  let finish = scalar_piece(
    "raw_entry_set",
    body,
    rd.exit_(),
    [ins[15]],
    sd_exp_view(regs1, [], hold(xs3)),
    rws=rules,
    vcs=[
      seq([
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_room")]))),
        sd_fact("sd_raw_entry_phase", [xs, eof], @int.asm_arith_tac),
        arw([]),
      ]),
    ],
  )
  let full = s0
    .then_(w0)
    .then_(s4)
    .then_(w4)
    .then_(s20)
    .then_(w20)
    .then_(s12)
    .then_(rd)
    .then_(finish)
  let before_loop = @lists.mk_list(
    @list.List(ins[:16].to_owned()),
    @kernel.type_of(tm("Drop")),
  )
  assert_true(
    @basics.aconv(parts(@kernel.concl(full.safe))[6], before_loop),
    msg="raw_entry",
  )
  sd_fragment_total("sd_raw_entry_total", full)
}

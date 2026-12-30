// The outer loop holds the phase in local 10. Each return publishes
// the phase, then the status. Keep the complete allocation in this
// contract so that a returned image can be used on the next call.

///|
fn sd_publish(xs : String, phase : String, rc : String) -> String {
  "sd_write(sd_write(\{xs},12,\{word(phase)}),32,\{word(rc)})"
}

///|
fn sd_owned(xs : String) -> String {
  region(["pts(val(\{word("p")}),\{xs})"])
}

///|
fn sd_publish_contract() -> Contract {
  let params = ["p", "phase", "status"]
  exact_contract(
    33,
    params,
    ["xs : " + bs],
    params,
    ["status"],
    sd_owned(sd_xs),
    sd_owned(sd_publish(sd_xs, "phase", "status")),
    req=sd_room_check,
    name="publish",
  )
}

///|
fn sd_publish_body(ctx : Calls, f : Contract) -> @kernel.Thm raise {
  let body = tm(f.goal())
  let a = parts(@basics.strip_forall(body).1)
  let ins = ops(f)
  let regs = ["p", "phase", "status"].map(word)
  let frame = sd_keep_frame(sd_room_check, [])
  let phase = "sd_write(\{sd_xs},12,\{word("phase")})"
  let store = (off : Int32, x : String, xs : String, fp : String) => {
    ctx.call(
      body,
      "write_at",
      [word("p"), word("word(\{off})"), word(x), xs, fp],
      regs,
    )
  }
  let one = store(12, "phase", sd_xs, frame)
  let two = store(32, "status", phase, "(fp : \{rty})")
  let rules = sd_exp_rws() +
    [thm("sd_room")] +
    [12, 32].map(i => @words.word_reduce_conv(tm("val(\{word("word(\{i})")})")))
  let expand = @tactics.rule_assum_tac(
    @simp.rewrite_rule(ths([thm("sd_room")])),
  )
  let args = scalar_piece(
    "publish_phase",
    body,
    a[5],
    ins[:3].to_owned(),
    one.entry(),
    rws=rules,
    vcs=[seq([expand, @int.asm_arith_tac])],
  )
  let room = seq([
    expand,
    sd_fact("sd_write_view", [sd_xs, "12", word("phase")], @int.asm_arith_tac),
    @int.asm_arith_tac,
  ])
  let rc = scalar_piece(
    "publish_status",
    body,
    one.exit_(),
    ins[4:7].to_owned(),
    two.entry(),
    rws=rules,
    vcs=[room],
  )
  let end_ = scalar_piece(
    "publish_return",
    body,
    two.exit_(),
    ins[8:].to_owned(),
    a[7],
    rws=rules,
  )
  ctx.finish(f, args.then_(one).then_(rc).then_(two).then_(end_))
}

///|
let sd_raw_regs : Array[String] = [
  "p", "src", "i", "n", "dst", "off", "cap", "eof",
]

///|
fn sd_raw_proto() -> Contract {
  exact_contract(19, sd_raw_regs, [], sd_raw_regs, [], "fp", "fp")
}

///|
fn sd_dispatch_locals() -> Array[String] {
  Array::makei(decoder_manifest.functions[19].locals.length(), i => "r\{10+i}")
}

///|
fn sd_dispatch_context() -> @kernel.Term raise {
  let proto = exact_contract(
    19,
    sd_raw_regs + sd_dispatch_locals(),
    ["xs : " + bs],
    sd_raw_regs,
    [],
    "fp",
    "fp",
  )
  sd_entry_context(proto)
}

///|
fn sd_dispatch_regs() -> Array[String] {
  (sd_raw_regs + sd_dispatch_locals()).map(word)
}

///|
fn sd_dispatch_mem() -> String {
  sd_keep_frame(sd_room_check, ["pts(val(\{word("p")}),\{sd_xs})"])
}

///|
fn sd_publish_arm(
  ctx : Calls,
  body : @kernel.Term,
  ins : Array[@kernel.Term],
  regs : Array[String],
  phase : String,
  rc : String,
  name : String,
) -> Piece raise {
  let pre = sd_exp_view(regs, [], sd_dispatch_mem())
  let call = ctx.call(
    body,
    "publish",
    [word("p"), word(phase), word(rc), sd_xs, "(fp : \{rty})"],
    regs,
  )
  let args = scalar_piece(
    name + "_args",
    body,
    pre,
    ins[:3].to_owned(),
    call.entry(),
    rws=sd_exp_rws(),
  )
  let post = sd_exp_view(regs, [rc], sd_owned(sd_publish(sd_xs, phase, rc)))
  let ret = scalar_piece(
    name + "_rc",
    body,
    call.exit_(),
    [],
    post,
    rws=sd_exp_rws(),
  )
  args.then_(call).then_(ret)
}

///|
fn sd_starved_total(ctx : Calls) -> Piece raise {
  let body = sd_dispatch_context()
  let code = ops(sd_raw_proto())
  let regs = sd_dispatch_regs()
  let op = code[20]
  let yes = sd_publish_arm(
    ctx,
    body,
    sd_arms(op, 1),
    regs,
    "word(11)",
    "word(4294967295)",
    "truncated",
  )
  let no = sd_publish_arm(
    ctx,
    body,
    sd_arms(op, 2),
    regs,
    "r10",
    "word(1)",
    "partial",
  )
  let flag = word(sd_cell_value("20"))
  let phase = "if \{flag} == word(0) { \{word("r10")} } else { word(11) }"
  let rc = "if \{flag} == word(0) { word(1) } else { word(4294967295) }"
  let post = sd_exp_view(regs, [rc], sd_owned(sd_publish(sd_xs, phase, rc)))
  let arm = branch(op, flag, yes, no, post)
  let cell = ctx.call(
    body,
    "header_read",
    [word("p"), word("word(20)"), sd_xs, "(fp : \{rty})"],
    regs,
  )
  let rules = sd_exp_rws() +
    [@words.word_reduce_conv(tm("val(\{word("word(20)")})"))]
  let args = scalar_piece(
    "starved_flag",
    body,
    sd_exp_view(regs, [], sd_dispatch_mem()),
    code[17:19].to_owned(),
    cell.entry(),
    rws=rules,
    vcs=[@int.arith_tac],
  )
  let load = scalar_piece(
    "starved_test",
    body,
    cell.exit_(),
    [],
    arm.entry(),
    rws=rules,
  )
  let suffix = args.then_(cell).then_(load).then_(arm)
  let expected = @lists.mk_list(
    @list.List(code[17:].to_owned()),
    @kernel.type_of(tm("Drop")),
  )
  assert_true(@basics.aconv(parts(@kernel.concl(suffix.safe))[6], expected))
  sd_fragment_total("sd_starved_total", suffix)
  suffix
}

///|
fn sd_publish_rules() -> Unit raise {
  let xs = sd_xs
  let j = "(j : Num)"
  let n = "(n : Num)"
  let w = word("x")
  let after = "sd_write(\{xs},\{j},\{w})"
  let _ = lemma(
    "sd_write_suffix",
    "∀ xs : \{bs}, ∀ j : Num, ∀ x : Word[32], ∀ n : Num, j+4 <= n && n <= LENGTH(xs) → drop(n,\{after}) == drop(n,xs)",
    seq([
      strip,
      sd_fact("sd_write_view", [xs, j, w], @int.asm_arith_tac),
      @simp.pure_once_rewrite_tac(ths([@lists.thm("LIST_EQ")])),
      arw([thm("length_drop")]),
      @tactics.x_gen_tac(tm("(i : Num)")),
      @tactics.disch_tac,
      @logic.have(
        "\{n}+(i : Num) < LENGTH(\{xs}) && \{n}+i < LENGTH(\{after})",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      @simp.asm_simp_tac(ths([thm("el_drop")])),
      @tactics.match_mp_tac(thm("sd_write_later")),
      @int.asm_arith_tac,
    ]),
  )
  let phase = word("phase")
  let status = word("status")
  let saved = "sd_write(\{xs},12,\{phase})"
  let next = sd_publish(xs, "phase", "status")
  let vars = "∀ xs : \{bs}, ∀ phase : Word[32], ∀ status : Word[32], "
  let fields = [0, 4, 8, 20, 24, 28, 36, 40, 44, 48, 52]
  let unchanged = fields
    .map(k => "sd_at(\{next},\{k}) == sd_at(xs,\{k})")
    .join(" && ")
  let _ = lemma(
    "sd_publish_image",
    vars +
    "40960 <= LENGTH(xs) → LENGTH(\{next}) == LENGTH(xs) && drop(40960,\{next}) == drop(40960,xs) && " +
    "sd_at(\{next},12) == val(phase) && sd_at(\{next},32) == val(status) && \{unchanged}",
    seq([
      gen,
      @tactics.disch_tac,
      seq(
        [(xs, "12", phase), (saved, "32", status)].mapi((i, t) => {
          let (buf, at_, value) = t
          let a = [buf, at_, value]
          let obs = if i == 0 { fields } else { fields + [12] }
          seq(
            [
              sd_fact("sd_write_view", a, @int.asm_arith_tac),
              sd_fact("sd_write_suffix", a + ["40960"], @int.asm_arith_tac),
            ] +
            obs.map(k => {
              sd_fact(
                "sd_write_other32",
                a + [k.to_string()],
                @int.asm_arith_tac,
              )
            }),
          )
        }),
      ),
      arw([]),
    ]),
    kind="theorem",
  )
  let t = "(t : StreamDecState)"
  let bytes = ["seed", "c", "out"].map(b => "(\{b} : \{bs})")
  let _ = lemma(
    "sd_publish_residual",
    vars +
    "∀ t : StreamDecState, ∀ seed : \{bs}, ∀ c : \{bs}, ∀ out : \{bs}, " +
    "40960 <= LENGTH(xs) && sd_valid(\{next}) && 2 <= val(phase) && val(phase) <= 9 && " +
    "sd_residual(\{saved},t,seed,c,out) → sd_rep(\{next},t)",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact("sd_publish_image", [xs, phase, status], arw([])),
      sd_fact("sd_write_view", [xs, "12", phase], @int.asm_arith_tac),
      sd_fact(
        "sd_metadata_write",
        [saved, t] + bytes + ["32", status],
        @int.asm_arith_tac,
      ),
      arw([thm("sd_rep")]),
      sd_witness(bytes),
      arw([]),
    ]),
    kind="theorem",
  )
}

///|
/// A terminal phase at the head of the loop returns immediately, even
/// at exact output capacity. Check the complete block in both cases.
fn sd_terminal_pass(ctx : Calls, done : Bool) -> Unit raise {
  let phase = if done { "word(10)" } else { "word(11)" }
  let status = if done { "word(0)" } else { "word(4294967295)" }
  let name = if done { "loop_done" } else { "loop_failed" }
  let code = ops(sd_raw_proto())
  let loop_ = sd_arms(code[16], 1)
  let block = loop_[0]
  let ins = sd_arms(block, 1)
  let regs = sd_dispatch_regs()
  regs[8] = word(phase)
  let pre = sd_exp_view(regs, [], sd_dispatch_mem())
  let post = sd_exp_view(
    regs,
    [status],
    sd_owned(sd_publish(sd_xs, phase, status)),
  )
  let (vars, t) = @basics.strip_forall(sd_dispatch_context())
  let a = parts(t)
  a[4] = post
  a[7] = tm(@logic.sa_false)
  let body = @bool.list_mk_forall(
    vars,
    @basics.list_mk_icomb("sl_triple_g", @list.List(a)),
  )
  let cut = if done { 3 } else { 7 }
  let mut from = pre
  let steps = []
  for i in [3, 7] {
    if i > cut {
      break
    }
    let op = ins[i]
    let test_ = "wasm_bool(\{regs[8]} == word(\{if i == 3 {10} else {11}}))"
    let target = if i == cut { a[7] } else { pre }
    let yes = if i == cut {
      let ops_ = sd_arms(op, 1)
      let publish = sd_publish_arm(ctx, body, ops_, regs, phase, status, name)
      sd_return_piece(body, publish, status)
    } else {
      sd_static_arm(body, op, test_, true, pre, target)
    }
    let no = if i == cut {
      sd_static_arm(body, op, test_, false, pre, target)
    } else {
      scalar_piece(name + "_skip", body, pre, [], pre, rws=sd_exp_rws())
    }
    let gate = branch(op, test_, yes, no, target)
    let start = scalar_piece(
      name + "_test_\{i}",
      body,
      from,
      ins[i - 3:i].to_owned(),
      gate.entry(),
      rws=sd_exp_rws(),
    )
    steps.push(start.then_(gate))
    from = target
  }
  let tail = sd_dead_code(body, ins[cut + 1:].to_owned())
  let full = steps
    .rev_fold(init=tail, (q, p) => p.then_(q))
    .block(@kernel.rand(parts(block)[0]))
  assert_true(
    @basics.aconv(parts(@kernel.concl(full.safe))[6], parts(code[16])[1]),
    msg=name,
  )
  sd_fragment_total("sd_" + name + "_total", full)
  sd_last_pass(name, full, sd_dead_code(body, code[17:].to_owned()))
}

///|
fn sd_return_piece(
  body : @kernel.Term,
  publish : Piece,
  status : String,
) -> Piece raise {
  let a = parts(@basics.strip_forall(body).1)
  let rule = @bool.ispecl(
    @list.List(
      a[:5].to_owned() +
      parts(publish.exit_()) +
      [tm("(NIL : List[B_e])"), a[7], a[8]],
    ),
    thm("sl_return_st_g"),
  )
  let need = @basics.dest_imp(@kernel.concl(rule)).0
  let proof = @tactics.prove(
    need,
    seq([
      @logic.beta_goal(),
      strip,
      sd_witness(["(NIL : List[Value])", values([status])]),
      arw([thm("st"), @lists.thm("APPEND")]),
    ]),
  )
  let safe = normal(@bool.mp(rule, proof))
  publish.then_({ safe, term: @logic.term_of_bound(module_ok(), safe), })
}

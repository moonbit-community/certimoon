// The build is reached exactly when the last transmitted entry is
// written. Its witness is the entire permutation, including the zeros.

///|
fn sd_cl_views() -> String {
  "sd_at((view : \{bs}),100)"
}

///|
fn sd_cl_length() -> String {
  "sd_at((view : \{bs}),96)"
}

///|
fn sd_cl_seen(wait : Bool) -> String {
  sd_cl_views() + (if wait { "" } else { "+1" })
}

///|
fn sd_cl_shape() -> String {
  "LENGTH(\{sd_cl_left}) == EL(\{sd_cl_views()},cl_order) && LENGTH(\{sd_cl_slot}) == 1 && \{sd_counts_initial()} == \{sd_cl_merge(sd_cl_slot)}"
}

///|
fn sd_cl_written(wait : Bool) -> String {
  "cl_lengths(\{sd_token_slice()},(p : Num)+3+14,\{sd_cl_seen(wait)})"
}

///|
fn sd_cl_path(path : String) -> String {
  let more = "\{sd_cl_seen(false)} < \{sd_cl_length()}"
  if path == "wait" {
    return "true"
  }
  if path == "width" {
    return more
  }
  "\{sd_cl_seen(false)} == \{sd_cl_length()} && " +
  (if path == "bad" { "!" } else { "" }) +
  "valid_code_tree(\{sd_cl_written(false)})"
}

///|
fn sd_cl_word_test() -> Unit raise {
  let nc = word("nc")
  let i = word("i")
  let add = word("word_add(\{i},word(1))")
  let _ = lemma(
    "sd_cl_word_test",
    "∀ nc : Word[32], ∀ i : Word[32], val(i) < val(nc) && val(nc) <= 19 → val(\{add}) == val(i)+1 && " +
    "(word_igt(nc,\{add}) == (val(i)+1 < val(nc)))",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @logic.have(
        "val(\{add}) == val(\{i})+1",
        seq([
          @tactics.mp_tac(at("val_add_nowrap", [i, word("word(1)")])),
          rw([@words.thm("VAL_WORD_1")]),
          @int.asm_arith_tac,
        ]),
      ),
      sd_fact("sd_token_small", [nc], @int.asm_arith_tac),
      sd_fact("sd_token_small", [add], @int.asm_arith_tac),
      arw([@words.thm("WORD_IGT")]),
      @int.arith_tac,
    ]),
  )
}

///|
fn sd_cl_accept() -> Unit raise {
  let _ = lemma(
    "sd_cl_accept",
    "∀ cltree : \{sd_ns}, LENGTH(cltree) == 19 → ((\{sd_cl_good}) == valid_code_tree(cltree))",
    seq([
      strip,
      arw([thm("sd_accept"), thm("valid_code_tree")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
    ]),
  )
}

///|
fn sd_cl_limits_rule(wait : Bool) -> Unit raise {
  let field = sd_hdr_field_read(6)
  let tuple = ["u", "r", "w", "a", "g"].map(word).join(",")
  let a = word("a")
  let g = word("g")
  let k = word("word(3)")
  let value = "val(\{a}) < 256 && sd_widths(\{sd_cl_merge(sd_cl_new_slot())},0,\{sd_cl_tree}) && ALL((v : Num) => v <= 7,\{sd_cl_tree})"
  let pre = tm(
    "\{field} == (\{tuple}) && " +
    (if wait { "val(\{g}) < 3" } else { "val(\{g}) == 3 && " + value }),
  )
  let facts = sd_fields(@kernel.assume_rule(pre))
  let test_ = "word_ugt(\{k},\{g})"
  let check = sd_under(
    tm(if wait { test_ } else { "!(\{test_})" }),
    [facts[1]],
    seq([
      rw([thm("val_ugt")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      @int.asm_arith_tac,
    ]),
  )
  let flag = if wait {
    []
  } else {
    [
      sd_under(
        tm("!word_ilt(\{a},word(0))"),
        [],
        seq([
          rw([
            @words.thm("WORD_ILT"),
            sd_apply(at("sd_token_small", [a]), facts, solve=g => {
              sd_arithmetic([facts[2]], g)
            }),
          ]),
          @tactics.conv_tac(@words.word_reduce_conv),
          @int.arith_tac,
        ]),
      ),
    ]
  }
  let proof = sd_under(
    tm(sd_cl_limits()),
    [],
    seq([
      rw(
        [
          thm("sd_cl_width_guard"),
          check,
          thm("wasm_bool_zero"),
          @pair.thm("FST"),
          @pair.thm("SND"),
        ] +
        flag +
        facts,
      ),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
    ]),
  )
  let done = @bool.gen_all(@bool.disch(pre, proof))
  sd_closed(
    if wait {
      "sd_cl_wait_guard"
    } else {
      "sd_cl_done_guard"
    },
    @kernel.concl(done),
    done,
  )
}

///|
fn sd_cl_limits_cases() -> Unit raise {
  for wait in [true, false] {
    sd_cl_limits_rule(wait)
  }
}

///|
fn sd_cl_rows_need(tree : String) -> String {
  "(sd_accept(\{tree},7,\{word("word(0)")}) → sd_canonical(take(230,drop(640,(next : \{bs}))),0,\{tree},7))"
}

///|
fn sd_cl_goal(built : Bool) -> @kernel.Term raise {
  let regs = sd_header_image_args()
  let slot = "(slot1 : \{bs})"
  let ws = sd_header_regs() + sd_hdr_initial(6).cells[15:].to_owned()
  ws[16] = slot
  let mem = if built { sd_cl_after(ws) } else { region(sd_hdr_cells(6, ws)) }
  let env = @list.List(sd_header_env().map(p => (tm(p.1), tm(p.0))))
  let eq = @kernel.vsubst(
    env,
    tm("\{sd_hdr_output(6)} == (\{word("rc")},\{mem})"),
  )
  let side = @kernel.vsubst(env, tm(sd_cl_limits()))
  let extra = if built { " && \{sd_cl_rows_need(sd_cl_tree)}" } else { "" }
  let req = "sd_header_image(\{regs.join(",")}) && take(19,drop(576,next)) == \{sd_cl_merge(slot)}\{extra}"
  let progress = tm(
    "∀ next : \{bs}, \{req} → sd_read_move(\{sd_move_args().join(",")})",
  )
  let g = if built { [tm("!(\{word("rc")} == word(0))")] } else { [] }
  let body = @bool.list_mk_conj(
    @list.List(
      [eq, side, tm("LENGTH(\{sd_cl_tree}) == 19"), tm("LENGTH(\{slot}) == 1")] +
      g +
      [progress],
    ),
  )
  @bool.list_mk_exists(
    @list.List((regs[2:].to_owned() + [sd_cl_tree, slot]).map(tm)),
    body,
  )
}

///|
fn sd_cl_data(path : String, pre : @kernel.Term) -> Array[@kernel.Thm] raise {
  let data = sd_header_data(6, path, pre)
  let view = "(view : \{bs})"
  let i = sd_cl_views()
  let c = sd_token_slice()
  let p = "(p : Num)+3+14"
  let old = sd_cl_written(true)
  let wait = path == "wait"
  let sizes = sd_fields(at("sd_cl_lengths_limit", [c, p, i]))
  let solve = (g : @kernel.Term) => sd_arithmetic(sd_numbers(data + sizes), g)
  let eq = sd_apply(
    at("sd_width_slice", [view, "576", "19", old]),
    data,
    solve~,
  )
  let prefix_ = data.filter(t => @logic.eq_of(@kernel.concl(t), "cl_lengths"))[0]
  let left = @kernel.eq_mp(
    @equal.sym(eq),
    @equal.subs(
      ths([@equal.sym(prefix_)]),
      data.filter(t => @logic.head_name(@kernel.concl(t)) == "sd_widths")[0],
    ),
  )
  let raw = @equal.subs(
    ths([
      sd_fill(
        tm("\{sd_counts_initial()} == \{sd_cl_merge(sd_cl_slot)}"),
        data,
        solve,
      ),
    ]),
    left,
  )
  let bits = if wait {
    [raw]
  } else {
    let bound = @equal.conv_rule(
      @calc_num.num_reduce_conv,
      at("le_bits_bound", ["3", c, sd_header_begin(6)]),
    )
    let small = sd_arithmetic(
      sd_numbers(data) + [bound],
      tm("val(\{word("a")}) < 256"),
    )
    let law = at("sd_cl_update", [
      c,
      p,
      i,
      word("a"),
      sd_cl_left,
      sd_cl_slot,
      sd_cl_right,
    ])
    [sd_apply(law, data + [raw, small], solve~), small]
  }
  let limits = sd_fields(at("sd_cl_lengths_limit", [c, p, sd_cl_seen(wait)]))
  let tree = sd_cl_written(wait)
  let env = sd_header_env() + [(sd_cl_tree, tree)]
  let test_ = sd_instance(
    if wait {
      "sd_cl_wait_guard"
    } else {
      "sd_cl_done_guard"
    },
    env,
  )
  let normalize = @simp.pure_rewrite_rule(
    ths([
      thm("sd_cell_val"),
      @words.word_reduce_conv(tm("val(\{word("word(3)")})")),
    ]),
  )
  let guard_ = sd_apply(normalize(test_), data + bits + limits)
  let idx = sd_apply(
    normalize(sd_instance("sd_cl_word_test", env)),
    data,
    solve~,
  )
  let ok = @bool.mp(at("sd_cl_accept", [tree]), limits[0])
  data + bits + limits + sd_fields(idx) + [guard_, ok]
}

///|
fn sd_cl_response(
  path : String,
  data : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let wait = path == "wait"
  let tree = sd_cl_written(wait)
  let env = sd_header_env() + [(sd_cl_tree, tree)]
  let actual = sd_header_field_reply(6, path, env, data)
  if wait {
    return actual
  }
  let more = sd_decision_width(path, data)
  let rules = data.filter(t => {
    (
      @basics.is_eq(@kernel.concl(t)) &&
      @logic.head_name(@equal.lhs(@kernel.concl(t))) == "word_igt"
    ) ||
    @logic.eq_of(@kernel.concl(t), "sd_accept")
  })
  let flags = data.filter(t => {
    @logic.head_name(@kernel.concl(t)) == "valid_code_tree" ||
    @basics.is_neg(@kernel.concl(t))
  })
  @simp.rewrite_rule(ths(rules + flags + [more]))(actual)
}

///|
fn sd_decision_width(
  path : String,
  data : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let less = sd_cl_path("width")
  sd_arithmetic(
    sd_numbers(data),
    tm(if path == "width" { less } else { "!(\{less})" }),
  )
}

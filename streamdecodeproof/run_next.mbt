// Each RLE arm uses the same three input cells. Only a suspended
// reader keeps a prefix in the extra-field or Huffman accumulators.

///|
fn sd_rle_subst(term : @kernel.Term) -> @kernel.Term raise {
  @kernel.vsubst(@list.List(sd_header_env().map(p => (tm(p.1), tm(p.0)))), term)
}

///|
fn sd_rle_regs(path : String) -> Array[String] {
  let ws = sd_hdr_initial(7).cells[:15].to_owned()
  for i, v in ["u", "r", "w"] {
    ws[i] = word(v)
  }
  for i in 3..<7 {
    ws[i] = word("word(0)")
  }
  ws[13] = word("word(0)")
  match path {
    "code" => {
      ws[5] = word("a")
      ws[6] = word("g")
    }
    "extra" => {
      ws[3] = word("a")
      ws[4] = word("g")
      ws[13] = word("sym")
    }
    "run" => ws[12] = word("idx1")
    _ => ()
  }
  ws
}

///|
fn sd_rle_args(path : String, rc : String) -> Array[@kernel.Term] raise {
  ([rc] + sd_rle_regs(path)).map(v => sd_rle_subst(tm(v)))
}

///|
fn sd_rle_preserved() -> Array[String] {
  [19, 230].mapi((i, n) => {
    let j = if i == 0 { 576 } else { 640 }
    "take(\{n},drop(\{j},(next : \{bs}))) == take(\{n},drop(\{j},(view : \{bs})))"
  })
}

///|
fn sd_rle_next_need(path : String, built : Bool) -> @kernel.Term raise {
  let buf = if path == "run" {
    sd_run_post_bytes()
  } else {
    "take(320,drop(256,(view : \{bs})))"
  }
  let extra = if built {
    [
      "((\{sd_table_good}) → sd_canonical(take(768,drop(4096,(next : \{bs}))),0,\{sd_ll},15) && sd_canonical(take(256,drop(5120,next)),0,\{sd_dd},15))",
    ]
  } else {
    []
  }
  let post = @basics.list_mk_icomb(
    "sd_header_image",
    @list.List(
      sd_header_image_args()[:2].to_owned().map(tm) +
      sd_rle_args(path, word("rc")),
    ),
  )
  let rest = ["take(320,drop(256,(next : \{bs}))) == \{buf}"] +
    sd_rle_preserved() +
    extra
  @bool.list_mk_conj(@list.List([post] + rest.map(tm)))
}

///|
fn sd_rle_tables_next(
  data : Array[@kernel.Thm],
  slices : Array[@kernel.Thm],
) -> Array[@kernel.Thm] raise {
  let tree = sd_rle_tree()
  let size = @bool.conjunct1(
    at("sd_cl_lengths_limit", [
      sd_token_slice(),
      "(p : Num)+3+14",
      sd_rle_at(96),
    ]),
  )
  [("sd_width_slice", "576", "19"), ("sd_table_slice", "640", "230")].mapi((
    i,
    pair,
  ) => {
    let get = (s : String) => {
      let args = [s, pair.1, pair.2, tree] + (if i == 1 { ["7"] } else { [] })
      sd_apply(at(pair.0, args), [], solve=g => {
        sd_arithmetic(sd_numbers(data) + [size], g)
      })
    }
    let old = get("(view : \{bs})")
    let new_ = get("(next : \{bs})")
    let before = @kernel.eq_mp(@equal.sym(old), data[16 + i])
    @kernel.eq_mp(new_, @equal.subs(ths([@equal.sym(slices[2 + i])]), before))
  })
}

///|
fn sd_rle_prefix_next(
  path : String,
  facts : Array[@kernel.Thm],
  slices : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let next = "(next : \{bs})"
  let c = sd_token_slice()
  let q = "(q : Num)"
  let filled = path == "run"
  let lens = if filled { sd_run_filled_lens() } else { "(lens : \{sd_ns})" }
  let k = if filled { "SUC((k : Num))" } else { "(k : Num)" }
  let a = if filled { q } else { "(a : Num)" }
  let tree = sd_rle_tree()
  let data = facts + sd_rle_tables_next(facts, slices)
  let nums = sd_numbers(data)
  let math = (g : @kernel.Term) => {
    sd_under(
      g,
      nums,
      seq([
        rw([@lists.thm("LENGTH_APPEND"), @lists.thm("LENGTH_REPLICATE")]),
        @int.asm_arith_tac,
      ]),
    )
  }
  let law = sd_apply(
    at("sd_width_slice", [next, "256", "320", lens]),
    [],
    solve=math,
  )
  let raw = if filled {
    sd_fill(tm("sd_widths(\{sd_run_post_bytes()},0,\{lens})"), data, math)
  } else {
    let old = sd_apply(
      at("sd_width_slice", ["(view : \{bs})", "256", "320", lens]),
      [],
      solve=math,
    )
    @kernel.eq_mp(@equal.sym(old), data[21])
  }
  let widths = @kernel.eq_mp(
    law,
    @equal.subs(ths([@equal.sym(slices[1])]), raw),
  )
  let goal = tm(
    "sd_rle_prefix(\{next},\{c},\{sd_header_begin(7)},\{q},\{tree},\{sd_rle_target()})",
  )
  let cells = data.filter(t => {
    @logic.eq_of(@kernel.concl(t), "sd_at") &&
    @basics.aconv(parts(@equal.lhs(@kernel.concl(t)))[0], tm(next))
  })
  sd_under(
    goal,
    [],
    seq([
      rw([thm("sd_rle_prefix"), data[15]] + data[data.length() - 2:].to_owned()),
      sd_witness([k, a, lens]),
      g => {
        let proof = sd_fill(g.1, data + [widths], h => {
          if @logic.head_name(h) == "COND" {
            if path == "extra" {
              return sd_rle_next_extra(h, data, cells)
            }
            return sd_under(
              h,
              [],
              seq([
                rw(cells + [thm("sd_code_prefix"), @arith.thm("ADD_CLAUSES")]),
                @tactics.repeat_tac(@tactics.conj_tac),
                @tactics.try_tac(
                  @logic.solve(
                    @tactics.first(
                      @list.List(data.map(t => @tactics.accept_tac(t))),
                    ),
                  ),
                ),
                rw([thm("dec_misses"), thm("fixed_prefix")]),
                z => @tactics.accept_tac(math(z.1))(z),
              ]),
            )
          }
          math(h)
        })
        @tactics.accept_tac(proof)(g)
      },
    ]),
  )
}

///|
fn sd_rle_next_extra(
  goal : @kernel.Term,
  data : Array[@kernel.Thm],
  cells : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let s = "val(\{word("sym")})"
  let neq = sd_arithmetic(sd_numbers(data), tm("!(\{s} == 0)"))
  let test_ = sd_under(
    tm(
      "(if \{s} == 16 { 2 } else if \{s} == 17 { 3 } else { 7 }) == sd_repeat_bits(\{s})",
    ),
    sd_numbers(data),
    seq([
      rw([thm("sd_repeat_bits")]),
      @tactics.repeat_tac(@class.cond_cases_tac),
      @int.asm_arith_tac,
    ]),
  )
  sd_under(
    goal,
    [],
    seq([
      rw(cells + [neq, test_]),
      sd_witness(["(b : Num)"]),
      rw([thm("sd_field_prefix")]),
      g => {
        @tactics.accept_tac(sd_fill(g.1, data, h => sd_header_solve(data, h)))(
          g,
        )
      },
    ]),
  )
}

///|
fn sd_rle_run_data(path : Int32) -> @kernel.Term raise {
  let plan = @kernel.vsubst(
    @list.List([(tm(sd_token_slice()), tm("(c : \{bs})"))]),
    sd_rle_subst(sd_run_plan_case(path)),
  )
  let body = @basics.strip_exists(plan).1
  @equal.rhs(
    @kernel.concl(@simp.pure_rewrite_conv(ths([thm("sd_cell_val")]))(body)),
  )
}

///|
fn sd_rle_pass(path : Int32) -> Unit raise {
  let built = path >= 2
  let pre = @bool.mk_conj(
    tm("\{sd_rle_history()} && \{sd_rle_read_run()}"),
    sd_rle_run_data(path),
  )
  let (start, work) = @bool.conj_pair(@kernel.assume_rule(pre))
  let data = sd_rle_context(sd_fields(start)) + sd_fields(work) + sd_flat(work)
  let commands = @bool.conj_pair(
    sd_apply(sd_instance("sd_rle_command_rules", []), data),
  )
  let solve = (g : @kernel.Term) => sd_arithmetic(sd_numbers(data), g)
  let step = if path == 0 {
    [sd_apply(commands.0, data, solve~)]
  } else {
    let before = sd_fields(sd_apply(commands.1, data, solve~))
    if path == 1 {
      [before[0]]
    } else {
      [sd_apply(before[path - 1], data, solve~)]
    }
  }
  let result = if path == 1 {
    "rle"
  } else if path == 3 {
    "fixed"
  } else {
    "bad"
  }
  let rc = word("word(\{sd_header_ret(result)})")
  let code = sd_fill(tm("\{word("rc")} == \{rc}"), data, solve)
  let regs = sd_rle_args("run", rc)
  let index = if path == 0 {
    [
      @simp.pure_rewrite_rule(
        ths([@equal.gsym(@words.thm("VAL_EQ")), thm("sd_cell_val")]),
      )(sd_fields(work).last().unwrap()),
    ]
  } else {
    []
  }
  let image = sd_header_image_facts(regs, data + index, path == 1 || path == 3)
  let need = sd_rle_next_need("run", built)
  let slices = sd_fields(@kernel.assume_rule(need))
  let facts = data + image + step
  let q = "(q : Num)"
  let advance = if path == 1 {
    let prefix_ = sd_rle_prefix_next("run", facts, slices)
    let support = sd_header_continue(7, q, facts + [prefix_])
    sd_header_finish(q, result, "saved", facts + support)
  } else if path == 3 {
    let next = "(next : \{bs})"
    let good = sd_fill(tm(sd_table_good), data, solve)
    let rows = sd_fields(@bool.mp(slices[4], good))
    let law = sd_apply(at("sd_alphabet_slices", [next, sd_ll, sd_dd]), facts, solve=g => {
      sd_arithmetic(sd_numbers(facts), g)
    })
    let join = sd_fill(
      tm("\{sd_run_filled_lens()} == APPEND(\{sd_ll},\{sd_dd})"),
      data,
      solve,
    )
    let widths = sd_fill(
      tm("sd_widths(\{sd_run_post_bytes()},0,\{sd_run_filled_lens()})"),
      data,
      solve,
    )
    let bytes = @equal.subs(ths([@equal.sym(slices[1]), join]), widths)
    let valid = @kernel.eq_mp(
      @equal.sym(law),
      sd_fill(@equal.rhs(@kernel.concl(law)), data + rows + [bytes], solve),
    )
    let token = sd_first_token(q, sd_ll, sd_dd, facts + [valid])
    let bit = sd_fill(tm("sd_at(\{next},16) == \{sd_rle_at(16)}"), facts, solve)
    let cmd = @equal.subs(ths([@equal.sym(bit)]), step[0])
    let phase = "Tokens(sd_at(\{next},16) == 1,\{sd_ll},\{sd_dd})"
    sd_header_finish(q, result, "commit", facts + [token, cmd], phase~)
  } else {
    sd_header_finish(q, result, "reject", facts)
  }
  let moved = @bool.prove_hyp(@equal.subs(ths([code]), slices[0]), advance)
  let progress = sd_under(
    tm("sd_read_move(\{sd_move_args().join(",")})"),
    [],
    seq([rw([code]), @tactics.accept_tac(moved)]),
  )
  let answer = @bool.gen_all(
    @bool.disch(
      pre,
      @bool.gen(tm("(next : \{bs})"), @bool.disch(need, progress)),
    ),
  )
  sd_closed("sd_rle_pass_\{path}", @kernel.concl(answer), answer)
}

///|
fn sd_rle_passes() -> Unit raise {
  for path in 0..<4 {
    sd_rle_pass(path) catch {
      e => raise Failure("run \{path} " + e.to_string())
    }
  }
}

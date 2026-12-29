// Decode a field against the exact prefix consumed by this call.
// Earlier fields keep their values, even when the read is partial.

///|
fn sd_header_start_formula() -> String {
  let args = sd_point_args()
  let c = "APPEND((base : \{bs}),\{args[7]})"
  "sd_point(\{args.join(",")}) && 40960 <= LENGTH(view) && sd_running(view) && " +
  "sd_account(view,v,x,y,t,(seed : \{bs}),\{c},(out : \{bs})) && sd_boundary(t,seed,sd_at(view,44),\{c},out,out,(p : Num),Header)"
}

///|
fn sd_header_begin(mode : Int32) -> String {
  sd_header_pos(mode, "(view : \{bs})")
}

///|
fn sd_header_end(mode : Int32) -> String {
  "\{sd_header_begin(mode)}+val(\{word("g")})"
}

///|
fn sd_header_stage(mode : Int32) -> String {
  sd_header_state(
    mode,
    "(view : \{bs})",
    "APPEND((base : \{bs}),(x : \{bs}))",
    "dec_bits((t : StreamDecState))",
  )
}

///|
fn sd_header_span_env(pos : String) -> Array[(String, String)] {
  [
    ("(c : \{bs})", "(base : \{bs})"),
    ("(input : \{bs})", "(chunk : \{bs})"),
    (word("len"), word("n")),
    ("(q : Num)", "dec_bits((t : StreamDecState))"),
    ("(b : Num)", pos),
  ]
}

///|
fn sd_header_read_law(mode : Int32) -> @kernel.Thm raise {
  let size = word("word(\{sd_header_width(mode)})")
  let env = sd_header_span_env(sd_header_end(mode)) +
    [
      (sd_state, "(view : \{bs})"),
      ("(p : Num)", sd_header_begin(mode)),
      (word("need"), size),
    ]
  let rule = sd_instance("sd_field_span", env)
  @simp.pure_rewrite_rule(ths([@words.word_reduce_conv(tm("val(\{size})"))]))(
    rule,
  )
}

///|
fn sd_header_branch_pre(
  mode : Int32,
  path : String,
  test_ : String,
) -> @kernel.Term raise {
  let law = sd_header_read_law(mode)
  let read = @basics.strip_exists(@basics.dest_imp(@kernel.concl(law)).1).1
  let (eq, body) = @basics.dest_conj(read)
  let (span, more) = @basics.dest_conj(body)
  let (value, end_) = @basics.dest_conj(more)
  let done = if path == "wait" {
    @basics.dest_disj(end_).1
  } else {
    tm("val(\{word("g")}) == \{sd_header_width(mode)}")
  }
  @bool.list_mk_conj(
    @list.List([
      tm(sd_header_start_formula()),
      tm(sd_header_stage(mode)),
      eq,
      span,
      value,
      done,
      tm(test_),
    ]),
  )
}

///|
fn sd_header_past(
  mode : Int32,
  f : Array[@kernel.Thm],
  span : @kernel.Thm,
  end_~ : String = "",
) -> Array[@kernel.Thm] raise {
  if mode == 2 {
    return []
  }
  let c = "APPEND((base : \{bs}),(x : \{bs}))"
  let z = "(a : \{bs})"
  let p = "(p : Num)"
  let s = "(view : \{bs})"
  let pos = if end_ == "" { sd_header_end(mode) } else { end_ }
  let extended = sd_apply(
    sd_instance("sd_read_bytes", sd_header_span_env(pos)),
    [span],
  )
  let data = sd_numbers(f)
  let earlier = sd_recover(extended, bytes => {
    let grow = sd_fields(bytes)[2]
    let apply_ = (name : String, args : Array[String]) => {
      sd_apply(at(name, args), data, solve=g => sd_arithmetic(data, g))
    }
    let prefix_ = [
      apply_("dec_prefix_bit", [c, z, p]),
      @bool.conjunct1(apply_("dec_prefix_bits", ["2", c, z, "\{p}+1"])),
    ]
    if mode == 31 {
      prefix_.push(
        @bool.conjunct1(
          apply_("dec_prefix_bits", ["16", c, z, sd_header_begin(3)]),
        ),
      )
    }
    if mode == 6 || mode == 7 || mode == 8 {
      prefix_.push(apply_("sd_counts_prefix", [c, z, "\{p}+3"]))
      let count = if mode == 6 { 100 } else { 96 }
      prefix_.push(
        apply_("sd_cl_lengths_prefix", [
          c,
          z,
          "\{p}+3+14",
          "sd_at(\{s},\{count})",
        ]),
      )
    }
    @equal.subs(ths([@equal.sym(grow)]), sd_pack(prefix_))
  })
  sd_flat(earlier)
}

///|
fn sd_header_data(
  mode : Int32,
  path : String,
  pre : @kernel.Term,
) -> Array[@kernel.Thm] raise {
  let f = sd_flat(@kernel.assume_rule(pre))
  let span = f.filter(t => @logic.head_name(@kernel.concl(t)) == "sd_read_span")[0]
  let field = f.filter(t => {
      @logic.head_name(@kernel.concl(t)) == "sd_field_prefix"
    })[0]
  let partial = sd_unfold("sd_field_prefix", field)
  let run = sd_unfold("sd_running", f[2])
  let common = sd_unfold("sd_common", run[2])
  let private_ = sd_unfold("sd_private", run[3])
  let sizes = sd_fields(
    sd_apply(
      sd_instance("sd_span_limit", sd_header_span_env(sd_header_end(mode))),
      [span],
    ),
  )
  let point = sd_unfold("sd_point", f[0])
  let sub = if mode == 2 || mode == 6 {
    sd_fields(
      @simp.rewrite_rule(ths([]))(
        @equal.conv_rule(
          @calc_num.num_reduce_conv,
          @simp.rewrite_rule(ths([f[5]]))(run[4]),
        ),
      ),
    )
  } else {
    []
  }
  let empty_code = @simp.rewrite_rule(ths([partial[4], @arith.thm("EXP")]))(
    private_[3],
  )
  let info = f +
    [empty_code] +
    sub +
    partial +
    sizes +
    sd_unfold("sd_read_span", span) +
    common +
    private_ +
    [point[3], point[5], sd_unfold("sd_boundary", f[4])[0]]
  let past = sd_header_past(mode, info, span)
  let pos = sd_header_begin(mode)
  let n = sd_header_width(mode).to_string()
  let a = word("a")
  let g = "val(\{word("g")})"
  let bound = at("le_bits_bound", [g, sd_token_slice(), pos])
  let low = sd_arithmetic(sd_numbers(info), tm("\{g} <= \{n}"))
  let limit = sd_under(
    tm("EXP(2,\{g}) <= EXP(2,\{n})"),
    [low],
    seq([rw([@arith.thm("LE_EXP")]), @int.asm_arith_tac]),
  )
  let small = sd_arithmetic(
    sd_numbers(info) +
    [bound, @equal.conv_rule(@calc_num.num_reduce_conv, limit)],
    tm("val(\{a}) < 2147483648 && val(a) <= 65535 && val(a) < EXP(2,\{g})"),
  )
  let extra = if path == "wait" {
    [
      sd_under(
        tm("val(\{word("w")}) == 0"),
        [],
        rw(f + [@words.thm("VAL_WORD_0")]),
      ),
    ]
  } else {
    [
      sd_arithmetic(
        partial[:3].to_owned() + sd_numbers(f),
        tm("dec_bits((t : StreamDecState)) < \{sd_header_end(mode)}"),
      ),
    ]
  }
  let full = if path == "wait" {
    []
  } else {
    let exact = sd_arithmetic(sd_numbers(f), tm("\{g} == \{n}"))
    let bits = sd_fill(
      tm("val(\{a}) == le_bits(\{sd_token_slice()},\{pos},\{g})"),
      f,
      g => raise Failure(@logic.show(g)),
    )
    [@equal.subs(ths([exact]), bits)]
  }
  info + past + sd_fields(small) + extra + full
}

///|
fn sd_header_pack(mode : Int32, path : String) -> Array[@kernel.Term] raise {
  let ws = sd_header_field_words(mode, path)
  let code = word("word(\{sd_header_ret(path)})")
  let env = @list.List(sd_header_env().map(p => (tm(p.1), tm(p.0))))
  ([code] + ws[:15].to_owned()).map(w => @kernel.vsubst(env, tm(w)))
}

///|
fn sd_header_solve(
  facts : Array[@kernel.Thm],
  g : @kernel.Term,
) -> @kernel.Thm raise {
  let nums = sd_numbers(facts)
  let eqs = facts.filter(t => {
    let term = @kernel.concl(t)
    if !@basics.is_eq(term) {
      return false
    }
    let k = @logic.head_name(@equal.lhs(term))
    k == "sd_at" ||
    k == "val" ||
    k == "le_bits" ||
    k == "stream_bit" ||
    k == "cl_lengths" ||
    k == "dec_bits"
  })
  let changed = eqs.filter(t => {
    @logic.eq_of(@kernel.concl(t), "sd_at") &&
    @basics.aconv(parts(@equal.lhs(@kernel.concl(t)))[0], tm("(next : \{bs})"))
  })
  let basic = [
    thm("le_bits"),
    thm("sd_cell_val"),
    @arith.thm("EXP"),
    @arith.thm("ADD_CLAUSES"),
    @words.thm("VAL_WORD_0"),
  ]
  sd_under(
    g,
    nums,
    seq([
      @tactics.try_tac(@logic.solve(rw(eqs + basic + nums))),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.try_tac(
        @logic.solve(seq([rw(changed + basic), @int.asm_arith_tac])),
      ),
      rw(eqs + basic),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_header_image_facts(
  regs : Array[@kernel.Term],
  data : Array[@kernel.Thm],
  live : Bool,
) -> Array[@kernel.Thm] raise {
  let args = sd_header_image_args()[:2].to_owned().map(tm) + regs
  let post = @kernel.assume_rule(
    @basics.list_mk_icomb("sd_header_image", @list.List(args)),
  )
  let normalize = @simp.rewrite_rule(ths([thm("sd_cell_val")]))
  let image = sd_unfold("sd_header_image", post).map(t => {
    normalize(@equal.conv_rule(@words.word_reduce_conv, normalize(t)))
  })
  let raw = data + image
  let seen = sd_fields(
    sd_apply(sd_instance("sd_header_common", []), raw, solve=g => {
      sd_header_solve(raw, g)
    }),
  )
  let next = "(next : \{bs})"
  let size = sd_arithmetic([image[0], data[1]], tm("40960 <= LENGTH(\{next})"))
  let running = if !live {
    []
  } else {
    let goal = tm("sd_running(\{next})")
    let mode = data.filter(t => {
      @basics.aconv(@kernel.concl(t), tm("sd_at((view : \{bs}),12) == 7"))
    })
    let rule = @simp.rewrite_conv(
      ths([thm("sd_running")] + seen + image + mode),
    )(goal)
    let eq = @equal.every_conv(
      @list.List([@calc_num.num_reduce_conv, @simp.rewrite_conv(ths([]))]),
    )(@equal.rhs(@kernel.concl(rule)))
    let finish = sd_fill(@equal.rhs(@kernel.concl(eq)), raw, g => {
      sd_header_solve(raw, g)
    })
    [@kernel.eq_mp(@equal.sym(@kernel.trans(rule, eq)), finish)]
  }
  [post, size] + image + seen + running
}

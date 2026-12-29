// A token read has two views of its input. Earlier symbols are stable
// under extension, and the last (possibly partial) field is evaluated
// on precisely the prefix that the reader consumed.

///|
fn sd_token_slice() -> String {
  "APPEND((base : \{bs}),take(val(\{word("u")}),(chunk : \{bs})))"
}

///|
fn sd_token_bit(sub : Int32) -> String {
  match sub {
    0 => "(p : Num)"
    2 => "(a : Num)"
    3 => "((a : Num)+EL((i : Num),len_extra))"
    _ => "(b : Num)"
  }
}

///|
fn sd_token_prefix_env(sub : Int32) -> Array[(String, String)] {
  let args = sd_point_args()
  [
    (sd_state, args[2]),
    ("(c : \{bs})", "APPEND((base : \{bs}),\{args[7]})"),
    ("(q : Num)", "dec_bits(\{args[9]})"),
    ("(h : \{bs})", "(out : \{bs})"),
  ] +
  (if sub == 0 { [] } else { [("(z : \{bs})", "(a : \{bs})")] })
}

///|
fn sd_token_read_env(sub : Int32) -> Array[(String, String)] {
  let args = sd_point_args()
  let s = args[2]
  let env = [
    (sd_state, s),
    ("(c : \{bs})", "(base : \{bs})"),
    ("(input : \{bs})", args[3]),
    (word("len"), args[4]),
    ("(q : Num)", "dec_bits(\{args[9]})"),
    ("(p : Num)", sd_token_bit(sub)),
  ]
  if sub == 0 || sub == 3 {
    let (rows, tree, cap) = if sub == 0 {
      ("768,drop(4096", "ll", 288)
    } else {
      ("256,drop(5120", "dd", 32)
    }
    env +
    [
      ("(rows : \{bs})", "take(\{rows},\{s}))"),
      ("(lens : \{sd_ns})", "(\{tree} : \{sd_ns})"),
      ("(limit : Num)", "15"),
      (word("cap"), word("word(\{cap})")),
    ]
  } else {
    env + [(word("need"), word("word(sd_at(\{s},116))"))]
  }
}

///|
fn sd_token_start_formula() -> String {
  let args = sd_point_args()
  let view = args[2]
  let seed = "(seed : \{bs})"
  let out = "(out : \{bs})"
  let c = "APPEND((base : \{bs}),\{args[7]})"
  let phase = "Tokens(sd_at(\{view},16) == 1,(ll : \{sd_ns}),(dd : \{sd_ns}))"
  "sd_point(\{args.join(",")}) && 40960 <= LENGTH(view) && sd_running(view) && sd_account(view,v,x,y,t,\{seed},\{c},\{out}) && " +
  "sd_boundary(t,seed,sd_at(view,44),\{c},out,out,(p : Num),\{phase}) && sd_alphabets(view,ll,dd) && sd_at(view,104) == 0"
}

///|
fn sd_token_stage(sub : Int32) -> @kernel.Term raise {
  let args = sd_point_args()
  let c = "APPEND((base : \{bs}),\{args[7]})"
  tm(sd_token_state(sub, args[2], c, "dec_bits(\{args[9]})"))
}

///|
fn sd_token_span_formula(sub : Int32) -> String {
  let bit = sd_token_bit(sub)
  let pos = "\{bit}+val(\{word("g")})"
  "sd_read_span((base : \{bs}),(chunk : \{bs}),(x : \{bs}),\{word("n")},dec_bits((t : StreamDecState)),\{pos},\{word("u")},\{word("r")},\{word("w")})"
}

///|
fn sd_token_past_rule(sub : Int32) -> Unit raise {
  let env = sd_token_prefix_env(sub)
  let pre = @bool.mk_conj(sd_token_stage(sub), tm(sd_token_span_formula(sub)))
  let (stage, span) = @bool.conj_pair(@kernel.assume_rule(pre))
  let change = [
    ("(c : \{bs})", "(base : \{bs})"),
    ("(input : \{bs})", "(chunk : \{bs})"),
    (word("len"), word("n")),
    ("(q : Num)", "dec_bits((t : StreamDecState))"),
    ("(b : Num)", "\{sd_token_bit(sub)}+val(\{word("g")})"),
  ]
  let bytes = sd_apply(sd_instance("sd_read_bytes", change), [span])
  let result = sd_recover(bytes, t => {
    let growth = sd_fields(t)[2]
    let extended = @bool.mp(sd_instance("sd_token_extend_\{sub}", env), stage)
    @equal.subs(ths([@equal.sym(growth)]), extended)
  })
  let proof = @bool.gen_all(@bool.disch(pre, result))
  assert_true(@kernel.hyp(proof).is_empty())
  @logic.record("sd_token_past_\{sub}", proof, kind="theorem")
}

///|
fn sd_token_past_length() -> Unit raise {
  sd_token_past_rule(2)
}

///|
fn sd_token_past_dist() -> Unit raise {
  sd_token_past_rule(3)
}

///|
fn sd_token_past_extra() -> Unit raise {
  sd_token_past_rule(4)
}

///|
fn sd_token_tag(path : String) -> String {
  match path {
    "literal" | "reserved" => "(sym : Num)"
    "invalid" => "0"
    "end" => "256"
    "length" => "257+(idx : Num)"
    _ => "(idx : Num)"
  }
}

///|
fn sd_token_case_pre(sub : Int32, path : String) -> @kernel.Term raise {
  let rule = sd_instance("sd_token_result_\{sub}_\{path}", sd_token_env())
  let eq = @basics.dest_conj(@basics.dest_imp(@kernel.concl(rule)).0).0
  let args = sd_point_args()
  let view = args[2]
  let stage = sd_token_stage(sub)
  let g = "val(\{word("g")})"
  let w = word("w")
  let end_ = sd_token_slice()
  let start = sd_token_bit(sub)
  let pos = "\{start}+\{g}"
  let pause = "\{word("n")} == \{word("u")} && \{w} == word(0)"
  let size = "sd_at(\{view},116)"
  let extra = if sub == 0 || sub == 3 {
    let lens = if sub == 0 { "(ll : \{sd_ns})" } else { "(dd : \{sd_ns})" }
    let hit = "∀ z : \{bs}, decode_symbol(APPEND(\{end_},z),\{start},\{lens},15) == "
    let sym = sd_token_tag(path)
    let value = match path {
      "invalid" => "(\{hit}(0,0))"
      "wait" =>
        "\{pause} && \{g} < sd_search_limit(\{lens},15) && dec_misses(\{g},\{end_},\{start},\{lens})"
      _ => {
        let test_ = match path {
          "literal" => "\{sym} < 256"
          "length" => "(idx : Num) < 29"
          "distance" => "(idx : Num) < 30"
          "reserved" =>
            if sub == 3 {
              "30 <= \{sym} && \{sym} < 32"
            } else {
              "285 < \{sym} && \{sym} < 288"
            }
          _ => "true"
        }
        "0 < \{g} && (\{hit}(\{sym},\{pos})) && \{test_}"
      }
    }
    "val(\{word("a")}) == fixed_prefix(\{g},\{end_},\{start}) && \{value}"
  } else {
    let n = "sd_at(\{view},112)+val(\{word("a")})"
    let guard_ = match path {
      "wait" => "\{g} < \{size} && \{pause}"
      "count" => "\{g} == \{size}"
      "match" => "\{g} == \{size} && \{n} <= sd_at(\{view},56) && \{n} <= sd_at(\{view},44)"
      _ => "\{g} == \{size} && (sd_at(\{view},56) < \{n} || sd_at(\{view},44) < \{n})"
    }
    "val(\{word("a")}) == le_bits(\{end_},\{start},\{g}) && \{guard_}"
  }
  @bool.list_mk_conj(
    @list.List([
      tm(sd_token_start_formula()),
      stage,
      tm(sd_token_span_formula(sub)),
      eq,
      @kernel.vsubst(
        @list.List([(tm(word("a")), tm(word("readval")))]),
        tm(extra.replace_all(old=word("a"), new=word("readval"))),
      ),
    ]),
  )
}

///|
fn sd_token_data(
  sub : Int32,
  path : String,
  pre : @kernel.Term,
) -> Array[@kernel.Thm] raise {
  let args = sd_point_args()
  let t = args[9]
  let f = sd_flat(@kernel.assume_rule(pre))
  let span = f.filter(t_ => {
      @logic.head_name(@kernel.concl(t_)) == "sd_read_span"
    })[0]
  let start = sd_token_bit(sub)
  let pos = "\{start}+val(\{word("g")})"
  let end_ = sd_token_slice()
  let env = [
    ("(c : \{bs})", "(base : \{bs})"),
    ("(input : \{bs})", args[3]),
    (word("len"), args[4]),
    ("(q : Num)", "dec_bits(\{t})"),
    ("(b : Num)", pos),
  ]
  let sizes = sd_fields(sd_apply(sd_instance("sd_span_limit", env), [span]))
  let past = if sub == 0 {
    []
  } else {
    sd_fields(sd_apply(sd_instance("sd_token_past_\{sub}", []), f))
  }
  let run = sd_unfold("sd_running", f[2])
  let common = sd_unfold("sd_common", run[2])
  let private_ = sd_unfold("sd_private", run[3])
  let hist = sd_unfold(
    "sd_history",
    sd_unfold("sd_residual", sd_unfold("sd_account", f[3])[1])[6],
  )
  let history = @simp.pure_rewrite_rule(
    ths([@lists.thm("LENGTH_APPEND"), @lists.thm("LENGTH_REVERSE")]),
  )(hist[0])
  let name = if sub == 0 || sub == 3 {
    "sd_code_prefix"
  } else {
    "sd_field_prefix"
  }
  let prior = sd_unfold(
    name,
    f.filter(t_ => @logic.head_name(@kernel.concl(t_)) == name)[0],
  )
  let idle = prior[prior.length() - 1]
  let zero = @simp.rewrite_rule(ths([idle, @arith.thm("EXP")]))(
    private_[if sub == 0 || sub == 3 { 1 } else { 3 }],
  )
  let initial = f +
    past +
    sizes +
    [idle, zero, prior[0]] +
    [history, common[6], common[7], common[12], private_[7], private_[12], private_[13]]
  let extra = if sub == 0 || sub == 3 {
    let depth = sd_fields(
      sd_apply(
        at("sd_limit_bound", [
          if sub == 0 {
            "(ll : \{sd_ns})"
          } else {
            "(dd : \{sd_ns})"
          },
          "15",
        ]),
        [],
        solve=g => sd_arithmetic([], g),
      ),
    )
    let range = if path == "wait" {
      depth + [at("sd_prefix_bound", ["val(\{word("g")})", end_, start])]
    } else if path == "invalid" {
      []
    } else {
      let hit = sd_instance(
        "sd_span_symbol_hit",
        sd_token_read_env(sub) +
        [("(b : Num)", pos), ("(sym : Num)", sd_token_tag(path))],
      )
      sd_fields(
        sd_apply(hit, initial, solve=g => {
          sd_arithmetic(
            [f[f.length() - 4], f[f.length() - 3]] +
            f.filter(v => @logic.head_name(@kernel.concl(v)) == "<"),
            g,
          )
        }),
      )
    }
    let params = if path == "length" || path == "distance" {
      let field = if path == "length" { "len" } else { "dist" }
      let bounds = sd_fields(
        sd_apply(at("sd_" + field + "_params", ["(idx : Num)"]), initial),
      )
      bounds +
      ["base", "extra"].map(k => {
        sd_apply(at("sd_val_word", ["EL((idx : Num),\{field}_\{k})"]), bounds, solve=g => {
          sd_arithmetic(bounds, g)
        })
      })
    } else if path == "literal" {
      [
        sd_apply(at("sd_val_word", ["(sym : Num)"]), initial, solve=g => {
          sd_arithmetic([f[f.length() - 1]], g)
        }),
      ]
    } else {
      []
    }
    range + params
  } else {
    let idx = if sub == 2 { "(i : Num)" } else { "(j : Num)" }
    let field = if sub == 2 { "len" } else { "dist" }
    let limits = sd_fields(
      sd_apply(at("sd_" + field + "_params", [idx]), initial),
    )
    let value = at("le_bits_bound", ["val(\{word("g")})", end_, start])
    limits + [value]
  }
  let length = if sub >= 3 {
    sd_fields(
      sd_apply(at("sd_length_value", ["(i : Num)", end_, "(a : Num)"]), initial),
    )
  } else {
    []
  }
  initial + extra + length
}

// A non-writing reject, a partial alphabet and the final pair of
// alphabets each have their own exact frame. Only a successful table
// call promises canonical rows.

///|
fn sd_run_plan_vars() -> Array[String] {
  [
    "(pre : \{bs})",
    sd_old_run,
    "(rest : \{bs})",
    "(written : \{bs})",
    sd_lwidth,
    sd_dwidth,
    sd_ll,
    sd_dd,
    word("idx1"),
    word("rc"),
  ]
}

///|
fn sd_run_plan_input() -> String {
  let n = "val(\{word("nl")})"
  let m = "val(\{word("nd")})"
  let i = "val(\{word("i")})"
  let s = "val(\{word("sym")})"
  let a = word("extra")
  let k = "sd_repeat_bits(\{s})"
  "val(\{word("p")})+40960 <= 4294967296 && 257 <= \{n} && \{n} <= 286 && 1 <= \{m} && \{m} <= 32 && \{i} < \{n}+\{m} && " +
  "LENGTH(\{sd_lrows}) == 768 && LENGTH(\{sd_drows}) == 256 && LENGTH((buf : \{bs})) == 320 && " +
  "sd_widths(buf,0,(lens : \{sd_ns})) && LENGTH(lens) == \{i} && ALL((w : Num) => w <= 15,lens) && " +
  "\{s} < 19 && 0 < (b : Num) && (q : Num) == b+\{k} && q <= 8*LENGTH((c : \{bs})) && val(\{a}) == le_bits(c,b,\{k}) && (\{s} == 16 → !(\{i} == 0))"
}

///|
fn sd_run_prior_bytes() -> String {
  "APPEND([\{sd_padding}],(pre : \{bs}))"
}

///|
fn sd_run_post_bytes() -> String {
  "APPEND((pre : \{bs}),APPEND((written : \{bs}),(rest : \{bs})))"
}

///|
fn sd_run_response_call() -> String {
  let xs = sd_rle_state_args("sym", "extra", "(fp : \{rty})")
  "sd_run_response(\{xs[:6].to_owned().join(",")},\{sd_ll},\{sd_dd},\{sd_lwidth})"
}

///|
fn sd_run_region(built : Bool) -> String {
  let head = if built {
    sd_run_built().replace_all(old=sd_run_end, new=word("idx1"))
  } else {
    region(sd_run_bytes("idx1", "(written : \{bs})"))
  }
  head.replace_all(old=sd_prior, new=sd_run_prior_bytes())
}

///|
fn sd_run_effect(built : Bool) -> Array[String] {
  let vars = sd_run_plan_vars()
  let xs = sd_rle_state_args("sym", "extra", "(fp : \{rty})")
  let call = "sd_run_result_mem(\{xs.join(",")})"
  let prior = sd_run_prior_bytes()
  let pre = vars[0]
  let rest = vars[2]
  let fields = [
    "LENGTH(\{pre}) == val(\{word("i")})",
    "(buf : \{bs}) == APPEND(\{pre},APPEND(\{sd_old_run},\{rest}))",
    "LENGTH(\{vars[3]}) == LENGTH(\{sd_old_run})",
    "LENGTH(\{sd_run_post_bytes()}) == 320",
    "val(\{sd_pre_addr})+LENGTH(\{prior}) <= 4294967296",
    "val(\{word("i")}) < LENGTH(\{prior})",
    sd_run_limits,
    "\{sd_run_response_call()} == \{word("rc")}",
    "(∀ fp : \{rty}, \{call} == (\{sd_run_region(built)}))",
    "!(\{word("rc")} == word(0))",
  ]
  if built {
    fields.push(
      "APPEND(\{pre},\{vars[3]}) == APPEND(\{sd_lwidth},\{sd_dwidth})",
    )
    fields.push("LENGTH(\{sd_lwidth}) == val(\{word("nl")})")
    fields.push("LENGTH(\{sd_dwidth}) == val(\{word("nd")})")
  }
  fields.map(s => s.replace_all(old=sd_prior, new=prior))
}

///|
fn sd_run_filled_lens() -> String {
  "APPEND((lens : \{sd_ns}),REPLICATE((num : Num),(width : Num)))"
}

///|
fn sd_run_plan_body(path : Int32) -> Array[String] {
  let vars = sd_run_plan_vars()
  let end_ = "LENGTH((lens : \{sd_ns}))+(num : Num)"
  let total = "val(\{word("nl")})+val(\{word("nd")})"
  let filled = sd_run_filled_lens()
  let rc = if path == 1 { 7 } else if path == 3 { 8 } else { 11 }
  let facts = sd_run_effect(path >= 2) +
    [
      "\{word("rc")} == word(\{rc})",
      "read_run((c : \{bs}),(lens : \{sd_ns}),(val(\{word("sym")}),(b : Num))) == ((q : Num),(num : Num),(width : Num))",
      "0 < (num : Num)",
    ]
  if path == 0 {
    facts.push("\{total} < \{end_}")
    facts.push("\{vars[8]} == \{word("i")}")
  } else {
    facts.push("val(\{vars[8]}) == \{end_}")
    facts.push("\{end_} " + (if path == 1 { "<" } else { "==" }) + " \{total}")
    facts.push("sd_widths(\{sd_run_post_bytes()},0,\{filled})")
    if path >= 2 {
      facts.push("\{filled} == APPEND(\{sd_ll},\{sd_dd})")
      facts.push("LENGTH(\{sd_ll}) == val(\{word("nl")})")
      facts.push("LENGTH(\{sd_dd}) == val(\{word("nd")})")
      let good = "(valid_litlen_tree(\{sd_ll}) && valid_distance_tree(\{sd_dd}))"
      facts.push(if path == 2 { "!\{good}" } else { good })
      facts.push(
        if path == 2 {
          "!(\{sd_table_good})"
        } else {
          "(\{sd_table_good})"
        },
      )
    }
  }
  facts
}

///|
fn sd_run_plan_case(path : Int32) -> @kernel.Term raise {
  let vars = sd_run_plan_vars() + ["(num : Num)", "(width : Num)"]
  @bool.list_mk_exists(
    @list.List(vars.map(tm)),
    @bool.list_mk_conj(@list.List(sd_run_plan_body(path).map(tm))),
  )
}

///|
fn sd_run_pick(
  cases : Array[@kernel.Term],
  i : Int32,
  proof : @kernel.Thm,
) -> @kernel.Thm raise {
  if cases.length() == 1 {
    return proof
  }
  let tail = cases[1:].to_owned()
  if i == 0 {
    @bool.disj1(proof, @bool.list_mk_disj(@list.List(tail)))
  } else {
    @bool.disj2(cases[0], sd_run_pick(tail, i - 1, proof))
  }
}

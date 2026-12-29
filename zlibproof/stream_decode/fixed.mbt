// A fixed block writes the four constant runs of literal/length widths
// followed by all 32 distance widths. Rejoin those five byte slices for
// the call to tables. On rejection its scratch rows remain unspecified.

///|
let sd_fx_runs : Array[(Int32, Int32, Int32)] = [
  (256, 144, 8),
  (400, 112, 9),
  (512, 24, 7),
  (536, 8, 8),
  (544, 32, 5),
]

///|
fn sd_fx_start(j : Int32) -> String {
  "val(word_add(\{word("p")},word(\{j})))"
}

///|
fn sd_fx_fill(k : Int32) -> String {
  let (_, n, x) = sd_fx_runs[k]
  "REPLICATE(\{n},(word(\{x}) : Word[8]))"
}

///|
fn sd_fx_left() -> String {
  "APPEND(\{sd_fx_fill(0)},APPEND(\{sd_fx_fill(1)},APPEND(\{sd_fx_fill(2)},\{sd_fx_fill(3)})))"
}

///|
fn sd_fx_guard() -> String {
  let checks = []
  for i, (j, n, _) in sd_fx_runs {
    checks.push("LENGTH((run\{i} : \{bs})) == \{n}")
    checks.push("\{sd_fx_start(j)}+\{n} <= 4294967296")
    if i < 4 {
      checks.push("\{sd_fx_start(j)}+\{n} == \{sd_fx_start(j+n)}")
    }
  }
  for j in [48, 52] {
    checks.push("\{sd_fx_start(j)} == val(\{word("p")})+\{j}")
  }
  checks.push("\{sd_fx_start(256)}+288 <= 4294967296")
  checks.push("\{sd_fx_start(4096)}+LENGTH(\{sd_lrows}) <= 4294967296")
  checks.push("\{sd_fx_start(5120)}+LENGTH(\{sd_drows}) <= 4294967296")
  checks.push("768 <= LENGTH(\{sd_lrows}) && 256 <= LENGTH(\{sd_drows})")
  checks.join(" && ")
}

///|
fn sd_fx_rules() -> Unit raise {
  let get = lemma(
    "sd_el_fill",
    "∀ n : Num, ∀ j : Num, ∀ x : A, j < n → EL(j,REPLICATE(n,x)) == x",
    seq([
      @nums.induct_tac,
      @nums.induct_tac,
      rw([
        @lists.thm("REPLICATE"),
        @lists.thm("EL"),
        @lists.thm("TL"),
        @lists.thm("HD"),
        @arith.thm("LT_SUC"),
        arith("∀ i : Num, !(i < 0)"),
      ]),
      strip,
      @tactics.first_assum(t => @tactics.match_mp_tac(t)),
      arw([]),
    ]),
  )
  let all = lemma(
    "sd_all_fill",
    "∀ n : Num, ∀ x : Num, ALL((w : Num) => w <= 15,REPLICATE(n,x)) == (n == 0 || x <= 15)",
    seq([
      @nums.induct_tac,
      arw([@lists.thm("ALL"), @lists.thm("REPLICATE"), @nums.thm("NOT_SUC")]),
      @meson.meson_tac(ths([])),
    ]),
  )
  let _ = lemma(
    "sd_fixed_sizes",
    "LENGTH(fixed_litlen_lengths) == 288 && LENGTH(fixed_dist_lengths) == 32",
    seq([
      rw([
        thm("fixed_litlen_lengths"),
        thm("fixed_dist_lengths"),
        @lists.thm("LENGTH_REPLICATE"),
        @lists.thm("LENGTH_APPEND"),
      ]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
    ]),
  )
  let _ = lemma(
    "sd_fixed_widths",
    "sd_widths(\{sd_fx_left()},0,fixed_litlen_lengths) && sd_widths(\{sd_fx_fill(4)},0,fixed_dist_lengths) && " +
    "ALL((w : Num) => w <= 15,fixed_litlen_lengths) && ALL((w : Num) => w <= 15,fixed_dist_lengths)",
    seq([
      rw([
        thm("sd_widths"),
        thm("zbyte"),
        thm("fixed_litlen_lengths"),
        thm("fixed_dist_lengths"),
        @arith.thm("ADD_CLAUSES"),
        @lists.thm("ALL_APPEND"),
        all,
        @lists.thm("LENGTH_APPEND"),
        @lists.thm("LENGTH_REPLICATE"),
      ]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.repeat_tac(@tactics.conj_tac),
      strip,
      rw([@lists.thm("EL_APPEND"), @lists.thm("LENGTH_REPLICATE")]),
      @tactics.repeat_tac(seq([@class.cond_cases_tac, arw([])])),
      @tactics.try_tac(
        @logic.have("(i : Num)-144-112-24 < 8", @int.asm_arith_tac),
      ),
      @simp.asm_simp_tac(ths([get])),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
    ]),
  )
}

///|
fn sd_fx_rws() -> Array[@kernel.Thm] raise {
  let rules = [
    thm("sd_fixed_sizes"),
    thm("sd_fixed_widths"),
    arith("256 < 288"),
    arith("288 <= 288"),
    arith("32 <= 32"),
    thm("pts_split"),
    @lists.thm("LENGTH_REPLICATE"),
    @lists.thm("LENGTH_APPEND"),
    @words.word_reduce_conv(tm("word_add(\{word("word(288)")},word(256))")),
  ]
  for n in [144, 112, 24, 8, 32, 288] {
    rules.push(@words.word_reduce_conv(tm("val(\{word("word(\{n})")})")))
    rules.push(arith("0 < \{n}"))
  }
  for n in [5, 7, 8, 9] {
    rules.push(
      @words.word_reduce_conv(tm("(word_zx(\{word("word(\{n})")}) : Word[8])")),
    )
  }
  rules
}

///|
fn sd_fx_fill_call(
  args : Array[String],
  cells : Array[String],
  prefix : Array[String],
) -> (String, Array[String], Array[String]) raise {
  let off = sd_tok_number(args[1])
  for i, (j, _, _) in sd_fx_runs {
    if j == off {
      let old = cells[15 + i]
      let fr = sd_hdr_mem(2, cells, omit=[off])
      cells[15 + i] = sd_fx_fill(i)
      return ("fill_entry", args + [old, fr], prefix)
    }
  }
  raise Failure("unexpected fixed table offset")
}

///|
fn sd_fx_tables(
  args : Array[String],
  cells : Array[String],
  prefix : Array[String],
) -> (String, Array[String], Array[String]) {
  let frame = region(
    sd_hdr_cells(2, cells, omit=[256, 400, 512, 536, 544, 4096, 5120]),
  )
  let params = args +
    [
      "fixed_litlen_lengths",
      "fixed_dist_lengths",
      sd_fx_left(),
      sd_fx_fill(4),
      sd_lrows,
      sd_drows,
      frame,
    ]
  cells.push("built")
  ("tables", params, prefix)
}

///|
fn sd_fx_good() -> String {
  sd_table_good
  .replace_all(old=sd_ll, new="fixed_litlen_lengths")
  .replace_all(old=sd_dd, new="fixed_dist_lengths")
  .replace_all(old=sd_lwidth, new=sd_fx_left())
}

///|
fn sd_fx_after(ws : Array[String]) -> String {
  let kept = sd_hdr_cells(2, ws, omit=[256, 400, 512, 536, 544, 4096, 5120]) +
    [
      "pts(\{sd_fx_start(256)},\{sd_fx_left()})",
      "pts(\{sd_fx_start(544)},\{sd_fx_fill(4)})",
    ]
  let all = kept +
    ["pts(\{sd_fx_start(4096)},a)", "pts(\{sd_fx_start(5120)},b)"]
  "(gs : List[Value]) => (ms : Num) => (h : \{heap}) => ∃ a : \{bs}, ∃ b : \{bs}, " +
  "LENGTH(a) == LENGTH(\{sd_lrows}) && LENGTH(b) == LENGTH(\{sd_drows}) && " +
  "(\{sd_fx_good()} → sd_canonical(a,0,fixed_litlen_lengths,15) && sd_canonical(b,0,fixed_dist_lengths,15)) && " +
  "(\{region(all)})(gs,ms,h)"
}

///|
fn sd_fx_normalize() -> @tactics.Tactic raise {
  seq([
    @tactics.first_x_assum(t => {
      if @logic.head_name(@kernel.concl(t)) != "star" {
        raise Failure("not a region")
      }
      @tactics.mp_tac(t)
    }),
    arw(sd_stars()),
  ])
}

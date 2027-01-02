// The dictionary is the final owned region in the raw leaf's frame.
// Expose it to memory.copy only on the cold path. All scratch, header
// and destination rules keep their original region indices.

///|
fn dict_rules() -> Unit raise {
  let parts = ["u", "v0", "v1", "v2", "v3"].map(x => {
    "(" + x + " : " + hprop + ")"
  })
  let raw = @equal.beta_rule(
    at("st_memory_copy_slice", [
      "(v : List[Value])",
      "(l : List[Value])",
      as_word("dst"),
      "(xs : \{bs})",
      region(stars(parts, frame)),
      as_word("j"),
      as_word("dp"),
      "(seed : \{bs})",
      as_word("ix"),
      as_word("k"),
    ]),
  )
  // [seed,dst,src,m0,m1,ws,hdr] -> [src,dst,m0,m1,ws,hdr,seed].
  let mut perm = @logic.focus_region(2)
  for k in 1..<6 {
    let mut swap = @logic.focus_region(1)
    for _ in 0..<k {
      swap = @equal.rand_conv(swap)
    }
    perm = @equal.thenc(perm, swap)
  }
  let focus = @equal.once_depth_conv(perm)
  let rule = @equal.conv_rule(
    @equal.rand_conv(
      @equal.thenc(@equal.rator_conv(focus), @equal.rand_conv(focus)),
    ),
    raw,
  )
  @logic.record("zdict_copy", @bool.gen_all(rule))
  let n = "(n : Num)"
  def("zsplice", "zsplice(n,q) == (if n < q { n } else { q })")
  let _ = lemma(
    "zsplice_size",
    "∀ n : Num, ∀ q : Num, 0 < n && 0 < q → 0 < zsplice(n,q) && zsplice(n,q) <= n && zsplice(n,q) <= q && (zsplice(n,q) < n → zsplice(n,q) == q)",
    seq([rw([thm("zsplice")]), gen(), @class.cond_cases_tac, @int.asm_arith_tac]),
  )
  let _ = lemma(
    "zsplice_select",
    "∀ n : Num, ∀ q : Num, n < 4294967296 && q < 4294967296 → zpick(word(n),word(q),word_ult((word(n) : Word[32]),word(q))) == word(zsplice(n,q))",
    seq([
      strip(),
      rw([thm("zpick"), thm("val_ult"), thm("zsplice")]),
      val_words_tac(),
      @class.cond_cases_tac,
      arw([]),
    ]),
  )
  let _ = lemma(
    "zsplice_normal",
    "∀ n : Num, ∀ q : Num, zpick(word(n),word(q),n < q) == word(zsplice(n,q))",
    seq([
      rw([thm("zpick"), thm("zsplice")]),
      gen(),
      @class.cond_cases_tac,
      arw([]),
    ]),
  )
  let d = "(d : Num)"
  let seed = "(seed : \{bs})"
  let len = "LENGTH(\{history})"
  let count = "zsplice(\{n},\{d}-\{len})"
  let _ = lemma(
    "zsplice_history",
    "∀ n : Num, ∀ d : Num, ∀ hist : \{bs}, ∀ seed : \{bs}, LENGTH(hist) < d && d <= LENGTH(hist)+LENGTH(seed) → seed_copy(n,d,hist,seed) == copy(n-\{count},d,stored_bytes(\{count},seed,LENGTH(seed)-(d-LENGTH(hist)),hist))",
    seq([
      strip(),
      @tactics.match_mp_tac(thm("seed_copy_splice")),
      arw([thm("zsplice")]),
    ]),
  )
  let _ = lemma(
    "zseed_length",
    "∀ n : Num, ∀ d : Num, ∀ hist : \{bs}, ∀ seed : \{bs}, 1 <= d && d <= LENGTH(hist)+LENGTH(seed) → LENGTH(seed_copy(n,d,hist,seed)) == LENGTH(hist)+n",
    seq([
      strip(),
      @class.asm_cases_tac(tm("\{d} <= \{len}")),
      @tactics.first(
        @list.List([
          solve(asimp([thm("seed_copy_inside"), thm("copy_length")])),
          seq([
            get_fact("zsplice_history", [n, d, history, seed]),
            arw([thm("copy_length"), thm("stored_length"), thm("zsplice")]),
            @class.cond_cases_tac,
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
  )
}

///|
fn dict_cut() -> Fragment raise {
  let ops = token_parts(4).0
  let d = "(offset : Num)"
  let n = "(n : Num)"
  let seed = "(seed : \{bs})"
  let len = "LENGTH(\{history})"
  let q = "\{d}-\{len}"
  let k = "zsplice(\{n},\{q})"
  let index = "LENGTH(\{seed})-(\{q})"
  let hist = "stored_bytes(\{k},\{seed},\{index},\{history})"
  let fits = "\{d} <= \{len}+LENGTH(\{seed})"
  let test_ = "\{len} < \{d}"
  let valid = "\{fits} && \{test_} && \{d} <= (win : Num) && (p : Num) <= \{bit_end}"
  let rules = [thm("zmatch"), thm("match_command")] + commit_rules()
  let base = seq([
    comparisons(),
    get_fact("zword_sub", [d, len]),
    use_words(),
    val_words_tac(),
  ])
  let invalid = (cond : String) => {
    seq([
      base,
      have(cond, @int.asm_arith_tac),
      resolve_by("zmatch", rules),
      member_done(),
    ])
  }
  let header = seq([
    sub_test(capacity, len, n),
    base,
    have(valid, @int.asm_arith_tac),
    @logic.split_conjs(),
    get_fact("zseed_length", [n, d, history, seed]),
  ])
  let full = seq([
    header,
    have("!(\{len}+\{n} <= \{capacity})", @int.asm_arith_tac),
    resolve_by("zmatch", rules),
    member_done(),
  ])
  let ok = seq([
    header,
    have("\{len}+\{n} <= \{capacity}", @int.asm_arith_tac),
    get_fact("zsplice_size", [n, q]),
    get_fact("zsplice_select", [n, q]),
    get_fact("zword_sub", ["LENGTH(\{seed})", q]),
    use_words(),
    val_words_tac(),
  ])
  let side = seq([ok, asimp([thm("zbuffer_length")]), @int.asm_arith_tac])
  let write = seq([
    ok,
    both([thm("zsplice_normal")]),
    get_fact("zword_sub", [n, k]),
    use_words(),
    val_words_tac(),
    get_fact("zsplice_history", [n, d, history, seed]),
    get_fact("zstored_bulk", ["(buf : \{bs})", history, k, seed, index]),
    have(
      "\{len} <= \{len}+\{k}+(\{n}-\{k}) && \{len}+\{k} <= \{capacity} && \{len}+\{k}+(\{n}-\{k}) <= \{capacity}",
      @int.asm_arith_tac,
    ),
    @logic.split_conjs(),
    @tactics.rule_assum_tac(t => {
      let c = @kernel.concl(t)
      if @basics.is_eq(c) && @basics.aconv(@equal.lhs(c), tm("0")) {
        @equal.sym(t)
      } else {
        t
      }
    }),
    take_star(),
    arw([@equal.gsym(@words.thm("WORD_ADD"))]),
    @tactics.disch_tac,
  ])
  let done = seq([
    write,
    have("\{n}-\{k} == 0 && SUC((fuel : Num)-1) == fuel", @int.asm_arith_tac),
    @logic.split_conjs(),
    witnesses({ "hist": hist, "fuel": "(fuel : Num)-1" }),
    resolve_by("zmatch", rules + [thm("copy"), thm("stored_length")]),
    arw([thm("stored_length")]),
    @int.asm_arith_tac,
  ])
  let remainder = seq([
    write,
    have(
      "\{k} == \{q}",
      seq([
        @tactics.first_x_assum(t => @tactics.match_mp_tac(t)),
        @int.asm_arith_tac,
      ]),
    ),
    have(
      "0 < \{n}-\{k} && \{d} <= LENGTH(\{hist}) && \{d} <= LENGTH(\{hist})+LENGTH(\{seed}) && LENGTH(\{hist})+(\{n}-\{k}) <= \{capacity}",
      seq([rw([thm("stored_length")]), @int.asm_arith_tac]),
    ),
    @logic.split_conjs(),
    get_fact("seed_copy_inside", ["\{n}-\{k}", d, hist, seed]),
    witnesses({ "hist": hist, "n": "\{n}-\{k}" }),
    resolve_by("zmatch", rules),
    arw([thm("stored_length"), @equal.gsym(@words.thm("WORD_ADD"))]),
    @int.asm_arith_tac,
  ])
  let skip = seq([comparisons(), witnesses({}), arw([]), @int.asm_arith_tac])
  cut(
    "zdict_splice",
    match_ready(),
    ops[18:22].to_owned(),
    match_ready(inside=true),
    [end_block()] + outer_labels(),
    [
      invalid("!(\{fits})"),
      invalid("!(\{d} <= (win : Num))"),
      full,
      side,
      done,
      remainder,
      skip,
    ],
    rules=["zselect32", "zdict_copy"],
  )
}

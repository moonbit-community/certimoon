// Bulk operations splice a slice into the uncommitted suffix of the
// destination. History is newest first, whereas memory is in stream order.

///|
fn bulk_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let take = @wasm.thm("take")
  let drop = @wasm.thm("drop")
  let app = @equal.gsym(l("APPEND_ASSOC"))
  let _ = lemma(
    "zslice",
    "∀ ys : \{bs}, ∀ zs : \{bs}, take(LENGTH(ys),APPEND(ys,zs)) == ys && drop(LENGTH(ys),APPEND(ys,zs)) == zs",
    seq([@lists.list_induct_tac, arw([l("LENGTH"), l("APPEND"), take, drop])]),
  )
  let _ = lemma(
    "zrest_drop",
    "∀ n : Num, ∀ k : Num, ∀ buf : \{bs}, k+n <= LENGTH(buf) → drop(n,zrest(k,buf)) == zrest(k+n,buf)",
    seq([
      @nums.induct_tac,
      rw([drop, a("ADD_CLAUSES")]),
      strip(),
      have("SUC((k : Num))+(n : Num) <= \{capacity}", @int.asm_arith_tac),
      @tactics.first_assum(t => {
        @tactics.mp_tac(specialize(t, ["(SUC(k) : Num)", "(buf : \{bs})"]))
      }),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, rw([a("ADD_CLAUSES"), thm("zrest")])]),
      ),
      have(
        "∃ b : Word[8], ∃ ys : \{bs}, zrest((k : Num),(buf : \{bs})) == CONS(b,ys)",
        seq([
          @tactics.match_mp_tac(thm("nonempty_cons")),
          have("(k : Num) <= \{capacity}", @int.asm_arith_tac),
          asimp([thm("zrest_length")]),
          @int.asm_arith_tac,
        ]),
      ),
      @tactics.pop_assum(t => @tactics.strip_assume_tac(t)),
      arw([drop, l("TL")]),
    ]),
  )
  let _ = lemma(
    "zslice_head",
    "∀ xs : \{bs}, ∀ i : Num, ∀ n : Num, i < LENGTH(xs) → take(SUC(n),drop(i,xs)) == CONS(EL(i,xs),take(n,drop(SUC(i),xs)))",
    seq([
      @lists.list_induct_tac,
      @nums.induct_tac,
      arw([
        l("LENGTH"),
        a("LT"),
        a("LT_SUC"),
        l("EL"),
        l("HD"),
        l("TL"),
        a("ADD_CLAUSES"),
        take,
        drop,
        arith("1 == SUC(0)"),
      ]),
    ]),
  )
  let _ = lemma(
    "zstored_slice",
    "∀ n : Num, ∀ input : \{bs}, ∀ i : Num, ∀ hist : \{bs}, i+n <= LENGTH(input) → REVERSE(stored_bytes(n,input,i,hist)) == APPEND(REVERSE(hist),take(n,drop(i,input))) && LENGTH(stored_bytes(n,input,i,hist)) == LENGTH(hist)+n",
    seq([
      @nums.induct_tac,
      rw([thm("stored_bytes"), take, l("APPEND_NIL"), a("ADD_CLAUSES")]),
      strip(),
      have(
        "(i : Num) < LENGTH(\{source}) && i+1+(n : Num) <= LENGTH(input)",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      asimp([
        thm("zslice_head"),
        a("ADD1"),
        l("REVERSE"),
        l("LENGTH"),
        app,
        l("APPEND"),
      ]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "zrle_slice",
    "∀ n : Num, ∀ hist : \{bs}, REVERSE(copy(n,1,hist)) == APPEND(REVERSE(hist),REPLICATE(n,EL(0,hist)))",
    seq([
      @nums.induct_tac,
      arw([
        thm("copy"),
        a("SUB_REFL"),
        l("EL"),
        l("HD"),
        l("REVERSE"),
        l("REPLICATE"),
        app,
        l("APPEND"),
        l("APPEND_NIL"),
      ]),
    ]),
  )
  let h = "LENGTH(\{history})"
  let j = "(n : Num)"
  let d = "(d : Num)"
  let cnt = "(cnt : Num)"
  let start = "\{h}-\{d}"
  let rev = "REVERSE(\{history})"
  let _ = lemma(
    "zmatch_slice",
    "∀ cnt : Num, ∀ d : Num, ∀ hist : \{bs}, 1 <= d && d <= LENGTH(hist) && cnt <= d → REVERSE(copy(cnt,d,hist)) == APPEND(REVERSE(hist),take(cnt,drop(LENGTH(hist)-d,REVERSE(hist))))",
    seq([
      strip(),
      @simp.pure_once_rewrite_tac(ths([l("LIST_EQ")])),
      have(
        "\{start}+\{cnt} <= LENGTH(\{rev})",
        seq([rw([l("LENGTH_REVERSE")]), @int.asm_arith_tac]),
      ),
      asimp([
        l("LENGTH_REVERSE"),
        l("LENGTH_APPEND"),
        thm("copy_length"),
        thm("bulk_slice_length"),
      ]),
      strip(),
      rw([l("EL_APPEND"), l("LENGTH_REVERSE")]),
      @class.cond_cases_tac,
      @tactics.try_tac(solve(asimp([thm("copy_prefix")]))),
      get_fact(
        "el_take",
        ["drop(\{start},\{rev})", cnt, "\{j}-\{h}"],
        tac=seq([
          rw([thm("length_drop"), l("LENGTH_REVERSE")]),
          @int.asm_arith_tac,
        ]),
      ),
      get_fact(
        "el_drop",
        [rev, start, "\{j}-\{h}"],
        tac=seq([rw([l("LENGTH_REVERSE")]), @int.asm_arith_tac]),
      ),
      have(
        "\{h}+(\{j}-\{h}) == \{j} && \{start}+(\{j}-\{h}) == \{j}-\{d} && \{j}-\{d} < \{h}",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      @tactics.mp_tac(at("copy_forward_index", [cnt, d, history, "\{j}-\{h}"])),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, @tactics.all_tac]),
      ),
      asimp([thm("copy_prefix")]),
    ]),
  )
  prove_period()
  prove_splices()
}

///|
/// After copying one period, both of the last two periods name the
/// same bytes. Prepending the next byte shifts that invariant by one.
fn prove_period() -> Unit raise {
  let d = "(d : Num)"
  let h = "LENGTH(\{history})"
  let i = "(i : Num)"
  let n = "(n : Num)"
  let period = "(∀ i : Num, i < d → EL(i,hist) == EL(i+d,hist))"
  let vars = "∀ n : Num, ∀ d : Num, ∀ hist : \{bs}, "
  let _ = lemma(
    "zcopy_period",
    vars + "1 <= d && \{period} → copy(n,d+d,hist) == copy(n,d,hist)",
    seq([
      @nums.induct_tac,
      rw([thm("copy")]),
      strip(),
      have(
        "EL(\{d}+\{d}-1,\{history}) == EL(\{d}-1,hist)",
        seq([
          @tactics.first_x_assum(t => {
            @tactics.mp_tac(@bool.spec(tm("\{d}-1"), t))
          }),
          have("\{d}-1 < d && d-1+d == d+d-1", @int.asm_arith_tac),
          @logic.split_conjs(),
          arw([]),
          @tactics.disch_then(t => @tactics.accept_tac(@equal.sym(t))),
        ]),
      ),
      arw([]),
      @tactics.first_assum(t => @tactics.match_mp_tac(t)),
      arw([]),
      @tactics.gen_tac,
      @tactics.struct_cases_tac(@bool.spec(tm(i), @nums.thm("num_CASES"))),
      rw([
        @arith.thm("ADD_CLAUSES"),
        @lists.thm("EL"),
        @lists.thm("HD"),
        @lists.thm("TL"),
      ]),
      rw([@lists.thm("EL_CONS")]),
      strip(),
      asimp([arith("∀ i : Num, ∀ d : Num, SUC(i) < d → i < d")]),
      have("!((d : Num) == 0)", @int.asm_arith_tac),
      arw([]),
    ]),
  )
  let j = "\{d}-SUC(\{i})"
  let xs = "copy(\{d},\{d},\{history})"
  let _ = lemma(
    "zcopy_pair",
    "∀ d : Num, ∀ hist : \{bs}, ∀ i : Num, 1 <= d && d <= LENGTH(hist) && i < d → EL(i,copy(d,d,hist)) == EL(i+d,copy(d,d,hist))",
    seq([
      strip(),
      @tactics.mp_tac(at("copy_forward_index", [d, d, history, j])),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([@int.asm_arith_tac, @tactics.all_tac]),
      ),
      get_fact(
        "history_forward",
        [xs, i],
        tac=seq([rw([thm("copy_length")]), @int.asm_arith_tac]),
      ),
      get_fact(
        "history_forward",
        [xs, "\{i}+\{d}"],
        tac=seq([rw([thm("copy_length")]), @int.asm_arith_tac]),
      ),
      have(
        "\{h}+\{d}-SUC(\{i}) == \{h}+(\{j}) && \{h}+\{d}-SUC(\{i}+\{d}) == \{h}+(\{j})-\{d}",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      arw([thm("copy_length")]),
    ]),
  )
  let add = lemma(
    "zcopy_add",
    "∀ k : Num, " + vars + "copy(k+n,d,hist) == copy(n,d,copy(k,d,hist))",
    seq([@nums.induct_tac, arw([@arith.thm("ADD_CLAUSES"), thm("copy")])]),
  )
  let _ = lemma(
    "zcopy_double",
    vars +
    "1 <= d && d <= LENGTH(hist) && d <= n → copy(n-d,d+d,copy(d,d,hist)) == copy(n,d,hist)",
    seq([
      strip(),
      @tactics.mp_tac(specialize(add, [d, "\{n}-\{d}", d, history])),
      have("\{d}+(\{n}-\{d}) == n", @int.asm_arith_tac),
      arw([]),
      @tactics.disch_then(t => @tactics.subst1_tac(t)),
      @tactics.match_mp_tac(thm("zcopy_period")),
      arw([]),
      strip(),
      @tactics.match_mp_tac(thm("zcopy_pair")),
      arw([]),
    ]),
  )
}

///|
fn prove_splices() -> Unit raise {
  let xs = "zbuffer(buf,hist)"
  let h = "LENGTH(hist)"
  let pre = "take(\{h},\{xs})"
  let tail = "drop(n,drop(\{h},\{xs}))"
  let zs = "zrest(LENGTH(\{history}),(buf : \{bs}))"
  let vars = "∀ buf : \{bs}, ∀ hist : \{bs}, ∀ n : Num, "
  for
    (name, extra, guard_, data, result) in [
      (
        "zstored_bulk",
        "∀ input : \{bs}, ∀ i : Num, ",
        "i+n <= LENGTH(input) && ",
        "take(n,drop(i,input))",
        "stored_bytes(n,input,i,hist)",
      ),
      ("zrle_bulk", "", "", "REPLICATE(n,EL(0,hist))", "copy(n,1,hist)"),
      (
        "zmatch_bulk",
        "∀ d : Num, ",
        "1 <= d && d <= LENGTH(hist) && n <= d && ",
        "take(n,drop(LENGTH(hist)-d,\{pre}))",
        "copy(n,d,hist)",
      ),
    ] {
    let _ = lemma(
      name,
      vars +
      extra +
      guard_ +
      "LENGTH(hist)+n <= LENGTH(buf) → APPEND(\{pre},APPEND(\{data},\{tail})) == zbuffer(buf,\{result})",
      seq([
        strip(),
        @tactics.mp_tac(at("zslice", ["REVERSE(\{history})", zs])),
        rw([@lists.thm("LENGTH_REVERSE")]),
        strip(),
        asimp([
          thm("zbuffer"),
          thm("copy_length"),
          thm("zstored_slice"),
          thm("zmatch_slice"),
          thm("zrle_slice"),
          thm("zrest_drop"),
          @equal.gsym(@lists.thm("APPEND_ASSOC")),
        ]),
      ]),
    )
  }
  // Put the input region back in front of the updated output. Its
  // ownership, the metadata and the workspace all survive both rules.
  let fr = region("star(pts(val((src : Word[32])),\{source}),\{frame})")
  let focus = @equal.once_depth_conv(@logic.focus_region(1))
  for
    (name, rule) in [
      ("zfill", "st_memory_fill_slice"),
      ("zwithin", "st_memory_copy_within"),
    ] {
    let raw = @equal.beta_rule(
      at(rule, [
        "(v : List[Value])",
        "(l : List[Value])",
        "(dst : Word[32])",
        "(xs : \{bs})",
        fr,
        "(j : Word[32])",
        "(x : Word[32])",
        "(k : Word[32])",
      ]),
    )
    let focused = @equal.conv_rule(
      @equal.rand_conv(
        @equal.thenc(@equal.rator_conv(focus), @equal.rand_conv(focus)),
      ),
      raw,
    )
    @logic.record(name, @bool.gen_all(focused))
  }
}

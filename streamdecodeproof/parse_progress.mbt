// A malformed code may be rejected without reading any more bits.
// In that arm the depth bound follows from the reader itself, without
// requiring a successful symbol to exist.

///|
fn sd_search_depth() -> Unit raise {
  let g = word("g")
  let d = "word_add(\{g},word(1))"
  let depth = (x : String) => "val(FST(SND(SND(SND(SND(\{x}))))))"
  let call = "sd_search(n,len,input,rows,cap,u,r,w,a,g)"
  let words = ["len", "cap", "u", "r", "w", "a", "g"]
  let vars = "∀ n : Num, ∀ input : \{bs}, ∀ rows : \{bs}, " +
    words.map(name => "∀ \{name} : Word[32], ").join("")
  let pair = [@pair.thm("FST"), @pair.thm("SND")]
  let _ = lemma(
    "sd_search_depth",
    vars + "val(g)+n <= 15 → val(g) <= \{depth(call)}",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([rw([thm("sd_search")] + pair), @int.arith_tac]),
        seq([
          gen,
          @tactics.disch_tac,
          @logic.have(
            "val(\{d}) == val(\{g})+1",
            seq([
              @tactics.mp_tac(at("val_add_nowrap", [g, word("word(1)")])),
              rw([@words.thm("VAL_WORD_1")]),
              @int.asm_arith_tac,
            ]),
          ),
          rw([thm("sd_search"), thm("sd_lookup")]),
          @tactics.repeat_tac(@class.cond_cases_tac),
          rw(pair),
          @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
          goal => {
            let mut x = @kernel.rand(goal.1)
            for _ in 0..<6 {
              x = @kernel.rand(x)
            }
            let a = parts(x)
            guard @logic.head_name(x) == "sd_search" else {
              raise Failure(@logic.show(x))
            }
            let rest = @list.List([a[2], a[3], a[1]] + a[4:].to_owned())
            seq([
              @tactics.first_assum(t => @tactics.mp_tac(@bool.ispecl(rest, t))),
              @tactics.thenl(
                @tactics.ants_tac,
                @list.List([@int.asm_arith_tac, @int.asm_arith_tac]),
              ),
            ])(goal)
          },
        ]),
      ]),
    ),
  )
}

///|
fn sd_read_span() -> Unit raise {
  let c = "(c : \{bs})"
  let input = "(input : \{bs})"
  let x = "(x : \{bs})"
  let len = word("len")
  let u = word("u")
  let w = word("w")
  let r = word("r")
  let q = "(q : Num)"
  let b = "(b : Num)"
  let used = "val(\{u})"
  let end_ = "take(\{used},\{input})"
  let pre = "\{x} == take(LENGTH(x),\{input}) && val(\{len}) == LENGTH(input) && \{used} <= val(len) && LENGTH(x) <= \{used} && " +
    "\{q} <= \{b} && b+val(\{w}) == 8*(LENGTH(\{c})+\{used}) && val(w) < 8 && val(\{r}) == le_bits(APPEND(c,\{end_}),b,val(w))"
  def(
    "sd_read_span",
    "sd_read_span(\{c},\{input},\{x},\{len},\{q},\{b},\{u},\{r},\{w}) == (\{pre})",
  )
  let a = "(a : \{bs})"
  let left = "LENGTH(\{x})"
  let k = "(\{used}-\{left})"
  let bytes = "take(\{k},drop(\{left},\{input}))"
  sd_all(
    "sd_read_bytes",
    "sd_read_span(\{c},\{input},\{x},\{len},\{q},\{b},\{u},\{r},\{w}) → " +
    "(∃ a : \{bs}, APPEND(x,a) == \{end_} && LENGTH(x)+LENGTH(a) == \{used} && " +
    "APPEND(\{c},\{end_}) == APPEND(APPEND(c,x),\{a}) && b+val(w) == 8*LENGTH(APPEND(APPEND(c,x),a)) && val(r) == le_bits(APPEND(APPEND(c,x),a),b,val(w)))",
    seq([
      gen,
      @tactics.disch_then(t => {
        let data = sd_unfold("sd_read_span", t)
        let nums = data[1:4].to_owned()
        let prove = g => sd_arithmetic(nums, g)
        let size = sd_apply(
          at("bulk_slice_length", [input, left, k]),
          data,
          solve=prove,
        )
        let total = sd_apply(
          at("length_take", [input, used]),
          data,
          solve=prove,
        )
        let eq = prove(tm("\{left}+\{k} == \{used}"))
        let cut = sd_apply(
          at("sd_stored_prefix_bytes", [x, input, k]),
          data,
          solve=prove,
        )
        let join = @equal.subs(
          ths([eq]),
          @simp.pure_rewrite_rule(ths([@lists.thm("LENGTH_APPEND"), size]))(cut),
        )
        seq([
          @tactics.exists_tac(tm(bytes)),
          rw([@equal.gsym(@lists.thm("APPEND_ASSOC")), join]),
          rw([@lists.thm("LENGTH_APPEND"), total, size, data[5], data[7]]),
          @tactics.accept_tac(eq),
        ])
      }),
    ]),
  )
}

///|
fn sd_field_span() -> Unit raise {
  let s = sd_state
  let c = "(c : \{bs})"
  let x = "(x : \{bs})"
  let input = "(input : \{bs})"
  let p = "(p : Num)"
  let q = "(q : Num)"
  let u = word("u")
  let g = word("g")
  let need = word("need")
  let len = word("len")
  let regs = ["u", "r", "w", "a", "g"].map(word)
  let rule = sd_instance("sd_field_at_point", [])
  let pre = @basics.dest_imp(@kernel.concl(rule)).0
  let f = sd_fields(@kernel.assume_rule(pre))
  let reader = sd_unfold("sd_reader_input", f[0])
  let partial = sd_unfold("sd_field_prefix", f[3])
  let (cursor, results) = @bool.conj_pair(@bool.undisch(rule))
  let old = sd_unfold("sd_fcursor", @bool.conjunct1(cursor))
  let viewed = @simp.pure_rewrite_rule(ths([thm("sd_cell_val")]))
  let read = @simp.pure_once_rewrite_rule(ths([thm("sd_field_out")]))(
    @bool.conjunct1(results),
  )
  let used = @equal.subs(
    ths([f[1]]),
    @bool.mp(
      at("length_take", [input, "sd_at(\{s},0)"]),
      sd_arithmetic(
        [reader[0], reader[1]],
        tm("sd_at(\{s},0) <= LENGTH(\{input})"),
      ),
    ),
  )
  let prefix_ = @equal.sym(@equal.subs(ths([@equal.sym(used)]), f[1]))
  let claim = sd_recover(read, t => {
    let h = sd_fields(t)
    let cut = sd_unfold(
      "sd_fcursor",
      @bool.mp(at("sd_fcursor_cut", [c, input, p, need, len] + regs), h[1]),
    )
    let data = sd_unfold("sd_fcursor", h[1])
    let mode = sd_under(
      tm(
        "\{g} == \{need} || (val(g) < val(need) && \{word("w")} == word(0) && \{len} == \{u})",
      ),
      [h[3], data[1]],
      seq([
        @tactics.rule_assum_tac(
          @simp.rewrite_rule(ths([@equal.gsym(@words.thm("VAL_EQ"))])),
        ),
        rw([@equal.gsym(@words.thm("VAL_EQ"))]),
        @int.asm_arith_tac,
      ]),
    )
    let context = [
      partial[0],
      used,
      viewed(old[1]),
      viewed(old[5]),
      reader[0],
      reader[2],
      reader[3],
      data[3],
      data[5],
      h[2],
      mode,
    ]
    let progress = sd_under(
      tm("sd_at(\{s},0) <= val(\{u}) && \{q} <= \{p}+val(\{g})"),
      context,
      seq([
        @tactics.rule_assum_tac(
          @simp.rewrite_rule(ths([@equal.gsym(@words.thm("VAL_EQ"))])),
        ),
        @tactics.conv_tac(@words.word_reduce_conv),
        @tactics.rule_assum_tac(z => {
          @equal.conv_rule(@words.word_reduce_conv, z)
        }),
        @int.asm_arith_tac,
      ]),
    )
    let span = tm(
      "sd_read_span(\{c},\{input},\{x},\{len},\{q},\{p}+val(\{g}),\{u},\{word("r")},\{word("w")})",
    )
    let obs = sd_under(
      span,
      [],
      seq([
        rw([thm("sd_read_span")]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.try_tac(
          @logic.solve(
            @tactics.first(
              @list.List(
                ([prefix_, h[2], cut[7]] + data + sd_fields(progress)).map(v => {
                  @tactics.accept_tac(v)
                }),
              ),
            ),
          ),
        ),
        rw([used] + sd_fields(progress)),
      ]),
    )
    sd_pack_witnesses(regs, sd_pack([h[0], obs, cut[6], mode]))
  })
  let proof = @bool.gen_all(@bool.disch(pre, claim))
  assert_true(@kernel.hyp(proof).is_empty())
  @logic.record("sd_field_span", proof, kind="theorem")
}

///|
fn sd_symbol_extent() -> Unit raise {
  let lens = "(lens : \{sd_ns})"
  let limit = "(limit : Num)"
  let c = "(c : \{bs})"
  let input = "(input : \{bs})"
  let p = "(p : Num)"
  let len = word("len")
  let result = "(result : \{sd_search_ty})"
  let sym = "(sym : Num)"
  let last = "SND(SND(SND(SND(SND(\{result})))))"
  sd_all(
    "sd_symbol_extent",
    "sd_symbol_out(\{lens},\{limit},\{c},\{input},\{p},\{len},\{result}) && LENGTH(lens) <= 288 → " +
    "val(FST(result)) <= val(len) && (\{last} == \{sd_hshort} → \{len} == FST(result))",
    seq([
      gen,
      rw([thm("sd_symbol_out")]),
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.first_assum(t => {
        guard @logic.head_name(@kernel.concl(t)) == "sd_hcursor" else {
          return @tactics.no_tac
        }
        @tactics.assume_tac(sd_unfold("sd_hcursor", t)[2])
      }),
      @logic.subst_only("result"),
      arw([@pair.thm("FST"), @pair.thm("SND")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      rw([]),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      sd_fact("sd_val_word", [sym], @int.asm_arith_tac),
      rw([@equal.gsym(@words.thm("VAL_EQ"))]),
      @tactics.conv_tac(@words.word_reduce_conv),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_symbol_span() -> Unit raise {
  let s = sd_state
  let c = "(c : \{bs})"
  let x = "(x : \{bs})"
  let input = "(input : \{bs})"
  let p = "(p : Num)"
  let q = "(q : Num)"
  let u = word("u")
  let g = word("g")
  let len = word("len")
  let regs = ["u", "r", "w", "a", "g"].map(word)
  let rule = sd_instance("sd_symbol_at_point", [])
  let pre = @basics.dest_imp(@kernel.concl(rule)).0
  let f = sd_fields(@kernel.assume_rule(pre))
  let reader = sd_unfold("sd_reader_input", f[0])
  let partial = sd_unfold("sd_code_prefix", f[3])
  let table = sd_unfold("sd_search_table", f[5])
  let results = @bool.conjunct2(@bool.undisch(rule))
  let full = @bool.conjunct1(results)
  let read = @simp.pure_once_rewrite_rule(ths([thm("sd_symbol_out")]))(
    @bool.conjunct2(results),
  )
  let result = parts(@kernel.concl(full))[6]
  let a = parts(result)
  let depth = @bool.specl(
    @list.List([a[0], a[2], a[3], a[1]] + a[4:].to_owned()),
    thm("sd_search_depth"),
  )
  let small = sd_arithmetic([partial[3], f[2]], tm("sd_at(\{s},76) <= 15"))
  let bound = sd_apply(depth, [], solve=h => {
    sd_under(h, [small], seq([rw([thm("sd_cell_val")]), @int.asm_arith_tac]))
  })
  let extent = sd_apply(
    @kernel.inst_rule(
      @list.List([(result, tm("(result : \{sd_search_ty})"))]),
      @bool.spec_all(thm("sd_symbol_extent")),
    ),
    [full],
    solve=h => sd_arithmetic(table[3:].to_owned(), h),
  )
  let used = @equal.subs(
    ths([f[1]]),
    @bool.mp(
      at("length_take", [input, "sd_at(\{s},0)"]),
      sd_arithmetic(
        [reader[0], reader[1]],
        tm("sd_at(\{s},0) <= LENGTH(\{input})"),
      ),
    ),
  )
  let prefix_ = @equal.sym(@equal.subs(ths([@equal.sym(used)]), f[1]))
  let claim = sd_recover(read, t => {
    let h = sd_fields(t)
    let tag = @term_syntax.print_term(result)
    let shape = tm(
      "FST(\{tag}) == \{u} && FST(SND(SND(SND(SND(\{tag}))))) == \{g}",
    )
    let layout = sd_under(
      shape,
      [],
      seq([
        @tactics.strip_assume_tac(h[3]),
        arw([@pair.thm("FST"), @pair.thm("SND")]),
      ]),
    )
    let fix = @simp.pure_rewrite_rule(ths([layout, thm("sd_cell_val")]))
    let cut = sd_unfold("sd_hcursor", fix(h[0]))
    let context = [
      partial[0],
      used,
      fix(bound),
      reader[2],
      cut[4],
      h[1],
      @simp.pure_rewrite_rule(ths([f[1], @lists.thm("LENGTH_APPEND")]))(
        reader[3],
      ),
    ]
    let progress = sd_arithmetic(
      context,
      tm("sd_at(\{s},0) <= val(\{u}) && \{q} <= \{p}+val(\{g})"),
    )
    let span = tm(
      "sd_read_span(\{c},\{input},\{x},\{len},\{q},\{p}+val(\{g}),\{u},\{word("r")},\{word("w")})",
    )
    let obs = sd_under(
      span,
      [],
      seq([
        rw([thm("sd_read_span")]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.try_tac(
          @logic.solve(
            @tactics.first(
              @list.List(
                ([prefix_, h[1], reader[1], @bool.conjunct1(fix(extent))] +
                cut +
                sd_fields(progress)).map(v => @tactics.accept_tac(v)),
              ),
            ),
          ),
        ),
        rw([used] + sd_fields(progress)),
      ]),
    )
    sd_pack_witnesses(
      regs,
      sd_pack([obs, cut[5], h[2], @bool.conjunct2(fix(extent)), fix(h[3])]),
    )
  })
  let proof = @bool.gen_all(@bool.disch(pre, claim))
  assert_true(@kernel.hyp(proof).is_empty())
  @logic.record("sd_symbol_span", proof, kind="theorem")
}

///|
fn sd_span_limit() -> Unit raise {
  let c = "(c : \{bs})"
  let input = "(input : \{bs})"
  let x = "(x : \{bs})"
  let len = word("len")
  let b = "(b : Num)"
  let q = "(q : Num)"
  let u = word("u")
  let w = word("w")
  let r = word("r")
  let used = "val(\{u})"
  let end_ = "APPEND(\{c},take(\{used},\{input}))"
  let span = "sd_read_span(\{c},\{input},\{x},\{len},\{q},\{b},\{u},\{r},\{w})"
  let f = sd_unfold("sd_read_span", @kernel.assume_rule(tm(span)))
  let size = sd_apply(at("length_take", [input, used]), f, solve=g => {
    sd_arithmetic([f[1], f[2]], g)
  })
  let law = sd_under(
    tm(
      "\{b} <= 8*LENGTH(\{end_}) && val(\{w}) < 8 && val(\{r}) < EXP(2,val(w)) && \{q} <= \{b}",
    ),
    [f[4], f[5], f[6]],
    seq([
      @tactics.mp_tac(at("le_bits_bound", ["val(\{w})", end_, b])),
      rw([f[7], @lists.thm("LENGTH_APPEND"), size]),
      @int.asm_arith_tac,
    ]),
  )
  @logic.record(
    "sd_span_limit",
    @bool.gen_all(@bool.disch(tm(span), law)),
    kind="theorem",
  )
}

///|
fn sd_span_symbol_hit() -> Unit raise {
  let c = "(c : \{bs})"
  let input = "(input : \{bs})"
  let x = "(x : \{bs})"
  let len = word("len")
  let b = "(b : Num)"
  let q = "(q : Num)"
  let u = word("u")
  let w = word("w")
  let r = word("r")
  let lens = "(lens : \{sd_ns})"
  let p = "(p : Num)"
  let sym = "(sym : Num)"
  let limit = "(limit : Num)"
  let end_ = "APPEND(\{c},take(val(\{u}),\{input}))"
  let span = "sd_read_span(\{c},\{input},\{x},\{len},\{q},\{b},\{u},\{r},\{w})"
  let pre = tm(
    "\{span} && sd_code_prefix(\{sd_state},APPEND(c,x),\{p},\{q},\{lens},\{limit}) && 0 < b && " +
    "(∀ z : \{bs}, decode_symbol(APPEND(\{end_},z),p,lens,limit) == (\{sym},b))",
  )
  let f = sd_fields(@kernel.assume_rule(pre))
  let hit = @simp.pure_rewrite_rule(ths([@lists.thm("APPEND_NIL")]))(
    @bool.spec(tm("(NIL : \{bs})"), f[3]),
  )
  let bytes = sd_apply(sd_instance("sd_read_bytes", []), f)
  let more = sd_recover(bytes, h => {
    let pos = @equal.subs(ths([sd_fields(h)[2]]), hit)
    sd_apply(
      at("sd_symbol_progress", [
        sd_state,
        "APPEND(\{c},\{x})",
        "(a : \{bs})",
        p,
        lens,
        limit,
        q,
        sym,
        b,
      ]),
      f + [pos],
    )
  })
  let proof = @bool.gen_all(@bool.disch(pre, sd_pack([more, hit])))
  assert_true(@kernel.hyp(proof).is_empty())
  @logic.record("sd_span_symbol_hit", proof, kind="theorem")
}

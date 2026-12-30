// The fixed-size decode tables occupy disjoint intervals of scratch.
// Express the other three intervals as a single frame for both calls.

///|
fn sd_rows_data() -> Array[String] {
  let scratch = sd_parts32()[30]
  ["take(768,drop(3976,\{scratch}))", "take(256,drop(5000,\{scratch}))"]
}

///|
fn sd_rows_frame() -> String {
  let scratch = sd_parts32()[30]
  let p = "val(\{word("p")})"
  let mid = sd_stored_side("\{p}+4864", "drop(4744,\{scratch})", "256", "256")
  "star(pts(\{p}+120,take(3976,\{scratch})),\{mid})"
}

///|
fn sd_token_tables() -> Unit raise {
  let scratch = sd_parts32()[30]
  let p = "val(\{word("p")})"
  let rows = sd_rows_data()
  let pre = tm("LENGTH(\{scratch}) == 8072")
  let len = @kernel.assume_rule(pre)
  let rule = (a : String, x : String, i : String, k : String) => {
    let proof = sd_apply(at("bulk_focus", [a, x, i, k]), [], solve=g => {
      sd_under(g, [], seq([rw([thm("length_drop"), len]), @int.arith_tac]))
    })
    @equal.conv_rule(
      @calc_num.num_reduce_conv,
      @simp.pure_rewrite_rule(
        ths([@equal.gsym(@arith.thm("ADD_ASSOC")), thm("sd_drop_twice")]),
      )(proof),
    )
  }
  let left = rule("\{p}+120", scratch, "3976", "768")
  let right = rule("\{p}+4864", "drop(4744,\{scratch})", "256", "256")
  let target = tm(
    "LENGTH(\{rows[0]}) == 768 && LENGTH(\{rows[1]}) == 256 && pts(\{p}+120,\{scratch}) == star(pts(\{p}+4096,\{rows[0]}),star(pts(\{p}+5120,\{rows[1]}),\{sd_rows_frame()}))",
  )
  let proof = sd_under(
    target,
    [len],
    seq([
      sd_fact("bulk_slice_length", [scratch, "3976", "768"], @int.asm_arith_tac),
      sd_fact("bulk_slice_length", [scratch, "5000", "256"], @int.asm_arith_tac),
      arw(
        [
          left,
          right,
          thm("sd_drop_twice"),
          @equal.gsym(@arith.thm("ADD_ASSOC")),
        ] +
        sd_stars(),
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw(sd_stars()),
    ]),
  )
  let result = @bool.gen_all(@bool.disch(pre, proof))
  sd_closed("sd_token_tables", @kernel.concl(result), result)
}

///|
fn sd_token_table_view() -> Unit raise {
  let view = "(view : \{bs})"
  let s = sd_parts32()[30]
  let rows = sd_rows_data()
  sd_all(
    "sd_token_table_view",
    "40960 <= LENGTH(\{view}) && take(8072,drop(120,view)) == \{s} → " +
    "take(768,drop(4096,view)) == \{rows[0]} && take(256,drop(5120,view)) == \{rows[1]}",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact(
        "sd_subslice",
        [view, "120", "8072", "3976", "768"],
        @int.asm_arith_tac,
      ),
      sd_fact(
        "sd_subslice",
        [view, "120", "8072", "5000", "256"],
        @int.asm_arith_tac,
      ),
      @logic.subst_only("scratch"),
      arw([]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
    ]),
  )
}

///|
fn sd_token_new_cells() -> Array[String] {
  let cells = sd_parts32()
  for i, k in sd_tok_offsets {
    cells[k / 4] = sd_token_regs()[i]
  }
  cells
}

///|
fn sd_fast_rows_frame(p : String, scratch : String) -> String {
  let mid = sd_stored_side("\{p}+4864", "drop(4744,\{scratch})", "256", "256")
  "star(pts(\{p}+120,take(1928,\{scratch})),star(pts(\{p}+3200,take(896,drop(3080,\{scratch}))),\{mid}))"
}

///|
fn sd_token_tables_fast() -> Unit raise {
  let scratch = sd_parts32()[30]
  let llr = "(llroot1 : \{bs})"
  let ddr = "(droot1 : \{bs})"
  let p = "val(\{word("p")})"
  let rows = sd_rows_data()
  def(
    "sd_scratch_replace",
    "sd_scratch_replace(\{scratch},\{llr},\{ddr}) == " +
    "APPEND(take(1928,\{scratch}),APPEND(\{llr},APPEND(\{ddr},drop(3080,\{scratch}))))",
  )
  let rep = "sd_scratch_replace(\{scratch},\{llr},\{ddr})"
  let _ = lemma(
    "sd_scratch_replace_props",
    "∀ scratch : \{bs}, ∀ llroot1 : \{bs}, ∀ droot1 : \{bs}, " +
    "LENGTH(scratch) == 8072 && LENGTH(llroot1) == 1024 && LENGTH(droot1) == 128 → " +
    "LENGTH(\{rep}) == 8072 && take(1928,\{rep}) == take(1928,scratch) && drop(3080,\{rep}) == drop(3080,scratch)",
    seq([
      strip,
      rw([thm("sd_scratch_replace")]),
      @logic.have("LENGTH(take(1928,\{scratch})) == 1928", seq([@tactics.match_mp_tac(thm("length_take")), @int.asm_arith_tac])),
      @logic.have("LENGTH(drop(3080,\{scratch})) == 4992", seq([rw([thm("length_drop")]), @int.asm_arith_tac])),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          @logic.solve(seq([arw([@lists.thm("LENGTH_APPEND")]), @int.asm_arith_tac])),
          @logic.solve(seq([rw([@lists.thm("LIST_EQ")]), @logic.have("LENGTH(take(1928,APPEND(take(1928,\{scratch}),APPEND(\{llr},APPEND(\{ddr},drop(3080,\{scratch})))))) == 1928", seq([@tactics.match_mp_tac(thm("length_take")), arw([@lists.thm("LENGTH_APPEND")]), @int.asm_arith_tac])), arw([]), strip, sd_fact("el_take", ["APPEND(take(1928,\{scratch}),APPEND(\{llr},APPEND(\{ddr},drop(3080,\{scratch}))))", "1928", "(n : Num)"], seq([arw([@lists.thm("LENGTH_APPEND")]), @int.asm_arith_tac])), arw([@lists.thm("EL_APPEND")])])),
          @logic.solve(seq([rw([@lists.thm("LIST_EQ"), thm("length_drop")]), arw([@lists.thm("LENGTH_APPEND")]), @tactics.conv_tac(@calc_num.num_reduce_conv), strip, sd_fact("el_drop", ["APPEND(take(1928,\{scratch}),APPEND(\{llr},APPEND(\{ddr},drop(3080,\{scratch}))))", "3080", "(n : Num)"], seq([arw([@lists.thm("LENGTH_APPEND")]), @int.asm_arith_tac])), arw([@lists.thm("EL_APPEND"), @lists.thm("LENGTH_APPEND")]), @tactics.repeat_tac(seq([@class.cond_cases_tac, @tactics.try_tac(@logic.solve(@int.asm_arith_tac))])), @logic.have("3080+(n : Num)-1928-1024-128 == n", @int.asm_arith_tac), arw([])])),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_token_tables_fast",
    "∀ p : Word[32], ∀ scratch : \{bs}, LENGTH(scratch) == 8072 → " +
    "LENGTH(take(1024,drop(1928,scratch))) == 1024 && LENGTH(take(128,drop(2952,scratch))) == 128 && " +
    "LENGTH(\{rows[0]}) == 768 && LENGTH(\{rows[1]}) == 256 && " +
    "pts(\{p}+120,scratch) == star(pts(\{p}+2048,take(1024,drop(1928,scratch))),star(pts(\{p}+3072,take(128,drop(2952,scratch))),star(pts(\{p}+4096,\{rows[0]}),star(pts(\{p}+5120,\{rows[1]}),\{sd_fast_rows_frame(p, scratch)}))))",
    seq([
      strip,
      sd_fact("sd_token_tables", [word("p"), scratch], arw([])),
      sd_fact("bulk_slice_length", [scratch, "1928", "1024"], @int.asm_arith_tac),
      sd_fact("bulk_slice_length", [scratch, "2952", "128"], @int.asm_arith_tac),
      @logic.have(
        "pts(\{p}+120,take(3976,\{scratch})) == star(pts(\{p}+120,take(1928,\{scratch})),star(pts(\{p}+2048,take(1024,drop(1928,\{scratch}))),star(pts(\{p}+3072,take(128,drop(2952,\{scratch}))),pts(\{p}+3200,take(896,drop(3080,\{scratch}))))))",
        seq([
          @logic.have("LENGTH(take(3976,\{scratch})) == 3976 && LENGTH(take(1928,\{scratch})) == 1928", seq([@tactics.conj_tac, @tactics.match_mp_tac(thm("length_take")), @int.asm_arith_tac])),
          @logic.split_conjs(),
          sd_fact("bulk_slice_length", [scratch, "3080", "896"], @int.asm_arith_tac),
          @logic.have(
            "take(3976,\{scratch}) == APPEND(take(1928,\{scratch}),APPEND(take(1024,drop(1928,\{scratch})),APPEND(take(128,drop(2952,\{scratch})),take(896,drop(3080,\{scratch})))))",
            seq([
              rw([@lists.thm("LIST_EQ")]),
              arw([@lists.thm("LENGTH_APPEND")]),
              @tactics.conv_tac(@calc_num.num_reduce_conv),
              strip,
              sd_fact("el_take", [scratch, "3976", "(n : Num)"], @int.asm_arith_tac),
              arw([@lists.thm("EL_APPEND")]),
              @tactics.thenl(
                @class.cond_cases_tac,
                @list.List([
                  seq([sd_fact("el_take", [scratch, "1928", "(n : Num)"], @int.asm_arith_tac), arw([])]),
                  @tactics.thenl(
                    @class.cond_cases_tac,
                    @list.List([
                      seq([sd_fact("sd_slice_byte", [scratch, "1928", "1024", "(n : Num)-1928"], @int.asm_arith_tac), @logic.have("1928+((n : Num)-1928) == n", @int.asm_arith_tac), arw([])]),
                      @tactics.thenl(
                        @class.cond_cases_tac,
                        @list.List([
                          seq([sd_fact("sd_slice_byte", [scratch, "2952", "128", "(n : Num)-1928-1024"], @int.asm_arith_tac), @logic.have("2952+((n : Num)-1928-1024) == n", @int.asm_arith_tac), arw([])]),
                          seq([sd_fact("sd_slice_byte", [scratch, "3080", "896", "(n : Num)-1928-1024-128"], @int.asm_arith_tac), @logic.have("3080+((n : Num)-1928-1024-128) == n", @int.asm_arith_tac), arw([])]),
                        ]),
                      ),
                    ]),
                  ),
                ]),
              ),
            ]),
          ),
          @tactics.first_assum(eq_t => {
            guard @basics.is_eq(@kernel.concl(eq_t)) && @basics.aconv(@equal.lhs(@kernel.concl(eq_t)), tm("take(3976,\{scratch})")) else { return @tactics.no_tac }
            @simp.pure_once_rewrite_tac(ths([eq_t]))
          }),
          arw([thm("pts_split"), @equal.gsym(@arith.thm("ADD_ASSOC"))]),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          rw(sd_stars()),
        ]),
      ),
      arw(sd_stars()),
    ]),
  )
  let _ = lemma(
    "sd_token_tables_reassemble",
    "∀ p : Word[32], ∀ scratch : \{bs}, ∀ llroot1 : \{bs}, ∀ droot1 : \{bs}, " +
    "LENGTH(scratch) == 8072 && LENGTH(llroot1) == 1024 && LENGTH(droot1) == 128 → " +
    "pts(\{p}+120,\{rep}) == star(pts(\{p}+2048,\{llr}),star(pts(\{p}+3072,\{ddr}),star(pts(\{p}+4096,\{rows[0]}),star(pts(\{p}+5120,\{rows[1]}),\{sd_fast_rows_frame(p, scratch)}))))",
    seq([
      strip,
      sd_fact("sd_scratch_replace_props", [scratch, llr, ddr], @int.asm_arith_tac),
      sd_fact("sd_token_tables_fast", [word("p"), rep], arw([])),
      @logic.have(
        "take(1024,drop(1928,\{rep})) == \{llr} && take(128,drop(2952,\{rep})) == \{ddr}",
        seq([
          rw([thm("sd_scratch_replace")]),
          @logic.have("LENGTH(take(1928,\{scratch})) == 1928", seq([@tactics.match_mp_tac(thm("length_take")), @int.asm_arith_tac])),
          @tactics.conj_tac,
          @tactics.first(
            @list.List([
              @logic.solve(seq([rw([@lists.thm("LIST_EQ")]), @logic.have("LENGTH(take(1024,drop(1928,APPEND(take(1928,\{scratch}),APPEND(\{llr},APPEND(\{ddr},drop(3080,\{scratch}))))))) == 1024", seq([@tactics.match_mp_tac(thm("length_take")), rw([thm("length_drop"), @lists.thm("LENGTH_APPEND")]), @int.asm_arith_tac])), arw([]), strip, sd_fact("sd_slice_byte", ["APPEND(take(1928,\{scratch}),APPEND(\{llr},APPEND(\{ddr},drop(3080,\{scratch}))))", "1928", "1024", "(n : Num)"], seq([rw([@lists.thm("LENGTH_APPEND"), thm("length_drop")]), @int.asm_arith_tac])), arw([@lists.thm("EL_APPEND")]), @tactics.repeat_tac(seq([@class.cond_cases_tac, @tactics.try_tac(@logic.solve(@int.asm_arith_tac))])), @logic.have("1928+(n : Num)-1928 == n", @int.asm_arith_tac), arw([])])),
              @logic.solve(seq([rw([@lists.thm("LIST_EQ")]), @logic.have("LENGTH(take(128,drop(2952,APPEND(take(1928,\{scratch}),APPEND(\{llr},APPEND(\{ddr},drop(3080,\{scratch}))))))) == 128", seq([@tactics.match_mp_tac(thm("length_take")), rw([thm("length_drop"), @lists.thm("LENGTH_APPEND")]), @int.asm_arith_tac])), arw([]), strip, sd_fact("sd_slice_byte", ["APPEND(take(1928,\{scratch}),APPEND(\{llr},APPEND(\{ddr},drop(3080,\{scratch}))))", "2952", "128", "(n : Num)"], seq([rw([@lists.thm("LENGTH_APPEND"), thm("length_drop")]), @int.asm_arith_tac])), arw([@lists.thm("EL_APPEND")]), @tactics.repeat_tac(seq([@class.cond_cases_tac, @tactics.try_tac(@logic.solve(@int.asm_arith_tac))])), @logic.have("2952+(n : Num)-1928-1024 == n", @int.asm_arith_tac), arw([])])),
            ]),
          ),
        ]),
      ),
      @logic.have(
        "drop(3976,\{rep}) == drop(3976,scratch) && drop(5000,\{rep}) == drop(5000,scratch) && drop(4744,\{rep}) == drop(4744,scratch)",
        seq([
          @logic.have("3976 == 3080+896 && 5000 == 3080+1920 && 4744 == 3080+1664", @int.arith_tac),
          @logic.split_conjs(),
          @tactics.repeat_tac(@tactics.conj_tac),
          seq([
            @tactics.first_assum(t => {
              guard @basics.is_eq(@kernel.concl(t)) && @basics.aconv(@equal.lhs(@kernel.concl(t)), tm("drop(3080,\{rep})")) else { return @tactics.no_tac }
              arw([@equal.gsym(thm("sd_drop_twice"))])
            }),
          ]),
        ]),
      ),
      arw([]),
    ]),
  )
}

///|
fn sd_token_payload_image() -> Unit raise {
  let old = sd_bytes32(sd_phase_cells(word("r10"), sd_parts32()))
  let rc = word("rc")
  let llr = "(llroot1 : \{bs})"
  let ddr = "(droot1 : \{bs})"
  let next_cells = sd_phase_cells(
    "(if \{rc} == word(0) { \{word("r10")} } else { rc })",
    sd_token_new_cells(),
  )
  let s = sd_parts32()[30]
  let r = sd_parts32()[31]
  next_cells[30] = "sd_scratch_replace(\{s},\{llr},\{ddr})"
  let next = sd_bytes32(next_cells)
  let image = "sd_token_image(\{old},\{next},\{rc},\{sd_token_regs().join(",")})"
  sd_all(
    "sd_token_payload_image",
    "LENGTH(\{s}) == 8072 && LENGTH(\{r}) == 32768 && LENGTH(\{llr}) == 1024 && LENGTH(\{ddr}) == 128 → \{image}",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact("sd_scratch_replace_props", [s, llr, ddr], @int.asm_arith_tac),
      @logic.have(
        "sd_token_scratch_eq(\{old},\{next})",
        seq([
          rw([thm("sd_token_scratch_eq")]),
          sd_fact(
            "sd_payload_ranges",
            sd_phase_cells(word("r10"), sd_parts32())[:31].to_owned() + [sd_parts32()[32], sd_parts32()[31]],
            arw([]),
          ),
          sd_fact(
            "sd_payload_ranges",
            next_cells[:31].to_owned() + [next_cells[32], next_cells[31]],
            arw([]),
          ),
          @logic.split_conjs(),
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([
              seq([
                @tactics.mp_tac(@equal.conv_rule(@calc_num.num_reduce_conv, at("sd_subslice", [old, "120", "8072", "0", "1928"]))),
                @tactics.thenl(@tactics.ants_tac, @list.List([@int.asm_arith_tac, @tactics.disch_then(t => @tactics.assume_tac(@equal.sym(t)))])),
                @tactics.mp_tac(@equal.conv_rule(@calc_num.num_reduce_conv, at("sd_subslice", [next, "120", "8072", "0", "1928"]))),
                @tactics.thenl(@tactics.ants_tac, @list.List([@int.asm_arith_tac, @tactics.disch_then(t => @tactics.assume_tac(@equal.sym(t)))])),
                arw([@wasm.thm("drop")]),
              ]),
              seq([
                @tactics.mp_tac(@equal.conv_rule(@calc_num.num_reduce_conv, at("sd_subslice", [old, "120", "8072", "3080", "4992"]))),
                @tactics.thenl(@tactics.ants_tac, @list.List([@int.asm_arith_tac, @tactics.disch_then(t => @tactics.assume_tac(@equal.sym(t)))])),
                @tactics.mp_tac(@equal.conv_rule(@calc_num.num_reduce_conv, at("sd_subslice", [next, "120", "8072", "3080", "4992"]))),
                @tactics.thenl(@tactics.ants_tac, @list.List([@int.asm_arith_tac, @tactics.disch_then(t => @tactics.assume_tac(@equal.sym(t)))])),
                arw([]),
              ]),
            ]),
          ),
        ]),
      ),
      @class.asm_cases_tac(tm("\{rc} == word(0)")),
      @simp.asm_simp_tac(
        ths([
          thm("sd_token_image"),
          thm("sd_payload_cells"),
          thm("sd_payload_ranges"),
          thm("sd_payload_ring"),
        ]),
      ),
    ]),
  )
}

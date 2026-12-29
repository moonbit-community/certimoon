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
fn sd_token_payload_image() -> Unit raise {
  let old = sd_bytes32(sd_phase_cells(word("r10"), sd_parts32()))
  let rc = word("rc")
  let next = sd_bytes32(
    sd_phase_cells(
      "(if \{rc} == word(0) { \{word("r10")} } else { rc })",
      sd_token_new_cells(),
    ),
  )
  let s = sd_parts32()[30]
  let r = sd_parts32()[31]
  let image = "sd_token_image(\{old},\{next},\{rc},\{sd_token_regs().join(",")})"
  sd_all(
    "sd_token_payload_image",
    "LENGTH(\{s}) == 8072 && LENGTH(\{r}) == 32768 → \{image}",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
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

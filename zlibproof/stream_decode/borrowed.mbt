// Bulk memory instructions check even zero-length spans. A nonempty
// payload witnesses its own upper bound. For an empty payload the
// preceding length word still witnesses the one-past-the-end address.

///|
fn sd_borrowed_ranges() -> Unit raise {
  let p = word("p")
  let xs = sd_xs
  let m = "(m : (Limit_t,\{bs}))"
  let rest = "(r : \{@logic.hprop})"
  let a = "val(word_sub(\{p},word(4)))"
  let data = "pts(val(\{p}),\{xs})"
  let length = "serialise_i32(word(LENGTH(\{xs})))"
  let pair = "star(\{data},star(pts(\{a},\{length}),\{rest}),heap_of(\{m}))"
  let four = @words.word_reduce_conv(tm("val(\{word("word(4)")})"))
  let _ = lemma(
    "sd_borrowed_inside",
    "∀ p : Word[32], ∀ xs : \{bs}, ∀ r : \{@logic.hprop}, ∀ m : (Limit_t,\{bs}), " +
    "4 <= val(p) && \{pair} → val(p)+LENGTH(xs) <= mem_length(m)",
    seq([
      strip,
      @tactics.thenl(
        @class.asm_cases_tac(tm("0 < LENGTH(\{xs})")),
        @list.List([
          seq([
            @tactics.mp_tac(
              at("bulk_inside", [
                "val(\{p})",
                xs,
                "star(pts(\{a},\{length}),\{rest})",
                m,
              ]),
            ),
            arw([]),
          ]),
          seq([
            sd_fact("val_sub_nowrap", [p, word("word(4)")], arw([four])),
            @tactics.mp_tac(
              at("bulk_inside", [a, length, "star(\{data},\{rest})", m]),
            ),
            @tactics.thenl(
              @tactics.ants_tac,
              @list.List([
                seq([@tactics.undisch_tac(tm(pair)), rw(sd_stars())]),
                seq([
                  arw([four, thm("serialise_i32_length")]),
                  @int.asm_arith_tac,
                ]),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  let given = sd_borrowed.map(x => "4 <= val(\{x.0})").join(" && ")
  let spans = sd_borrowed
    .map(x => "val(\{x.0})+LENGTH(\{x.1}) <= mem_length(m)")
    .join(" && ")
  let parts = sd_control_data(sd_state)
  let rules = sd_stars() +
    [
      @equal.gsym(thm("region_whole")),
      thm("region_cons"),
      @pair.thm("FST"),
      @pair.thm("SND"),
    ]
  let _ = lemma(
    "sd_borrowed_ranges",
    "∀ m : (Limit_t,\{bs}), ∀ outside : \{heap}, ∀ rest : \{regions}, " +
    sd_borrowed.map(x => "∀ \{x.0} : Word[32], ").join("") +
    sd_buf_vars +
    "\{given} && region_image(\{sd_buffers("state","dst0")},outside,m) → \{spans}",
    seq([
      rw(rules),
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.thenl(
        @tactics.repeat_tac(@tactics.conj_tac),
        @list.List(
          sd_borrowed.mapi((k, _) => {
            let others = parts[:2 * k].to_owned() + parts[2 * k + 2:].to_owned()
            let frame = "region_cells(\{sd_cells(others)},(x : \{heap}) => x == (outside : \{heap}))"
            seq([
              @tactics.match_mp_tac(thm("sd_borrowed_inside")),
              @tactics.exists_tac(tm(frame)),
              arw(rules),
            ])
          }),
        ),
      ),
    ]),
    kind="theorem",
  )
}

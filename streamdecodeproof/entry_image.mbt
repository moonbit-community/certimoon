// The initialization witness controls the dictionary choice. A resumed
// call retains the old dictionary independently of the new ABI arguments.

///|
fn StartPath::initial_bytes(path : StartPath) -> String {
  let zeroed = sd_cleared(sd_state)
  let before = if path == Seeded {
    sd_dict_written().replace_all(old=sd_xs, new=zeroed)
  } else {
    zeroed
  }
  "sd_write(\{before},20,\{word("eof")})"
}

///|
fn sd_entry_images() -> Unit raise {
  let s = sd_state
  let seed = "(seed : \{bs})"
  let v = "(v : StreamDecState)"
  let eof = word("eof")
  let tail = "(tail : \{bs})"
  let ys = sd_bulk_ys
  let live = "sd_live(sd_rep,\{s},\{seed},\{v})"
  let old = word("word(sd_at(\{s},12))")
  let has = word("has")
  let abi = "sd_at(state,12) == 1 → seed == (if \{has} == word(0) { NIL } else { \{ys} })"
  let vars = "∀ state : \{bs}, ∀ seed : \{bs}, ∀ v : StreamDecState, ∀ ys : \{bs}, ∀ has : Word[32], ∀ eof : Word[32], "
  let guard_ = @equal.gsym(@words.thm("VAL_EQ"))
  let one = @words.word_reduce_conv(tm("val(\{word("word(1)")})"))
  let gate = "wasm_bool(\{old} == word(1)) == word(0)"
  let _ = lemma(
    "sd_resume_gate",
    "∀ state : \{bs}, (\{gate}) == !(sd_at(state,12) == 1)",
    seq([rw([thm("wasm_bool_zero")]), rw([guard_, thm("sd_cell_val"), one])]),
  )
  for path in [Existing, Empty, Seeded] {
    let phase = if path == Existing { old } else { word("word(2)") }
    let view = "sd_write(\{path.initial_bytes()},12,\{phase})"
    let test_ = path.guard_().replace_all(old=word("rphase"), new=old)
    let absent = "(NIL : \{bs})"
    let dict = if path == Empty { absent } else { ys }
    let proof = if path == Existing {
      seq([
        @tactics.try_tac(
          @logic.solve(
            seq([
              @tactics.mp_tac(at("sd_initial_valid", [tail])),
              strip,
              @tactics.undisch_tac(tm("!(sd_at(\{s},12) == 1)")),
              arw([thm("sd_initial_cells")]),
            ]),
          ),
        ),
        @tactics.match_mp_tac(at("sd_started_resume", [s, v, eof])),
        arw([]),
      ])
    } else {
      seq([
        @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
        @tactics.undisch_tac(
          tm(
            "sd_at(\{s},12) == 1 → \{seed} == (if \{has} == word(0) { NIL } else { \{ys} })",
          ),
        ),
        arw([thm("sd_initial_cells")]),
        @tactics.disch_tac,
        @tactics.mp_tac(at("sd_started_fresh", [tail, dict, eof])),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            arw([]),
            seq([
              if path == Empty {
                rw([thm("sd_absent_dictionary")])
              } else {
                @simp.asm_simp_tac(ths([thm("sd_dictionary_phase")]))
              },
              arw([]),
            ]),
          ]),
        ),
      ])
    }
    let _ = lemma(
      "sd_started_" + path.name() + "_image",
      vars +
      "\{live} && val(eof) <= 1 && LENGTH(ys) < 2147483648 && (\{abi}) && (\{test_}) → sd_started(state,v,\{view},eof)",
      seq([
        rw([thm("sd_live"), thm("sd_resume_gate")]),
        gen,
        @tactics.disch_tac,
        @logic.split_conjs(),
        proof,
      ]),
      kind="theorem",
    )
  }
}

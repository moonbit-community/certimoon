// The phase lives in a local until report stores it at offset 12.
// At a loop boundary we observe the image with this local overlaid.
// Only the copied suffix of the dictionary constrains ring contents.

///|
fn sd_restart_rules() -> Unit raise {
  let l = @lists.thm
  let s = "(state : \{bs})"
  let seed = "(seed : \{bs})"
  let n = "ring_len(LENGTH(\{seed}))"
  let view = "∀ i : Num, i < \{n} → EL(8192+i,\{s}) == EL(LENGTH(seed)-\{n}+i,seed)"
  let vars = "∀ state : \{bs}, ∀ seed : \{bs}, "
  let slots = "sd_at(state,56) == \{n} && sd_at(state,60) == ring_start(seed) && (\{view})"
  let _ = lemma(
    "sd_seed_history",
    vars + "\{slots} → sd_history(state,seed,NIL)",
    seq([
      gen,
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      @logic.have(
        "ring_load_dict(sd_ring(\{s}),\{seed}) == sd_ring(state)",
        seq([
          rw([@class.thm("FUN_EQ_THM"), thm("ring_load_dict"), thm("sd_ring")]),
          gen,
          @class.cond_cases_tac,
          @simp.asm_simp_tac(ths([])),
        ]),
      ),
      @tactics.mp_tac(at("ring_dictionary", ["sd_ring(\{s})", seed])),
      arw([thm("sd_history"), l("REVERSE"), l("APPEND"), l("LENGTH_REVERSE")]),
    ]),
    kind="theorem",
  )
  let fields = [40, 48, 52, 64, 68, 76, 104]
  let ready = fields.map(i => "sd_at(state,\{i}) == 0").join(" && ")
  let nil = "(NIL : \{bs})"
  let _ = lemma(
    "sd_residual_start",
    vars +
    "sd_at(state,12) == 2 && \{ready} && \{slots} → sd_residual(state,dec_start_win(seed,sd_at(state,44)),seed,NIL,NIL)",
    seq([
      gen,
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      sd_fact(
        "sd_seed_history",
        [s, seed],
        seq([arw([]), @tactics.first_assum(t => @tactics.accept_tac(t))]),
      ),
      arw([thm("sd_residual")]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([
              sd_witness(["0", nil, nil, "Header"]),
              arw([thm("sd_boundary_start"), l("APPEND")]),
              rw([thm("sd_command")]),
              @tactics.disj1_tac,
              arw([
                thm("sd_header_prefix"),
                thm("sd_field_prefix"),
                thm("dec_start_win"),
                thm("dec_bits"),
                thm("le_bits"),
                l("LENGTH"),
              ]),
              @tactics.conv_tac(@calc_num.num_reduce_conv),
              rw([]),
            ]),
          ),
          seq([
            arw(
              [
                "dec_exact", "dec_start_win", "dec_width", "dec_hold", "dec_bits",
                "dec_credit", "le_bits",
              ].map(thm) +
              [l("LENGTH")],
            ),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            rw([]),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  let k = "(i : Num)"
  let a = "(a : Num)"
  let x = word("x")
  let _ = lemma(
    "sd_write_byte",
    "∀ state : \{bs}, ∀ a : Num, ∀ x : Word[32], ∀ i : Num, " +
    "a+4 <= LENGTH(state) && i < LENGTH(state) && (i < a || a+4 <= i) → EL(i,sd_write(state,a,x)) == EL(i,state)",
    seq([
      gen,
      rw([thm("sd_write")]),
      @tactics.disch_tac,
      @tactics.match_mp_tac(
        at("sd_patch_other", [s, a, "4", "serialise_i32(\{x})", k]),
      ),
      rw([thm("serialise_i32_length")]),
      @tactics.first_assum(t => @tactics.accept_tac(t)),
    ]),
  )
  let _ = lemma(
    "sd_write_same",
    "∀ state : \{bs}, ∀ a : Num, a+4 <= LENGTH(state) → sd_write(state,a,word(sd_at(state,a))) == state",
    seq([
      rw([thm("sd_write")]),
      strip,
      @simp.asm_simp_tac(ths([thm("sd_at_word"), thm("bulk_join")])),
    ]),
  )
  let _ = lemma(
    "sd_seed_length",
    "∀ seed : \{bs}, \{n} <= LENGTH(seed) && \{n} <= 32768 && ring_start(seed) < 32768 && LENGTH(seed)-\{n}+\{n} == LENGTH(seed)",
    seq([
      rw([thm("ring_len"), thm("ring_start")]),
      gen,
      @class.cond_cases_tac,
      @int.asm_arith_tac,
    ]),
  )
  let prefix = "(tail : \{bs})"
  let src = "drop(LENGTH(\{seed})-\{n},seed)"
  let scratch = "APPEND(take(7936,\{prefix}),APPEND(\{src},drop(\{n},drop(7936,tail))))"
  def("sd_seed_scratch", "sd_seed_scratch(\{prefix},\{seed}) == \{scratch}")
  let _ = lemma(
    "sd_seed_scratch_view",
    "∀ tail : \{bs}, ∀ seed : \{bs}, 40704 <= LENGTH(tail) → " +
    "LENGTH(sd_seed_scratch(tail,seed)) == LENGTH(tail) && (∀ i : Num, i < \{n} → EL(7936+i,sd_seed_scratch(tail,seed)) == EL(LENGTH(seed)-\{n}+i,seed))",
    seq([
      strip,
      @tactics.mp_tac(at("sd_seed_length", [seed])),
      strip,
      @logic.have(
        "7936 <= LENGTH(\{prefix}) && LENGTH(\{src}) == \{n}",
        seq([rw([thm("length_drop")]), @int.asm_arith_tac]),
      ),
      @logic.split_conjs(),
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([
              rw([thm("sd_seed_scratch")]),
              @tactics.match_mp_tac(
                at("sd_patch_length", [prefix, "7936", n, src]),
              ),
              arw([]),
              @int.asm_arith_tac,
            ]),
          ),
          seq([
            @logic.have(
              "!(7936+\{k} < 7936) && 7936+i-7936 == i && LENGTH(\{seed})-\{n}+i < LENGTH(seed)",
              @int.asm_arith_tac,
            ),
            @logic.split_conjs(),
            @simp.asm_simp_tac(
              ths([
                thm("sd_seed_scratch"),
                l("EL_APPEND"),
                thm("length_take"),
                thm("el_drop"),
              ]),
            ),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

///|
/// Put a known sequence of header stores into the residual's byte view.
/// Each read uses either the precise last write or a disjoint-load proof.
fn sd_seed_store_rules() -> Unit raise {
  let seed = "(seed : \{bs})"
  let tail = "(tail : \{bs})"
  let n = "ring_len(LENGTH(\{seed}))"
  let pos = "ring_start(\{seed})"
  let init = "APPEND(sd_initial,\{tail})"
  let writes = [
    (56, word("word(\{n})")),
    (60, word("word(\{pos})")),
    (20, word("eof")),
    (12, word("word(2)")),
  ]
  let mut value = init
  let facts : Array[@tactics.Tactic] = []
  let ring : Array[@tactics.Tactic] = []
  let i = "(i : Num)"
  let cells = [0, 4, 12, 20, 40, 44, 48, 52, 56, 60, 64, 68, 76, 104]
  for j, (a, x) in writes {
    let args = [value, a.to_string(), x]
    facts.push(sd_fact("sd_write_view", args, @int.asm_arith_tac))
    for cell in cells {
      if !writes[j:].to_owned().iter().any(w => w.0 == cell) {
        facts.push(
          sd_fact(
            "sd_write_other32",
            args + [cell.to_string()],
            @int.asm_arith_tac,
          ),
        )
      }
    }
    ring.push(
      sd_fact("sd_write_byte", args + ["8192+\{i}"], @int.asm_arith_tac),
    )
    value = "sd_write(\{value},\{a},\{x})"
  }
  let base = "sd_seed_view(\{tail},\{seed},\{word("eof")})"
  def("sd_seed_view", "\{base} == \{value}")
  let obs = "sd_at(\{base},0) == 0 && sd_at(\{base},4) == 0 && sd_at(\{base},20) == val(eof) && LENGTH(\{base}) == 256+LENGTH(tail)"
  let vars = "∀ tail : \{bs}, ∀ seed : \{bs}, ∀ eof : Word[32], "
  let ring_eq = "∀ i : Num, i < \{n} → EL(7936+i,\{tail}) == EL(LENGTH(seed)-\{n}+i,seed)"
  let _ = lemma(
    "sd_seed_view_ready",
    vars +
    "40704 <= LENGTH(tail) && (\{ring_eq}) → \{obs} && sd_residual(\{base},dec_start(seed),seed,NIL,NIL)",
    seq([
      gen,
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      @tactics.mp_tac(at("sd_seed_length", [seed])),
      strip,
      sd_fact("sd_val_word", [n], @int.asm_arith_tac),
      sd_fact("sd_val_word", [pos], @int.asm_arith_tac),
      @logic.have(
        "LENGTH(\{init}) == 256+LENGTH(tail)",
        rw([@lists.thm("LENGTH_APPEND"), thm("sd_initial_length")]),
      ),
      seq(facts),
      arw([thm("sd_seed_view"), thm("sd_initial_cells")]),
      rw([@equal.gsym(thm("sd_dec_start_32768"))]),
      @logic.have(
        "sd_at(\{value},44) == 32768",
        arw([thm("sd_initial_cells")]),
      ),
      @tactics.first_assum(u => @tactics.subst1_tac(@equal.gsym(u))),
      @tactics.match_mp_tac(thm("sd_residual_start")),
      arw([
        thm("sd_initial_cells"),
        @words.word_reduce_conv(tm("val(\{word("word(2)")} )")),
      ]),
      strip,
      seq(ring),
      arw([
        @lists.thm("EL_APPEND"),
        thm("sd_initial_length"),
        arith("∀ i : Num, !(8192+i < 256) && 8192+i-256 == 7936+i"),
      ]),
      @tactics.first_assum(t => @tactics.match_mp_tac(t)),
      arw([]),
    ]),
    kind="theorem",
  )
  let scratch = "sd_seed_scratch(\{tail},\{seed})"
  let fresh = "sd_seed_view(\{scratch},\{seed},\{word("eof")})"
  let _ = lemma(
    "sd_seeded_start",
    vars +
    "40704 <= LENGTH(tail) → " +
    "sd_at(\{fresh},0) == 0 && sd_at(\{fresh},4) == 0 && sd_at(\{fresh},20) == val(eof) && LENGTH(\{fresh}) == LENGTH(APPEND(sd_initial,tail)) && sd_residual(\{fresh},dec_start(seed),seed,NIL,NIL)",
    seq([
      gen,
      @tactics.disch_tac,
      sd_fact("sd_seed_scratch_view", [tail, seed], arw([])),
      @tactics.mp_tac(at("sd_seed_view_ready", [scratch, seed, word("eof")])),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([arw([]), @tactics.first_assum(t => @tactics.accept_tac(t))]),
          arw([thm("sd_initial_length"), @lists.thm("LENGTH_APPEND")]),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

///|
fn sd_empty_seed() -> Unit raise {
  let tail = "(tail : \{bs})"
  let init = "APPEND(sd_initial,\{tail})"
  let eof = word("eof")
  let writes = [0, 4, 56, 60].map(a => {
    let _ = lemma(
      "sd_start_zero_\{a}",
      "∀ tail : \{bs}, sd_write(\{init},\{a},word(0)) == \{init}",
      seq([
        gen,
        @tactics.mp_tac(at("sd_write_same", [init, a.to_string()])),
        rw([
          thm("sd_initial_cells"),
          thm("sd_initial_length"),
          @lists.thm("LENGTH_APPEND"),
        ]),
        @tactics.thenl(@tactics.ants_tac, @list.List([@int.arith_tac, rw([])])),
      ]),
    )
    thm("sd_start_zero_\{a}")
  })
  let calc = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let _ = lemma(
    "sd_absent_dictionary",
    "∀ tail : \{bs}, ∀ eof : Word[32], sd_seed_view(sd_seed_scratch(\{tail},NIL),NIL,\{eof}) == " +
    "sd_write(sd_write(\{sd_cleared(init)},20,eof),12,word(2))",
    seq([
      rw([
        thm("sd_seed_view"),
        thm("sd_seed_scratch"),
        thm("ring_len"),
        thm("ring_start"),
        @lists.thm("LENGTH"),
      ]),
      calc,
      rw([]),
      calc,
      rw(writes + [@wasm.thm("drop"), @lists.thm("APPEND"), thm("bulk_join")]),
    ]),
    kind="theorem",
  )
  let seed = "(seed : \{bs})"
  let n = "ring_len(LENGTH(\{seed}))"
  let mask = @equal.conv_rule(
    @calc_num.num_reduce_conv,
    at("val_low_mask", [word("word(\{n})"), "15"]),
  )
  let _ = lemma(
    "sd_seed_mask",
    "∀ seed : \{bs}, word_and(\{word("word(\{n})")},word(32767)) == word(ring_start(seed))",
    seq([
      gen,
      @tactics.mp_tac(at("sd_seed_length", [seed])),
      strip,
      sd_fact("sd_val_word", [n], @int.asm_arith_tac),
      sd_fact("sd_val_word", ["ring_start(\{seed})"], @int.asm_arith_tac),
      @tactics.mp_tac(mask),
      arw([@equal.gsym(@words.thm("VAL_EQ"))]),
      rw([thm("ring_len"), thm("ring_start")]),
      @class.cond_cases_tac,
      @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
      calc,
      rw([]),
    ]),
    kind="theorem",
  )
}

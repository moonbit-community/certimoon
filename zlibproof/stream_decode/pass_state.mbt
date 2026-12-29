// Expose the 30 little-endian cells once, so a pass can borrow any
// subset of them. The scratch area, ring and allocation suffix remain
// distinct slices of the original payload.

///|
fn sd_words32() -> Array[String] {
  Array::makei(30, i => word("c\{4*i}"))
}

///|
fn sd_parts32() -> Array[String] {
  sd_words32() + ["scratch", "ring", "tail"].map(v => "(\{v} : \{bs})")
}

///|
fn sd_bytes32(args : Array[String]) -> String {
  "sd_payload(\{args.join(",")})"
}

///|
fn sd_pack_bytes(args : Array[String]) -> String {
  args[:args.length() - 1]
  .to_owned()
  .rev_fold(init=args[args.length() - 1], (t, h) => "APPEND(\{h},\{t})")
}

///|
fn sd_payload_def() -> Unit raise {
  let args = sd_parts32()
  let pieces = sd_words32().map(w => "serialise_i32(\{w})") +
    args[30:].to_owned()
  def("sd_payload", sd_bytes32(args) + " == " + sd_pack_bytes(pieces))
}

///|
fn sd_payload_unpack() -> Unit raise {
  let args = sd_parts32()
  let names = args.map(a => tm(a))
  let xs = sd_xs
  let lens = [8072, 32768]
  let req = "40960 <= LENGTH(\{xs})"
  let data = "LENGTH(\{args[30]}) == 8072 && LENGTH(\{args[31]}) == 32768 && \{xs} == \{sd_bytes32(args)}"
  let goal = @bool.mk_forall(
    tm(xs),
    @bool.mk_imp(tm(req), @bool.list_mk_exists(@list.List(names), tm(data))),
  )
  let cells = Array::makei(30, i => word("word(sd_at(\{xs},\{4*i}))"))
  let witnesses = cells +
    [
      "take(8072,drop(120,\{xs}))",
      "take(32768,drop(8192,\{xs}))",
      "drop(40960,\{xs})",
    ]
  let steps = Array::makei(30, i => {
    sd_fact("sd_at_word", [xs, (4 * i).to_string()], @int.asm_arith_tac)
  })
  let cuts = Array::makei(30, i => (4 * i, 4)) +
    [(120, lens[0]), (8192, lens[1])]
  let joins = cuts.map(pair => {
    let (start, width) = pair
    let join = at("bulk_join", ["drop(\{start},\{xs})", width.to_string()])
    @equal.conv_rule(
      @calc_num.num_reduce_conv,
      @simp.pure_rewrite_rule(ths([thm("sd_drop_twice")]))(join),
    )
  })
  let _ = @logic.lemma_term(
    "sd_payload_unpack",
    goal,
    seq([
      gen,
      @tactics.disch_tac,
      sd_witness(witnesses),
      seq(steps),
      sd_fact("bulk_slice_length", [xs, "120", "8072"], @int.asm_arith_tac),
      sd_fact("bulk_slice_length", [xs, "8192", "32768"], @int.asm_arith_tac),
      arw([thm("sd_payload")] + joins),
      rw([@wasm.thm("drop")]),
    ]),
  )
}

///|
fn sd_cell_shift() -> Unit raise {
  let a = word("a")
  let xs = sd_xs
  let pair = "APPEND(serialise_i32(\{a}),\{xs})"
  let i = "(i : Num)"
  let _ = lemma(
    "sd_after_word",
    "∀ a : Word[32], ∀ xs : \{bs}, ∀ i : Num, sd_at(\{pair},4+\{i}) == sd_at(xs,i)",
    seq([
      gen,
      rw([
        thm("sd_at_octets"),
        thm("zbyte"),
        @lists.thm("EL_APPEND"),
        thm("serialise_i32_length"),
      ]),
      @tactics.repeat_tac(
        seq([
          @class.cond_cases_tac,
          @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
        ]),
      ),
      rw([
        @equal.gsym(@arith.thm("ADD_ASSOC")),
        arith("∀ k : Num, 4+k-4 == k"),
      ]),
    ]),
  )
}

///|
fn sd_payload_cells() -> Unit raise {
  let args = sd_parts32()
  let cells = sd_words32()
  let image = sd_bytes32(args)
  let head = @simp.rewrite_rule(
    ths([@lists.thm("LENGTH"), @lists.thm("APPEND")]),
  )(at("sd_at_pack", ["(NIL : \{bs})", sd_xs, word("a")]))
  let rules = Array::makei(29, i => {
    @equal.conv_rule(
      @calc_num.num_reduce_conv,
      at("sd_after_word", [word("a"), sd_xs, (4 * i).to_string()]),
    )
  })
  let post = cells
    .mapi((i, v) => "sd_at(\{image},\{4*i}) == val(\{v})")
    .join(" && ")
  let _ = @logic.lemma_term(
    "sd_payload_cells",
    @bool.list_mk_forall(@list.List(args.map(tm)), tm(post)),
    rw([thm("sd_payload"), head] + rules),
  )
}

///|
fn sd_payload_phase() -> Unit raise {
  let args = sd_parts32()
  let replaced = args.copy()
  replaced[3] = word("ph")
  let pre = sd_pack_bytes(
    sd_words32()[:3].to_owned().map(w => "serialise_i32(\{w})"),
  )
  let slice = (data : String) => {
    @equal.conv_rule(
      @calc_num.num_reduce_conv,
      @simp.rewrite_rule(
        ths([@lists.thm("LENGTH_APPEND"), thm("serialise_i32_length")]),
      )(at("store_slice", [data, sd_xs])),
    )
  }
  let prefix = slice(pre)
  let field = slice("serialise_i32(\{word("c12")})")
  let stmt = tm(
    "sd_write(\{sd_bytes32(args)},12,\{word("ph")}) == \{sd_bytes32(replaced)}",
  )
  let _ = @logic.lemma_term(
    "sd_payload_phase",
    @bool.list_mk_forall(@kernel.frees(stmt), stmt),
    seq([
      rw([
        thm("sd_payload"),
        thm("sd_write"),
        @equal.gsym(@lists.thm("APPEND_ASSOC")),
        @simp.rewrite_rule(ths([@equal.gsym(@lists.thm("APPEND_ASSOC"))]))(
          prefix,
        ),
        field,
      ]),
    ]),
  )
}

///|
fn sd_all(name : String, goal : String, proof : @tactics.Tactic) -> Unit raise {
  let t = tm(goal)
  let _ = @logic.lemma_term(
    name,
    @bool.list_mk_forall(@kernel.frees(t), t),
    proof,
  )
}

///|
fn sd_payload_ranges() -> Unit raise {
  let args = sd_parts32()
  let image = sd_bytes32(args)
  let scratch = args[30]
  let ring = args[31]
  let tail = args[32]
  let req = "LENGTH(\{scratch}) == 8072 && LENGTH(\{ring}) == 32768"
  let front = sd_pack_bytes(sd_words32().map(w => "serialise_i32(\{w})"))
  let fields = ["sd_payload", "serialise_i32_length"].map(thm) +
    [@lists.thm("LENGTH_APPEND"), @equal.gsym(@lists.thm("APPEND_ASSOC"))]
  let cut = "take(8072,drop(120,\{image}))"
  let window = "take(32768,drop(8192,\{image}))"
  sd_all(
    "sd_payload_ranges",
    "\{req} → LENGTH(\{image}) == 40960+LENGTH(\{tail}) && drop(40960,\{image}) == \{tail} && \{cut} == \{scratch} && \{window} == \{ring}",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.mp_tac(
        at("store_slice", ["APPEND(\{front},APPEND(\{scratch},\{ring}))", tail]),
      ),
      @tactics.mp_tac(
        at("store_slice", [
          "APPEND(\{front},\{scratch})",
          "APPEND(\{ring},\{tail})",
        ]),
      ),
      @tactics.mp_tac(
        at("store_slice", [front, "APPEND(\{scratch},APPEND(\{ring},\{tail}))"]),
      ),
      @tactics.mp_tac(at("store_slice", [scratch, "APPEND(\{ring},\{tail})"])),
      @tactics.mp_tac(at("store_slice", [ring, tail])),
      arw(fields),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      strip,
      arw([]),
      @int.arith_tac,
    ]),
  )
}

///|
fn sd_payload_heap() -> Unit raise {
  let parts_ = sd_parts32()
  let base = "(addr : Num)"
  let image = sd_bytes32(parts_)
  let cells = sd_words32().mapi((i, w) => {
      "pts(\{base}+\{4*i},serialise_i32(\{w}))"
    }) +
    [120, 8192, 40960].mapi((i, k) => "pts(\{base}+\{k},\{parts_[30+i]})")
  let separated = cells[:32]
    .to_owned()
    .rev_fold(init=cells[32], (t, h) => "star(\{h},\{t})")
  sd_all(
    "sd_payload_heap",
    "LENGTH(\{parts_[30]}) == 8072 && LENGTH(\{parts_[31]}) == 32768 → pts(\{base},\{image}) == \{separated}",
    seq([
      strip,
      arw([
        thm("sd_payload"),
        thm("pts_split"),
        thm("serialise_i32_length"),
        @equal.gsym(@arith.thm("ADD_ASSOC")),
        @arith.thm("ADD_CLAUSES"),
      ]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
}

///|
fn sd_window_tracks() -> Unit raise {
  let xs = sd_xs
  let p = "(p : Num)"
  let h = "(h : \{bs})"
  let j = "(j : Num)"
  let slot = "ring_slot(\{p},\{j})"
  let _ = lemma(
    "sd_window_tracks",
    "∀ xs : \{bs}, ∀ ring : \{bs}, ∀ p : Num, ∀ h : \{bs}, 40960 <= LENGTH(xs) && take(32768,drop(8192,xs)) == ring → " +
    "(ring_tracks(sd_ring(xs),p,h) == ring_tracks(sd_slots(ring),p,h))",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @logic.subst_only("ring"),
      rw([thm("ring_tracks"), thm("sd_ring"), thm("sd_slots")]),
      @class.asm_cases_tac(tm("\{p} < 32768")),
      arw([]),
      @logic.have(
        "∀ j : Num, j < LENGTH(\{h}) && j < 32768 → EL(\{slot},take(32768,drop(8192,\{xs}))) == EL(8192+\{slot},xs)",
        seq([
          strip,
          sd_fact("ring_slot_range", [p, j], arw([])),
          @tactics.match_mp_tac(thm("sd_slice_byte")),
          @int.asm_arith_tac,
        ]),
      ),
      @meson.asm_meson_tac(ths([])),
    ]),
  )
}

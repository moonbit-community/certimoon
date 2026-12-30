// Focus the caller's slice even at the one-past-end address, which
// wraps to zero only for an empty slice.

///|
fn sd_parse_sides() -> String {
  sd_stored_side(
    "val(\{word("src")})",
    "(input : \{bs})",
    "val(\{word("i")})",
    "val(\{word("n")})",
  )
}

///|
fn sd_parse_slice() -> Unit raise {
  let a = "val(\{word("src")})"
  let i = "val(\{word("i")})"
  let n = "val(\{word("n")})"
  let input = "(input : \{bs})"
  let chunk = "(chunk : \{bs})"
  let here = "val(word_add(\{word("src")},\{word("i")}))"
  sd_all(
    "sd_parse_slice",
    "\{a}+LENGTH(\{input}) <= 4294967296 && \{i}+\{n} <= LENGTH(input) && \{chunk} == take(\{n},drop(\{i},input)) → " +
    "\{here}+LENGTH(chunk) <= 4294967296 && pts(\{a},input) == star(pts(\{here},chunk),\{sd_parse_sides()})",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @logic.subst_only("chunk"),
      sd_fact("bulk_slice_length", [input, i, n], arw([])),
      sd_fact("bulk_focus", [a, input, i, n], arw([])),
      @class.asm_cases_tac(tm("\{a}+\{i} < 4294967296")),
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([
              sd_fact(
                "val_add_nowrap",
                [word("src"), word("i")],
                @int.asm_arith_tac,
              ),
              arw([]),
              @int.asm_arith_tac,
            ]),
          ),
          seq([
            @logic.have("\{n} == 0", @int.asm_arith_tac),
            arw([@wasm.thm("take"), thm("pts_nil"), @lists.thm("LENGTH")]),
            @tactics.mp_tac(
              @bool.ispec(
                tm("word_add(\{word("src")},\{word("i")})"),
                @words.thm("VAL_BOUND"),
              ),
            ),
            rw([@words.thm("DIMINDEX_32")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.arith_tac,
          ]),
        ]),
      ),
    ]),
  )
}

///|
fn sd_parse_addresses() -> Unit raise {
  let p = word("p")
  let offsets = [
    256, 400, 432, 448, 464, 480, 496, 512, 528, 544, 560, 576, 640, 960, 1024, 1536,
    2048, 3072, 4096, 5120,
  ]
  let _ = lemma(
    "sd_parse_addresses",
    "∀ p : Word[32], val(p)+40960 <= 4294967296 → " +
    offsets.map(i => "val(word_add(p,word(\{i}))) == val(p)+\{i}").join(" && "),
    seq([
      gen,
      @tactics.disch_tac,
      @tactics.thenl(
        @tactics.repeat_tac(@tactics.conj_tac),
        @list.List(
          offsets.map(i => {
            let w = word("word(\{i})")
            seq([
              @tactics.mp_tac(at("val_add_nowrap", [p, w])),
              rw([@words.word_reduce_conv(tm("val(\{w})"))]),
              @int.asm_arith_tac,
            ])
          }),
        ),
      ),
    ]),
  )
}

///|
fn sd_payload_ring() -> Unit raise {
  let args = sd_parts32()
  let front = sd_pack_bytes(
    sd_words32().map(w => "serialise_i32(\{w})") + [args[30]],
  )
  let ring = args[31]
  let tail = args[32]
  let rule = @tactics.prove(
    tm(
      "∀ f : \{bs}, ∀ b : \{bs}, LENGTH(f) == 8192 → sd_ring(APPEND(f,b)) == ((i : Num) => EL(i,b))",
    ),
    seq([
      gen,
      @tactics.disch_tac,
      rw([@class.thm("FUN_EQ_THM")]),
      gen,
      arw([
        thm("sd_ring"),
        @lists.thm("EL_APPEND"),
        arith("∀ i : Num, !(8192+i < 8192) && 8192+i-8192 == i"),
      ]),
    ]),
  )
  sd_all(
    "sd_payload_ring",
    "LENGTH(\{args[30]}) == 8072 → sd_ring(\{sd_bytes32(args)}) == ((i : Num) => EL(i,APPEND(\{ring},\{tail})))",
    seq([
      gen,
      @tactics.disch_tac,
      @tactics.mp_tac(
        @bool.specl(
          @list.List([tm(front), tm("APPEND(\{ring},\{tail})")]),
          rule,
        ),
      ),
      arw([
        thm("sd_payload"),
        @equal.gsym(@lists.thm("APPEND_ASSOC")),
        @lists.thm("LENGTH_APPEND"),
        thm("serialise_i32_length"),
      ]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
}

///|
fn prove_tlsf_initialize_math() -> Unit raise {
  let w = w32
  let gen = @tactics.repeat_tac(@tactics.gen_tac)
  let rw = (xs : Array[@kernel.Thm]) => @simp.rewrite_tac(ths(xs))
  let arw = (xs : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(ths(xs))
  let strip = @tactics.disch_then(th => @tactics.strip_assume_tac(th))
  let mask = @equal.conv_rule(
    @words.word_reduce_conv,
    @equal.conv_rule(
      @calc_num.num_reduce_conv,
      inst(@words.thm("VAL_WORD_AND_NOT_MASK_WORD"), [
        "word_add((d : \{w}),word(15))",
        "4",
      ]),
    ),
  )
  let _ = lemma(
    "tlsf_initialize_base_value",
    "∀ d : \{w}, val(d) <= 4294965088 → val(tlsf_base(d)) == 16*DIV(val(d)+15,16)",
    () => {
      seq([
        gen,
        @tactics.disch_tac,
        free_have(
          "val(word_add((d : \{w}),word(15))) == val(d)+15",
          seq([@tactics.match_mp_tac(thm("val_add_small")), @int.asm_arith_tac]),
        ),
        arw([thm("tlsf_base"), mask]),
      ])
    },
  )
  let base = "val(tlsf_base((d : \{w})))"
  let _ = lemma(
    "tlsf_initialize_base_bounds",
    "∀ d : \{w}, val(d) <= 4294965088 → val(d) <= \{base} && \{base} <= 4294965088 && MOD(\{base},16) == 0 && MOD(\{base},8) == 0",
    () => {
      seq([
        gen,
        @tactics.disch_tac,
        @tactics.mp_tac(inst(thm("tlsf_initialize_base_value"), ["(d : \{w})"])),
        arw([]),
        @tactics.disch_tac,
        free_have(
          "DIV(val((d : \{w}))+15,16) <= 268435318",
          seq([
            @tactics.mp_tac(
              inst(@arith.thm("DIV_MONO"), [
                "val((d : \{w}))+15",
                "4294965088+15",
                "16",
              ]),
            ),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.asm_arith_tac,
          ]),
        ),
        free_have(
          "val((d : \{w})) <= \{base} && \{base} <= 4294965088",
          seq([
            @tactics.mp_tac(
              inst(@arith.thm("DIVISION"), ["val((d : \{w}))+15", "16"]),
            ),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.asm_arith_tac,
          ]),
        ),
        free_have("MOD(\{base},16) == 0", arw([@arith.thm("MOD_MULT")])),
        free_have(
          "MOD(\{base},8) == 0",
          seq([
            @tactics.mp_tac(
              inst(@arith.thm("MOD_MOD_EXP_MIN"), [base, "2", "4", "3"]),
            ),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            arw([]),
            @int.asm_arith_tac,
          ]),
        ),
        arw([]),
      ])
    },
  )
  let pages = "tlsf_initialize_pages((d : \{w}))"
  let _ = lemma(
    "tlsf_initialize_page_bounds",
    "∀ d : \{w}, val(d) <= 4294965088 → 1 <= \{pages} && \{pages} <= 65536 && \{base}+2208 <= \{pages}*65536 && \{pages}*65536 < \{base}+67744",
    () => {
      seq([
        gen,
        @tactics.disch_tac,
        @tactics.mp_tac(
          inst(thm("tlsf_initialize_base_bounds"), ["(d : \{w})"]),
        ),
        arw([]),
        strip,
        @tactics.mp_tac(inst(@arith.thm("DIVISION"), [base, "65536"])),
        @tactics.mp_tac(
          inst(@arith.thm("DIVISION"), ["MOD(\{base},65536)+67743", "65536"]),
        ),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        strip,
        rw([thm("tlsf_initialize_pages")]),
        @int.asm_arith_tac,
      ])
    },
  )
  let m = "tlsf_initialize_origin((d : \{w}))"
  let _ = lemma(
    "tlsf_initialize_origin_value",
    "∀ d : \{w}, val(d) <= 4294965088 → val(\{m}) == tlsf_origin(d) && !(\{m} == word(0)) && MOD(val(\{m}),8) == 0",
    () => {
      seq([
        gen,
        @tactics.disch_tac,
        @tactics.mp_tac(
          inst(thm("tlsf_initialize_base_bounds"), ["(d : \{w})"]),
        ),
        arw([]),
        strip,
        free_have(
          "val(\{m}) == \{base}+2176",
          seq([
            rw([thm("tlsf_initialize_origin")]),
            @tactics.match_mp_tac(thm("val_add_small")),
            @int.asm_arith_tac,
          ]),
        ),
        @tactics.mp_tac(inst(@arith.thm("MOD_ADD_MOD"), [base, "2176", "8"])),
        arw([
          thm("tlsf_origin"),
          @equal.gsym(@words.thm("VAL_EQ")),
          @words.thm("VAL_WORD_0"),
        ]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        arw([]),
        @int.asm_arith_tac,
      ])
    },
  )
  let shr16 = @tactics.prove(
    tm("∀ x : \{w}, val(word_jushr(x,word(16))) == DIV(val(x),65536)"),
    seq([
      gen,
      rw([
        @words.thm("word_jushr"),
        @words.thm("VAL_WORD_USHR"),
        @words.thm("VAL_WORD"),
        @words.thm("DIMINDEX_32"),
      ]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
    ]),
  )
  let low = "word_and(tlsf_base((d : \{w})),word(65535))"
  let mask16 = @equal.conv_rule(
    @words.word_reduce_conv,
    @equal.conv_rule(
      @calc_num.num_reduce_conv,
      inst(@words.thm("VAL_WORD_AND_MASK_WORD"), ["tlsf_base((d : \{w}))", "16"]),
    ),
  )
  let _ = lemma(
    "tlsf_initialize_required_value",
    "∀ d : \{w}, val(d) <= 4294965088 → val(tlsf_initialize_required(d)) == tlsf_initialize_pages(d)",
    () => {
      seq([
        gen,
        @tactics.disch_tac,
        have("val(\{low}) == MOD(\{base},65536)", @tactics.accept_tac(mask16)),
        have(
          "MOD(\{base},65536) < 65536",
          seq([
            @tactics.mp_tac(inst(@arith.thm("DIVISION"), [base, "65536"])),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @meson.meson_tac(ths([])),
          ]),
        ),
        have(
          "val(word_add(\{low},word(67743))) == MOD(\{base},65536)+67743",
          seq([
            @tactics.mp_tac(inst(thm("val_add_small"), [low, "67743"])),
            arw([]),
            @int.asm_arith_tac,
          ]),
        ),
        @tactics.mp_tac(
          inst(thm("tlsf_initialize_page_bounds"), ["(d : \{w})"]),
        ),
        arw([thm("tlsf_initialize_pages")]),
        strip,
        rw([thm("tlsf_initialize_required")]),
        @simp.once_rewrite_tac(ths([@words.thm("VAL_WORD_ADD")])),
        arw([@words.thm("DIMINDEX_32"), shr16]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        arw([thm("tlsf_initialize_pages")]),
        @tactics.match_mp_tac(@arith.thm("MOD_LT")),
        @int.asm_arith_tac,
      ])
    },
  )
}

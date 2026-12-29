// The low bit is BFINAL. The upper two bits select, in order, stored,
// fixed, dynamic and reserved blocks.

///|
fn sd_tag_bits() -> Unit raise {
  let c = "(c : \{bs})"
  let p = "(p : Num)"
  let a = word("a")
  let tag = "le_bits(\{c},\{p}+1,2)"
  let bit = "stream_bit(\{c},\{p})"
  let _ = lemma(
    "sd_tag_bits",
    "∀ c : \{bs}, ∀ p : Num, ∀ a : Word[32], val(a) == le_bits(c,p,3) → " +
    "val(word_and(a,word(1))) == \{bit} && \{bit} <= 1 && \{tag} < 4 && val(a) == \{bit}+2*\{tag}",
    seq([
      gen,
      @tactics.disch_tac,
      @tactics.mp_tac(at("sd_low_bit", [c, p, a, word("word(3)")])),
      @tactics.mp_tac(at("stream_bit_bound", [c, p])),
      @tactics.mp_tac(at("le_bits_bound", ["2", c, "\{p}+1"])),
      @tactics.mp_tac(at("store_read_split", ["1", c, p, "2"])),
      @tactics.conv_tac(@words.word_reduce_conv),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      arw([
        arith("1 == SUC(0)"),
        thm("le_bits"),
        @arith.thm("ADD_CLAUSES"),
        @arith.thm("MULT_CLAUSES"),
      ]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_tag_commands() -> Unit raise {
  let c = "(c : \{bs})"
  let p = "(p : Num)"
  let z = "(z : \{bs})"
  let input = "APPEND(\{c},\{z})"
  for k in [1, 3] {
    let phase = "Tokens(stream_bit(\{c},\{p}) == 1,fixed_litlen_lengths,fixed_dist_lengths)"
    let rhs = if k == 1 {
      "(false,ZState(\{p}+3,REVERSE((out : \{bs})),\{phase}))"
    } else {
      "bad_command"
    }
    sd_all(
      "sd_tag_command_\{k}",
      "\{p}+3 <= 8*LENGTH(\{c}) && le_bits(c,p+1,2) == \{k} → (∀ z : \{bs}, \{sd_header_cmd(input)} == \{rhs})",
      seq([
        gen,
        @tactics.disch_tac,
        @logic.split_conjs(),
        gen,
        sd_fact("dec_prefix_bit", [c, z, p], @int.asm_arith_tac),
        sd_fact("dec_prefix_bits", ["2", c, z, "\{p}+1"], @int.asm_arith_tac),
        @logic.have(
          "in_bits(\{input},\{p},3)",
          seq([
            rw([thm("in_bits"), @lists.thm("LENGTH_APPEND")]),
            @int.asm_arith_tac,
          ]),
        ),
        arw(sd_header_start() + [thm("block_command")]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        rw([]),
      ]),
    )
  }
}

///|
fn sd_align_span() -> Unit raise {
  let p = "(p : Num)"
  let b = "\{p}+3"
  let end_ = "align_byte(\{b})"
  let c = "(base : \{bs})"
  let input = "(chunk : \{bs})"
  let x = "(x : \{bs})"
  let q = "(q : Num)"
  let u = word("u")
  let r = word("r")
  let w = word("w")
  let n = word("n")
  let total = "LENGTH(\{c})+val(\{u})"
  let pre = "sd_read_span(\{c},\{input},\{x},\{n},\{q},\{b},\{u},\{r},\{w})"
  let stmt = "sd_read_span(\{c},\{input},\{x},\{n},\{q},\{end_},\{u},word(0),word(0))"
  sd_all(
    "sd_align_span",
    "\{pre} → \{stmt} && \{b} <= \{end_} && \{end_} <= 8*LENGTH(\{sd_token_slice()})",
    seq([
      gen,
      rw([thm("sd_read_span")]),
      @tactics.disch_tac,
      @logic.split_conjs(),
      @logic.have("val(\{u}) <= LENGTH(\{input})", @int.asm_arith_tac),
      @tactics.mp_tac(at("align_byte_bounds", [b])),
      @tactics.disch_tac,
      @logic.have(
        "\{end_} == 8*(\{total})",
        seq([
          @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("align_byte")]))),
          rw([thm("align_byte")]),
          @class.asm_cases_tac(tm("DIV(\{b}+7,8) < \{total}")),
          @class.asm_cases_tac(tm("\{total} < DIV(\{b}+7,8)")),
          @int.asm_arith_tac,
        ]),
      ),
      @simp.asm_simp_tac(
        ths([
          thm("length_take"),
          @lists.thm("LENGTH_APPEND"),
          @words.thm("VAL_WORD_0"),
          thm("le_bits"),
        ]),
      ),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(
        @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
      ),
      @int.asm_arith_tac,
    ]),
  )
}

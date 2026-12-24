// Decode HLIT, HDIST and HCLEN from the single 14-bit field. The
// signed shifts in the helper agree with division on this interval.

///|
fn sd_count_shift() -> Unit raise {
  let x = word("x")
  let k = "(k : Num)"
  let y = "(y : Num)"
  let shift = "word_jshr(\{x},word(\{k}))"
  let _ = lemma(
    "sd_count_shift",
    "∀ x : Word[32], ∀ k : Num, ∀ y : Num, val(x) < 2147483648 && k < 32 && DIV(val(x),EXP(2,k)) == y && y < 2147483648 → val(\{shift}) == y",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact("sd_token_small", [x], arw([])),
      sd_fact("sd_val_word", [k], @int.asm_arith_tac),
      sd_fact("sd_val_word", [y], @int.asm_arith_tac),
      sd_fact("sd_ival_word", [y], arw([])),
      @logic.have(
        "\{shift} == word(\{y})",
        seq([
          rw([
            @equal.gsym(@words.thm("IVAL_EQ")),
            @words.thm("word_jshr"),
            @words.thm("IVAL_WORD_ISHR"),
            @words.thm("DIMINDEX_32"),
          ]),
          @simp.asm_simp_tac(
            ths([
              @arith.thm("MOD_LT"),
              @int.thm("INT_OF_NUM_POW"),
              @int.thm("INT_OF_NUM_DIV"),
            ]),
          ),
        ]),
      ),
      arw([]),
    ]),
  )
}

///|
fn sd_count_words() -> Array[String] {
  let a = word("a")
  let fields = [
    "word_and(\{a},word(31))",
    "word_and(word_jshr(\{a},word(5)),word(31))",
    "word_jshr(\{a},word(10))",
  ]
  fields.mapi((i, v) => word("word_add(\{v},word(\{[257,1,4][i]}))"))
}

///|
fn sd_counts_values() -> Unit raise {
  let c = "(c : \{bs})"
  let p = "(p : Num)"
  let a = word("a")
  let cut = (p_ : String, m : String, n : String) => {
    let rule = at("sd_le_cut", [c, p_, m, n])
    sd_fields(sd_apply(rule, [], solve=g => sd_arithmetic([], g)))
  }
  let pre = tm("val(\{a}) == le_bits(\{c},\{p},14)")
  let given = @kernel.assume_rule(pre)
  let limit = (n : String, q : String) => {
    @equal.conv_rule(@calc_num.num_reduce_conv, at("le_bits_bound", [n, c, q]))
  }
  let sizes = [
    limit("14", p),
    limit("5", p),
    limit("9", p + "+5"),
    limit("5", p + "+5"),
    limit("4", p + "+10"),
  ]
  let digits = cut(p, "14", "5") + cut(p, "14", "10") + cut(p + "+5", "9", "5")
  let vals = [
    a,
    word("word_jshr(\{a},word(5))"),
    word("word_jshr(\{a},word(10))"),
  ]
  let masks = vals[:2]
    .to_owned()
    .map(v => {
      @equal.conv_rule(@calc_num.num_reduce_conv, at("val_low_mask", [v, "5"]))
    })
  let split = ["5", "10"].mapi((i, n) => {
    let next = "le_bits(\{c},\{p}+\{n},\{if i == 0 {9} else {4}})"
    sd_apply(at("sd_count_shift", [a, n, next]), sizes, solve=g => {
      sd_under(
        g,
        sizes,
        seq([
          rw([given] + digits),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          @int.asm_arith_tac,
        ]),
      )
    })
  })
  let words = sd_count_words()
  let values = [
    "257+le_bits(\{c},\{p},5)",
    "1+le_bits(\{c},\{p}+5,5)",
    "4+le_bits(\{c},\{p}+10,4)",
  ]
  let goals = words.mapi((i, v) => {
    let args = parts(@kernel.rand(tm("val(\{v})")))
    let law = @bool.specl(@list.List(args), thm("val_add_nowrap"))
    let rules = [given] +
      digits +
      split +
      digits.map(t => @equal.conv_rule(@calc_num.num_reduce_conv, t))
    let tac = seq([
      rw(masks + rules),
      @tactics.conv_tac(@words.word_reduce_conv),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw(rules),
      @int.asm_arith_tac,
    ])
    let add = sd_apply(law, [], solve=g => sd_under(g, sizes, tac))
    sd_under(tm("val(\{v}) == \{values[i]}"), sizes, seq([rw([add]), tac]))
  })
  let all = sd_pack(goals + sizes)
  let result = @bool.gen_all(@bool.disch(pre, all))
  sd_closed("sd_counts_values", @kernel.concl(result), result)
}

///|
fn sd_cl_clear() -> String {
  "REPLICATE(19,(word(0) : Word[8]))"
}

///|
fn sd_counts_bad_command() -> Unit raise {
  let c = "(c : \{bs})"
  let p = "(p : Num)"
  let z = "(z : \{bs})"
  let input = "APPEND(\{c},\{z})"
  sd_all(
    "sd_counts_bad_command",
    "le_bits(\{c},\{p}+1,2) == 2 && p+3+14 <= 8*LENGTH(c) && 286 < 257+le_bits(c,p+3,5) → " +
    "(∀ z : \{bs}, \{sd_header_cmd(input)} == bad_command)",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      gen,
      sd_fact("dec_prefix_bits", ["2", c, z, "\{p}+1"], @int.asm_arith_tac),
      sd_fact("sd_counts_prefix", [c, z, "\{p}+3"], @int.asm_arith_tac),
      arw(
        sd_header_start() +
        ["block_command", "dynamic_header", "expand_trees", "dynamic_command"].map(
          thm,
        ),
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
      @tactics.repeat_tac(@class.cond_cases_tac),
      rw([@pair.thm("FST")]),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_cl_cleared() -> Unit raise {
  let next = "(next : \{bs})"
  let c = "(c : \{bs})"
  let p = "(p : Num)"
  let tree = "cl_lengths(\{c},\{p},0)"
  let _ = lemma(
    "sd_cl_cleared",
    "∀ next : \{bs}, ∀ c : \{bs}, ∀ p : Num, 40960 <= LENGTH(next) && take(19,drop(576,next)) == \{sd_cl_clear()} → sd_widths(next,576,cl_lengths(c,p,0))",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.mp_tac(at("sd_cl_lengths_limit", [c, p, "0"])),
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact("sd_width_slice", [next, "576", "19", tree], @int.asm_arith_tac),
      @tactics.first_x_assum(t => {
        guard @logic.eq_of(@kernel.concl(t), "sd_widths") else {
          return @tactics.no_tac
        }
        rw([@equal.sym(t)])
      }),
      arw([thm("sd_widths"), thm("zbyte"), @arith.thm("ADD_CLAUSES")]),
      strip,
      @simp.asm_simp_tac(
        ths([thm("sd_el_fill"), thm("cl_lengths"), @lists.thm("EL_LIST_OF_SEQ")]),
      ),
      rw([thm("cl_order"), thm("cl_width"), @words.thm("VAL_WORD_0")]),
    ]),
  )
}

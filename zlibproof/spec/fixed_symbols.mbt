///|
fn fixed_symbols() -> Unit raise {
  lift_fixed_width()
  lift_fixed_code()
  def_q(
    "fixed_litlen",
    q("fixed_litlen(s) == reverse_bits(fixed_width(s), fixed_code(s))"),
  )
  def_q("fixed_dist", q("fixed_dist(s) == reverse_bits(5, s)"))
  for
    (name, enc, short, stmt) in [
      (
        "fixed_litlen_inverse_9",
        "fixed_litlen",
        true,
        q(
          (
            #|∀ input : List[Word[8]], ∀ p : Num, ∀ s : Num,
            #|  s < 288 && in_bits(input, p, fixed_width(s)) &&
            #|    le_bits(input, p, fixed_width(s)) == fixed_litlen(s) →
            #|  decode_symbol(input, p, fixed_litlen_lengths, 9) == (s, p + fixed_width(s))
          ),
        ),
      ),
      (
        "fixed_litlen_inverse_15",
        "fixed_litlen",
        false,
        q(
          (
            #|∀ input : List[Word[8]], ∀ p : Num, ∀ s : Num,
            #|  s < 288 && in_bits(input, p, fixed_width(s)) &&
            #|    le_bits(input, p, fixed_width(s)) == fixed_litlen(s) →
            #|  decode_symbol(input, p, fixed_litlen_lengths, 15) == (s, p + fixed_width(s))
          ),
        ),
      ),
      (
        "fixed_dist_inverse_5",
        "fixed_dist",
        true,
        q(
          (
            #|∀ input : List[Word[8]], ∀ p : Num, ∀ s : Num,
            #|  s < 30 && in_bits(input, p, 5) && le_bits(input, p, 5) == fixed_dist(s) →
            #|  decode_symbol(input, p, fixed_dist_lengths, 5) == (s, p + 5)
          ),
        ),
      ),
      (
        "fixed_dist_inverse_15",
        "fixed_dist",
        false,
        q(
          (
            #|∀ input : List[Word[8]], ∀ p : Num, ∀ s : Num,
            #|  s < 30 && in_bits(input, p, 5) && le_bits(input, p, 5) == fixed_dist(s) →
            #|  decode_symbol(input, p, fixed_dist_lengths, 15) == (s, p + 5)
          ),
        ),
      ),
    ] {
    let dist = enc == "fixed_dist"
    let path = (
      w : Int32,
      c : @quote.Quote,
      code : @quote.Quote,
      rank : @quote.Quote,
    ) => {
      let (slots, sym, depth, rest) = match w {
        5 =>
          (
            thm("fixed_slots_5"),
            thm("fixed_symbol_5"),
            q("4"),
            if short {
              q("0")
            } else {
              q("10")
            },
          )
        7 =>
          (
            thm("fixed_slots_7"),
            thm("fixed_symbol_7"),
            q("6"),
            if short {
              q("2")
            } else {
              q("8")
            },
          )
        8 =>
          (
            thm("fixed_slots_8"),
            thm("fixed_symbol_8"),
            q("7"),
            if short {
              q("1")
            } else {
              q("7")
            },
          )
        _ =>
          (
            thm("fixed_slots_9"),
            thm("fixed_symbol_9"),
            q("8"),
            if short {
              q("0")
            } else {
              q("6")
            },
          )
      }
      let rule = @quote.with_inst(
        thm("canonical_code_inverse"),
        [
          depth,
          q("input"),
          q("p"),
          if dist {
            q("fixed_dist_lengths")
          } else {
            q("fixed_litlen_lengths")
          },
          rest,
          c,
        ],
        t => @tactics.mp_tac(@equal.conv_rule(@calc_num.num_reduce_conv, t)),
      )
      let first = [slots, thm(enc), thm("fixed_code"), thm("fixed_width")]
      let specialize_code = if dist {
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm(enc)])))
      } else {
        seq([
          have_q(code, arw(first)),
          @tactics.pop_assum(t => {
            seq([
              @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm(enc), t]))),
              rw([t]),
            ])
          }),
        ])
      }
      seq([
        specialize_code,
        rule,
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            seq([arw(first), gz_split([]), @int.asm_arith_tac]),
            seq([
              @tactics.disch_then(t => rw([t, slots])),
              have_q(rank, seq([rw([slots]), @int.asm_arith_tac])),
              @tactics.rule_assum_tac(@simp.rewrite_rule(ths([slots]))),
              store_simp([sym, thm("fixed_width"), @pair.thm("PAIR_EQ")]),
              gz_split([]),
              @int.asm_arith_tac,
            ]),
          ]),
        ),
      ])
    }
    let lit = if dist {
      path(
        5,
        q("s"),
        q("true"),
        q("(s) - first(fixed_dist_lengths, 5) < count(fixed_dist_lengths, 5)"),
      )
    } else {
      @tactics.thenl(
        cases_q(q("s < 144")),
        @list.List([
          path(
            8,
            q("s + 48"),
            q("fixed_width(s) == 8 && fixed_code(s) == (s + 48)"),
            q(
              "(s + 48) - first(fixed_litlen_lengths, 8) < count(fixed_litlen_lengths, 8)",
            ),
          ),
          @tactics.thenl(
            cases_q(q("s < 256")),
            @list.List([
              path(
                9,
                q("s + 256"),
                q("fixed_width(s) == 9 && fixed_code(s) == (s + 256)"),
                q(
                  "(s + 256) - first(fixed_litlen_lengths, 9) < count(fixed_litlen_lengths, 9)",
                ),
              ),
              @tactics.thenl(
                cases_q(q("s < 280")),
                @list.List([
                  path(
                    7,
                    q("s - 256"),
                    q("fixed_width(s) == 7 && fixed_code(s) == (s - 256)"),
                    q(
                      "(s - 256) - first(fixed_litlen_lengths, 7) < count(fixed_litlen_lengths, 7)",
                    ),
                  ),
                  path(
                    8,
                    q("s - 88"),
                    q("fixed_width(s) == 8 && fixed_code(s) == (s - 88)"),
                    q(
                      "(s - 88) - first(fixed_litlen_lengths, 8) < count(fixed_litlen_lengths, 8)",
                    ),
                  ),
                ]),
              ),
            ]),
          ),
        ]),
      )
    }
    let _ = lemma_q(name, stmt, seq([gz_strip, lit]), kind="theorem")
  }
}

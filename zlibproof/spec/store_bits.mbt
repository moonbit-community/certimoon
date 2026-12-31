// Relate byte cursors to the LSB-first bit reader. Unroll only one
// byte, using the quotient/remainder equation at each bit position.

///|
fn store_bit_rules() -> Unit raise {
  let div = @arith.thm("DIV_MULT_ADD")
  let mod = @arith.thm("MOD_MULT_ADD")
  let add = @arith.thm("ADD_CLAUSES")
  let eight = arith_q(q("!(8 == 0)"))
  let _ = lemma_q(
    "store_byte_bound",
    q("∀ input : List[Word[8]], ∀ i : Num, zbyte(input, i) < 256"),
    rw([thm("zbyte"), thm("val_byte_bound")]),
  )
  let _ = lemma_q(
    "store_bit",
    q("∀ x : Num, MOD(x, 2) + 2 * DIV(x, 2) == x"),
    seq([
      gz_gen,
      rw([@arith.thm("ADD_SYM"), @arith.thm("DIVISION_SIMP")]),
      mp_at(@bool.conjunct2(@arith.thm("DIVISION_SIMP")), [q("x"), q("2")]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma_q(
    "store_div8",
    q(
      (
        #|∀ i : Num,
        #|  DIV(8 * i, 8) == i && MOD(8 * i, 8) == 0 && DIV(8 * i + 7, 8) == i &&
        #|    align_byte(8 * i + 3) == 8 * (i + 1)
      ),
    ),
    seq([
      gz_gen,
      rw([
        thm("align_byte"),
        arith_q(q("∀ i : Num, 8 * i + 3 + 7 == 8 * i + 10")),
      ]),
      store_simp([
        div,
        mod,
        @arith.thm("DIV_MULT"),
        @arith.thm("MOD_MULT"),
        eight,
      ]),
      store_calc,
      rw([add]),
    ]),
  )
  let _ = lemma_q(
    "store_last",
    q(
      (
        #|∀ input : List[Word[8]], ∀ i : Num,
        #|  stream_bit(input, 8 * i) == MOD(zbyte(input, i), 2)
      ),
    ),
    seq([
      rw([thm("stream_bit"), thm("store_div8"), thm("zbyte")]),
      store_calc,
      rw([@arith.thm("DIV_1")]),
    ]),
  )
  let rws = [thm("le_bits"), thm("store_last"), add]
  for
    (read, succ, bit) in [
      (
        q(
          (
            #|∀ input : List[Word[8]], ∀ i : Num,
            #|  le_bits(input, i, 1) == stream_bit(input, i) + 2 * le_bits(input, i + 1, 0)
          ),
        ),
        q("1 == SUC(0)"),
        Some(
          (
            q(
              (
                #|∀ input : List[Word[8]], ∀ i : Num,
                #|  stream_bit(input, 8 * i + 1) == MOD(DIV(zbyte(input, i), 2), 2)
              ),
            ),
            q("∀ i : Num, 8 * i + 1 + 1 == 8 * i + 2"),
          ),
        ),
      ),
      (
        q(
          (
            #|∀ input : List[Word[8]], ∀ i : Num,
            #|  le_bits(input, i, 2) == stream_bit(input, i) + 2 * le_bits(input, i + 1, 1)
          ),
        ),
        q("2 == SUC(1)"),
        Some(
          (
            q(
              (
                #|∀ input : List[Word[8]], ∀ i : Num,
                #|  stream_bit(input, 8 * i + 2) == MOD(DIV(zbyte(input, i), 4), 2)
              ),
            ),
            q("∀ i : Num, 8 * i + 2 + 1 == 8 * i + 3"),
          ),
        ),
      ),
      (
        q(
          (
            #|∀ input : List[Word[8]], ∀ i : Num,
            #|  le_bits(input, i, 3) == stream_bit(input, i) + 2 * le_bits(input, i + 1, 2)
          ),
        ),
        q("3 == SUC(2)"),
        Some(
          (
            q(
              (
                #|∀ input : List[Word[8]], ∀ i : Num,
                #|  stream_bit(input, 8 * i + 3) == MOD(DIV(zbyte(input, i), 8), 2)
              ),
            ),
            q("∀ i : Num, 8 * i + 3 + 1 == 8 * i + 4"),
          ),
        ),
      ),
      (
        q(
          (
            #|∀ input : List[Word[8]], ∀ i : Num,
            #|  le_bits(input, i, 4) == stream_bit(input, i) + 2 * le_bits(input, i + 1, 3)
          ),
        ),
        q("4 == SUC(3)"),
        Some(
          (
            q(
              (
                #|∀ input : List[Word[8]], ∀ i : Num,
                #|  stream_bit(input, 8 * i + 4) == MOD(DIV(zbyte(input, i), 16), 2)
              ),
            ),
            q("∀ i : Num, 8 * i + 4 + 1 == 8 * i + 5"),
          ),
        ),
      ),
      (
        q(
          (
            #|∀ input : List[Word[8]], ∀ i : Num,
            #|  le_bits(input, i, 5) == stream_bit(input, i) + 2 * le_bits(input, i + 1, 4)
          ),
        ),
        q("5 == SUC(4)"),
        Some(
          (
            q(
              (
                #|∀ input : List[Word[8]], ∀ i : Num,
                #|  stream_bit(input, 8 * i + 5) == MOD(DIV(zbyte(input, i), 32), 2)
              ),
            ),
            q("∀ i : Num, 8 * i + 5 + 1 == 8 * i + 6"),
          ),
        ),
      ),
      (
        q(
          (
            #|∀ input : List[Word[8]], ∀ i : Num,
            #|  le_bits(input, i, 6) == stream_bit(input, i) + 2 * le_bits(input, i + 1, 5)
          ),
        ),
        q("6 == SUC(5)"),
        Some(
          (
            q(
              (
                #|∀ input : List[Word[8]], ∀ i : Num,
                #|  stream_bit(input, 8 * i + 6) == MOD(DIV(zbyte(input, i), 64), 2)
              ),
            ),
            q("∀ i : Num, 8 * i + 6 + 1 == 8 * i + 7"),
          ),
        ),
      ),
      (
        q(
          (
            #|∀ input : List[Word[8]], ∀ i : Num,
            #|  le_bits(input, i, 7) == stream_bit(input, i) + 2 * le_bits(input, i + 1, 6)
          ),
        ),
        q("7 == SUC(6)"),
        Some(
          (
            q(
              (
                #|∀ input : List[Word[8]], ∀ i : Num,
                #|  stream_bit(input, 8 * i + 7) == MOD(DIV(zbyte(input, i), 128), 2)
              ),
            ),
            q("∀ i : Num, 8 * i + 7 + 1 == 8 * i + 8"),
          ),
        ),
      ),
      (
        q(
          (
            #|∀ input : List[Word[8]], ∀ i : Num,
            #|  le_bits(input, i, 8) == stream_bit(input, i) + 2 * le_bits(input, i + 1, 7)
          ),
        ),
        q("8 == SUC(7)"),
        None,
      ),
    ] {
    let th = @tactics.prove(
      @quote.elab_term(read),
      seq([
        gz_gen,
        @tactics.subst1_tac(arith_q(succ)),
        rw([thm("le_bits")]),
        store_calc,
        rw([]),
      ]),
    )
    rws.push(th)
    if bit is Some((digit, next)) {
      rws.push(
        @tactics.prove(
          @quote.elab_term(digit),
          seq([
            gz_gen,
            rw([thm("stream_bit"), thm("zbyte")]),
            store_simp([mod, div, eight]),
            store_calc,
            rw([add]),
          ]),
        ),
      )
      rws.push(arith_q(next))
    }
  }
  let equations = [
    q("DIV(zbyte(input, i), 1)"),
    q("DIV(zbyte(input, i), 2)"),
    q("DIV(zbyte(input, i), 4)"),
    q("DIV(zbyte(input, i), 8)"),
    q("DIV(zbyte(input, i), 16)"),
    q("DIV(zbyte(input, i), 32)"),
    q("DIV(zbyte(input, i), 64)"),
    q("DIV(zbyte(input, i), 128)"),
  ].map(x => mp_at(thm("store_bit"), [x]))
  let _ = lemma_q(
    "store_read8",
    q(
      (
        #|∀ input : List[Word[8]], ∀ i : Num,
        #|  le_bits(input, 8 * i, 8) == zbyte(input, i)
      ),
    ),
    seq(
      [
        gz_gen,
        rw(rws),
        have_q(
          q("DIV(zbyte(input, i), 256) == 0"),
          seq([
            @tactics.match_mp_tac(@arith.thm("DIV_LT")),
            rw([thm("store_byte_bound")]),
          ]),
        ),
      ] +
      equations +
      [
        rw([@arith.thm("DIV_DIV")]),
        store_calc,
        rw([@arith.thm("DIV_1")]),
        @int.asm_arith_tac,
      ],
    ),
  )
  let _ = lemma_q(
    "store_read_split",
    q(
      (
        #|∀ n : Num, ∀ input : List[Word[8]], ∀ i : Num, ∀ k : Num,
        #|  le_bits(input, i, n + k) ==
        #|    le_bits(input, i, n) + EXP(2, n) * le_bits(input, i + n, k)
      ),
    ),
    seq([
      @nums.induct_tac,
      arw([
        add,
        @arith.thm("MULT_CLAUSES"),
        @arith.thm("EXP"),
        thm("le_bits"),
        arith_q(q("∀ n : Num, ∀ k : Num, SUC(n) + k == SUC(n + k)")),
        arith_q(q("∀ i : Num, ∀ n : Num, i + SUC(n) == i + 1 + n")),
      ]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma_q(
    "store_read16",
    q(
      (
        #|∀ input : List[Word[8]], ∀ i : Num,
        #|  le_bits(input, 8 * i, 16) == zbyte(input, i) + 256 * zbyte(input, i + 1)
      ),
    ),
    seq([
      gz_gen,
      mp_at(thm("store_read_split"), [q("8"), q("input"), q("8 * i"), q("8")]),
      store_calc,
      rw([
        arith_q(q("∀ i : Num, 8 * i + 8 == 8 * (i + 1)")),
        thm("store_read8"),
      ]),
    ]),
  )
  let _ = lemma_q(
    "store_tag_bits",
    q(
      (
        #|∀ input : List[Word[8]], ∀ i : Num,
        #|  le_bits(input, 8 * i + 1, 2) == MOD(DIV(zbyte(input, i), 2), 4)
      ),
    ),
    seq([
      gz_gen,
      rw(rws),
      mp_at(thm("store_bit"), [q("DIV(zbyte(input, i), 2)")]),
      mp_at(thm("store_bit"), [q("DIV(zbyte(input, i), 4)")]),
      rw([@arith.thm("DIV_DIV")]),
      store_calc,
      gz_strip,
      @tactics.conv_tac(@equal.sym_conv),
      @tactics.match_mp_tac(@arith.thm("MOD_UNIQ")),
      exists_q(q("DIV(zbyte(input, i), 8)")),
      mp_at(thm("stream_bit_bound"), [q("input"), q("8 * i + 1")]),
      mp_at(thm("stream_bit_bound"), [q("input"), q("8 * i + 2")]),
      rw(rws),
      @int.asm_arith_tac,
    ]),
  )
}

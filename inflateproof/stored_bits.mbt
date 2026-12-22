// Relate byte cursors to the LSB-first bit reader. Unroll only one
// byte, using the quotient/remainder equation at each bit position.

///|
pub let input_vars : String = "∀ input : List[Word[8]], ∀ i : Num, "

///|
fn bit_rules() -> Unit raise {
  let div = @arith.thm("DIV_MULT_ADD")
  let mod = @arith.thm("MOD_MULT_ADD")
  let add = @arith.thm("ADD_CLAUSES")
  let eight = arith("!(8 == 0)")
  let _ = lemma(
    "zbyte_bound",
    input_vars + "zbyte(input,i) < 256",
    rw([thm("zbyte"), thm("val_byte_bound")]),
  )
  let _ = lemma(
    "zbit",
    "∀ x : Num, MOD(x,2) + 2*DIV(x,2) == x",
    seq([
      gen(),
      rw([@arith.thm("ADD_SYM"), @arith.thm("DIVISION_SIMP")]),
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List([tm("(x : Num)"), tm("2")]),
          @bool.conjunct2(@arith.thm("DIVISION_SIMP")),
        ),
      ),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "zdiv8",
    "∀ i : Num, DIV(8*i,8) == i && MOD(8*i,8) == 0 && DIV(8*i+7,8) == i && align_byte(8*i+3) == 8*(i+1)",
    seq([
      gen(),
      rw([thm("align_byte"), arith("∀ i : Num, 8*i+3+7 == 8*i+10")]),
      asimp([div, mod, @arith.thm("DIV_MULT"), @arith.thm("MOD_MULT"), eight]),
      calc(),
      rw([add]),
    ]),
  )
  let _ = lemma(
    "zlast",
    input_vars + "stream_bit(input,8*i) == MOD(zbyte(input,i),2)",
    seq([
      rw([thm("stream_bit"), thm("zdiv8"), thm("zbyte")]),
      calc(),
      rw([@arith.thm("DIV_1")]),
    ]),
  )
  let rws = [thm("le_bits"), thm("zlast"), add]
  for k in 1..<=8 {
    let n = k - 1
    let th = @tactics.prove(
      tm(
        input_vars +
        "le_bits(input,i,\{k}) == stream_bit(input,i)+2*le_bits(input,i+1,\{n})",
      ),
      seq([
        gen(),
        @tactics.subst1_tac(arith("\{k} == SUC(\{n})")),
        rw([thm("le_bits")]),
        calc(),
        rw([]),
      ]),
    )
    rws.push(th)
    if k < 8 {
      rws.push(
        @tactics.prove(
          tm(
            input_vars +
            "stream_bit(input,8*i+\{k}) == MOD(DIV(zbyte(input,i),\{1<<k}),2)",
          ),
          seq([
            gen(),
            rw([thm("stream_bit"), thm("zbyte")]),
            asimp([mod, div, eight]),
            calc(),
            rw([add]),
          ]),
        ),
      )
      rws.push(arith("∀ i : Num, 8*i+\{k}+1 == 8*i+\{k+1}"))
    }
  }
  let equations = []
  for k in 0..<8 {
    let x = "DIV(zbyte((input : \{bs}),(i : Num)),\{1<<k})"
    equations.push(@tactics.mp_tac(at("zbit", [x])))
  }
  let _ = lemma(
    "zread8",
    input_vars + "le_bits(input,8*i,8) == zbyte(input,i)",
    seq(
      [
        gen(),
        rw(rws),
        have(
          "DIV(zbyte((input : \{bs}),(i : Num)),256) == 0",
          seq([
            @tactics.match_mp_tac(@arith.thm("DIV_LT")),
            rw([thm("zbyte_bound")]),
          ]),
        ),
      ] +
      equations +
      [
        rw([@arith.thm("DIV_DIV")]),
        calc(),
        rw([@arith.thm("DIV_1")]),
        @int.asm_arith_tac,
      ],
    ),
  )
  let _ = lemma(
    "zread_split",
    "∀ n : Num, " +
    input_vars +
    "∀ k : Num, le_bits(input,i,n+k) == le_bits(input,i,n)+EXP(2,n)*le_bits(input,i+n,k)",
    seq([
      @nums.induct_tac,
      arw([
        add,
        @arith.thm("MULT_CLAUSES"),
        @arith.thm("EXP"),
        thm("le_bits"),
        arith("∀ n : Num, ∀ k : Num, SUC(n)+k == SUC(n+k)"),
        arith("∀ i : Num, ∀ n : Num, i+SUC(n) == i+1+n"),
      ]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "zread16",
    input_vars + "le_bits(input,8*i,16) == zbyte(input,i)+256*zbyte(input,i+1)",
    seq([
      gen(),
      @tactics.mp_tac(
        at("zread_split", ["8", "(input : \{bs})", "8*(i : Num)", "8"]),
      ),
      calc(),
      rw([arith("∀ i : Num, 8*i+8 == 8*(i+1)"), thm("zread8")]),
    ]),
  )
  let _ = lemma(
    "ztag_bits",
    input_vars + "le_bits(input,8*i+1,2) == MOD(DIV(zbyte(input,i),2),4)",
    seq([
      gen(),
      rw(rws),
      @tactics.mp_tac(at("zbit", ["DIV(zbyte((input : \{bs}),(i : Num)),2)"])),
      @tactics.mp_tac(at("zbit", ["DIV(zbyte((input : \{bs}),(i : Num)),4)"])),
      rw([@arith.thm("DIV_DIV")]),
      calc(),
      strip(),
      @tactics.conv_tac(@equal.sym_conv),
      @tactics.match_mp_tac(@arith.thm("MOD_UNIQ")),
      @tactics.exists_tac(tm("DIV(zbyte((input : \{bs}),(i : Num)),8)")),
      @tactics.mp_tac(
        at("stream_bit_bound", ["(input : \{bs})", "8*(i : Num)+1"]),
      ),
      @tactics.mp_tac(
        at("stream_bit_bound", ["(input : \{bs})", "8*(i : Num)+2"]),
      ),
      rw(rws),
      @int.asm_arith_tac,
    ]),
  )
}

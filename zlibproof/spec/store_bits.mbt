// Relate byte cursors to the LSB-first bit reader. Unroll only one
// byte, using the quotient/remainder equation at each bit position.

///|
let store_input_vars : String = "∀ input : List[Word[8]], ∀ i : Num, "

///|
fn store_bit_rules() -> Unit raise {
  let div = @arith.thm("DIV_MULT_ADD")
  let mod = @arith.thm("MOD_MULT_ADD")
  let add = @arith.thm("ADD_CLAUSES")
  let eight = arith("!(8 == 0)")
  let _ = lemma(
    "store_byte_bound",
    store_input_vars + "zbyte(input,i) < 256",
    rw([thm("zbyte"), thm("val_byte_bound")]),
  )
  let _ = lemma(
    "store_bit",
    "∀ x : Num, MOD(x,2) + 2*DIV(x,2) == x",
    seq([
      gz_gen,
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
    "store_div8",
    "∀ i : Num, DIV(8*i,8) == i && MOD(8*i,8) == 0 && DIV(8*i+7,8) == i && align_byte(8*i+3) == 8*(i+1)",
    seq([
      gz_gen,
      rw([thm("align_byte"), arith("∀ i : Num, 8*i+3+7 == 8*i+10")]),
      store_simp([div, mod, @arith.thm("DIV_MULT"), @arith.thm("MOD_MULT"), eight]),
      store_calc,
      rw([add]),
    ]),
  )
  let _ = lemma(
    "store_last",
    store_input_vars + "stream_bit(input,8*i) == MOD(zbyte(input,i),2)",
    seq([
      rw([thm("stream_bit"), thm("store_div8"), thm("zbyte")]),
      store_calc,
      rw([@arith.thm("DIV_1")]),
    ]),
  )
  let rws = [thm("le_bits"), thm("store_last"), add]
  for k in 1..<=8 {
    let n = k - 1
    let th = @tactics.prove(
      tm(
        store_input_vars +
        "le_bits(input,i,\{k}) == stream_bit(input,i)+2*le_bits(input,i+1,\{n})",
      ),
      seq([
        gz_gen,
        @tactics.subst1_tac(arith("\{k} == SUC(\{n})")),
        rw([thm("le_bits")]),
        store_calc,
        rw([]),
      ]),
    )
    rws.push(th)
    if k < 8 {
      rws.push(
        @tactics.prove(
          tm(
            store_input_vars +
            "stream_bit(input,8*i+\{k}) == MOD(DIV(zbyte(input,i),\{1<<k}),2)",
          ),
          seq([
            gz_gen,
            rw([thm("stream_bit"), thm("zbyte")]),
            store_simp([mod, div, eight]),
            store_calc,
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
    equations.push(@tactics.mp_tac(at("store_bit", [x])))
  }
  let _ = lemma(
    "store_read8",
    store_input_vars + "le_bits(input,8*i,8) == zbyte(input,i)",
    seq(
      [
        gz_gen,
        rw(rws),
        have(
          "DIV(zbyte((input : \{bs}),(i : Num)),256) == 0",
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
  let _ = lemma(
    "store_read_split",
    "∀ n : Num, " +
    store_input_vars +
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
    "store_read16",
    store_input_vars + "le_bits(input,8*i,16) == zbyte(input,i)+256*zbyte(input,i+1)",
    seq([
      gz_gen,
      @tactics.mp_tac(
        at("store_read_split", ["8", "(input : \{bs})", "8*(i : Num)", "8"]),
      ),
      store_calc,
      rw([arith("∀ i : Num, 8*i+8 == 8*(i+1)"), thm("store_read8")]),
    ]),
  )
  let _ = lemma(
    "store_tag_bits",
    store_input_vars + "le_bits(input,8*i+1,2) == MOD(DIV(zbyte(input,i),2),4)",
    seq([
      gz_gen,
      rw(rws),
      @tactics.mp_tac(at("store_bit", ["DIV(zbyte((input : \{bs}),(i : Num)),2)"])),
      @tactics.mp_tac(at("store_bit", ["DIV(zbyte((input : \{bs}),(i : Num)),4)"])),
      rw([@arith.thm("DIV_DIV")]),
      store_calc,
      gz_strip,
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

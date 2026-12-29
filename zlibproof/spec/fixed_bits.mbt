// A field is represented by its low bits and width. No alignment is
// implicit in concatenation. Only the final flush rounds up to a byte.

///|
fn fixed_bit_rules() -> Unit raise {
  let a = @arith.thm
  let ip = "(input : \{bs})"
  let p = "(p : Num)"
  let n = "(n : Num)"
  let c = "(c : Num)"
  def("append_bits","append_bits((x : Num),n,(y : Num),k) == (x+EXP(2,n)*y,n+k)")
  def("flush_byte","flush_byte(x,n) == ((word(x) : Word[8]),DIV(x,256),n-8)")
  let _ = lemma("fixed_join_unique",
    "∀ x : Num, ∀ y : Num, ∀ u : Num, ∀ v : Num, ∀ b : Num, "+
    "x < b && u < b && x+b*y == u+b*v → x == u && y == v",
    seq([gz_strip,@tactics.mp_tac(@bool.ispecl(@list.List(
      ["(x : Num)+(b : Num)*(y : Num)","(b : Num)","(y : Num)","(x : Num)","(v : Num)","(u : Num)"].map(tm)),
      a("DIVMOD_UNIQ_LEMMA"))),arw([a("MULT_SYM"),a("ADD_SYM")]),@int.asm_arith_tac]))
  let _ = lemma("append_bits_inverse",gz_vars+
    "∀ n : Num, ∀ k : Num, ∀ x : Num, ∀ y : Num, x < EXP(2,n) → "+
    "((le_bits(input,p,n+k) == FST(append_bits(x,n,y,k))) == "+
    "(le_bits(input,p,n) == x && le_bits(input,p+n,k) == y))",
    seq([gz_strip,rw([thm("store_read_split"),thm("append_bits"),@pair.thm("FST")]),
      @tactics.thenl(@tactics.eq_tac,@list.List([
        seq([@tactics.disch_tac,@tactics.match_mp_tac(thm("fixed_join_unique")),
          @tactics.exists_tac(tm("EXP(2,\{n})")),arw([thm("le_bits_bound")])]),seq([gz_strip,arw([])])]))]),kind="theorem")
  let _ = lemma("flush_byte_inverse",
    "∀ x : Num, ∀ n : Num, 8 <= n → append_bits(val(FST(flush_byte(x,n))),8,"+
    "FST(SND(flush_byte(x,n))),SND(SND(flush_byte(x,n)))) == (x,n)",
    seq([gz_strip,rw([thm("append_bits"),thm("flush_byte"),@pair.thm("FST"),@pair.thm("SND"),
      @words.thm("VAL_WORD"),@words.thm("DIMINDEX_8")]),store_calc,
      @tactics.mp_tac(@bool.ispecl(@list.List([tm("(x : Num)"),tm("256")]),a("DIVISION"))),
      rw([@pair.thm("PAIR_EQ")]),@int.asm_arith_tac]),kind="theorem")
  prim("reverse_bits",
    "reverse_bits(0,(c : Num)) == 0 && reverse_bits(SUC(n),c) == reverse_bits(n,DIV(c,2))+EXP(2,n)*MOD(c,2)")
  prim("fixed_prefix",
    "fixed_prefix(0,(input : \{bs}),(p : Num)) == 0 && "+
    "fixed_prefix(SUC(n),input,p) == 2*fixed_prefix(n,input,p)+stream_bit(input,p+n)")
  let _ = lemma("reverse_bits_bound","∀ n : Num, ∀ c : Num, reverse_bits(n,c) < EXP(2,n)",
    seq([@nums.induct_tac,rw([thm("reverse_bits"),a("EXP"),arith("0 < 1")]),@tactics.gen_tac,
      @tactics.first_assum(t=>@tactics.assume_tac(@bool.spec(tm("DIV(\{c},2)"),t))),
      have("MOD(\{c},2) == 0 || MOD(\{c},2) == 1",seq([@tactics.mp_tac(@bool.ispecl(@list.List([tm(c),tm("2")]),a("DIVISION"))),@int.arith_tac])),
      @tactics.pop_assum(t=>@tactics.strip_assume_tac(t)),
      arw([a("MULT_CLAUSES")]),@int.asm_arith_tac]))
  let _ = lemma("fixed_read_suc",gz_vars+"∀ n : Num, le_bits(input,p,SUC(n)) == "+
    "le_bits(input,p,n)+EXP(2,n)*stream_bit(input,p+n)",
    seq([gz_gen,@tactics.mp_tac(at("store_read_split",[n,ip,p,"1"])),
      rw([arith("1 == SUC(0)"),thm("le_bits"),a("ADD_CLAUSES"),a("MULT_CLAUSES")])]))
  let _ = lemma("reverse_bits_inverse","∀ n : Num, "+gz_vars+"∀ c : Num, "+
    "c < EXP(2,n) && le_bits(input,p,n) == reverse_bits(n,c) → fixed_prefix(n,input,p) == c",
    @tactics.thenl(@nums.induct_tac,@list.List([
      seq([rw([thm("fixed_prefix"),a("EXP")]),@int.arith_tac]),
      seq([rw([thm("fixed_read_suc"),thm("reverse_bits"),thm("fixed_prefix"),a("EXP")]),gz_strip,
        @tactics.mp_tac(at("store_bit",[c])),
        have("le_bits(\{ip},\{p},\{n}) == reverse_bits(n,DIV(\{c},2)) && stream_bit(input,p+n) == MOD(c,2)",
          seq([@tactics.match_mp_tac(thm("fixed_join_unique")),@tactics.exists_tac(tm("EXP(2,\{n})")),
            arw([thm("reverse_bits_bound"),thm("le_bits_bound")])])),
        @logic.split_conjs(),@tactics.disch_tac,
        have("DIV(\{c},2) < EXP(2,\{n})",@int.asm_arith_tac),
        @tactics.first_x_assum(t=>@tactics.mp_tac(@bool.ispecl(@list.List([ip,p,"DIV(\{c},2)"].map(tm)),t))),
        @tactics.thenl(@tactics.ants_tac,@list.List([arw([]),seq([@tactics.disch_tac,@int.asm_arith_tac])]))]),
    ])),kind="theorem")
}

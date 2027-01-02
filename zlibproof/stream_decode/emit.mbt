// One emission updates the output slice and ring with the very same
// byte. The read precedes both stores, even when distance is 32768.

///|
fn sd_emit_rules() -> Unit raise {
  let frame = region(["pts(val(\{word("base")}), (ring : \{bs}))"])
  let st = normal(
    at("st_store_byte_at", [
      "(al : Num)",
      "(v : List[Value])",
      "(lc : List[Value])",
      word("dst"),
      "(ys : \{bs})",
      word("i"),
      frame,
      word("x"),
    ]),
  )
  let focus = @equal.once_depth_conv(@logic.focus_region(1))
  let rotated = @equal.conv_rule(
    @equal.rand_conv(
      @equal.thenc(@equal.rator_conv(focus), @equal.rand_conv(focus)),
    ),
    st,
  )
  @logic.record(
    "sd_emit_store",
    @bool.gen_all(@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(rotated)),
  )
  let _ = lemma(
    "sd_mod_window",
    "∀ x : Word[32], val(word_and(x,word(32767))) < 32768",
    seq([
      gen,
      @tactics.mp_tac(at("val_low_mask", [word("x"), "15"])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.disch_tac,
      arw([]),
      rw([@arith.thm("MOD_LT_EQ")]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_emit_decrement",
    "∀ k : Word[32], 0 < val(k) → val(word_sub(k,word(1))) == val(k)-1 && ((word_sub(k,word(1)) == word(0)) == (val(k) == 1))",
    seq([
      strip,
      @simp.asm_simp_tac(
        ths([
          @equal.gsym(@words.thm("VAL_EQ")),
          thm("val_sub_nowrap"),
          @words.thm("VAL_WORD_1"),
          @words.thm("VAL_WORD_0"),
          arith("∀ n : Num, 0 < n → 1 <= n"),
        ]),
      ),
      @int.asm_arith_tac,
    ]),
  )
  def(
    "sd_emit_byte",
    "sd_emit_byte((rs : \{bs}),\{word("j")},\{word("d")},\{word("x")}) == " +
    "(if d == word(0) { x } else { word_zx(EL(val(word_and(word_sub(j,d),word(32767))),rs)) })",
  )
  let byte = "sd_emit_byte(rs,j,d,x)"
  let ring = "list_update(rs,val(j),word_zx(\{byte}))"
  let buf = "list_update(ys,val(i),word_zx(\{byte}))"
  let pos = "word_and(word_add(j,word(1)),word(32767))"
  let more = "word_add(i,word(1)),\{pos},d,\{byte},\{ring},\{buf}"
  let ty = "(Num,Word[32],Word[32],Word[32],Word[32],\{bs},\{bs}) -> (\{bs},\{bs})"
  let eqs = "(sd_emit_run : \{ty})(0,i,j,d,x,rs,ys) == (rs,ys) && " +
    "sd_emit_run(SUC(k),i,j,d,x,rs,ys) == sd_emit_run(k,\{more})"
  @logic.record(
    "sd_emit_run",
    @recursion.new_recursive_definition(@nums.thm("num_RECURSION"))(tm(eqs)),
    kind="definition",
  )
  let _ = lemma(
    "sd_emit_unroll",
    "∀ k : Num, ∀ i : Word[32], ∀ j : Word[32], ∀ d : Word[32], ∀ x : Word[32], ∀ rs : \{bs}, ∀ ys : \{bs}, " +
    "0 < k → sd_emit_run(k,i,j,d,x,rs,ys) == sd_emit_run(k-1,\{more})",
    seq([
      @nums.induct_tac,
      rw([thm("sd_emit_run"), @arith.thm("SUC_SUB1"), arith("!(0 < 0)")]),
    ]),
  )
}

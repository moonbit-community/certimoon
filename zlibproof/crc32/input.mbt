///|
/// Read any four bytes in range. The alignment annotation is only a hint.
/// Focus the exact slice at the effective address, then reassemble it.
fn input_rules() -> Unit raise {
  let vars = "∀ v : List[Value], ∀ l : List[Value], ∀ P : Word[32], ∀ xs : \{bs}, ∀ fp : \{rty}, "
  let stk = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let ptr = "(P : Word[32])"
  let xs = "(xs : \{bs})"
  let j = "(J : Word[32])"
  let off = "(off : Num)"
  let pos = "val(\{j})+\{off}"
  let mid = "take(4,drop(\{pos},\{xs}))"
  let parts = "star(pts(val(\{ptr}),take(\{pos},\{xs})),pts(val(P)+(\{pos})+4,drop(4,drop(\{pos},xs))))"
  let base = at("sl_load_i32",[
    "\{state_lambda}vs == \{stk} && lc == \{lc} && (fp : \{rty})(gs,ms,h)",ptr,"0",off,xs])
  let args = @basics.strip_comb(@kernel.concl(@bool.undisch(base))).1.to_array()
  let stmt = (addr : String, start : String, data : String) => {
    let mem = region("star(pts(\{start},xs),fp(gs,ms))")
    "sl_triple(st(APPEND(v,[\{i32(addr)}]),l,\{mem}),[Load(T_i32,NONE,0,off)],st(APPEND(v,[\{i32("deserialise_i32("+data+")")}]),l,\{mem}))"
  }
  let direct = lemma("crc_input_direct",
    vars+"∀ off : Num, LENGTH(xs) == 4 → "+stmt("P","val(P)+off","xs"),
    seq([strip(),@tactics.match_mp_tac(thm("sl_conseq")),
      @tactics.exists_tac(args[0]),@tactics.exists_tac(args[2]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(@list.List([
        solve(seq([@tactics.match_mp_tac(base),arw([])])),
        seq([rw([thm("st"),thm("star_pure_r"),@class.thm("ETA_AX")]),
          strip(),subst_vars(),@tactics.try_tac(exs([stk])),arw([])]),
      ]))]))
  let rule = @equal.beta_rule(specialize(direct,[
    stk,lc,"word_add(\{ptr},\{j})",mid,region("star(\{parts},\{frame})"),off]))
  let side = seq([asimp([thm("bulk_slice_length")]),@int.asm_arith_tac])
  let _ = lemma("crc_input_slice",
    vars+"∀ J : Word[32], ∀ off : Num, val(P)+LENGTH(xs) <= 4294967296 && val(J)+off+4 <= LENGTH(xs) → "+
    stmt("word_add(P,J)","val(P)",mid),
    seq([strip(),have("val(\{ptr})+val(\{j}) < 4294967296",@int.asm_arith_tac),
      @tactics.mp_tac(at("bulk_focus",["val(\{ptr})",xs,pos,"4"])),
      @tactics.thenl(@tactics.ants_tac,@list.List([side,@tactics.disch_then(t => rw([t]))])),
      @tactics.mp_tac(rule),@tactics.thenl(@tactics.ants_tac,@list.List([
        side,asimp([thm("val_add_nowrap"),@arith.thm("ADD_ASSOC")]+star_rules()),
      ]))]))
  let view = region("star(arr(val((t : Word[32])),crc_slices),\{frame})")
  let read = @equal.beta_rule(at("crc_input_slice",[stk,lc,ptr,xs,view,j,off]))
  let focus = @equal.once_depth_conv(@logic.focus_region(1))
  let read = @equal.conv_rule(@equal.rand_conv(@equal.thenc(
    @equal.rator_conv(focus),@equal.rand_conv(focus))),read)
  @logic.record("crc_input_load",@bool.gen_all(@simp.rewrite_rule(ths([@class.thm("ETA_AX")]))(read)))
}

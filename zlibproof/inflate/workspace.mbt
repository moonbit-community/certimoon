///|
let ws_ty = "List[Word[32]]"

///|
fn workspace_rules() -> Unit raise {
  let _ = lemma(
    "zroom_star",
    "∀ work : Word[32], ∀ rest : \{hprop}, ∀ h : \{heap}, star(zroom(work),rest,h) == (∃ ws : \{ws_ty}, LENGTH(ws) == 1022 && star(arr(val(work)+8,ws),rest,h))",
    seq([rw([thm("star"), thm("zroom")]), @meson.meson_tac(ths([]))]),
  )
  let _ = lemma(
    "zroom_open",
    "∀ a : \{hprop}, ∀ b : \{hprop}, ∀ c : \{hprop}, ∀ d : \{hprop}, ∀ work : Word[32], ∀ rest : \{hprop}, ∀ h : \{heap}, star(a,star(b,star(c,star(d,star(zroom(work),rest)))),h) == (∃ ws : \{ws_ty}, LENGTH(ws) == 1022 && star(a,star(b,star(c,star(d,star(arr(val(work)+8,ws),rest)))),h))",
    seq([
      gen(),
      @tactics.conv_tac(@equal.once_depth_conv(@logic.focus_region(4))),
      rw([thm("zroom_star")]),
      rw(star_rules()),
    ]),
  )
}

///|
/// The inline-WAT kernel keeps the constant part of each array address
/// as the load/store immediate. The first two words belong to the ABI.
fn workspace_access() -> Unit raise {
  let _ = lemma(
    "zscratch_address",
    "∀ P : Word[32], ∀ J : Word[32], ∀ off : Num, val(P)+4096 <= 4294967296 && 8 <= off && MOD(off,4) == 0 && DIV(off,4)-2+val(J) < 1022 → val(word_add(P,word_jshl(J,word(2))))+off == val(P)+8+4*(DIV(off,4)-2+val(J))",
    seq([
      strip(),
      @tactics.mp_tac(
        at("array_offset_addr", [
          "(P : Word[32])", "(J : Word[32])", "1024", "(off : Num)",
        ]),
      ),
      @tactics.mp_tac(specialize(@arith.thm("DIVISION"), ["(off : Num)", "4"])),
      calc(),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
}

///|
/// Split off the last word only after the final block. All tree-building
/// cuts continue to use the same array model (1022 unconstrained words).
fn cursor_workspace() -> Unit raise {
  let emp_r = lemma(
    "zstar_emp",
    "∀ p : \{hprop}, star(p,emp) == p",
    rw([@class.thm("FUN_EQ_THM"), thm("star_emp_r")]),
  )
  let end = cell("work", 4092, "v")
  let start = "val((work : Word[32]))+8"
  let front = "arr(\{start},(ys : \{ws_ty}))"
  let full = "arr(\{start},APPEND((ys : \{ws_ty}),[(v : Word[32])]))"
  let last = lemma(
    "zlast_arr",
    "∀ work : Word[32], ∀ ys : \{ws_ty}, ∀ v : Word[32], LENGTH(ys) == 1021 → \{full} == star(\{end},\{front})",
    seq([
      strip(),
      arw([
        thm("arr_split"),
        thm("arr_cons"),
        thm("arr"),
        thm("words_bytes"),
        thm("pts_nil"),
        emp_r,
      ]),
      calc(),
      rw([arith("∀ a : Num, a+8+4084 == a+4092"), thm("star_comm")]),
    ]),
  )
  let vars = "∀ work : Word[32], ∀ rest : \{hprop}, ∀ h : \{heap}, "
  let front_star = lemma(
    "zfront_star",
    "\{vars}star(zfront(work),rest,h) == (∃ ys : \{ws_ty}, LENGTH(ys) == 1021 && star(\{front},rest,h))",
    seq([rw([thm("star"), thm("zfront")]), @meson.meson_tac(ths([]))]),
  )
  let _ = lemma(
    "zfront_put",
    "\{vars}∀ v : Word[32], star(\{end},star(zfront(work),rest),h) → star(zroom(work),rest,h)",
    seq([
      gen(),
      @tactics.conv_tac(
        @equal.land_conv(@equal.rator_conv(@logic.focus_region(1))),
      ),
      rw([front_star, thm("zroom_star")]),
      strip(),
      exs(["APPEND((ys : \{ws_ty}),[(v : Word[32])])"]),
      take_star(),
      asimp(
        [last, @lists.thm("LENGTH_APPEND"), @lists.thm("LENGTH")] + star_rules(),
      ),
      calc(),
      arw(star_rules()),
    ]),
  )
  let at_end = "EL(1021,\{ws})"
  let split = "(ws : \{ws_ty}) == APPEND((ys : \{ws_ty}),CONS(\{at_end},(tail : \{ws_ty})))"
  let _ = lemma(
    "zfront_get",
    "\{vars}∀ ws : \{ws_ty}, LENGTH(ws) == 1022 → star(arr(\{start},ws),rest,h) → star(\{cell("work",4092,at_end)},star(zfront(work),rest),h)",
    seq([
      gen(),
      @tactics.disch_tac,
      have(
        "∃ ys : \{ws_ty}, ∃ tail : \{ws_ty}, LENGTH(ys) == 1021 && \{split}",
        seq([@tactics.match_mp_tac(thm("split_at")), arw([]), calc()]),
      ),
      @tactics.pop_assum(t => @tactics.strip_assume_tac(t)),
      have(
        "(tail : \{ws_ty}) == NIL",
        seq([
          @tactics.undisch_then(tm(split), t => {
            @tactics.mp_tac(
              @equal.ap_term(tm("(LENGTH : (\{ws_ty}) -> Num)"), t),
            )
          }),
          arw([
            @lists.thm("LENGTH_APPEND"),
            @lists.thm("LENGTH"),
            @equal.gsym(@lists.thm("LENGTH_EQ_NIL")),
          ]),
          @int.asm_arith_tac,
        ]),
      ),
      @tactics.conv_tac(
        @equal.rand_conv(@equal.rator_conv(@logic.focus_region(1))),
      ),
      rw([front_star]),
      @tactics.undisch_then(tm(split), t => {
        @tactics.conv_tac(
          @equal.land_conv(@simp.pure_once_rewrite_conv(ths([t]))),
        )
      }),
      @tactics.disch_tac,
      exs(["(ys : \{ws_ty})"]),
      take_star(),
      asimp([last] + star_rules()),
    ]),
  )
}

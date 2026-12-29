///|
/// At raw success the final cursor is already separate. Open exactly the
/// next two words after the metadata. Neither has an initial value constraint.
fn scratch_rules() -> Unit raise {
  let ws = "(ws : List[Word[32]])"
  let words = "arr(val((work : Word[32]))+16,\{ws})"
  let vars = "∀ work : Word[32], ∀ rest : \{hprop}, ∀ h : \{heap}, "
  let _ = lemma("gtail_star",
    vars+"star(gtail(work),rest,h) == (∃ ws : List[Word[32]], LENGTH(ws) == 1019 && star(\{words},rest,h))",
    seq([rw([thm("star"),thm("gtail")]),@meson.meson_tac(ths([]))]))
  let parts = stars(["gtail(work)",cell("work",8,"u"),cell("work",12,"v")],"rest")
  let split = (xs : String,head : String,tail : String) => {
    seq([have("∃ \{head} : Word[32], ∃ \{tail} : List[Word[32]], (\{xs} : List[Word[32]]) == CONS(\{head},\{tail})",
        seq([@tactics.match_mp_tac(thm("nonempty_cons")),arw([]),@int.asm_arith_tac])),
      @tactics.pop_assum(t=>@tactics.strip_assume_tac(t)),@logic.subst_only(xs),
      both([@lists.thm("LENGTH")])])
  }
  let _ = lemma("gfront_open",
    vars+"star(zfront(work),rest,h) == (∃ u : Word[32], ∃ v : Word[32], \{parts}(h))",
    seq([gen(),rw([thm("zfront_star"),thm("gtail_star")]),
      @tactics.thenl(@tactics.eq_tac,@list.List([
        seq([strip(),split("ys","a","xs"),split("xs","b","tail"),
          exs([as_word("a"),as_word("b"),"(tail : List[Word[32]])"])]),
        seq([strip(),exs(["CONS((u : Word[32]),CONS((v : Word[32]),\{ws}))"])]),
      ])),
      both([@lists.thm("LENGTH"),thm("arr_cons"),arith("∀ a : Num, a+8+4 == a+12"),
        arith("∀ a : Num, a+12+4 == a+16")]),
      take_star(),arw(star_rules()),strip(),arw([]),@int.asm_arith_tac]))
}

///|
fn range_rules() -> Unit raise {
  let _ = lemma("ggate_sign",
    "∀ nw : Word[32], ∀ tab : \{bs}, \{table_len} < 2147483648 → " +
    "(word_ilt(ggate(nw,word(\{table_len})),word(0)) == \{short})",
    seq([strip(),rw([thm("ggate"),thm("gshort")]),val_words_tac(),
      @class.cond_cases_tac,@tactics.conv_tac(@words.word_reduce_conv),arw([])]))
  let _ = lemma("gsize",
    "∀ nw : Word[32], ∀ tab : \{bs}, !\{short} → !(\{window} < 4096) && !(\{table_len} < 8192)",
    seq([rw([thm("gshort")]),@int.arith_tac]))
  let _ = lemma("gname_bounds",
    "∀ input : \{bs}, ∀ origin : Num, \{name_end} == 0 || \{start}+10 <= \{name_end} && \{name_end} <= \{source_len}",
    seq([gen(),rw([thm("gzip_name")]),@tactics.match_mp_tac(thm("gzip_string_bounds")),
      @tactics.match_accept_tac(thm("gzip_fixed_bounds"))]))
  let _ = lemma("gcap",
    "∀ prefix : \{bs}, ∀ buf : \{bs}, word_sub((word(LENGTH(\{full})) : Word[32]),word(\{offset})) == word(\{cap})",
    seq([gen(),rw([@lists.thm("LENGTH_APPEND")]),asimp([thm("zword_sub"),
      arith("∀ a : Num, ∀ b : Num, a <= a+b"),arith("∀ a : Num, ∀ b : Num, a+b-a == b")])]))
  let _ = lemma("gsplit",
    "∀ dst : Word[32], ∀ prefix : \{bs}, ∀ buf : \{bs}, LENGTH(\{full}) < 2147483648 && val(dst)+LENGTH(\{full}) <= 4294967296 → "+
    "val(\{suffix_ptr})+LENGTH(buf) <= 4294967296 && \{dst_mem(full)} == star(\{dst_mem(prefix_bytes)},pts(val(\{suffix_ptr}),buf))",
    seq([gen(),rw([@lists.thm("LENGTH_APPEND"),thm("pts_split")]),@tactics.disch_then(t=>@tactics.strip_assume_tac(t)),
      have("\{offset} < 4294967296",@int.asm_arith_tac),
      @class.asm_cases_tac(tm("\{remaining} == NIL")),
      arw([@lists.thm("LENGTH"),thm("pts_nil"),thm("zempty_address")]),
      have("!(\{cap} == 0)",arw([@lists.thm("LENGTH_EQ_NIL")])),
      have("val((dst : Word[32])) + val((word(\{offset}) : Word[32])) < 4294967296",seq([val_words_tac(),@int.asm_arith_tac])),
      asimp([thm("val_add_nowrap"),thm("zval")]),@int.asm_arith_tac]))
  let _ = lemma("gdata_size",
    "∀ buf : \{bs}, ∀ out : \{bs}, LENGTH(out) <= LENGTH(buf) → LENGTH(zdata(buf,out)) == LENGTH(buf)",
    seq([strip(),asimp([thm("zdata"),@lists.thm("LENGTH_APPEND"),thm("zrest_length")]),@int.asm_arith_tac]))
}

// The fixed alphabet has a full code space at depth 15. In particular
// its end-of-block symbol is present, so the native table call succeeds.

///|
fn sd_fixed_complete() -> Unit raise {
  let mut depth = "0"
  for _ in 0..<15 {
    depth = "SUC(\{depth})"
  }
  let calc = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let sizes = thm("sd_fixed_sizes")
  let _ = lemma(
    "sd_fixed_complete",
    "tree_complete(fixed_litlen_lengths,15) && tree_complete(fixed_dist_lengths,15)",
    seq([
      rw([thm("tree_complete"), thm("sd_fixed_widths")]),
      rw([
        arith("15 == \{depth}"),
        thm("code_space"),
        thm("first"),
        thm("count"),
        thm("fixed_litlen_lengths"),
        thm("fixed_dist_lengths"),
        @lists.thm("FILTER_APPEND"),
        @lists.thm("LENGTH_APPEND"),
        thm("fixed_filter"),
      ]),
      calc,
      rw([]),
      calc,
      rw([]),
    ]),
  )
  let _ = lemma(
    "sd_fixed_valid",
    "valid_litlen_tree(fixed_litlen_lengths) && valid_distance_tree(fixed_dist_lengths) && (\{sd_fx_good()})",
    seq([
      rw([
        thm("valid_litlen_tree"),
        thm("valid_distance_tree"),
        sizes,
        thm("sd_accept"),
        thm("sd_fixed_complete"),
        thm("wasm_bool_zero"),
      ]),
      rw([
        thm("fixed_litlen_lengths"),
        @lists.thm("EL_APPEND"),
        @lists.thm("LENGTH_REPLICATE"),
      ]),
      calc,
      rw([]),
      @simp.simp_tac(ths([thm("sd_el_fill"), arith("0 < 24")])),
      @tactics.conv_tac(@words.word_reduce_conv),
      calc,
      rw([]),
    ]),
  )
}

///|
fn sd_widths_append() -> Unit raise {
  let _ = lemma(
    "sd_widths_append",
    "∀ xs : \{bs}, ∀ ys : \{bs}, ∀ ll : \{sd_ns}, ∀ dd : \{sd_ns}, LENGTH(xs) == LENGTH(ll) && sd_widths(xs,0,ll) && sd_widths(ys,0,dd) → " +
    "sd_widths(APPEND(xs,ys),0,APPEND(ll,dd))",
    seq([
      gen,
      rw([
        thm("sd_widths"),
        thm("zbyte"),
        @arith.thm("ADD_CLAUSES"),
        @lists.thm("LENGTH_APPEND"),
      ]),
      @tactics.disch_tac,
      @logic.split_conjs(),
      strip,
      arw([@lists.thm("EL_APPEND")]),
      @class.cond_cases_tac,
      rw([]),
      @tactics.first_assum(t => @tactics.match_mp_tac(t)),
      @int.asm_arith_tac,
    ]),
  )
}

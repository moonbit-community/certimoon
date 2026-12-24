// Rejoin byte 255 with the already written widths. The remaining
// suffix stays framed on both a short read and an overlong repeat.

///|
fn sd_rle_pad() -> Unit raise {
  let x = sd_work_parts()[1]
  let _ = lemma(
    "sd_rle_pad",
    "∀ buf255 : \{bs}, LENGTH(buf255) == 1 → (∃ pad : Word[8], buf255 == [pad])",
    seq([
      gen,
      @tactics.struct_cases_tac(@bool.ispec(tm(x), @lists.thm("list_CASES"))),
      rw([@lists.thm("LENGTH")]),
      @tactics.disch_tac,
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      sd_witness(["(h : Word[8])"]),
      @logic.have("LENGTH((t : \{bs})) == 0", @int.asm_arith_tac),
      @tactics.first_assum(t => {
        @tactics.assume_tac(
          @simp.rewrite_rule(ths([@lists.thm("LENGTH_EQ_NIL")]))(t),
        )
      }),
      arw([]),
    ]),
  )
}

///|
fn sd_rle_point_bounds() -> Unit raise {
  let point = sd_instance("sd_point_read_header", [])
  let fields = @basics.conjuncts(@basics.dest_imp(@kernel.concl(point)).0).to_array()
  let pre = @bool.list_mk_conj(
    @list.List(fields[:3].to_owned() + [tm("\{sd_rle_at(12)} == 7")]),
  )
  let given = sd_fields(@kernel.assume_rule(pre))
  let h = sd_apply(point, given, solve=g => sd_arithmetic([given[3]], g))
  let proof = sd_recover(h, body => {
    let bounds = sd_unfold(
      "sd_private",
      sd_unfold("sd_running", @bool.conjunct1(body))[3],
    )
    @bool.conj(bounds[11], bounds[8])
  })
  let result = @bool.gen_all(@bool.disch(pre, proof))
  sd_closed("sd_rle_point_bounds", @kernel.concl(result), result)
}

///|
fn sd_rle_cut_heap() -> Unit raise {
  let p = word("p")
  let pre = "(pre : \{bs})"
  let old = sd_old_run
  let suffix = "(rest : \{bs})"
  let i = "(i : Num)"
  let x = "val(\{p})+256"
  let first = "val(\{p})+255"
  let buf = "(buf : \{bs})"
  let _ = lemma(
    "sd_rle_pad_heap",
    "∀ p : Word[32], ∀ pad : Word[8], ∀ pre : \{bs}, " +
    "pts(\{first},\{sd_run_prior_bytes()}) == star(pts(\{first},[pad]),pts(\{x},pre))",
    seq([
      gen,
      rw([
        thm("pts_split"),
        @lists.thm("LENGTH"),
        @equal.gsym(@arith.thm("ADD_ASSOC")),
      ]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
  let _ = lemma(
    "sd_rle_cut_heap",
    "∀ p : Word[32], ∀ buf : \{bs}, ∀ pre : \{bs}, ∀ old : \{bs}, ∀ rest : \{bs}, ∀ i : Num, " +
    "LENGTH(pre) == i && buf == APPEND(pre,APPEND(old,rest)) → " +
    "pts(\{x},\{buf}) == star(pts(\{x},\{pre}),star(pts(\{x}+\{i},\{old}),pts(\{x}+\{i}+LENGTH(old),\{suffix})))",
    seq([gen, @tactics.disch_tac, @logic.split_conjs(), arw([thm("pts_split")])]),
  )
}

///|
fn sd_rle_built_heap() -> Unit raise {
  let x = "val(\{word("p")})+256"
  let pre = "(pre : \{bs})"
  let written = "(written : \{bs})"
  let eq = "APPEND(\{pre},\{written}) == APPEND(\{sd_lwidth},\{sd_dwidth})"
  let n = "(n : Num)"
  let i = "(i : Num)"
  sd_all(
    "sd_rle_built_heap",
    "\{eq} && LENGTH(\{sd_lwidth}) == \{n} && LENGTH(\{pre}) == \{i} && LENGTH(\{written}) == LENGTH(\{sd_old_run}) → " +
    "pts(\{x},\{sd_run_post_bytes()}) == star(pts(\{x},\{sd_lwidth}),star(pts(\{x}+\{n},\{sd_dwidth}),pts(\{x}+\{i}+LENGTH(\{sd_old_run}),(rest : \{bs}))))",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @logic.have(
        "\{x}+\{i}+LENGTH(\{sd_old_run}) == \{x}+\{n}+LENGTH(\{sd_dwidth})",
        seq([
          @tactics.undisch_tac(tm(eq)),
          @tactics.disch_then(t => {
            @tactics.mp_tac(
              @equal.ap_term(@kernel.rator(tm("LENGTH(\{pre})")), t),
            )
          }),
          rw([@lists.thm("LENGTH_APPEND")]),
          @int.asm_arith_tac,
        ]),
      ),
      arw([@lists.thm("APPEND_ASSOC")]),
      rw([@equal.gsym(@lists.thm("APPEND_ASSOC"))]),
      arw([thm("pts_split")]),
    ]),
  )
}

// Reconstruct the permuted code-length alphabet on a longer input.
// The unsent suffix contributes zero, including before the first field.

///|
fn sd_cl_width_prefix() -> Unit raise {
  let c = "(c : \{bs})"
  let z = "(z : \{bs})"
  let p = "(p : Num)"
  let _ = lemma(
    "sd_cl_width_prefix",
    "∀ order : \{sd_ns}, ∀ c : \{bs}, ∀ z : \{bs}, ∀ p : Num, ∀ n : Num, ∀ s : Num, " +
    "p+3*n <= 8*LENGTH(c) → cl_width(order,APPEND(c,z),p,n,s) == cl_width(order,c,p,n,s)",
    seq([
      @lists.list_induct_tac,
      gen,
      rw([thm("cl_width")]),
      @tactics.disch_tac,
      @class.asm_cases_tac(tm("(n : Num) == 0")),
      arw([]),
      sd_fact("dec_prefix_bits", ["3", c, z, p], @int.asm_arith_tac),
      @class.cond_cases_tac,
      arw([]),
      @tactics.first_assum(t => @tactics.match_mp_tac(t)),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_cl_width_limit() -> Unit raise {
  let _ = lemma(
    "sd_cl_width_limit",
    "∀ order : \{sd_ns}, ∀ c : \{bs}, ∀ p : Num, ∀ n : Num, ∀ s : Num, cl_width(order,c,p,n,s) <= 7",
    seq([
      @lists.list_induct_tac,
      gen,
      rw([thm("cl_width")]),
      @tactics.repeat_tac(@class.cond_cases_tac),
      @tactics.try_tac(
        @logic.solve(@tactics.first_assum(t => @tactics.match_accept_tac(t))),
      ),
      @tactics.mp_tac(at("le_bits_bound", ["3", "(c : \{bs})", "(p : Num)"])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @int.arith_tac,
    ]),
  )
}

///|
fn sd_cl_lengths_prefix() -> Unit raise {
  let _ = lemma(
    "sd_cl_lengths_prefix",
    "∀ c : \{bs}, ∀ z : \{bs}, ∀ p : Num, ∀ n : Num, " +
    "p+3*n <= 8*LENGTH(c) → cl_lengths(APPEND(c,z),p,n) == cl_lengths(c,p,n)",
    seq([
      gen,
      @tactics.disch_tac,
      rw([thm("cl_lengths")]),
      @simp.asm_simp_tac(ths([thm("sd_cl_width_prefix")])),
    ]),
  )
}

///|
fn sd_cl_lengths_limit() -> Unit raise {
  let _ = lemma(
    "sd_cl_lengths_limit",
    "∀ c : \{bs}, ∀ p : Num, ∀ n : Num, " +
    "LENGTH(cl_lengths(c,p,n)) == 19 && ALL((w : Num) => w <= 7,cl_lengths(c,p,n))",
    seq([
      gen,
      rw([
        thm("cl_lengths"),
        @lists.thm("LENGTH_LIST_OF_SEQ"),
        @equal.gsym(@lists.thm("ALL_EL")),
      ]),
      strip,
      @simp.asm_simp_tac(
        ths([@lists.thm("EL_LIST_OF_SEQ"), thm("sd_cl_width_limit")]),
      ),
    ]),
  )
}

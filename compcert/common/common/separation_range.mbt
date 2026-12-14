// CompCert v3.18, common/Separation.v, byte ranges and typed values.
// Copyright INRIA, by Xavier Leroy. See separation.mbt for the license.
// The RV64 Ptrofs modulus is two_power_nat(64). A range gives every
// permission in its half-open interval. It can be empty.

///|
fn define_sep_range() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  sep_assertion(
    "sep_range", "∀ b : Positive, ∀ lo : Int, ∀ hi : Int, ", "sep_range(b, lo, hi)",
    (
      #|(m : Mem) => int_of_num(0) <= lo && hi <= two_power_nat(64) &&
      #|  (∀ i : Int, ∀ k : Perm_kind, ∀ p : Permission, lo <= i && i < hi → mem_perm(m, b, i, k, p))
    ),
    "(b' : Positive) => (ofs' : Int) => b' == b && lo <= ofs' && ofs' < hi",
    seq([
      gens, @tactics.disch_then(@tactics.strip_assume_tac), @tactics.disch_then(changed =>
        @tactics.mp_tac(@drule.match_mp(thm("mem_perm_unchanged_on"))(changed))),
      asm_rw([]), meson([]),
    ]),
    seq([strip(), subst_vars(), meson([thm("mem_perm_valid_block")])]),
  )
}

///|
fn define_sep_contains() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let args = "∀ chunk : Memory_chunk, ∀ b : Positive, ∀ ofs : Int, "
  let access = [thm("mem_valid_access"), thm("mem_range_perm")]
  sep_assertion(
    "sep_contains", args + "∀ spec : (Val) -> Bool, ", "sep_contains(chunk, b, ofs, spec)",
    (
      #|(m : Mem) => int_of_num(0) <= ofs && ofs + size_chunk(chunk) <= two_power_nat(64) &&
      #|  mem_valid_access(m, chunk, b, ofs, Freeable) &&
      #|  (∃ v : Val, mem_load(chunk, m, b, ofs) == SOME(v) && spec(v))
    ),
    "(b' : Positive) => (ofs' : Int) => b' == b && ofs <= ofs' && ofs' < ofs + size_chunk(chunk)",
    seq([
      gens, rw(access), @tactics.disch_then(@tactics.strip_assume_tac),
      @tactics.disch_then(changed => {
        let keep = (name : String) => @drule.match_mp(thm(name))(changed)
        let load = @bool.specl(@list.List([
          tm("(chunk : Memory_chunk)"), tm("(b : Positive)"), tm("(ofs : Int)"),
        ]), keep("mem_load_unchanged_on"))
        seq([@tactics.mp_tac(load),
          @tactics.mp_tac(@bool.spec(tm("(b : Positive)"), keep("mem_perm_unchanged_on"))),
          asm_rw([]), meson([])])
      }),
    ]),
    seq([rw(access), strip(), subst_vars(), meson([thm("mem_perm_valid_block")])]),
  )
  let _ = def("sep_hasvalue", args + (
    #|∀ v : Val, sep_hasvalue(chunk, b, ofs, v) == sep_contains(chunk, b, ofs, (v' : Val) => v' == v)
  ))
}

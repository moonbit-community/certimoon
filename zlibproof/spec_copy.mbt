// R is newest-first. Each iteration reads the current history, so a
// match can read a byte produced by an earlier iteration of that match.

///|
fn define_copy() -> Unit raise {
  prim(
    "copy",
    "copy(0, (d : Num), (hist : \{bs})) == hist && copy(SUC(n), d, hist) == copy(n, d, CONS(EL(d - 1, hist), hist))",
  )
  let copy = @logic.thm("copy")
  let length = @lists.thm("LENGTH")
  let reverse = @lists.thm("REVERSE")
  let len_rev = @lists.thm("LENGTH_REVERSE")
  let app = @lists.thm("EL_APPEND")
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let vars = "∀ n : Num, ∀ d : Num, ∀ hist : \{bs}, "
  let _ = lemma(
    "copy_length",
    vars + "LENGTH(copy(n, d, hist)) == LENGTH(hist) + n",
    seq([@nums.induct_tac, arw([copy, length]), @int.arith_tac]),
  )
  let _ = lemma(
    "copy_prefix",
    vars +
    "∀ i : Num, i < LENGTH(hist) → EL(i, REVERSE(copy(n, d, hist))) == EL(i, REVERSE(hist))",
    seq([
      @nums.induct_tac,
      rw([copy]),
      strip,
      have(
        "(i : Num) < LENGTH(CONS(EL((d : Num) - 1, (hist : \{bs})), hist))",
        seq([rw([length]), @int.asm_arith_tac]),
      ),
      @simp.asm_simp_tac(ths([reverse, app, len_rev])),
    ]),
  )
  let _ = lemma(
    "history_forward",
    "∀ hist : \{bs}, ∀ j : Num, j < LENGTH(hist) → EL(j, hist) == EL(LENGTH(hist) - SUC(j), REVERSE(hist))",
    seq([
      @lists.list_induct_tac,
      rw([length, arith("∀ n : Num, !(n < 0)")]),
      @tactics.gen_tac,
      @tactics.struct_cases_tac(
        @bool.spec(tm("(j : Num)"), @nums.thm("num_CASES")),
      ),
      rw([
        @lists.thm("EL"),
        @lists.thm("HD"),
        @lists.thm("TL"),
        reverse,
        app,
        len_rev,
        arith("∀ n : Num, ∀ m : Num, SUC(n) - SUC(m) == n - m"),
        arith("∀ n : Num, ∀ m : Num, (SUC(m) < SUC(n)) == (m < n)"),
        @arith.thm("SUB_0"),
        @arith.thm("SUB_REFL"),
        @arith.thm("LT_REFL"),
      ]),
      @tactics.disch_tac,
      @simp.asm_simp_tac(
        ths([arith("∀ n : Num, ∀ m : Num, m < n → n - SUC(m) < n")]),
      ),
    ]),
  )
  let head = "CONS(EL((d : Num) - 1, (hist : \{bs})), hist)"
  let _ = lemma(
    "copy_first",
    vars +
    "1 <= d && d <= LENGTH(hist) → EL(LENGTH(hist), REVERSE(copy(SUC(n), d, hist))) == EL(LENGTH(hist) - d, REVERSE(copy(SUC(n), d, hist)))",
    seq([
      strip,
      rw([copy]),
      have(
        "LENGTH((hist : \{bs})) < LENGTH(\{head}) && LENGTH(hist) - d < LENGTH(\{head})",
        seq([rw([length]), @int.asm_arith_tac]),
      ),
      @logic.split_conjs(),
      @simp.asm_simp_tac(ths([@logic.thm("copy_prefix")])),
      have(
        "LENGTH((hist : \{bs})) - (d : Num) < LENGTH(hist)",
        @int.asm_arith_tac,
      ),
      arw([
        reverse,
        app,
        len_rev,
        @arith.thm("LT_REFL"),
        @arith.thm("SUB_REFL"),
        @lists.thm("EL"),
        @lists.thm("HD"),
      ]),
      @tactics.mp_tac(
        at("history_forward", ["(hist : \{bs})", "(d : Num) - 1"]),
      ),
      have(
        "(d : Num) - 1 < LENGTH((hist : \{bs})) && SUC(d - 1) == d",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      arw([]),
    ]),
  )
  let _ = lemma(
    "copy_forward_index",
    vars +
    "∀ i : Num, 1 <= d && d <= LENGTH(hist) && i < n → EL(LENGTH(hist) + i, REVERSE(copy(n, d, hist))) == EL(LENGTH(hist) + i - d, REVERSE(copy(n, d, hist)))",
    seq([
      @nums.induct_tac,
      rw([arith("∀ i : Num, !(i < 0)")]),
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.struct_cases_tac(
        @bool.spec(tm("(i : Num)"), @nums.thm("num_CASES")),
      ),
      strip,
      @tactics.first(
        @list.List([
          @logic.solve(
            seq([
              rw([@arith.thm("ADD_CLAUSES")]),
              @tactics.match_mp_tac(@logic.thm("copy_first")),
              arw([]),
            ]),
          ),
          seq([
            rw([copy]),
            @tactics.first_x_assum(th => {
              guard @basics.is_forall(@kernel.concl(th)) else {
                return @tactics.no_tac
              }
              @tactics.mp_tac(
                @bool.ispecl(
                  @list.List([tm("(d : Num)"), tm(head), tm("(n' : Num)")]),
                  th,
                ),
              )
            }),
            rw([length, @arith.thm("ADD_CLAUSES")]),
            @tactics.ants_tac,
            @tactics.first(
              @list.List([@logic.solve(rw([])), @int.asm_arith_tac]),
            ),
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
}

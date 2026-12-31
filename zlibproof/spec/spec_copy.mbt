// R is newest-first. Each iteration reads the current history, so a
// match can read a byte produced by an earlier iteration of that match.

///|
fn define_copy() -> Unit raise {
  prim_q(
    "copy",
    q(
      (
        #|copy(0, (d : Num), (hist : List[Word[8]])) == hist &&
        #|  copy(SUC(n), d, hist) == copy(n, d, CONS(EL(d - 1, hist), hist))
      ),
    ),
  )
  let copy = @logic.thm("copy")
  let length = @lists.thm("LENGTH")
  let reverse = @lists.thm("REVERSE")
  let len_rev = @lists.thm("LENGTH_REVERSE")
  let app = @lists.thm("EL_APPEND")
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let _ = lemma_q(
    "copy_length",
    q(
      (
        #|∀ n : Num, ∀ d : Num, ∀ hist : List[Word[8]],
        #|  LENGTH(copy(n, d, hist)) == LENGTH(hist) + n
      ),
    ),
    seq([@nums.induct_tac, arw([copy, length]), @int.arith_tac]),
  )
  let _ = lemma_q(
    "copy_prefix",
    q(
      (
        #|∀ n : Num, ∀ d : Num, ∀ hist : List[Word[8]], ∀ i : Num,
        #|  i < LENGTH(hist) →
        #|  EL(i, REVERSE(copy(n, d, hist))) == EL(i, REVERSE(hist))
      ),
    ),
    seq([
      @nums.induct_tac,
      rw([copy]),
      strip,
      have_q(
        q("i < LENGTH(CONS(EL(d - 1, hist), hist))"),
        seq([rw([length]), @int.asm_arith_tac]),
      ),
      @simp.asm_simp_tac(ths([reverse, app, len_rev])),
    ]),
  )
  let _ = lemma_q(
    "history_forward",
    q(
      (
        #|∀ hist : List[Word[8]], ∀ j : Num,
        #|  j < LENGTH(hist) →
        #|  EL(j, hist) == EL(LENGTH(hist) - SUC(j), REVERSE(hist))
      ),
    ),
    seq([
      @lists.list_induct_tac,
      rw([length, arith_q(q("∀ n : Num, !(n < 0)"))]),
      @tactics.gen_tac,
      @quote.with_inst(@nums.thm("num_CASES"), [q("j")], t0 => {
        @tactics.struct_cases_tac(t0)
      }),
      rw([
        @lists.thm("EL"),
        @lists.thm("HD"),
        @lists.thm("TL"),
        reverse,
        app,
        len_rev,
        arith_q(q("∀ n : Num, ∀ m : Num, SUC(n) - SUC(m) == n - m")),
        arith_q(q("∀ n : Num, ∀ m : Num, (SUC(m) < SUC(n)) == (m < n)")),
        @arith.thm("SUB_0"),
        @arith.thm("SUB_REFL"),
        @arith.thm("LT_REFL"),
      ]),
      @tactics.disch_tac,
      @simp.asm_simp_tac(
        ths([arith_q(q("∀ n : Num, ∀ m : Num, m < n → n - SUC(m) < n"))]),
      ),
    ]),
  )
  let _ = lemma_q(
    "copy_first",
    q(
      (
        #|∀ n : Num, ∀ d : Num, ∀ hist : List[Word[8]],
        #|  1 <= d && d <= LENGTH(hist) →
        #|  EL(LENGTH(hist), REVERSE(copy(SUC(n), d, hist))) ==
        #|    EL(LENGTH(hist) - d, REVERSE(copy(SUC(n), d, hist)))
      ),
    ),
    seq([
      strip,
      rw([copy]),
      have_q(
        q(
          (
            #|LENGTH(hist) < LENGTH(CONS(EL(d - 1, hist), hist)) &&
            #|  LENGTH(hist) - d < LENGTH(CONS(EL(d - 1, hist), hist))
          ),
        ),
        seq([rw([length]), @int.asm_arith_tac]),
      ),
      @logic.split_conjs(),
      @simp.asm_simp_tac(ths([@logic.thm("copy_prefix")])),
      have_q(q("LENGTH(hist) - d < LENGTH(hist)"), @int.asm_arith_tac),
      arw([
        reverse,
        app,
        len_rev,
        @arith.thm("LT_REFL"),
        @arith.thm("SUB_REFL"),
        @lists.thm("EL"),
        @lists.thm("HD"),
      ]),
      mp_at(thm("history_forward"), [q("hist"), q("d - 1")]),
      have_q(q("d - 1 < LENGTH(hist) && SUC(d - 1) == d"), @int.asm_arith_tac),
      @logic.split_conjs(),
      arw([]),
    ]),
  )
  let _ = lemma_q(
    "copy_forward_index",
    q(
      (
        #|∀ n : Num, ∀ d : Num, ∀ hist : List[Word[8]], ∀ i : Num,
        #|  1 <= d && d <= LENGTH(hist) && i < n →
        #|  EL(LENGTH(hist) + i, REVERSE(copy(n, d, hist))) ==
        #|    EL(LENGTH(hist) + i - d, REVERSE(copy(n, d, hist)))
      ),
    ),
    seq([
      @nums.induct_tac,
      rw([arith_q(q("∀ i : Num, !(i < 0)"))]),
      @tactics.repeat_tac(@tactics.gen_tac),
      @quote.with_inst(@nums.thm("num_CASES"), [q("i")], t0 => {
        @tactics.struct_cases_tac(t0)
      }),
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
              mp_at(th, [
                q("d"),
                q("CONS(EL(d - 1, hist), hist)"),
                q("(n' : Num)"),
              ])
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

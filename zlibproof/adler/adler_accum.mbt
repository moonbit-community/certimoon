// Project the six live SIMD accumulators to the existing deferred
// checksum. Each new row shifts the previous byte sum by 32 positions.

///|
priv struct Accum {
  sums : Term
  before : Term
  cols : Array[Term]
}

///|
fn accum_vars() -> Accum raise {
  { sums: vec_var("sums"), before: vec_var("before"), cols: columns(), }
}

///|
fn accum_zero() -> Accum raise {
  let zero = vec_zero()
  { sums: zero, before: zero, cols: Array::make(4, zero), }
}

///|
/// Binder order is also the order of the witnesses in the vector loop.
fn Accum::args(self : Accum) -> Array[Term] {
  [self.sums, self.before] + self.cols
}

///|
fn Accum::advance(self : Accum, x : Term, y : Term) -> Accum raise {
  {
    sums: vec_add(self.sums, vec_row(x, y)),
    before: vec_add(self.before, self.sums),
    cols: advance_cols(self.cols, x, y),
  }
}

///|
/// During the loop the last contribution is the exact dot product. On
/// exit it is the horizontal sum of the vector computed by the fold.
fn Accum::project(self : Accum, last : Term) -> (Term, Term) raise {
  let a = num_var("a")
  let b = num_var("b")
  let k = num_var("k")
  (
    add(a, hsum(self.sums)),
    sum([b, mul(a, k), mul(hsum(self.before), nat(32)), last]),
  )
}

///|
fn adler_accumulators() -> Unit raise {
  let adler = word_var("adler")
  let out = output()
  let i = num_var("i")
  let k = num_var("k")
  let a = num_var("a")
  let b = num_var("b")
  let acc = accum_vars()
  let args = [adler, out, i, k, a, b] + acc.args()
  let dots = app("adler_dots", acc.cols)
  let (a0, b0) = acc.project(dots)
  let projected = app("adler_deferred", [adler, out, i, k, a0, b0])
  def_q(
    "adler_blocks",
    q("adler_blocks(k) == (∃ rows : Num, k == 32*rows && rows <= 173)"),
  )
  let blocks = lemma_q(
    "adler_blocks_next",
    q("∀ k : Num, adler_blocks(k) && k < 5521 → adler_blocks(k+32)"),
    seq([
      rw([thm("adler_blocks")]),
      strip(),
      exs_q([q("rows+1")]),
      @int.asm_arith_tac,
    ]),
  )
  let zeros = acc.args().map(v => mk_eq(v, vec_zero()))
  define_body(
    "adler_simd",
    args,
    conjs(
      [projected, app("adler_blocks", [k])] +
      col_bounds(acc.cols, k) +
      [mk_imp(mk_eq(k, nat(0)), conjs(zeros))],
    ),
  )
  let pred = app("adler_simd", args)
  let initial = [adler, out, i, a, b]
  let _ = lemma_term(
    "adler_simd_start",
    all(
      initial,
      mk_imp(
        app("adler_at", initial),
        app("adler_simd", [adler, out, i, nat(0), a, b] + accum_zero().args()),
      ),
    ),
    seq([
      strip(),
      asimp([
        thm("adler_simd"),
        thm("adler_hzero"),
        thm("adler_dots_zero"),
        thm("adler_col_zero"),
        @arith.thm("MULT_CLAUSES"),
        @arith.thm("ADD_CLAUSES"),
        thm("adler_enter"),
        thm("adler_blocks"),
      ]),
      exs_term([nat(0)]),
      calc(),
    ]),
  )
  let size = lemma_q(
    "adler_deferred_size",
    q(
      (
        #|∀ adler : Word[32], ∀ out : List[Word[8]], ∀ i : Num, ∀ k : Num, ∀ a : Num, ∀ b : Num,
        #|  adler_deferred(adler,out,i,k,a,b) → a < 4294967296 && b < 4294967296
      ),
    ),
    seq([rw([thm("adler_deferred")]), strip(), arw([])]),
  )
  let (_, folded) = acc.project(hsum(vec_weighted(acc.cols, adler_weights())))
  let _ = lemma_term(
    "adler_simd_fold",
    all(
      args,
      mk_imp(pred, app("adler_deferred", [adler, out, i, k, a0, folded])),
    ),
    seq([
      rw([thm("adler_simd")]),
      strip(),
      @tactics.first_assum(t => {
        @tactics.strip_assume_tac(@drule.match_mp(size)(t))
      }),
      have_tm(fits32(dots), @int.asm_arith_tac),
      asimp([thm("adler_dots_hsum")]),
    ]),
  )
  let (x, y) = row_inputs()
  let s = hsum(acc.sums)
  let t = hsum(acc.before)
  let end = add(i, nat(32))
  let next = [adler, out, end, add(k, nat(32)), a, b] + acc.advance(x, y).args()
  let plus = arith_q(
    q(
      (
        #|∀ b : Num, ∀ a : Num, ∀ k : Num, ∀ t : Num, ∀ s : Num, ∀ w : Num, ∀ r : Num,
        #|  b+a*(k+32)+(t+s)*32+(w+r) == b+a*k+t*32+w+32*(a+s)+r
      ),
    ),
  )
  let _ = lemma_term(
    "adler_simd_step",
    all(
      args,
      mk_imp(
        conjs([pred, app("<=", [end, app("LENGTH", [out])]), lt(k, nat(5521))]),
        app("adler_simd", next),
      ),
    ),
    seq([
      rw([thm("adler_simd")]),
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      have_q(q("k+32 <= 5552"), @int.asm_arith_tac),
      @tactics.mp_tac(at_term("adler_advance32", [adler, out, i, k, a0, b0])),
      @tactics.mp_tac(at_term("adler_dots_step", acc.cols + [x, y, k])),
      arw([]),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      @tactics.disch_then(t => {
        seq([
          @tactics.assume_tac(t),
          @tactics.strip_assume_tac(@drule.match_mp(size)(t)),
        ])
      }),
      have_tm(fits32(add(s, app("row_sum", [x, y]))), @int.asm_arith_tac),
      have_tm(fits32(add(t, s)), @int.asm_arith_tac),
      asimp([
        blocks,
        thm("adler_hadd"),
        thm("adler_row_hsum"),
        plus,
        arith_q(q("∀ a : Num, ∀ s : Num, ∀ r : Num, a+(s+r) == a+s+r")),
        arith_q(q("∀ k : Num, !(k+32 == 0)")),
      ]),
    ]),
  )
}

///|
fn prove_adler_math() -> Unit raise {
  let shifted = @equal.conv_rule(
    @calc_num.num_reduce_conv,
    @simp.rewrite_rule(ths([@words.thm("VAL_WORD"), @words.thm("DIMINDEX_32")]))(
      at_q("val_jushr", [q("x"), q("word(16)")], ctx=[word_var("x")]),
    ),
  )
  let _ = lemma_q(
    "adler_init_words",
    q(
      (
        #|∀ x : Word[32],
        #|  word_umod(word_and(x,word(65535)),word(65521)) == word(adler_lo(val(x))) &&
        #|  word_umod(word_jushr(x,word(16)),word(65521)) == word(adler_hi(val(x)))
      ),
    ),
    seq([
      gen(),
      @tactics.mp_tac(shifted),
      rw([]),
      strip(),
      arw([
        @words.thm("word_umod"),
        @words.thm("modular"),
        thm("adler_zmask_65535"),
        thm("val_jushr"),
        @words.thm("VAL_WORD"),
        @words.thm("DIMINDEX_32"),
        thm("adler_lo"),
        thm("adler_hi"),
      ]),
      calc(),
      rw([]),
    ]),
  )
  let _ = lemma_q(
    "adler_byte",
    q(
      (
        #|∀ adler : Word[32], ∀ xs : List[Word[8]], ∀ a : Num, ∀ b : Num, ∀ x : Word[8],
        #|  adler_chunk(xs,adler_lo(val(adler)),adler_hi(val(adler))) == (MOD(a,65521),MOD(b,65521)) →
        #|  adler_chunk(APPEND(xs,[x]),adler_lo(val(adler)),adler_hi(val(adler))) ==
        #|    (MOD(a + val(x),65521), MOD(b + (a + val(x)),65521))
      ),
    ),
    seq([
      strip(),
      have_q(
        q("MOD(val(x),65521) == val(x)"),
        seq([
          @tactics.match_mp_tac(@arith.thm("MOD_LT")),
          mp_at(thm("val_byte_bound"), [q("x")]),
          @int.arith_tac,
        ]),
      ),
      arw([
        thm("adler_chunk_append"),
        thm("adler_chunk"),
        @pair.thm("FST"),
        @pair.thm("SND"),
      ]),
      mp_at(@arith.thm("MOD_ADD_MOD"), [q("a"), q("val(x)"), q("65521")]),
      arw([]),
      @tactics.disch_then(t => seq([rw([t]), rw([@arith.thm("MOD_ADD_MOD")])])),
    ]),
  )
  def_q(
    "adler_bound",
    q("adler_bound(k) == 65520 * (k+1) + DIV(255*k*(k+1),2)"),
  )
  let _ = lemma_q(
    "adler_bound_step",
    q("∀ k : Num, adler_bound(k+1) == adler_bound(k) + (65520 + 255*(k+1))"),
    seq([
      gen(),
      rw([
        thm("adler_bound"),
        arith_q(
          q("∀ k : Num, 255*(k+1)*(k+1+1) == 2*(255*(k+1)) + 255*k*(k+1)"),
        ),
      ]),
      asimp([@arith.thm("DIV_MULT_ADD"), arith_q(q("!(2 == 0)"))]),
      @int.arith_tac,
    ]),
  )
  let _ = lemma_q(
    "adler_byte_bound",
    q(
      (
        #|∀ a : Num, ∀ b : Num, ∀ k : Num, ∀ x : Word[8],
        #|  a <= 65520 + 255*k && b <= adler_bound(k) && k < 5552 →
        #|  a + val(x) <= 65520 + 255*(k+1) &&
        #|  b + (a + val(x)) <= adler_bound(k+1) &&
        #|  a + val(x) < 4294967296 &&
        #|  b + (a + val(x)) < 4294967296
      ),
    ),
    seq([
      strip(),
      mp_at(thm("val_byte_bound"), [q("x")]),
      mp_at(thm("adler_nmax_bound"), [q("k+1")]),
      rw([@equal.gsym(thm("adler_bound")), thm("adler_bound_step")]),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn prove_adler_cursor() -> Unit raise {
  def_q(
    "adler_at",
    q(
      (
        #|adler_at((adler : Word[32]),(out : List[Word[8]]),i,a,b) == (
        #|  i <= LENGTH(out) &&
        #|  a < 65521 &&
        #|  b < 65521 &&
        #|  (∃ ys : List[Word[8]], ∃ zs : List[Word[8]],
        #|    APPEND(ys,zs) == out && LENGTH(ys) == i &&
        #|    adler_chunk(ys,adler_lo(val(adler)),adler_hi(val(adler))) == (a,b)))
      ),
    ),
  )
  def_q(
    "adler_deferred",
    q(
      (
        #|adler_deferred(adler,out,i,k,a,b) == (
        #|  adler_at(adler,out,i,MOD(a,65521),MOD(b,65521)) &&
        #|  k <= 5552 &&
        #|  a <= 65520 + 255*k &&
        #|  b <= adler_bound(k) &&
        #|  a < 4294967296 &&
        #|  b < 4294967296)
      ),
    ),
  )
  let _ = lemma_q(
    "adler_start",
    q(
      (
        #|∀ adler : Word[32], ∀ out : List[Word[8]],
        #|  adler_at(adler,out,0,adler_lo(val(adler)),adler_hi(val(adler)))
      ),
    ),
    seq([
      gen(),
      mp_at(thm("adler_seed_bounds"), [q("val(adler)")]),
      strip(),
      arw([thm("adler_at"), @arith.thm("LE_0")]),
      calc(),
      rw([]),
      exs_q([q("NIL"), q("out")]),
      rw([@lists.thm("APPEND"), @lists.thm("LENGTH"), thm("adler_chunk")]),
    ]),
  )
  let _ = lemma_q(
    "adler_enter",
    q(
      (
        #|∀ adler : Word[32], ∀ out : List[Word[8]], ∀ i : Num, ∀ a : Num, ∀ b : Num,
        #|  adler_at(adler,out,i,a,b) →
        #|  adler_deferred(adler,out,i,0,a,b)
      ),
    ),
    seq([
      gen(),
      @tactics.disch_tac,
      rw([thm("adler_deferred"), thm("adler_bound")]),
      calc(),
      @tactics.first_assum(t => {
        @tactics.mp_tac(@simp.rewrite_rule(ths([thm("adler_at")]))(t))
      }),
      strip(),
      asimp([@arith.thm("MOD_LT")]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma_q(
    "adler_next",
    q(
      (
        #|∀ adler : Word[32], ∀ out : List[Word[8]], ∀ i : Num, ∀ a : Num, ∀ b : Num, ∀ k : Num,
        #|  adler_deferred(adler,out,i,k,a,b) && k < 5552 && i < LENGTH(out) →
        #|  adler_deferred(adler,out,i+1,k+1,a+val(EL(i,out)),b+(a+val(EL(i,out))))
      ),
    ),
    seq([
      gen(),
      rw([thm("adler_deferred"), thm("adler_at")]),
      strip(),
      mp_at(thm("adler_byte_bound"), [q("a"), q("b"), q("k"), q("EL(i,out)")]),
      arw([]),
      strip(),
      asimp([@arith.thm("MOD_LT_EQ"), arith_q(q("!(65521 == 0)"))]),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(solve(@int.asm_arith_tac)),
      @logic.subst_only("out"),
      @logic.subst_only("i"),
      have_q(
        q(
          "∃ x0 : Word[8], ∃ tail : List[Word[8]], (zs : List[Word[8]]) == CONS(x0,tail)",
        ),
        seq([
          @tactics.match_mp_tac(thm("nonempty_cons")),
          both([@lists.thm("LENGTH_APPEND")]),
          @int.asm_arith_tac,
        ]),
      ),
      @tactics.pop_assum(t => @tactics.strip_assume_tac(t)),
      @logic.subst_only("zs"),
      exs_q([q("APPEND(ys,[x0])"), q("tail")]),
      rw([
        @equal.gsym(@lists.thm("APPEND_ASSOC")),
        @lists.thm("APPEND"),
        @lists.thm("LENGTH_APPEND"),
        @lists.thm("LENGTH"),
        thm("el_split"),
      ]),
      calc(),
      rw([]),
      @tactics.match_mp_tac(thm("adler_byte")),
      arw([]),
    ]),
  )
  let _ = lemma_q(
    "adler_end",
    q(
      (
        #|∀ adler : Word[32], ∀ out : List[Word[8]], ∀ i : Num, ∀ a : Num, ∀ b : Num,
        #|  adler_at(adler,out,i,a,b) && LENGTH(out) <= i →
        #|  i == LENGTH(out) &&
        #|  adler32_seed_update(val(adler),out) == 65536*b+a
      ),
    ),
    seq([
      rw([thm("adler_at")]),
      strip(),
      @logic.subst_only("out"),
      both([@lists.thm("LENGTH_APPEND")]),
      have_q(q("LENGTH(zs) == 0"), @int.asm_arith_tac),
      @tactics.pop_assum(t => {
        @tactics.subst1_tac(
          @simp.rewrite_rule(ths([@lists.thm("LENGTH_EQ_NIL")]))(t),
        )
      }),
      arw([
        @lists.thm("LENGTH"),
        @arith.thm("ADD_CLAUSES"),
        @lists.thm("APPEND_NIL"),
        thm("adler32_seed_update"),
        @pair.thm("FST"),
        @pair.thm("SND"),
      ]),
    ]),
  )
}

///|
/// Strings retained for callers that still assemble their call specs in HOL syntax.
pub let adler_mem : String = "star(pts(val((dst : Word[32])),(out : List[Word[8]])),\{frame})"

///|
pub let adler_limits : String = "(zfact : Bool) && LENGTH((out : List[Word[8]])) <= (upper : Num) && LENGTH((out : List[Word[8]])) < 2147483648 && val((dst : Word[32])) + LENGTH(out) <= 4294967296"

///|
let adler_update_pre : String = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{@logic.heap}) => args == \{values(["adler", "src", "off", "word(LENGTH((out : List[Word[8]])))"])} && (word_add(src,off) == dst && \{adler_limits}) && \{adler_mem}(h)"

///|
let adler_update_post : String = "(args : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{@logic.heap}) => args == \{values(["word(adler32_seed_update(val((adler : Word[32])),out))"])} && ((zfact : Bool)) && \{adler_mem}(h)"

///|
fn frame_var() -> Term raise {
  @kernel.mk_var(
    "fp",
    elab_type(qty("(List[Value], Num, (Num) -> Option[Word[8]]) -> Bool")),
  )
}

///|
fn adler_vars() -> Array[Term] raise {
  ["adler", "src", "off", "dst"].map(word_var) +
  [
    output(),
    num_var("upper"),
    @kernel.mk_var("zfact", @kernel.bool_ty),
    frame_var(),
  ]
}

///|
fn adler_mem_term(s : StateVars) -> Term raise {
  let pts = @proofutil.pts_term(app("val", [word_var("dst")]), output())
  @proofutil.star_term(pts, @proofutil.frame_term(frame_var(), s.gs, s.ms))
}

///|
fn adler_limit_parts() -> Array[Term] raise {
  let length = app("LENGTH", [output()])
  let end = add(app("val", [word_var("dst")]), length)
  [
    @kernel.mk_var("zfact", @kernel.bool_ty),
    app("<=", [length, num_var("upper")]),
    lt(length, @nums.mk_small_numeral(2147483648L)),
    app("<=", [end, @nums.mk_small_numeral(4294967296L)]),
  ]
}

///|
fn adler_limits_term() -> Term raise {
  conjs(adler_limit_parts())
}

///|
fn update_predicates() -> (Term, Term) raise {
  let s = state_vars()
  let args = value_var("args")
  let mem = @kernel.mk_comb(adler_mem_term(s), s.h)
  let bind = (values : Array[Term], fact : Term) => {
    @basics.list_mk_abs(
      @list.List([args, s.gs, s.ms, s.h]),
      conjs([mk_eq(args, values_term(values)), fact, mem]),
    )
  }
  let adler = word_var("adler")
  let src = word_var("src")
  let off = word_var("off")
  let dst = word_var("dst")
  let pre = bind(
    [adler, src, off, word32(app("LENGTH", [output()]))],
    conjs([mk_eq(app("word_add", [src, off]), dst), adler_limits_term()]),
  )
  let result = app("adler32_seed_update", [app("val", [adler]), output()])
  let post = bind([word32(result)], @kernel.mk_var("zfact", @kernel.bool_ty))
  (pre, post)
}

///|
fn update_zeros() -> Term raise {
  value_list(
    Array::make(4, i32_term(word32(nat(0)))) +
    Array::make(8, v128_term(vec_zero())),
  )
}

///|
fn update_body(args : Term) -> (Term, Term) raise {
  let (pre, post) = update_predicates()
  let s = state_vars()
  let zeros = update_zeros()
  let entry = s.bind(
    conjs([
      mk_eq(s.vs, value_list([])),
      mk_eq(s.lc, app("APPEND", [args, zeros])),
      apply(pre, [args, s.gs, s.ms, s.h]),
    ]),
  )
  (entry, s.bind(apply(post, [s.vs, s.gs, s.ms, s.h])))
}

///|
fn adler_temps() -> Array[Term] raise {
  [vec_var("tmp0"), vec_var("tmp1")]
}

///|
fn cursor_vars() -> Array[Term] raise {
  ["i", "a", "b"].map(num_var)
}

///|
priv enum Layout {
  Extracted
  Source
}

///|
/// The source uses 6 for s2 and 7 for count, then columns, sums, before
/// and two scratch vectors. The optimizer swaps the counters and moves
/// the scratch vectors to 10 and 15. Neither is live across rows.
fn Layout::state(
  self : Layout,
  inner : Bool,
  rank : Term,
  vector~ : Bool = false,
) -> Term raise {
  let s = state_vars()
  let adler = word_var("adler")
  let out = output()
  let length = app("LENGTH", [out])
  let i = num_var("i")
  let a = num_var("a")
  let b = num_var("b")
  let k = if inner { num_var("k") } else { nat(0) }
  let temps = adler_temps()
  let acc = if vector { accum_vars() } else { accum_zero() }
  let vars = cursor_vars() +
    (if inner { [k] } else { [] }) +
    temps +
    (if vector { acc.args() } else { [] })
  let facts = if inner {
    let args = [adler, out, i, k, a, b]
    let cursor = if vector {
      app("adler_simd", args + acc.args())
    } else {
      app("adler_deferred", args)
    }
    [cursor, mk_eq(add(app("-", [length, i]), k), num_var("outer"))]
  } else {
    [app("adler_at", [adler, out, i, a, b])]
  }
  let (scalars, vec) = match self {
    Extracted =>
      (
        [length, i, a, k, b],
        [acc.sums, acc.before, temps[0]] + acc.cols + [temps[1]],
      )
    Source => ([length, i, a, b, k], acc.cols + [acc.sums, acc.before] + temps)
  }
  let regs = [adler, word_var("dst"), word_var("off")] + scalars.map(word32)
  let locals = value_list(regs.map(i32_term) + vec.map(v128_term))
  // The invariant is a single right-associated conjunction under the binders.
  let body = conjs(
    adler_limit_parts() +
    facts +
    [rank, mk_eq(s.lc, locals), @kernel.mk_comb(adler_mem_term(s), s.h)],
  )
  s.bind(
    conjs([
      mk_eq(s.vs, value_list([])),
      @bool.list_mk_exists(@list.List(vars), body),
    ]),
  )
}

///|
fn Layout::vector_state(self : Layout, rank : Term) -> Term raise {
  self.state(true, rank, vector=true)
}

///|
fn vector_facts() -> @tactics.Tactic raise {
  seq([
    @tactics.first_assum(t => {
      if @logic.head_name(@kernel.concl(t)) != "adler_simd" {
        return @tactics.no_tac
      }
      @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("adler_simd")]))(t))
    }),
    both([@equal.gsym(@words.thm("WORD_ADD"))]),
    adler_facts(),
  ])
}

///|
fn vector_vcs() -> Array[@tactics.Tactic] raise {
  let facts = vector_facts()
  let load = seq([facts, @int.asm_arith_tac])
  let (x, y) = row_inputs()
  let acc = accum_vars()
  let k = num_var("k")
  let step = seq([
    facts,
    exs_term(
      [
        add(num_var("i"), nat(32)),
        num_var("a"),
        num_var("b"),
        add(k, nat(32)),
        x,
        y,
      ] +
      acc.advance(x, y).args(),
    ),
    val_words_tac(),
    rw([@arith.thm("ADD_CLAUSES")]),
    @tactics.repeat_tac(@tactics.conj_tac),
    @tactics.first(
      @list.List([
        solve(
          seq([
            @tactics.match_mp_tac(thm("adler_simd_step")),
            arw([]),
            @int.asm_arith_tac,
          ]),
        ),
        @int.asm_arith_tac,
      ]),
    ),
  ])
  let done = seq([
    facts,
    exs_term(cursor_vars() + [k] + adler_temps() + acc.args()),
    arw([]),
    @int.asm_arith_tac,
  ])
  [load, load, step, done]
}

///|
fn vector_rank(enter : Bool) -> @tactics.Tactic raise {
  let k = if enter { nat(0) } else { num_var("k") }
  let acc = if enter { accum_zero() } else { accum_vars() }
  let vals = cursor_vars() + [k] + adler_temps() + acc.args()
  let rank = if enter {
    nat(173)
  } else {
    app("-", [nat(173), num_var("rows")])
  }
  let rows = if enter {
    @tactics.all_tac
  } else {
    seq([
      @tactics.first_assum(t => {
        if @logic.head_name(@kernel.concl(t)) != "adler_simd" {
          return @tactics.no_tac
        }
        @tactics.strip_assume_tac(
          @simp.rewrite_rule(ths([thm("adler_simd"), thm("adler_blocks")]))(t),
        )
      }),
    ])
  }
  seq([
    strip(),
    arw([]),
    rows,
    @tactics.exists_tac(rank),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        @int.asm_arith_tac,
        seq([
          exs_term(vals),
          asimp([@arith.thm("ADD_CLAUSES"), thm("adler_simd_start")]),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
  ])
}

///|
fn fold_vcs(layout : Layout) -> Array[@tactics.Tactic] raise {
  // The source multiplies count by s1, in that order.
  let product = match layout {
    Extracted => []
    Source =>
      [
        @bool.ispecl(
          @list.List([num_var("k"), num_var("a")]),
          @arith.thm("MULT_SYM"),
        ),
      ]
  }
  let acc = accum_vars()
  let w = vec_weighted(acc.cols, adler_weights())
  let (a, b) = acc.project(hsum(w))
  let temps = adler_temps()
  let folded = seq([
    exs_term([num_var("i"), a, b, num_var("k"), w, temps[1]]),
    rw([
      @equal.gsym(@words.thm("WORD_ADD")),
      @equal.gsym(@words.thm("WORD_MUL")),
      @words.thm("word_jshl"),
      @words.thm("VAL_WORD"),
      @words.thm("DIMINDEX_32"),
    ]),
    calc(),
    rw([@words.thm("WORD_SHL_WORD")] + product),
    calc(),
    arw([
      @equal.gsym(@words.thm("WORD_ADD")),
      @equal.gsym(thm("adler_hsum")),
      arith_q(q("∀ n : Num, 32*n == n*32")),
    ]),
    @tactics.match_mp_tac(thm("adler_simd_fold")),
    arw([]),
  ])
  let empty = seq([
    vector_facts(),
    both([@equal.gsym(@words.thm("VAL_EQ"))]),
    val_words_tac(),
    @logic.subst_only("k"),
    both([]),
    @logic.split_conjs(),
    seq(acc.args().map(v => @logic.subst_only(@kernel.dest_var(v).0))),
    both([
      thm("adler_hzero"),
      thm("adler_dots_zero"),
      @arith.thm("MULT_CLAUSES"),
      @arith.thm("ADD_CLAUSES"),
    ]),
    exs_term(cursor_vars() + [nat(0)] + temps),
    arw([@arith.thm("ADD_CLAUSES")]),
    val_words_tac(),
  ])
  [folded, empty]
}

///|
fn prove_update_loops(layout : Layout, code : Term) -> Fragment raise {
  let prefix = match layout {
    Source => "adler_source_"
    Extracted => "adler_"
  }
  let args = value_var("args")
  let (pre, post) = update_body(args)
  let (init, outer, finish) = split_loop(code)
  let (_, vector, rest) = split_loop(outer)
  let (fold, inner, reduce) = split_loop(
    @lists.mk_list(@list.List(rest), @kernel.type_of(rest[0])),
  )
  let rp = assertion("rp")
  let r = num_var("r")
  let outer_rank = num_var("outer")
  let upper = num_var("upper")
  let i = num_var("i")
  let k = num_var("k")
  let length = app("LENGTH", [output()])
  let remaining = app("-", [length, i])
  let budget = app("-", [nat(5552), k])
  let ib = layout.state(true, lt(budget, r))
  let ob = layout.state(false, lt(remaining, outer_rank))
  let before = layout.state(true, mk_eq(budget, r))
  let ctx = [k, i, output()]
  let (byte_exit, row_exit) = match layout {
    Extracted =>
      (
        q("!(k < 5552 && i < LENGTH(out))"),
        q("!(k < 5521 && i+31 < LENGTH(out))"),
      )
    Source =>
      (
        q("!(i < LENGTH(out) && k < 5552)"),
        q("!(i+31 < LENGTH(out) && k < 5521)"),
      )
  }
  let after = layout.state(true, elab_term(byte_exit, ctx~))
  let params = adler_vars() + [rp]
  let vars = params + [outer_rank]
  let start = layout.state(false, mk_eq(remaining, outer_rank))
  let exit = layout.vector_state(elab_term(row_exit, ctx~))
  let progress = add(k, mul(nat(32), r))
  let rows = fragment(
    prefix + "vector_body",
    vars + [r],
    rp,
    layout.vector_state(mk_eq(progress, nat(5536))),
    @basics.dest_list(vector).to_array(),
    exit,
    [layout.vector_state(lt(nat(5536), progress)), ob, rp],
    vector_vcs(),
  ).ranked(
    prefix + "vector_loop",
    r,
    nat(173),
    start,
    vector_rank(false),
    vector_rank(true),
  )
  let tail = layout.state(true, elab_term(q("true")))
  let combine = fragment(
    prefix + "fold",
    vars,
    rp,
    exit,
    fold,
    tail,
    [ob, rp],
    fold_vcs(layout),
  )
  let body = fragment(
    prefix + "byte_body",
    vars + [r],
    rp,
    before,
    @basics.dest_list(inner).to_array(),
    after,
    [ib, ob, rp],
    adler_vcs(),
  )
  let bytes = body.ranked(
    prefix + "byte_loop",
    r,
    nat(5552),
    tail,
    adler_rank(true),
    adler_rank(true),
  )
  let complete = layout.state(false, app("<=", [length, i]))
  let rem = seq([val_words_tac(), @int.asm_arith_tac])
  let reduced_vc = seq([
    adler_facts(),
    exs_term(
      [
        i,
        app("MOD", [num_var("a"), nat(65521)]),
        app("MOD", [num_var("b"), nat(65521)]),
      ] +
      adler_temps(),
    ),
    asimp([thm("adler_zmod")]),
    @int.asm_arith_tac,
  ])
  let reduced = fragment(
    prefix + "reduce",
    vars,
    rp,
    after,
    reduce,
    complete,
    [ob, rp],
    [rem, rem, reduced_vc, reduced_vc],
  )
  let first = layout.state(false, lt(remaining, add(upper, nat(1))))
  let chunks = rows
    .then_(combine)
    .then_(bytes)
    .then_(reduced)
    .ranked(
      prefix + "chunks",
      outer_rank,
      upper,
      first,
      adler_rank(false),
      adler_rank(false),
    )
  let seed = app("val", [word_var("adler")])
  let start_vc = seq([
    exs_term([
      nat(0),
      app("adler_lo", [seed]),
      app("adler_hi", [seed]),
      vec_zero(),
      vec_zero(),
    ]),
    arw([thm("adler_start"), thm("adler_init_words"), @arith.thm("SUB_0")]),
    @int.asm_arith_tac,
  ])
  let init = fragment(
    prefix + "init",
    params + [args],
    rp,
    pre,
    init,
    first,
    [rp],
    [rem, rem, start_vc],
  )
  let finish_vc = seq([
    mp_at(thm("adler_end"), [q("adler"), q("out"), q("i"), q("a"), q("b")]),
    arw([]),
    strip(),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("adler_at")]))),
    @logic.split_conjs(),
    asimp([thm("adler_pack_words")]),
  ])
  let finish = fragment(
    prefix + "result",
    params,
    rp,
    complete,
    finish,
    post,
    [rp],
    [finish_vc],
    rws=star_rules(),
  )
  init.then_(chunks).then_(finish)
}

///|
fn adler_facts() -> @tactics.Tactic raise {
  seq([
    @tactics.first_assum(t => {
      if @logic.head_name(@kernel.concl(t)) != "adler_deferred" {
        return @tactics.no_tac
      }
      @tactics.strip_assume_tac(
        @simp.rewrite_rule(ths([thm("adler_deferred")]))(t),
      )
    }),
    @tactics.first_assum(t => {
      if @logic.head_name(@kernel.concl(t)) != "adler_at" {
        return @tactics.no_tac
      }
      @tactics.assume_tac(
        @bool.conjunct1(@simp.rewrite_rule(ths([thm("adler_at")]))(t)),
      )
    }),
    both([
      thm("adler_zand_bool"),
      thm("val_ult"),
      thm("val_ugt"),
      arith_q(q("∀ x : Num, ∀ y : Num, (x > y) == (y < x)")),
    ]),
    val_words_tac(),
    @logic.split_conjs(),
  ])
}

///|
fn adler_vcs() -> Array[@tactics.Tactic] raise {
  let facts = adler_facts()
  let i = num_var("i")
  let k = num_var("k")
  let a = add(num_var("a"), app("val", [app("EL", [i, output()])]))
  let next = seq([
    facts,
    exs_term(
      [add(i, nat(1)), a, add(num_var("b"), a), add(k, nat(1))] + adler_temps(),
    ),
    rw([@words.thm("word_zx"), @equal.gsym(@words.thm("WORD_ADD"))]),
    @tactics.repeat_tac(@tactics.conj_tac),
    @tactics.first(
      @list.List([
        solve(seq([@tactics.match_mp_tac(thm("adler_next")), arw([])])),
        @int.asm_arith_tac,
      ]),
    ),
  ])
  let done = seq([facts, exs_term(cursor_vars() + [k] + adler_temps()), arw([])])
  [seq([facts, @int.asm_arith_tac]), next, done]
}

///|
fn adler_rank(inner : Bool) -> @tactics.Tactic raise {
  let r = if inner {
    app("-", [nat(5552), num_var("k")])
  } else {
    app("-", [app("LENGTH", [output()]), num_var("i")])
  }
  let vals = cursor_vars()
  if inner {
    vals.push(num_var("k"))
  }
  seq([
    strip(),
    arw([]),
    @tactics.exists_tac(r),
    @tactics.conj_tac,
    @tactics.first(
      @list.List([
        solve(@int.asm_arith_tac),
        seq([
          exs_term(vals + adler_temps()),
          arw([@arith.thm("ADD_CLAUSES")]),
          calc(),
          asimp([thm("adler_enter")]),
        ]),
      ]),
    ),
  ])
}

///|
let shared_update : Ref[Fragment?] = Ref::{ val: None, }

///|
fn share_update(proof : Fragment) -> Unit raise {
  shared_update.val = Some(proof)
  @logic.record("adler_update_body", @bool.gen_all(proof.safe))
}

///|
/// Other closures can specialize this proof of the extracted SIMD Adler-32
/// instruction list to their own call environment and return assertion. The
/// consumer checks equality with its own extracted code in the HOL kernel.
pub fn update_proof() -> (String, String, @kernel.Thm, @kernel.Thm) raise {
  load()
  let proof = shared_update.val.unwrap()
  (adler_update_pre, adler_update_post, proof.safe, proof.term)
}

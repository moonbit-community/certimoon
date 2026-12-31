// The horizontal sum and the four dot products are natural numbers.
// Before eliminating any modular reduction, prove its individual bound.

///|
fn vec_zero() -> Term raise {
  elab_term(q("mk_v128(word(0))"))
}

///|
fn vec_bin(op : String, x : Term, y : Term) -> Term raise {
  app("v128_bin", [app(op, []), x, y])
}

///|
fn vec_un(op : String, x : Term) -> Term raise {
  app("app_unop_vec_v", [app(op, []), x])
}

///|
fn vec_add(x : Term, y : Term) -> Term raise {
  vec_bin("I32x4_add", x, y)
}

///|
fn vec_col(j : Int32, c : Term, x : Term) -> Term raise {
  let op = if j % 2 == 0 {
    "I16x8_extend_low_i8x16_u"
  } else {
    "I16x8_extend_high_i8x16_u"
  }
  vec_bin("I16x8_add", c, vec_un(op, x))
}

///|
fn vec_row(x : Term, y : Term) -> Term raise {
  let pair = (v : Term) => vec_un("I16x8_extadd_pairwise_i8x16_u", v)
  vec_un(
    "I32x4_extadd_pairwise_i16x8_u",
    vec_bin("I16x8_add", pair(x), pair(y)),
  )
}

///|
fn lane_facts(n : Int32) -> Array[@kernel.Thm] raise {
  Array::makei(n, j => @int.arith_rule(lt(nat(j), nat(n))))
}

///|
fn hsum(v : Term) -> Term raise {
  app("adler_hsum", [v])
}

///|
/// Find innermost reductions, so each bound refers only to the
/// unreduced lane values established in the previous pass.
fn lane_moduli(t : @kernel.Term, acc : Array[@kernel.Term]) -> Bool {
  guard t is Comb(f, x) else { return false }
  let l = lane_moduli(f, acc)
  let r = lane_moduli(x, acc)
  if l || r {
    return true
  }
  if f is Comb(Const("MOD", _), _) {
    if !acc.contains(t) {
      acc.push(t)
    }
    return true
  }
  false
}

///|
fn exact_lanes() -> @tactics.Tactic {
  g => {
    let mods = []
    ignore(lane_moduli(g.1, mods))
    if mods.is_empty() {
      return @tactics.all_tac(g)
    }
    let proofs = mods.map(m => {
      let x = @kernel.rand(@kernel.rator(m))
      have_tm(
        @basics.mk_eq(m, x),
        seq([@tactics.match_mp_tac(@arith.thm("MOD_LT")), @int.asm_arith_tac]),
      )
    })
    seq(proofs + [@logic.use_eqs(t => @logic.eq_of(t, "MOD")), exact_lanes()])(
      g,
    )
  }
}

///|
fn byte_bounds(x : Term, indexes : Array[Term]) -> @tactics.Tactic raise {
  seq(indexes.map(i => @tactics.assume_tac(at_term("adler_u8_bound", [x, i]))))
}

///|
fn adler_lanes() -> Unit raise {
  let four = lane_facts(4)
  let eight = lane_facts(8)
  let x = vec_var("x")
  let y = vec_var("y")
  let i = num_var("i")
  let c = vec_var("c")
  let k = num_var("k")
  define_body(
    "adler_hsum",
    [x],
    sum(Array::makei(4, j => app("v128_u32", [x, nat(j)]))),
  )
  let total = add(hsum(x), hsum(y))
  let _ = lemma_term(
    "adler_hadd",
    all([x, y], mk_imp(fits32(total), mk_eq(hsum(vec_add(x, y)), total))),
    seq([
      rw([thm("adler_hsum")]),
      strip(),
      asimp([thm("lane_i32x4_add")] + four),
      exact_lanes(),
      @int.arith_tac,
    ]),
  )
  let _ = lemma_q(
    "adler_u8_bound",
    q("∀ x : V128, ∀ i : Num, v128_u8(x,i) < 256"),
    seq([
      rw([@wasm.thm("v128_u8")]),
      gen(),
      @tactics.match_accept_tac(thm("val_byte_bound")),
    ]),
  )
  let offsets = Array::makei(4, j => {
    add(mul(nat(2), add(mul(nat(2), i), nat(j / 2))), nat(j % 2))
  })
  let bytes = Array::makei(8, j => {
    app("v128_u8", [if j < 4 { x } else { y }, add(mul(nat(4), i), nat(j % 4))])
  })
  let row = vec_row(x, y)
  let _ = lemma_term(
    "adler_four_pairs",
    all(
      [x, y, i],
      mk_imp(lt(i, nat(4)), mk_eq(app("v128_u32", [row, i]), sum(bytes))),
    ),
    seq([
      strip(),
      have_q(q("2*i < 8"), @int.asm_arith_tac),
      have_q(q("2*i+1 < 8"), @int.asm_arith_tac),
      asimp([
        thm("lane_i32x4_extadd_pairwise_i16x8_u"),
        thm("lane_i16x8_add"),
        thm("lane_i16x8_extadd_pairwise_i8x16_u"),
      ]),
      byte_bounds(x, offsets),
      byte_bounds(y, offsets),
      both([
        @arith.thm("ADD_CLAUSES"),
        arith_q(q("∀ i : Num, 2*(2*i) == 4*i")),
        arith_q(q("∀ i : Num, 2*(2*i+1) == 4*i+2")),
        arith_q(q("∀ i : Num, 4*i+2+1 == 4*i+3")),
      ]),
      exact_lanes(),
      @int.arith_tac,
    ]),
  )
  let _ = lemma_term(
    "adler_row_hsum",
    all([x, y], mk_eq(hsum(row), app("row_sum", [x, y]))),
    seq([
      gen(),
      asimp([thm("adler_hsum"), thm("adler_four_pairs"), thm("row_sum")] + four),
      calc(),
      @int.arith_tac,
    ]),
  )
  def_q(
    "adler_col",
    q("adler_col(c,k) == (∀ i : Num, i < 8 → 32*v128_u16(c,i) <= 255*k)"),
  )
  for j in 0..<2 {
    let half = if j == 0 { "low" } else { "high" }
    let index = if j == 0 { i } else { add(i, nat(8)) }
    let col = vec_col(j, c, x)
    let lane = mk_eq(
      app("v128_u16", [col, i]),
      add(app("v128_u16", [c, i]), app("v128_u8", [x, index])),
    )
    let _ = lemma_term(
      "adler_col_" + half,
      all(
        [c, x, k],
        mk_imp(
          conjs([app("adler_col", [c, k]), lt(k, nat(5521))]),
          conjs([
            app("adler_col", [col, add(k, nat(32))]),
            all([i], mk_imp(lt(i, nat(8)), lane)),
          ]),
        ),
      ),
      seq([
        rw([thm("adler_col")]),
        strip(),
        have_q(
          q("32*v128_u16(c,i) <= 255*k"),
          seq([@tactics.first_assum(t => @tactics.match_mp_tac(t)), arw([])]),
        ),
        asimp([thm("lane_i16x8_add"), thm("lane_i16x8_extend_\{half}_i8x16_u")]),
        byte_bounds(x, [add(i, nat(8 * j))]),
        both([@arith.thm("ADD_CLAUSES")]),
        exact_lanes(),
        @int.asm_arith_tac,
      ]),
    )
  }
  let _ = lemma_term(
    "adler_hzero",
    mk_eq(hsum(vec_zero()), nat(0)),
    seq([asimp([thm("adler_hsum"), thm("v128_zero32")] + four), calc()]),
  )
  let _ = lemma_term(
    "adler_col_zero",
    app("adler_col", [vec_zero(), nat(0)]),
    seq([
      rw([thm("adler_col")]),
      strip(),
      asimp([thm("v128_zero16")] + eight),
      calc(),
    ]),
  )
}

///|
/// Form the exact v128 literals in the extracted program. Their lane
/// values are checked below by the kernel, independently of the parser.
fn adler_weights() -> Array[Term] raise {
  let weights = []
  for j in 0..<4 {
    let lanes = Array::makei(8, i => (32 - 8 * j - i).to_string())
    let code = @wasm.code_of_wat("v128.const i16x8 " + lanes.join(" "))
    let instr = @basics.dest_list(code).to_array()[0]
    weights.push(@kernel.rand(@kernel.rand(instr)))
  }
  weights
}

///|
fn vec_dot(c : Term, w : Term) -> Term raise {
  vec_add(
    vec_bin("I32x4_extmul_low_i16x8_u", c, w),
    vec_bin("I32x4_extmul_high_i16x8_u", c, w),
  )
}

///|
fn vec_weighted(cols : Array[Term], ws : Array[Term]) -> Term raise {
  let d = cols.mapi((j, c) => vec_dot(c, ws[j]))
  vec_add(vec_add(d[0], d[1]), vec_add(d[2], d[3]))
}

///|
fn columns() -> Array[Term] raise {
  ["c0", "c1", "c2", "c3"].map(vec_var)
}

///|
fn col_bounds(cols : Array[Term], k : Term) -> Array[Term] raise {
  cols.map(c => app("adler_col", [c, k]))
}

///|
fn advance_cols(cols : Array[Term], x : Term, y : Term) -> Array[Term] raise {
  cols.mapi((j, c) => vec_col(j, c, if j < 2 { x } else { y }))
}

///|
fn adler_dots() -> Unit raise {
  let four = lane_facts(4)
  let eight = lane_facts(8)
  let ws = adler_weights()
  let cols = columns()
  let c = vec_var("c")
  let w = vec_var("w")
  let x = vec_var("x")
  let y = vec_var("y")
  let k = num_var("k")
  let products = Array::makei(8, i => {
    mul(app("v128_u16", [c, nat(i)]), app("v128_u16", [w, nat(i)]))
  })
  define_body("adler_dot", [c, w], sum(products))
  let d = cols.mapi((i, c) => app("adler_dot", [c, ws[i]]))
  let low = add(d[0], d[1])
  let high = add(d[2], d[3])
  define_body("adler_dots", cols, add(low, high))
  let dot = app("adler_dot", [c, w])
  let _ = lemma_term(
    "adler_dot_hsum",
    all([c, w], mk_imp(fits32(dot), mk_eq(hsum(vec_dot(c, w)), dot))),
    seq([
      rw([thm("adler_hsum"), thm("adler_dot")]),
      strip(),
      asimp(
        [
          thm("lane_i32x4_add"),
          thm("lane_i32x4_extmul_low_i16x8_u"),
          thm("lane_i32x4_extmul_high_i16x8_u"),
        ] +
        four,
      ),
      calc(),
      exact_lanes(),
      @int.arith_tac,
    ]),
  )
  let dots = app("adler_dots", cols)
  let bounds = d + [low, high]
  let _ = lemma_term(
    "adler_dots_hsum",
    all(cols, mk_imp(fits32(dots), mk_eq(hsum(vec_weighted(cols, ws)), dots))),
    seq(
      [rw([thm("adler_dots")]), strip()] +
      bounds.map(x => have_tm(fits32(x), @int.asm_arith_tac)) +
      [asimp([thm("adler_hadd"), thm("adler_dot_hsum")])],
    ),
  )
  let _ = lemma_term(
    "adler_dots_zero",
    mk_eq(app("adler_dots", Array::make(4, vec_zero())), nat(0)),
    seq([
      asimp(
        [
          thm("adler_dots"),
          thm("adler_dot"),
          thm("v128_zero16"),
          @arith.thm("MULT_CLAUSES"),
        ] +
        eight,
      ),
      calc(),
    ]),
  )
  let weights = []
  let conv = @wasm.compute_conv([])
  for w in ws {
    for i in 0..<8 {
      weights.push(conv(app("v128_u16", [w, nat(i)])))
    }
  }
  let next = advance_cols(cols, x, y)
  let steps = cols.mapi((j, c) => {
    let name = if j % 2 == 0 { "adler_col_low" } else { "adler_col_high" }
    let v = if j < 2 { x } else { y }
    @tactics.mp_tac(at_term(name, [c, v, k]))
  })
  let step = mk_eq(
    app("adler_dots", next),
    add(dots, app("row_weight", [x, y])),
  )
  let _ = lemma_term(
    "adler_dots_step",
    all(
      cols + [x, y, k],
      mk_imp(
        conjs(col_bounds(cols, k) + [lt(k, nat(5521))]),
        conjs(col_bounds(next, add(k, nat(32))) + [step]),
      ),
    ),
    seq(
      [gen(), @tactics.disch_then(t => @tactics.strip_assume_tac(t))] +
      steps +
      [
        arw([]),
        strip(),
        asimp(
          [thm("adler_dots"), thm("adler_dot"), thm("row_weight")] +
          eight +
          weights,
        ),
        calc(),
        @int.arith_tac,
      ],
    ),
  )
}

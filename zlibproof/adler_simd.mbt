// The horizontal sum and the four dot products are natural numbers.
// Before eliminating any modular reduction, prove its individual bound.

///|
let vec_zero = "mk_v128(word(0))"

///|
fn vec_add(x : String, y : String) -> String {
  "v128_bin(I32x4_add,\{x},\{y})"
}

///|
fn vec_col(j : Int, c : String, x : String) -> String {
  let half = if j % 2 == 0 { "low" } else { "high" }
  "v128_bin(I16x8_add,\{c},app_unop_vec_v(I16x8_extend_\{half}_i8x16_u,\{x}))"
}

///|
fn vec_row(x : String, y : String) -> String {
  let pair = (v : String) => "app_unop_vec_v(I16x8_extadd_pairwise_i8x16_u,\{v})"
  "app_unop_vec_v(I32x4_extadd_pairwise_i16x8_u,v128_bin(I16x8_add,\{pair(x)},\{pair(y)}))"
}

///|
fn lane_facts(n : Int) -> Array[@kernel.Thm] raise {
  let facts = []
  for j in 0..<n {
    facts.push(arith("\{j} < \{n}"))
  }
  facts
}

///|
/// Find innermost reductions, so each bound refers only to the
/// unreduced lane values established in the previous pass.
fn lane_moduli(t : @kernel.Term, acc : Array[@kernel.Term]) -> Bool {
  guard t is Comb(f,x) else { return false }
  let l = lane_moduli(f,acc)
  let r = lane_moduli(x,acc)
  if l || r { return true }
  if f is Comb(Const("MOD",_),_) {
    if !acc.contains(t) { acc.push(t) }
    return true
  }
  false
}

///|
fn exact_lanes() -> @tactics.Tactic {
  g => {
    let mods = []
    ignore(lane_moduli(g.1,mods))
    if mods.is_empty() { return @tactics.all_tac(g) }
    let proofs = mods.map(m => {
      let x = @kernel.rand(@kernel.rator(m))
      have_tm(@basics.mk_eq(m,x),seq([
        @tactics.match_mp_tac(@arith.thm("MOD_LT")),
        @int.asm_arith_tac,
      ]))
    })
    seq(proofs + [@logic.use_eqs(t => @logic.eq_of(t,"MOD")),exact_lanes()])(g)
  }
}

///|
fn byte_bounds(x : String, indexes : Array[String]) -> @tactics.Tactic raise {
  seq(indexes.map(i => @tactics.assume_tac(at("adler_u8_bound",["(\{x} : V128)",i]))))
}

///|
fn adler_lanes() -> Unit raise {
  let four = lane_facts(4)
  let eight = lane_facts(8)
  def("adler_hsum","adler_hsum(x) == " + Array::makei(4,i => "v128_u32(x,\{i})").join("+"))
  let _ = lemma(
    "adler_hadd",
    "∀ x : V128, ∀ y : V128, adler_hsum(x)+adler_hsum(y) < 4294967296 → adler_hsum(\{vec_add("x","y")}) == adler_hsum(x)+adler_hsum(y)",
    seq([
      rw([thm("adler_hsum")]), strip(),
      asimp([thm("lane_i32x4_add")] + four),
      exact_lanes(), @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "adler_u8_bound",
    "∀ x : V128, ∀ i : Num, v128_u8(x,i) < 256",
    seq([rw([@wasm.thm("v128_u8")]),gen(),@tactics.match_accept_tac(thm("val_byte_bound"))]),
  )
  let i = "(i : Num)"
  let offsets = Array::makei(4,j => "2*(2*\{i}+\{j/2})+\{j%2}")
  let _ = lemma(
    "adler_four_pairs",
    "∀ x : V128, ∀ y : V128, ∀ i : Num, i < 4 → v128_u32(\{vec_row("x","y")},i) == " +
    ["x","y"].map(v => Array::makei(4,j => "v128_u8(\{v},4*i+\{j})").join("+")).join("+"),
    seq([
      strip(),
      have("2*\{i} < 8",@int.asm_arith_tac),
      have("2*\{i}+1 < 8",@int.asm_arith_tac),
      asimp([thm("lane_i32x4_extadd_pairwise_i16x8_u"),thm("lane_i16x8_add"),thm("lane_i16x8_extadd_pairwise_i8x16_u")]),
      byte_bounds("x",offsets),byte_bounds("y",offsets),
      both([@arith.thm("ADD_CLAUSES"),
        arith("∀ i : Num, 2*(2*i) == 4*i"),
        arith("∀ i : Num, 2*(2*i+1) == 4*i+2"),
        arith("∀ i : Num, 4*i+2+1 == 4*i+3")]),
      exact_lanes(), @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "adler_row_hsum",
    "∀ x : V128, ∀ y : V128, adler_hsum(\{vec_row("x","y")}) == row_sum(x,y)",
    seq([gen(),asimp([thm("adler_hsum"),thm("adler_four_pairs"),thm("row_sum")] + four),calc(),@int.arith_tac]),
  )
  def("adler_col","adler_col(c,k) == (∀ i : Num, i < 8 → 32*v128_u16(c,i) <= 255*k)")
  for j in 0..<2 {
    let half = if j == 0 { "low" } else { "high" }
    let index = if j == 0 { "i" } else { "i+8" }
    let col = vec_col(j,"c","x")
    let lane = lemma(
      "adler_col_" + half,
      "∀ c : V128, ∀ x : V128, ∀ k : Num, adler_col(c,k) && k < 5521 → adler_col(\{col},k+32) && (∀ i : Num, i < 8 → v128_u16(\{col},i) == v128_u16(c,i)+v128_u8(x,\{index}))",
      seq([
        rw([thm("adler_col")]),strip(),
        have("32*v128_u16((c : V128),\{i}) <= 255*(k : Num)",seq([
          @tactics.first_assum(t => @tactics.match_mp_tac(t)), arw([]),
        ])),
        asimp([thm("lane_i16x8_add"),thm("lane_i16x8_extend_\{half}_i8x16_u")]),
        byte_bounds("x",["\{i}+\{8*j}"]),
        both([@arith.thm("ADD_CLAUSES")]),
        exact_lanes(),@int.asm_arith_tac,
      ]),
    )
    ignore(lane)
  }
  let _ = lemma(
    "adler_hzero",
    "adler_hsum(\{vec_zero}) == 0",
    seq([asimp([thm("adler_hsum"),thm("v128_zero32")] + four),calc()]),
  )
  let _ = lemma(
    "adler_col_zero",
    "adler_col(\{vec_zero},0)",
    seq([rw([thm("adler_col")]),strip(),asimp([thm("v128_zero16")]+eight),calc()]),
  )
}

///|
/// Form the exact v128 literals in the extracted program. Their lane
/// values are checked below by the kernel, independently of the parser.
fn adler_weights() -> Array[String] raise {
  let weights = []
  for j in 0..<4 {
    let lanes = Array::makei(8,i => (32-8*j-i).to_string())
    let code = @wasm.code_of_wat("v128.const i16x8 " + lanes.join(" "))
    let instr = @basics.dest_list(code).to_array()[0]
    weights.push(@logic.show(@kernel.rand(@kernel.rand(instr))))
  }
  weights
}

///|
fn vec_dot(c : String, w : String) -> String {
  vec_add("v128_bin(I32x4_extmul_low_i16x8_u,\{c},\{w})",
    "v128_bin(I32x4_extmul_high_i16x8_u,\{c},\{w})")
}

///|
fn vec_weighted(cols : Array[String], ws : Array[String]) -> String {
  let d = cols.mapi((j,c) => vec_dot(c,ws[j]))
  vec_add(vec_add(d[0],d[1]),vec_add(d[2],d[3]))
}

///|
let col_names : Array[String] = ["c0","c1","c2","c3"]

///|
fn vec_vars(names : Array[String]) -> String {
  names.map(x => "∀ \{x} : V128, ").join("")
}

///|
fn col_bounds(cols : Array[String], k : String) -> String {
  cols.map(c => "adler_col(\{c},\{k})").join(" && ")
}

///|
fn advance_cols(cols : Array[String], x : String, y : String) -> Array[String] {
  cols.mapi((j,c) => vec_col(j,c,if j < 2 { x } else { y }))
}

///|
fn adler_dots() -> Unit raise {
  let four = lane_facts(4)
  let eight = lane_facts(8)
  let ws = adler_weights()
  let cols = col_names
  let args = cols.join(",")
  def("adler_dot","adler_dot(c,w) == " + Array::makei(8,i => "v128_u16(c,\{i})*v128_u16(w,\{i})").join("+"))
  let d = cols.mapi((i,c) => "adler_dot(\{c},\{ws[i]})")
  def("adler_dots","adler_dots(\{args}) == (\{d[0]}+\{d[1]})+(\{d[2]}+\{d[3]})")
  let _ = lemma(
    "adler_dot_hsum",
    "∀ c : V128, ∀ w : V128, adler_dot(c,w) < 4294967296 → adler_hsum(\{vec_dot("c","w")}) == adler_dot(c,w)",
    seq([
      rw([thm("adler_hsum"),thm("adler_dot")]),strip(),
      asimp([thm("lane_i32x4_add"),thm("lane_i32x4_extmul_low_i16x8_u"),thm("lane_i32x4_extmul_high_i16x8_u")]+four),
      calc(),exact_lanes(),@int.arith_tac,
    ]),
  )
  let dots = cols.mapi((i,c) => "adler_dot((\{c} : V128),\{ws[i]})")
  let bounds = dots + ["\{dots[0]}+\{dots[1]}","\{dots[2]}+\{dots[3]}"]
  let _ = lemma(
    "adler_dots_hsum",
    vec_vars(cols) + "adler_dots(\{args}) < 4294967296 → adler_hsum(\{vec_weighted(cols,ws)}) == adler_dots(\{args})",
    seq([rw([thm("adler_dots")]),strip()] +
      bounds.map(x => have("\{x} < 4294967296",@int.asm_arith_tac)) +
      [asimp([thm("adler_hadd"),thm("adler_dot_hsum")])]),
  )
  let _ = lemma(
    "adler_dots_zero",
    "adler_dots(\{Array::make(4,vec_zero).join(",")}) == 0",
    seq([asimp([thm("adler_dots"),thm("adler_dot"),thm("v128_zero16"),@arith.thm("MULT_CLAUSES")]+eight),calc()]),
  )
  let weights = []
  let conv = @wasm.compute_conv([])
  for w in ws {
    for i in 0..<8 {
      weights.push(conv(tm("v128_u16(\{w},\{i})")))
    }
  }
  let next = advance_cols(cols,"x","y")
  let steps = cols.mapi((j,c) => {
    let name = if j % 2 == 0 { "adler_col_low" } else { "adler_col_high" }
    let v = if j < 2 { "x" } else { "y" }
    @tactics.mp_tac(at(name,["(\{c} : V128)","(\{v} : V128)","(k : Num)"]))
  })
  let _ = lemma(
    "adler_dots_step",
    vec_vars(cols+["x","y"]) + "∀ k : Num, \{col_bounds(cols,"k")} && k < 5521 → \{col_bounds(next,"k+32")} && adler_dots(\{next.join(",")}) == adler_dots(\{args})+row_weight(x,y)",
    seq([gen(),@tactics.disch_then(t => @tactics.strip_assume_tac(t))]+steps+[
      arw([]),strip(),
      asimp([thm("adler_dots"),thm("adler_dot"),thm("row_weight")]+eight+weights),
      calc(),@int.arith_tac,
    ]),
  )
}

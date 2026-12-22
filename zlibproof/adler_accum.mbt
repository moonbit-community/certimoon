// Project the six live SIMD accumulators to the existing deferred
// checksum. Each new row shifts the previous byte sum by 32 positions.

///|
let accum_names : Array[String] = ["sums","before"] + col_names

///|
let accum_args : String = accum_names.join(",")

///|
let accum_zero : String = Array::make(6,vec_zero).join(",")

///|
let accum_zero_eq : String = accum_names.map(v => "\{v} == \{vec_zero}").join(" && ")

///|
let accum_vars : String = row_vars + "∀ k : Num, ∀ a : Num, ∀ b : Num, " + vec_vars(accum_names)

///|
let accum_pred : String = "adler_simd(adler,out,i,k,a,b,\{accum_args})"

///|
fn typed_vec(x : String) -> String {
  "(\{x} : V128)"
}

///|
fn advance_accum(x : String, y : String, typed~ : Bool = false) -> Array[String] {
  let v = if typed { accum_names.map(typed_vec) } else { accum_names }
  [vec_add(v[0],vec_row(x,y)),vec_add(v[1],v[0])] +
  advance_cols(v[2:].to_owned(),x,y)
}

///|
fn adler_accumulators() -> Unit raise {
  let cols = col_names.join(",")
  let x = row_load("i")
  let y = row_load("i+16")
  let a0 = "a+adler_hsum(sums)"
  let b0 = "b+a*k+adler_hsum(before)*32+adler_dots(\{cols})"
  let projected = "adler_deferred(adler,out,i,k,\{a0},\{b0})"
  def("adler_blocks","adler_blocks(k) == (∃ rows : Num, k == 32*rows && rows <= 173)")
  let blocks = lemma(
    "adler_blocks_next",
    "∀ k : Num, adler_blocks(k) && k < 5521 → adler_blocks(k+32)",
    seq([rw([thm("adler_blocks")]),strip(),exs(["(rows : Num)+1"]),@int.asm_arith_tac]),
  )
  def("adler_simd","\{accum_pred} == (\{projected} && adler_blocks(k) && \{col_bounds(col_names,"k")} && (k == 0 → \{accum_zero_eq}))")
  let _ = lemma(
    "adler_simd_start",
    row_vars + "∀ a : Num, ∀ b : Num, adler_at(adler,out,i,a,b) → adler_simd(adler,out,i,0,a,b,\{accum_zero})",
    seq([
      strip(),
      asimp([thm("adler_simd"),thm("adler_hzero"),thm("adler_dots_zero"),thm("adler_col_zero"),
        @arith.thm("MULT_CLAUSES"),@arith.thm("ADD_CLAUSES"),thm("adler_enter"),thm("adler_blocks")]),
      exs(["0"]),calc(),
    ]),
  )
  let size = lemma(
    "adler_deferred_size",
    row_vars + "∀ k : Num, ∀ a : Num, ∀ b : Num, adler_deferred(adler,out,i,k,a,b) → a < 4294967296 && b < 4294967296",
    seq([rw([thm("adler_deferred")]),strip(),arw([])]),
  )
  let _ = lemma(
    "adler_simd_fold",
    accum_vars + "\{accum_pred} → adler_deferred(adler,out,i,k,\{a0},b+a*k+adler_hsum(before)*32+adler_hsum(\{vec_weighted(col_names,adler_weights())}))",
    seq([
      rw([thm("adler_simd")]),strip(),
      @tactics.first_assum(t => @tactics.strip_assume_tac(@drule.match_mp(size)(t))),
      have("adler_dots(\{col_names.map(typed_vec).join(",")}) < 4294967296",@int.asm_arith_tac),
      asimp([thm("adler_dots_hsum")]),
    ]),
  )
  let out = "(out : \{bs})"
  let i = "(i : Num)"
  let k = "(k : Num)"
  let a = "(a : Num)"
  let b = "(b : Num)"
  let x0 = "deserialise_v128(take(16,drop(\{i},\{out})))"
  let y0 = "deserialise_v128(take(16,drop(\{i}+16,\{out})))"
  let s = "adler_hsum((sums : V128))"
  let t = "adler_hsum((before : V128))"
  let w = "adler_dots(\{col_names.map(typed_vec).join(",")})"
  let next = advance_accum(x,y)
  let plus = arith("∀ b : Num, ∀ a : Num, ∀ k : Num, ∀ t : Num, ∀ s : Num, ∀ w : Num, ∀ r : Num, b+a*(k+32)+(t+s)*32+(w+r) == b+a*k+t*32+w+32*(a+s)+r")
  let _ = lemma(
    "adler_simd_step",
    accum_vars + "\{accum_pred} && i+32 <= LENGTH(out) && k < 5521 → adler_simd(adler,out,i+32,k+32,a,b,\{next.join(",")})",
    seq([
      rw([thm("adler_simd")]),gen(),@tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      have("\{k}+32 <= 5552",@int.asm_arith_tac),
      @tactics.mp_tac(at("adler_advance32",["(adler : Word[32])",out,i,k,"\{a}+\{s}","\{b}+\{a}*\{k}+\{t}*32+\{w}"])),
      @tactics.mp_tac(at("adler_dots_step",col_names.map(typed_vec)+[x0,y0,k])),
      arw([]),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      @tactics.disch_then(t => seq([@tactics.assume_tac(t),@tactics.strip_assume_tac(@drule.match_mp(size)(t))])),
      have("\{s}+row_sum(\{x0},\{y0}) < 4294967296",@int.asm_arith_tac),
      have("\{t}+\{s} < 4294967296",@int.asm_arith_tac),
      asimp([blocks,thm("adler_hadd"),thm("adler_row_hsum"),plus,
        arith("∀ a : Num, ∀ s : Num, ∀ r : Num, a+(s+r) == a+s+r"),
        arith("∀ k : Num, !(k+32 == 0)")]),
    ]),
  )
}

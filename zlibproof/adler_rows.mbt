// Fold a row in byte order using the same one-byte refinement as the
// scalar tail. Weight is the sum of the new prefixes, including this byte.

///|
let row_vars = "∀ adler : Word[32], ∀ out : List[Word[8]], ∀ i : Num, "

///|
fn row_load(index : String) -> String {
  "deserialise_v128(take(16,drop(\{index},out)))"
}

///|
fn row_byte(j : Int) -> String {
  let x = if j < 16 { "x" } else { "y" }
  "v128_u8(\{x},\{j % 16})"
}

///|
fn adler_rows() -> Unit raise {
  prim(
    "adler_sum",
    "adler_sum(0,(out : \{bs}),i) == 0 && adler_sum(SUC(n),out,i) == adler_sum(n,out,i) + val(EL(i+n,out))",
  )
  prim(
    "adler_weight",
    "adler_weight(0,(out : \{bs}),i) == 0 && adler_weight(SUC(n),out,i) == adler_weight(n,out,i) + adler_sum(SUC(n),out,i)",
  )
  let out = "(out : \{bs})"
  let i = "(i : Num)"
  let k = "(k : Num)"
  let n = "(n : Num)"
  let a = "(a : Num)"
  let b = "(b : Num)"
  let va = "\{a}+adler_sum(\{n},\{out},\{i})"
  let vb = "\{b}+\{n}*\{a}+adler_weight(\{n},\{out},\{i})"
  let span = lemma(
    "adler_span",
    "∀ n : Num, \{row_vars}∀ k : Num, ∀ a : Num, ∀ b : Num, adler_deferred(adler,out,i,k,a,b) && i+n <= LENGTH(out) && k+n <= 5552 → adler_deferred(adler,out,i+n,k+n,a+adler_sum(n,out,i),b+n*a+adler_weight(n,out,i))",
    @tactics.thenl(@nums.induct_tac,@list.List([
      seq([strip(),arw([thm("adler_sum"),thm("adler_weight"),@arith.thm("ADD_CLAUSES"),@arith.thm("MULT_CLAUSES")])]),
      seq([
        strip(),
        have("adler_deferred((adler : Word[32]),\{out},\{i}+\{n},\{k}+\{n},\{va},\{vb})",seq([
          @tactics.first_assum(t => @tactics.match_mp_tac(t)),
          arw([]), @int.asm_arith_tac,
        ])),
        @tactics.mp_tac(at("adler_next",["(adler : Word[32])",out,"\{i}+\{n}",va,vb,"\{k}+\{n}"])),
        @tactics.thenl(@tactics.ants_tac,@list.List([
          seq([arw([]),@int.asm_arith_tac]),
          seq([
            rw([thm("adler_weight"),thm("adler_sum"),@arith.thm("ADD1"),
              arith("∀ n : Num, ∀ a : Num, (n+1)*a == n*a+a"),@arith.thm("ADD_ASSOC")]),
            rw([arith("∀ b : Num, ∀ n : Num, ∀ a : Num, ∀ w : Num, b+n*a+w+a == b+n*a+a+w")]),
          ]),
        ])),
      ]),
    ])),
  )
  let terms = Array::makei(32,row_byte)
  let weighted = terms.mapi((j,x) => "\{32-j}*\{x}")
  def("row_sum","row_sum(x,y) == " + terms.join("+"))
  def("row_weight","row_weight(x,y) == " + weighted.join("+"))
  let x = row_load("i")
  let y = row_load("i+16")
  // Expand the fixed arity at proof construction time. Do not unroll
  // either of the variable-length checksum loops.
  let equations = [thm("adler_weight"),thm("adler_sum")]
  for j in 1..=32 {
    for f in ["adler_sum","adler_weight"] {
      let defn = @bool.conjunct2(thm(f))
      let eq = @equal.conv_rule(@calc_num.num_reduce_conv,
        @kernel.inst_rule(@list.List([(tm("\{j-1}"),tm(n))]),defn))
      equations.push(eq)
    }
  }
  let rws = [arith("∀ i : Num, i+0 == i")]
  for j in 0..<16 {
    rws.push(arith("\{j} < 16"))
    rws.push(arith("∀ i : Num, i+16+\{j} == i+\{16+j}"))
  }
  let row = lemma(
    "adler_row",
    "∀ out : List[Word[8]], ∀ i : Num, i+32 <= LENGTH(out) → adler_sum(32,out,i) == row_sum(\{x},\{y}) && adler_weight(32,out,i) == row_weight(\{x},\{y})",
    seq([
      strip(),
      have("\{i}+16 <= LENGTH(\{out})",@int.asm_arith_tac),
      have("\{i}+16+16 <= LENGTH(\{out})",@int.asm_arith_tac),
      asimp([thm("row_sum"),thm("row_weight"),thm("v128_load_byte")] + rws),
      rw(equations + rws),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "adler_advance32",
    row_vars + "∀ k : Num, ∀ a : Num, ∀ b : Num, adler_deferred(adler,out,i,k,a,b) && i+32 <= LENGTH(out) && k+32 <= 5552 → adler_deferred(adler,out,i+32,k+32,a+row_sum(\{x},\{y}),b+32*a+row_weight(\{x},\{y}))",
    seq([
      strip(),
      @tactics.mp_tac(specialize(span,["32","(adler : Word[32])",out,i,k,a,b])),
      asimp([row]),
    ]),
  )
}

// Fold a row in byte order using the same one-byte refinement as the
// scalar tail. Weight is the sum of the new prefixes, including this byte.

///|
fn row_load(index : Term) -> Term raise {
  app("deserialise_v128", [
    app("take", [nat(16), app("drop", [index, output()])]),
  ])
}

///|
fn row_inputs() -> (Term, Term) raise {
  let i = num_var("i")
  (row_load(i), row_load(add(i, nat(16))))
}

///|
fn adler_rows() -> Unit raise {
  prim_q(
    "adler_sum",
    q(
      (
        #|adler_sum(0,(out : List[Word[8]]),i) == 0 &&
        #|  adler_sum(SUC(n),out,i) == adler_sum(n,out,i) + val(EL(i+n,out))
      ),
    ),
  )
  prim_q(
    "adler_weight",
    q(
      (
        #|adler_weight(0,(out : List[Word[8]]),i) == 0 &&
        #|  adler_weight(SUC(n),out,i) == adler_weight(n,out,i) + adler_sum(SUC(n),out,i)
      ),
    ),
  )
  let adler = word_var("adler")
  let out = output()
  let i = num_var("i")
  let k = num_var("k")
  let n = num_var("n")
  let a = num_var("a")
  let b = num_var("b")
  let va = add(a, app("adler_sum", [n, out, i]))
  let vb = add(add(b, mul(n, a)), app("adler_weight", [n, out, i]))
  let span = lemma_q(
    "adler_span",
    q(
      (
        #|∀ n : Num, ∀ adler : Word[32], ∀ out : List[Word[8]], ∀ i : Num, ∀ k : Num, ∀ a : Num, ∀ b : Num,
        #|  adler_deferred(adler,out,i,k,a,b) && i+n <= LENGTH(out) && k+n <= 5552 →
        #|  adler_deferred(adler,out,i+n,k+n,a+adler_sum(n,out,i),b+n*a+adler_weight(n,out,i))
      ),
    ),
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        seq([
          strip(),
          arw([
            thm("adler_sum"),
            thm("adler_weight"),
            @arith.thm("ADD_CLAUSES"),
            @arith.thm("MULT_CLAUSES"),
          ]),
        ]),
        seq([
          strip(),
          have_tm(
            app("adler_deferred", [adler, out, add(i, n), add(k, n), va, vb]),
            seq([
              @tactics.first_assum(t => @tactics.match_mp_tac(t)),
              arw([]),
              @int.asm_arith_tac,
            ]),
          ),
          @tactics.mp_tac(
            at_term("adler_next", [adler, out, add(i, n), va, vb, add(k, n)]),
          ),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              seq([arw([]), @int.asm_arith_tac]),
              seq([
                rw([
                  thm("adler_weight"),
                  thm("adler_sum"),
                  @arith.thm("ADD1"),
                  arith_q(q("∀ n : Num, ∀ a : Num, (n+1)*a == n*a+a")),
                  @arith.thm("ADD_ASSOC"),
                ]),
                rw([
                  arith_q(
                    q(
                      "∀ b : Num, ∀ n : Num, ∀ a : Num, ∀ w : Num, b+n*a+w+a == b+n*a+a+w",
                    ),
                  ),
                ]),
              ]),
            ]),
          ),
        ]),
      ]),
    ),
  )
  let x = vec_var("x")
  let y = vec_var("y")
  let terms = Array::makei(32, j => {
    app("v128_u8", [if j < 16 { x } else { y }, nat(j % 16)])
  })
  define_body("row_sum", [x, y], sum(terms))
  define_body(
    "row_weight",
    [x, y],
    sum(terms.mapi((j, v) => mul(nat(32 - j), v))),
  )
  let (x, y) = row_inputs()
  // Expand the fixed arity at proof construction time. Do not unroll
  // either of the variable-length checksum loops.
  let equations = [thm("adler_weight"), thm("adler_sum")]
  for j in 1..<=32 {
    for f in ["adler_sum", "adler_weight"] {
      let defn = @bool.conjunct2(thm(f))
      let eq = @equal.conv_rule(
        @calc_num.num_reduce_conv,
        @kernel.inst_rule(@list.List([(nat(j - 1), n)]), defn),
      )
      equations.push(eq)
    }
  }
  let rws = [arith_q(q("∀ i : Num, i+0 == i"))]
  for j in 0..<16 {
    rws.push(@int.arith_rule(lt(nat(j), nat(16))))
    rws.push(
      @int.arith_rule(
        all([i], mk_eq(add(add(i, nat(16)), nat(j)), add(i, nat(16 + j)))),
      ),
    )
  }
  let length = app("LENGTH", [out])
  let end = add(i, nat(32))
  let within = app("<=", [end, length])
  let total = app("row_sum", [x, y])
  let weight = app("row_weight", [x, y])
  let row = lemma_term(
    "adler_row",
    all(
      [out, i],
      mk_imp(
        within,
        conjs([
          mk_eq(app("adler_sum", [nat(32), out, i]), total),
          mk_eq(app("adler_weight", [nat(32), out, i]), weight),
        ]),
      ),
    ),
    seq([
      strip(),
      have_q(q("i+16 <= LENGTH(out)"), @int.asm_arith_tac),
      have_q(q("i+16+16 <= LENGTH(out)"), @int.asm_arith_tac),
      asimp([thm("row_sum"), thm("row_weight"), thm("v128_load_byte")] + rws),
      rw(equations + rws),
      @int.arith_tac,
    ]),
  )
  let vars = [adler, out, i, k, a, b]
  let count = add(k, nat(32))
  let _ = lemma_term(
    "adler_advance32",
    all(
      vars,
      mk_imp(
        conjs([
          app("adler_deferred", vars),
          within,
          app("<=", [count, nat(5552)]),
        ]),
        app("adler_deferred", [
          adler,
          out,
          end,
          count,
          add(a, total),
          add(add(b, mul(nat(32), a)), weight),
        ]),
      ),
    ),
    seq([
      strip(),
      @tactics.mp_tac(@bool.ispecl(@list.List([nat(32)] + vars), span)),
      asimp([row]),
    ]),
  )
}

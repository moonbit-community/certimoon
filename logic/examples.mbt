// Programs verified with the rules alone: each step is a rule instance,
// glued with sl_seq, and sl_conseq where one rule's postcondition is not
// literally the next rule's precondition.

///|
/// `th` with its beta-redexes reduced.
fn beta(th : @kernel.Thm) -> @kernel.Thm raise {
  @simp.rewrite_rule(ths([]))(th)
}

///|
/// (p, bs, q) of `sl_triple(p, bs, q)`.
fn triple_parts(th : @kernel.Thm) -> (@kernel.Term, @kernel.Term, @kernel.Term) raise {
  let (_, args) = @basics.strip_comb(@kernel.concl(th))
  guard args.to_array() is [p, bs, q] else {
    raise Failure("certimoon/logic: not a triple: " + show(@kernel.concl(th)))
  }
  (p, bs, q)
}

///|
/// ⊢ ∀ vs ls gs h. a(vs, ls, gs, ms, h) → b(vs, ls, gs, ms, h): the stacks agree
/// (after reassociating appends, with `reassoc`), and the rest follows from
/// the premise. Without `reassoc`, b's stack must match a's as written:
/// MESON cannot see that vs0 ++ [x, y] is (vs0 ++ [x]) ++ [y].
fn entails(
  a : @kernel.Term,
  b : @kernel.Term,
  reassoc? : Bool = true,
) -> @kernel.Thm raise {
  let vs = tm("(vs : List[Value])")
  let ls = tm("(ls : List[Value])")
  let gs = tm("(gs : List[Value])")
  let ms = tm("(ms : Num)")
  let h = tm("(h : \{heap})")
  let app = (t : @kernel.Term) => @basics.list_mk_comb(t, @list.List([vs, ls, gs, ms, h]))
  let goal = @bool.list_mk_forall(@list.List([vs, ls, gs, ms, h]), @bool.mk_imp(app(a), app(b)))
  @tactics.prove(
    goal,
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(ths([])),
      @tactics.repeat_tac(@tactics.strip_tac),
      subst_vars(),
      if reassoc {
        @simp.rewrite_tac(ths([@equal.gsym(@lists.thm("APPEND_ASSOC")), @lists.thm("APPEND")]))
      } else {
        @tactics.all_tac
      },
      @meson.asm_meson_tac(ths([])),
    ]),
  )
}

///|
/// t1 then t2: sl_seq, after weakening t2's precondition to t1's
/// postcondition when they differ (`entails`, with `reassoc`).
fn then_rule(
  t1 : @kernel.Thm,
  t2 : @kernel.Thm,
  reassoc? : Bool = true,
) -> @kernel.Thm raise {
  let t1 = beta(t1)
  let t2 = beta(t2)
  let (_, _, q1) = triple_parts(t1)
  let (p2, _, q2) = triple_parts(t2)
  let t2 = if @basics.aconv(q1, p2) {
    t2
  } else {
    @drule.match_mp(thm("sl_conseq"))(
      @bool.conj(entails(q1, p2, reassoc~), @bool.conj(t2, entails(q2, q2, reassoc~))),
    )
  }
  @simp.rewrite_rule(ths([@lists.thm("APPEND")]))(
    @drule.match_mp(thm("sl_seq"))(@bool.conj(t1, t2)),
  )
}

///|
/// deserialise_i32 undoes serialise_i32: loading back what was stored
/// gives the value.
fn prove_roundtrip() -> @kernel.Thm raise {
  let num_of_le = lemma(
    "num_of_le_bytes",
    "∀ k : Num, ∀ n : Num, num_of_bytes(le_bytes(k, n)) == MOD(n, EXP(256, k))",
    seq([
      @nums.induct_tac,
      @simp.rewrite_tac(
        ths([
          @wasm.thm("le_bytes"),
          @wasm.thm("num_of_bytes"),
          @arith.thm("EXP"),
          @arith.thm("MOD_1"),
          @words.thm("VAL_WORD"),
          @words.thm("DIMINDEX_8"),
          @arith.thm("MOD_MULT_MOD"),
        ]),
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.asm_rewrite_tac(ths([])),
      @tactics.try_tac(@simp.rewrite_tac(ths([@arith.thm("ADD_SYM")]))),
    ]),
  )
  let bound = @equal.conv_rule(
    @calc_num.num_reduce_conv,
    @simp.rewrite_rule(ths([@words.thm("DIMINDEX_32")]))(
      @bool.ispec(tm("(v : \{w32})"), @words.thm("VAL_BOUND")),
    ),
  )
  lemma(
    "deserialise_serialise_i32",
    "∀ v : \{w32}, deserialise_i32(serialise_i32(v)) == v",
    seq([
      @tactics.gen_tac,
      @simp.rewrite_tac(ths([@wasm.thm("deserialise_i32"), @wasm.thm("serialise_i32"), num_of_le])),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.simp_tac(ths([@arith.thm("MOD_LT"), bound, @words.thm("WORD_VAL")])),
    ]),
  )
}

///|
fn prove_examples() -> Unit raise {
  let roundtrip = thm("deserialise_serialise_i32")
  // [i32.const k; i32.const v; i32.store; i32.const k; i32.load]: it loads
  // back v from val(k) + off, and the frame p still holds
  let addr = "val((k : \{w32})) + (off : Num)"
  let p = "(p : \{sassn})"
  let bs = "(bs : List[\{w8}])"
  let k = tm("ConstInt32((k : \{w32}))")
  let v = tm("ConstInt32((v : \{w32}))")
  let length = tm("LENGTH(\{bs}) == 4")
  let pre = tm(
    "(vs : List[Value]) => (ls : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => star(pts(\{addr}, \{bs}), \{p}(vs, ls, gs, ms), h)",
  )
  let const_rule = (q : @kernel.Term, c : @kernel.Term) => beta(
    @bool.ispecl(@list.List([q, c]), thm("sl_const")),
  )
  let t1 = const_rule(pre, k)
  let t2 = const_rule(triple_parts(t1).2, v)
  let vars = (xs : Array[String]) => @list.List(xs.map(tm))
  let t3 = @bool.mp(
    @bool.ispecl(
      vars([p, "(k : \{w32})", "(a : Num)", "(off : Num)", "(v : \{w32})", bs]),
      thm("sl_store_i32"),
    ),
    @kernel.assume_rule(length),
  )
  let t4 = const_rule(triple_parts(beta(t3)).2, k)
  let t5 = @bool.mp(
    @bool.ispecl(
      vars([p, "(k : \{w32})", "(a : Num)", "(off : Num)", "serialise_i32((v : \{w32}))"]),
      thm("sl_load_i32"),
    ),
    @bool.spec(tm("(v : \{w32})"), thm("serialise_i32_length")),
  )
  let th = then_rule(then_rule(then_rule(then_rule(t1, t2), t3), t4), t5)
  let th = @simp.rewrite_rule(ths([roundtrip]))(th)
  record("example_store_load", @bool.gen_all(@bool.disch(length, th)), kind="example")
  prove_example_sum()
  prove_example_fill()
  prove_example_array_sum()
  prove_example_sort()
  prove_example_call()
  prove_example_fact()
  prove_example_qsort()
  prove_example_indirect()
}

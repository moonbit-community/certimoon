///|
test "sym paths distinguish identical loops and joins, including both if arms" {
  let _ = extend_theory("sym_paths", fn() raise {
    let repeated = "Loop(Tbv(NONE),[Local_get(0),Local_set(0)])"
    let one = "V_num(ConstInt32((word(1) : \{w32})))"
    let two = "V_num(ConstInt32((word(2) : \{w32})))"
    let inv = (v : String) => {
      "(lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => lc == [\{v}] && (R : \{rty})(gs,ms,h)"
    }
    let join = (v : String) => "st(NIL,[\{v}],(R : \{rty}))"
    let arm = (n : Int32) => {
      "[EConstNum(ConstInt32(word(\{n}))),Local_set(0),\{repeated},Local_get(0),Drop]"
    }
    let post = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => vs == NIL && (R : \{rty})(gs,ms,h)"
    let straight = "[\{repeated},EConstNum(ConstInt32(word(2))),Local_set(0),\{repeated},Local_get(0)]"
    let a = sym_prove(
      "paths_sequential",
      "∀ R : \{rty}, sl_triple(\{join(one)},\{straight},st([\{two}],[\{two}],R))",
      [inv(one), inv(two)],
      [],
      afters=[join(one), join(two)],
    )
    let b = sym_prove(
      "paths_branches",
      "∀ R : \{rty}, ∀ c : \{w32}, sl_triple(st([V_num(ConstInt32(c))],[\{one}],R),[If(Tbv(NONE),\{arm(1)},\{arm(2)})],\{post})",
      [inv(one), inv(two)],
      [],
      afters=[join(one), join(two)],
    )
    assert_true(@kernel.hyp(a).is_empty() && @kernel.hyp(b).is_empty())
  })
  @testkit.check_axioms()
}

///|
test "ordinary and general chunks consume a whole control subtree" {
  let _ = extend_theory("sym_subtrees", fn() raise {
    let env = "∀ G : \{specs_ty}, ∀ fs : List[Cl], ∀ tabs : List[(Tab_t,List[V_ref])], ∀ inst : Inst, ∀ rp : \{sassn}, ∀ ls : List[\{sassn}], "
    let vars = "∀ x : Value, ∀ R : \{rty}, "
    let pre = "st(NIL,[(x : Value)],(R : \{rty}))"
    let post = "st([x],[x],R)"
    let inv = "(lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => lc == [(x : Value)] && (R : \{rty})(gs,ms,h)"
    let inner = "Loop(Tbv(NONE),[Local_get(0),Drop])"
    let prefix = "Local_get(0),Drop,Block(Tbv(NONE),[\{inner},Local_get(0),Drop])"
    let code = program("paths_chunk_code", "[\{prefix}]")
    let chunk = sym_prove(
      "paths_chunk",
      "\{vars}sl_triple(\{pre},\{code},\{pre})",
      [inv],
      [],
      afters=[pre],
    )
    let gtr = (bs : String, q : String) => {
      "\{env}\{vars}sl_triple_g(G,fs,tabs,inst,rp,\{pre},\{bs},\{q},ls)"
    }
    let gchunk = sym_prove("paths_g_chunk", gtr(code, pre), [inv], [], afters=[
      pre,
    ])
    let ordinary = "\{vars}sl_triple(\{pre},[\{prefix},Local_get(0)],\{post})"
    ignore(sym_prove("paths_ordinary", ordinary, [], [], chunks=[chunk]))
    // Existing proofs may still supply the outer Block join, the inner
    // Loop invariant and its join. The chunk skips all three.
    ignore(
      sym_prove("paths_legacy", ordinary, [inv], [], afters=[pre, pre], chunks=[
        chunk,
      ]),
    )
    for k, th in [chunk, gchunk] {
      let a = sym_prove(
        "paths_consume_\{k}",
        gtr("[\{prefix},Local_get(0)]", post),
        [],
        [],
        chunks=[th],
      )
      assert_true(@kernel.hyp(a).is_empty())
    }
    // A partial prefix must not hide the first loop, and advancing by
    // three instructions over the actual chunk must still find the last.
    ignore(
      sym_prove(
        "paths_around_chunk",
        "\{vars}sl_triple(\{pre},[Local_get(0),Drop,\{inner},\{prefix},\{inner},Local_get(0)],\{post})",
        [inv, inv],
        [],
        afters=[pre, pre],
        chunks=[chunk],
      ),
    )
  })
  @testkit.check_axioms()
}

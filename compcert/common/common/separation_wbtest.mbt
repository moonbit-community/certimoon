// Regression proofs for CompCert v3.18, common/Separation.v.

///|
test "a store in the first four bytes preserves a value in the next four" {
  load()
  let lo = "int_of_num(0)"
  let mid = "int_of_num(4)"
  let hi = "int_of_num(8)"
  let alloc = "mem_alloc(mem_empty, \{lo}, \{hi})"
  let block = "(b : Positive)"
  let m = "(m : Mem)"
  let v = "Vint(word(42))"
  let w = "Vint(word(7))"
  let spec = (name : String, args : Array[String]) =>
    @bool.specl(@list.List(args.map(tm)), thm(name))
  let whole = "sep_pure_assert(T)"
  let fresh = spec("alloc_rule", ["mem_empty", lo, hi, block, m, whole])
  let fresh = @tactics.prove(tm((
    $| \{alloc} == (\{m}, \{block}) → m_pred(sepconj(sep_range(b, \{lo}, \{hi}), \{whole}), m)
  )), seq([
    @tactics.mp_tac(fresh), rw([thm("sep_pure_assert_pred"), thm("two_power_nat")]),
    @tactics.conv_tac(@calc_num.num_reduce_conv), @tactics.conv_tac(@int.int_reduce_conv), rw([]),
  ]))
  let split = spec("range_split", [block, lo, hi, whole, mid, m])
  let split = @bool.mp(split, int_arith_rule("\{lo} <= \{mid} && \{mid} <= \{hi}"))
  let swap = @simp.rewrite_rule(ths([thm("massert_eqv_eq")]))(thm("sep_swap"))
  let exchange = (h : @kernel.Thm) =>
    @equal.conv_rule(@equal.land_conv(@simp.rewr_conv(swap)), h)
  let store = (src : @kernel.Thm, start : String, ofs : String, value : String) => {
    let cell = spec("range_contains", ["Mint32", block, ofs])
    let cell = @equal.conv_rule(@int.int_reduce_conv,
      @simp.rewrite_rule(ths([thm("size_chunk")]))(cell))
    let aligned = @tactics.prove(tm("int_divides(align_chunk(Mint32), \{ofs})"),
      seq([rw([thm("align_chunk")]), divides_num()]))
    let ready = @bool.mp(@drule.match_mp(cell)(src), aligned)
    let rule = spec("store_rule'", ["Mint32", start, block, ofs, value])
    @simp.rewrite_rule(ths([thm("val_load_result")]))(@drule.match_mp(rule)(ready))
  }
  let goal = tm((
    $|∀ m : Mem, ∀ b : Positive, \{alloc} == (m, b) →
    #|(∃ m1 : Mem, ∃ m2 : Mem,
    $|  mem_store(Mint32, m, b, \{mid}, \{v}) == SOME(m1) &&
    $|  mem_store(Mint32, m1, b, \{lo}, \{w}) == SOME(m2) &&
    $|  mem_load(Mint32, m2, b, \{lo}) == SOME(\{w}) &&
    $|  mem_load(Mint32, m2, b, \{mid}) == SOME(\{v}))
  ))
  let writes = @tactics.prove(goal, seq([
    @tactics.gen_tac, @tactics.gen_tac, @tactics.disch_then(h => {
      let parts = @bool.mp(split, @bool.mp(fresh, h))
      let first = store(exchange(parts), m, mid, v)
      let m1 = tm("(m1 : Mem)")
      let m2 = tm("(m2 : Mem)")
      @tactics.x_choose_then(m1)(a => {
        let second = store(exchange(@bool.conjunct2(a)), "(m1 : Mem)", lo, w)
        @tactics.x_choose_then(m2)(b => {
          let read = (name : String) => {
            let cell = @drule.match_mp(thm(name))(@bool.conjunct2(b))
            @drule.match_mp(thm("load_rule"))(@simp.rewrite_rule(ths([thm("sep_hasvalue")]))(cell))
          }
          seq([
            @tactics.exists_tac(m1), @tactics.exists_tac(m2),
            rw([@bool.conjunct1(a), @bool.conjunct1(b)]), meson([read("sep_pick1"), read("sep_pick2")]),
          ])
        })(second)
      })(first)
    }),
  ]))
  let actual = @equal.sym(@bool.ispec(tm(alloc), @pair.thm("PAIR")))
  let result = @drule.match_mp(writes)(actual)
  assert_true(@kernel.hyp(result).is_empty())
  assert_true(@kernel.frees(@kernel.concl(result)).is_empty())
}

///|
test "adjacent half-open byte ranges separate but a one-byte overlap does not" {
  load()
  let check = @tactics.prove(tm((
    #|∀ b : Positive,
    #|  disjoint_footprint(sep_range(b, int_of_num(0), int_of_num(4)),
    #|                     sep_range(b, int_of_num(4), int_of_num(8))) &&
    #|  !disjoint_footprint(sep_range(b, int_of_num(0), int_of_num(4)),
    #|                      sep_range(b, int_of_num(3), int_of_num(8)))
  )), seq([
    @tactics.gen_tac, rw([thm("disjoint_footprint"), thm("sep_range_footprint")]),
    @tactics.thenl(@tactics.conj_tac, @list.List([
      seq([strip(), asm_int_arith()]),
      seq([@tactics.disch_then(h =>
        @tactics.mp_tac(@bool.specl(@list.List([tm("(b : Positive)"), tm("int_of_num(3)")]), h))),
        rw([]), int_arith()]),
    ])),
  ]))
  assert_true(@kernel.hyp(check).is_empty())
  assert_true(@kernel.frees(@kernel.concl(check)).is_empty())
}

///|
/// Specialize the rules to concrete bytes with arbitrary stack, locals,
/// frame and call environment. Check the full postcondition and linear cost.
test "bulk memory total correctness" {
  load()
  let v = "(v : List[Value])"
  let l = "(l : List[Value])"
  let fp = "(fp : \{rty})"
  let env = [
    "(G : \{specs_ty})", "(fs : List[Cl])", "(tabs : List[(Tab_t,List[V_ref])])",
    "(inst : Inst)", "(rp : \{sassn})", "(ls : List[\{sassn}])",
  ]
  let w = (n : Int) => "(word(\{n}) : Word[32])"
  let bytes = (xs : Array[Int]) => {
    let data = xs.map(n => "word(\{n})").join(",")
    if xs.is_empty() { "(NIL : \{bulk_bytes})" } else { "([\{data}] : \{bulk_bytes})" }
  }
  let calc = @wasm.compute_conv([])
  let check = (copy : Bool, rule : @kernel.Thm, post : String, steps : Int) => {
    // Exercise the default symbolic dispatcher, including selection of the
    // empty-range rule and the within-region rule from their preconditions.
    let goal = @basics.dest_imp(@kernel.concl(rule)).1
    guard args_of(goal, "sl_triple", 3) is Some([pre, _, _]) else { fail("missing triple") }
    let selected = step_rule(step_rules, tm(bulk_op(copy)), pre)
    let safe = if @basics.is_imp(@kernel.concl(selected)) {
      let premise = @basics.dest_imp(@kernel.concl(selected)).0
      @bool.mp(selected, @tactics.prove(premise, @tactics.conv_tac(calc)))
    } else {
      selected
    }
    let name = bulk_op(copy).to_lower()
    let total = @drule.match_mp(term_at(thm("sl_total_" + name), env))(safe)
    let result = @simp.rewrite_rule(ths([thm("sl_total_g")]))(total)
    assert_true(@kernel.hyp(result).is_empty())
    let spec = @kernel.concl(@bool.conjunct1(result))
    let term = @kernel.concl(@bool.conjunct2(result))
    guard args_of(spec, "sl_triple_g", 9) is Some(args) else { fail("missing safety") }
    guard args_of(term, "sl_term", 6) is Some(cost) else { fail("missing bound") }
    let expected = tm("st(\{v},\{l},\{bulk_region}\{post})")
    assert_eq(@equal.rhs(@kernel.concl(calc(args[7]))), expected)
    assert_eq(@equal.rhs(@kernel.concl(calc(cost[5]))), tm("\{steps}"))
  }
  for (copy, d, x, n) in [
    (false, 8, 511, 0), (false, 2, 511, 2),
    (true, 8, 8, 0), (true, 2, 6, 2), (true, 6, 2, 2),
  ] {
    let old = bytes(Array::make(n, 0))
    let data = bytes(if n == 0 { [] } else { [17, 23] })
    let out = if copy { data } else { bytes(Array::make(n, 255)) }
    let rule = "st_" + bulk_op(copy).to_lower() + (if n == 0 { "" } else { "_nonempty" })
    let args = [w(d), w(x), w(n), v, l, old] + (if copy { [data] } else { [] }) + [fp]
    check(
      copy, term_at(thm(rule), args),
      bulk_pts(copy, "\{d}", "\{x}", out, data, "\{fp}(gs,ms)"),
      (if copy { 3 } else { 2 }) * n + 1,
    )
  }
  // The final one-past pointer wraps at the address-space boundary.
  check(
    false,
    term_at(thm("st_memory_fill_nonempty"), [
      "(word(4294967294) : Word[32])", w(1), w(2), v, l, bytes([0, 0]), fp,
    ]),
    "star(pts(4294967294,\{bytes([1, 1])}),\{fp}(gs,ms))",
    5,
  )
  let xs = bytes([9, 1, 2, 3, 4, 8])
  check(
    false,
    term_at(thm("st_memory_fill_slice"), [v, l, w(10), xs, fp, w(1), w(259), w(2)]),
    "star(pts(10,\{bytes([9, 3, 3, 3, 4, 8])}),\{fp}(gs,ms))",
    5,
  )
  let ys = bytes([9, 1, 2, 1, 2, 8])
  let src = bytes([6, 1, 2, 7])
  check(
    true,
    term_at(thm("st_memory_copy_slice"), [
      v, l, w(10), xs, fp, w(3), w(30), src, w(1), w(2),
    ]),
    "star(pts(30,\{src}),star(pts(10,\{ys}),\{fp}(gs,ms)))",
    7,
  )
  check(
    true,
    term_at(thm("st_memory_copy_within"), [v, l, w(10), xs, fp, w(3), w(1), w(2)]),
    "star(pts(10,\{ys}),\{fp}(gs,ms))",
    7,
  )
  // The structural rule has no stack information. It composes the
  // two worst-case costs at the maximum unsigned i32 length.
  let bound = step_bound(tm("[Memory_copy,Memory_fill]"))
  assert_true(@kernel.hyp(bound).is_empty())
  assert_eq(@kernel.concl(bound), tm("step_bound([Memory_copy,Memory_fill],21474836477)"))
  @testkit.check_axioms()
}

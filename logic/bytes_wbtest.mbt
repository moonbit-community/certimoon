///|
test "load8_u, store8 and the framed prefix update" {
  load()
  for
    name in [
      "st_load_byte_at", "st_store_byte_at", "st_load_byte_read", "st_store_byte_append",
      "st_arr_load_offset", "st_arr_store_offset", "prefix_untouched_suffix",
    ] {
    assert_true(@kernel.hyp(thm(name)).is_empty(), msg=name)
  }
  let region = (xs : String) => {
    "(gs : List[Value]) => (ms : Num) => star(pts(val((word(16) : Word[32])), \{xs}), (fp : \{rty})(gs, ms))"
  }
  let xs = "[(word(8) : Word[8]), word(9), word(10)]"
  let addr = "V_num(ConstInt32(word_add(word(16), word(1))))"
  for
    (store, stack, code, post, bytes) in [
      (
        "load",
        "[\{addr}]",
        "Load(T_i32, SOME((Tp_i8, U)), 0, 1)",
        "[V_num(ConstInt32(word_zx((word(10) : Word[8]))))]",
        xs,
      ),
      (
        "store",
        "[\{addr}, V_num(ConstInt32(word(267)))]",
        "Store(T_i32, SOME(Tp_i8), 0, 1)",
        "NIL",
        "[(word(8) : Word[8]), word(9), word(11)]",
      ),
    ] {
    let rule = step_rule(
      step_rules,
      tm(code),
      tm("st(\{stack}, NIL, \{region(xs)})"),
    )
    let conv = @equal.repeatc(
      @equal.changed_conv(@equal.thenc(@words.word_reduce_conv, norm_conv())),
    )
    let computed = @equal.conv_rule(conv, rule)
    let expected = conv(
      tm(
        "sl_triple(st(\{stack}, NIL, \{region(xs)}), [\{code}], st(\{post}, NIL, \{region(bytes)}))",
      ),
    )
    assert_true(
      @basics.aconv(
        @kernel.concl(computed),
        @equal.rhs(@kernel.concl(expected)),
      ),
      msg=store + ": " + show(@kernel.concl(computed)),
    )
    assert_true(@kernel.hyp(computed).is_empty())
  }
  let before = tm(
    "star(pts(0, [(word(1) : Word[8])]), star(pts(4, [(word(2) : Word[8])]), star(arr(8, [word(3)]), emp)))",
  )
  let after = @equal.rhs(@kernel.concl(focus_region(2)(before)))
  assert_true(
    @basics.aconv(
      after,
      tm(
        "star(arr(8, [word(3)]), star(pts(0, [word(1)]), star(pts(4, [word(2)]), emp)))",
      ),
    ),
  )
  let prefix = @tactics.prove(
    tm(
      "list_update(APPEND([(word(65) : Word[8])], CONS(word(0), [word(9)])), LENGTH([(word(65) : Word[8])]), word(66)) == APPEND(APPEND([word(65)], [word(66)]), [word(9)])",
    ),
    @tactics.match_accept_tac(thm("prefix_append_byte")),
  )
  assert_true(@kernel.hyp(prefix).is_empty())
  @testkit.check_axioms()
}

///|
test "i32.rem_u computes FCHECK and Adler divisors and traps at zero" {
  load()
  for d in [31, 65521, 0] {
    let expr = tm("int_rem_u((word(100000) : Word[32]), word(\{d}))")
    let normal = norm_conv()(expr)
    let rhs = @equal.rhs(@kernel.concl(normal))
    if d == 0 {
      assert_true(
        @basics.aconv(rhs, tm("(NONE : Option[Word[32]])")),
        msg=show(rhs),
      )
    } else {
      let reduced = @equal.rhs(@kernel.concl(@words.word_reduce_conv(rhs)))
      assert_true(
        @basics.aconv(reduced, tm("SOME((word(\{100000 % d}) : Word[32]))")),
        msg=show(rhs),
      )
      let step = step_rule(
        step_rules,
        tm("Binop(T_i32, Binop_i(Rem(U)))"),
        tm(
          "st([V_num(ConstInt32(word(100000))), V_num(ConstInt32(word(\{d})))], NIL, (r : \{rty}))",
        ),
      )
      let done = @equal.conv_rule(
        norm_conv(),
        @equal.conv_rule(@words.word_reduce_conv, step),
      )
      assert_true(
        head_name(@kernel.concl(done)) == "sl_triple",
        msg=show(@kernel.concl(done)),
      )
      assert_true(@kernel.hyp(done).is_empty())
    }
  }
}

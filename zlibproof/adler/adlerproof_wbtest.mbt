///|
test "the theory listing" (t : @test.Test) {
  t.write(listing())
  t.snapshot(filename="theory.md")
}

///|
test "the theory as data" (t : @test.Test) {
  t.write(listing_json())
  t.snapshot(filename="theory.json")
}

///|
test "what each theorem depends on" (t : @test.Test) {
  t.write(dependencies())
  t.snapshot(filename="dependencies.md")
}

///|
test "shared SIMD Adler-32 update proof is closed and axiom-free" {
  let (_, _, safe, term) = update_proof()
  assert_true(@kernel.hyp(safe).is_empty())
  assert_eq(@kernel.hyp(term).length(), 1)
  let body = thm("adler_update_body")
  assert_true(@kernel.hyp(body).is_empty())
  assert_true(@kernel.frees(@kernel.concl(body)).is_empty())
  @testkit.check_axioms()
}

///|
test "typed Adler predicates agree with the public string API" {
  let (pre, post, _, _) = update_proof()
  let (typed_pre, typed_post) = update_predicates()
  assert_true(@basics.aconv(adler_mem_term(state_vars()), @logic.tm(adler_mem)))
  assert_true(@basics.aconv(adler_limits_term(), @logic.tm(adler_limits)))
  assert_true(@basics.aconv(typed_pre, @logic.tm(pre)))
  assert_true(@basics.aconv(typed_post, @logic.tm(post)))
}

///|
test "typed adler32_update_func is aconv-equivalent to reference Adler source WAT" {
  let reference_source_wat =
    #|local.get 1
    #|local.get 2
    #|i32.add
    #|local.set 1
    #|local.get 0
    #|i32.const 65535
    #|i32.and
    #|i32.const 65521
    #|i32.rem_u
    #|local.set 5
    #|local.get 0
    #|i32.const 16
    #|i32.shr_u
    #|i32.const 65521
    #|i32.rem_u
    #|local.set 6
    #|loop
    #|  loop
    #|    local.get 4
    #|    i32.const 31
    #|    i32.add
    #|    local.get 3
    #|    i32.lt_u
    #|    local.get 7
    #|    i32.const 5521
    #|    i32.lt_u
    #|    i32.and
    #|    if
    #|      local.get 1
    #|      local.get 4
    #|      i32.add
    #|      v128.load offset=0 align=2**4
    #|      local.set 14
    #|      local.get 1
    #|      local.get 4
    #|      i32.add
    #|      v128.load offset=16 align=2**4
    #|      local.set 15
    #|      local.get 13
    #|      local.get 12
    #|      i32x4.add
    #|      local.set 13
    #|      local.get 8
    #|      local.get 14
    #|      i16x8.extend_low_i8x16_u
    #|      i16x8.add
    #|      local.set 8
    #|      local.get 9
    #|      local.get 14
    #|      i16x8.extend_high_i8x16_u
    #|      i16x8.add
    #|      local.set 9
    #|      local.get 10
    #|      local.get 15
    #|      i16x8.extend_low_i8x16_u
    #|      i16x8.add
    #|      local.set 10
    #|      local.get 11
    #|      local.get 15
    #|      i16x8.extend_high_i8x16_u
    #|      i16x8.add
    #|      local.set 11
    #|      local.get 12
    #|      local.get 14
    #|      i16x8.extadd_pairwise_i8x16_u
    #|      local.get 15
    #|      i16x8.extadd_pairwise_i8x16_u
    #|      i16x8.add
    #|      i32x4.extadd_pairwise_i16x8_u
    #|      i32x4.add
    #|      local.set 12
    #|      local.get 4
    #|      i32.const 32
    #|      i32.add
    #|      local.set 4
    #|      local.get 7
    #|      i32.const 32
    #|      i32.add
    #|      local.set 7
    #|      br 1
    #|    end
    #|  end
    #|  local.get 7
    #|  if
    #|    local.get 8
    #|    v128.const i32x4 0x001f0020 0x001d001e 0x001b001c 0x0019001a
    #|    i32x4.extmul_low_i16x8_u
    #|    local.get 8
    #|    v128.const i32x4 0x001f0020 0x001d001e 0x001b001c 0x0019001a
    #|    i32x4.extmul_high_i16x8_u
    #|    i32x4.add
    #|    local.get 9
    #|    v128.const i32x4 0x00170018 0x00150016 0x00130014 0x00110012
    #|    i32x4.extmul_low_i16x8_u
    #|    local.get 9
    #|    v128.const i32x4 0x00170018 0x00150016 0x00130014 0x00110012
    #|    i32x4.extmul_high_i16x8_u
    #|    i32x4.add
    #|    i32x4.add
    #|    local.get 10
    #|    v128.const i32x4 0x000f0010 0x000d000e 0x000b000c 0x0009000a
    #|    i32x4.extmul_low_i16x8_u
    #|    local.get 10
    #|    v128.const i32x4 0x000f0010 0x000d000e 0x000b000c 0x0009000a
    #|    i32x4.extmul_high_i16x8_u
    #|    i32x4.add
    #|    local.get 11
    #|    v128.const i32x4 0x00070008 0x00050006 0x00030004 0x00010002
    #|    i32x4.extmul_low_i16x8_u
    #|    local.get 11
    #|    v128.const i32x4 0x00070008 0x00050006 0x00030004 0x00010002
    #|    i32x4.extmul_high_i16x8_u
    #|    i32x4.add
    #|    i32x4.add
    #|    i32x4.add
    #|    local.set 14
    #|    local.get 6
    #|    local.get 7
    #|    local.get 5
    #|    i32.mul
    #|    i32.add
    #|    local.get 13
    #|    i32x4.extract_lane 0
    #|    local.get 13
    #|    i32x4.extract_lane 1
    #|    i32.add
    #|    local.get 13
    #|    i32x4.extract_lane 2
    #|    i32.add
    #|    local.get 13
    #|    i32x4.extract_lane 3
    #|    i32.add
    #|    i32.const 5
    #|    i32.shl
    #|    i32.add
    #|    local.get 14
    #|    i32x4.extract_lane 0
    #|    local.get 14
    #|    i32x4.extract_lane 1
    #|    i32.add
    #|    local.get 14
    #|    i32x4.extract_lane 2
    #|    i32.add
    #|    local.get 14
    #|    i32x4.extract_lane 3
    #|    i32.add
    #|    i32.add
    #|    local.set 6
    #|    local.get 5
    #|    local.get 12
    #|    i32x4.extract_lane 0
    #|    local.get 12
    #|    i32x4.extract_lane 1
    #|    i32.add
    #|    local.get 12
    #|    i32x4.extract_lane 2
    #|    i32.add
    #|    local.get 12
    #|    i32x4.extract_lane 3
    #|    i32.add
    #|    i32.add
    #|    local.set 5
    #|    v128.const i32x4 0x00000000 0x00000000 0x00000000 0x00000000
    #|    local.set 8
    #|    v128.const i32x4 0x00000000 0x00000000 0x00000000 0x00000000
    #|    local.set 9
    #|    v128.const i32x4 0x00000000 0x00000000 0x00000000 0x00000000
    #|    local.set 10
    #|    v128.const i32x4 0x00000000 0x00000000 0x00000000 0x00000000
    #|    local.set 11
    #|    v128.const i32x4 0x00000000 0x00000000 0x00000000 0x00000000
    #|    local.set 12
    #|    v128.const i32x4 0x00000000 0x00000000 0x00000000 0x00000000
    #|    local.set 13
    #|  end
    #|  loop
    #|    local.get 4
    #|    local.get 3
    #|    i32.lt_u
    #|    local.get 7
    #|    i32.const 5552
    #|    i32.lt_u
    #|    i32.and
    #|    if
    #|      local.get 6
    #|      local.get 5
    #|      local.get 1
    #|      local.get 4
    #|      i32.add
    #|      i32.load8_u offset=0 align=2**0
    #|      i32.add
    #|      local.tee 5
    #|      i32.add
    #|      local.set 6
    #|      local.get 4
    #|      i32.const 1
    #|      i32.add
    #|      local.set 4
    #|      local.get 7
    #|      i32.const 1
    #|      i32.add
    #|      local.set 7
    #|      br 1
    #|    end
    #|  end
    #|  local.get 5
    #|  i32.const 65521
    #|  i32.rem_u
    #|  local.set 5
    #|  local.get 6
    #|  i32.const 65521
    #|  i32.rem_u
    #|  local.set 6
    #|  i32.const 0
    #|  local.set 7
    #|  local.get 4
    #|  local.get 3
    #|  i32.lt_u
    #|  br_if 0
    #|end
    #|local.get 6
    #|i32.const 16
    #|i32.shl
    #|local.get 5
    #|i32.or
  assert_true(
    @basics.aconv(
      adler32_update_func.code_term(),
      @wasm.code_of_wat(reference_source_wat),
    ),
  )
}

///|
test "typed expected_func is aconv-equivalent to reference expected source WAT" {
  let reference_expected_wat =
    #|local.get 0
    #|i32.load offset=4 align=2**2
  assert_true(
    @basics.aconv(
      expected_func.code_term(),
      @wasm.code_of_wat(reference_expected_wat),
    ),
  )
}

///|
test "inline Adler program and total contract match the independent roots" {
  load()
  for name, expected in release_roots() {
    let root = thm(name)
    assert_true(@kernel.hyp(root).is_empty())
    assert_true(@kernel.frees(@kernel.concl(root)).is_empty())
    assert_true(@basics.aconv(@kernel.concl(root), expected))
  }
  @testkit.check_axioms()
}

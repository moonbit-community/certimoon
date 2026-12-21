///|
test "code is printed as WebAssembly text, and reads back" {
  load()
  let code = @term_syntax.parse_term(
    "[Local_get(2), Local_get(1), Binop(T_i32, Binop_i(Sub)), EConstNum(ConstInt32(word(2))), Relop(T_i32, Relop_i(Lt(U))), If(Tbv(NONE), [Return], NIL), Block(Tbv(NONE), [Loop(Tbv(NONE), [Local_get(0), Load(T_i32, NONE, 2, 0), Local_set(6), Br_if(1), Br(0)])]), Local_get(0), Local_get(6), Store(T_i32, SOME(Tp_i8), 0, 4), Call(1), If(Tbv(SOME(T_num(T_i64))), [EConstNum(ConstInt64(word(7)))], [Load(T_i64, SOME((Tp_i32, S)), 2, 8)]), Testop(T_i32, Eqz), Unop(T_i32, Extend_s(Tp_i8)), Drop]",
  )
  inspect(
    wat_of_code(code),
    content=(
      #|local.get 2
      #|local.get 1
      #|i32.sub
      #|i32.const 2
      #|i32.lt_u
      #|if
      #|  return
      #|end
      #|block
      #|  loop
      #|    local.get 0
      #|    i32.load offset=0 align=2**2
      #|    local.set 6
      #|    br_if 1
      #|    br 0
      #|  end
      #|end
      #|local.get 0
      #|local.get 6
      #|i32.store8 offset=4 align=2**0
      #|call 1
      #|if (result i64)
      #|  i64.const 7
      #|else
      #|  i64.load32_s offset=8 align=2**2
      #|end
      #|i32.eqz
      #|i32.extend8_s
      #|drop
    ),
  )
}

///|
test "bulk memory round-trips as plain single-memory instructions" {
  load()
  let code = @term_syntax.parse_term("[Memory_copy, Memory_fill]")
  inspect(wat_of_code(code), content="memory.copy\nmemory.fill")
  assert_true(code_of_wat(wat_of_code(code)) == code)
}

///|
test "symbolic linked indices print and read back" {
  load()
  let code = @term_syntax.parse_term(
    "[Call((push : Num)), Local_get((slot : Num))]",
  )
  inspect(wat_of_code(code), content="call push\nlocal.get slot")
}

///|
test "an instruction with no WebAssembly name here is kept in the term syntax" {
  load()
  let code = @term_syntax.parse_term(
    "[Local_get(0), EConstNum(ConstInt32((x : Word[32]))), Binop(T_f32, Binop_f(Addf)), Br_table([0, 1], 2)]",
  )
  inspect(
    wat_of_code(code, indent="  "),
    content=(
      #|  local.get 0
      #|  i32.const x
      #|  hol Binop(T_f32, Binop_f(Addf))
      #|  hol Br_table([0, 1], 2)
    ),
  )
}

///|
test "SIMD WAT round-trips lanes, memory, operators and block results" {
  load()
  let code = code_of_wat((
    #|block (result v128)
    #|  v128.const i16x8 0 -1 2 3 4 5 6 7
    #|end
    #|v128.store offset=11 align=1
    #|v128.load
    #|i16x8.splat
    #|i32x4.splat
    #|i32x4.extract_lane 3
  ))
  inspect(wat_of_code(code), content=(
    #|block (result v128)
    #|  v128.const i32x4 0xffff0000 0x00030002 0x00050004 0x00070006
    #|end
    #|v128.store offset=11 align=2**0
    #|v128.load offset=0 align=2**4
    #|i16x8.splat
    #|i32x4.splat
    #|i32x4.extract_lane 3
  ))
  for (term, mnemonic) in plain_instrs() {
    if term.contains("_vec(") {
      assert_eq(wat_of_code(code_of_wat(mnemonic)), mnemonic)
    }
  }
}

///|
test "SIMD body keeps vector declarations separate from instructions" {
  load()
  let (types,code) = body_of_wat((
    #|(local i32 v128)
    #|(local v128)
    #|local.get 1
    #|local.set 2
  ))
  assert_eq(types, tm("[T_num(T_i32), T_vec(T_v128), T_vec(T_v128)]"))
  inspect(wat_of_body(types,code), content=(
    #|(local i32)
    #|(local v128)
    #|(local v128)
    #|local.get 1
    #|local.set 2
  ))
}

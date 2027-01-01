// Unit, validation, round-trip, and corpus tests for `tools/lift_wat`.

///|
async fn expect_lift_err(
  f : async () -> Unit raise LiftError,
  substr : String,
) -> Unit {
  let got : String? = try {
    f()
    None
  } catch {
    LiftError(msg) => Some(msg)
  }
  guard got is Some(msg) else {
    abort("expected LiftError containing `\{substr}`, but succeeded")
  }
  if !msg.contains(substr) {
    abort("expected LiftError containing `\{substr}`, got: \{msg}")
  }
}

///|
async test "expand_input_paths sorts non-test .mbt and .wasm.mbt lexicographically and skips -o" {
  let root = @fs.tmpdir(prefix="lift_wat_dir_test_")
  defer @fs.remove(root, recursive=true, allow_missing=true)
  @fs.write_text(
    "\{root}/b.wasm.mbt",
    "#hol.wat\nextern \"wasm\" fn b(x : Int) -> Int =\n  #|(func (param i32) (result i32) local.get 0)\n",
  )
  @fs.write_text(
    "\{root}/aa_long.mbt",
    "#hol.wat\nextern \"wasm\" fn a(x : Int) -> Int =\n  #|(func (param i32) (result i32) local.get 0)\n",
  )
  @fs.write_text("\{root}/skip_test.mbt", "test \"skip\" {}\n")
  @fs.write_text("\{root}/skip_wbtest.mbt", "test \"skip_wb\" {}\n")
  @fs.write_text("\{root}/lifted.mbt", "// generated\n")
  @fs.write_text("\{root}/NOTES.md", "ignored\n")

  let root_real = @fs.realpath(root)
  let expanded = expand_input_paths(
    ["\{root}/"],
    Some("\{root}/lifted.mbt"),
    Some(root_real),
  ) catch {
    LiftError(msg) => fail(msg)
  }
  assert_eq(expanded.length(), 2)
  assert_eq(expanded[0].2, "aa_long.mbt")
  assert_eq(expanded[1].2, "b.wasm.mbt")

  // Explicit file colliding with -o fails loudly
  expect_lift_err(
    () => {
      ignore(
        expand_input_paths(
          ["\{root}/lifted.mbt"],
          Some("\{root}/lifted.mbt"),
          Some(root_real),
        ),
      )
    },
    "collides with input file",
  )

  // Empty directory (only test files) fails loudly
  let empty_dir = @fs.tmpdir(prefix="lift_wat_empty_dir_")
  defer @fs.remove(empty_dir, recursive=true, allow_missing=true)
  @fs.write_text("\{empty_dir}/only_test.mbt", "test \"skip\" {}\n")
  expect_lift_err(
    () => ignore(expand_input_paths([empty_dir], None, None)),
    "no non-test `.mbt` files",
  )
}

///|
async test "--check passes when in sync and detects WAT body and #borrow/#owned drift" {
  let root = @fs.tmpdir(prefix="lift_wat_check_test_")
  defer @fs.remove(root, recursive=true, allow_missing=true)
  let src_p = "\{root}/kern.wasm.mbt"
  let out_p = "\{root}/kern_wat.mbt"
  let initial_src =
    #|#hol.wat
    #|#borrow(buf)
    #|pub extern "wasm" fn peek(buf : Bytes, off : Int) -> Int =
    #|  #|(func (param i32 i32) (result i32)
    #|  #|  local.get 0
    #|  #|  local.get 1
    #|  #|  i32.add
    #|  #|  i32.load8_u)
  @fs.write_text(src_p, initial_src)

  // Generate output
  let generated = run_lift_wat(
    [root],
    out_path=Some(out_p),
    check_mode=false,
    is_private=true,
    prefix="",
    select_all=false,
    source_root=Some(root),
  ) catch {
    LiftError(msg) => fail(msg)
  }
  assert_true(generated.contains("buf : Bytes [#borrow]"))

  // --check passes cleanly
  ignore(
    run_lift_wat(
      [root],
      out_path=Some(out_p),
      check_mode=true,
      is_private=true,
      prefix="",
      select_all=false,
      source_root=Some(root),
    ) catch {
      LiftError(msg) => fail(msg)
    },
  )

  // Mutation 1: Edit WAT body (`i32.add` -> `i32.sub`) -> --check detects drift
  @fs.write_text(src_p, initial_src.replace(old="i32.add", new="i32.sub"))
  expect_lift_err(
    () => {
      ignore(
        run_lift_wat(
          [root],
          out_path=Some(out_p),
          check_mode=true,
          is_private=true,
          prefix="",
          select_all=false,
          source_root=Some(root),
        ),
      )
    },
    "is out of date",
  )

  // Mutation 2: Restore WAT body, flip `#borrow(buf)` -> `#owned(buf)` -> --check detects drift
  @fs.write_text(
    src_p,
    initial_src.replace(old="#borrow(buf)", new="#owned(buf)"),
  )
  expect_lift_err(
    () => {
      ignore(
        run_lift_wat(
          [root],
          out_path=Some(out_p),
          check_mode=true,
          is_private=true,
          prefix="",
          select_all=false,
          source_root=Some(root),
        ),
      )
    },
    "is out of date",
  )
}

///|
async test "attribute and ownership validation rejects invalid annotations and accepts valid #borrow/#owned" {
  // Valid mixed #borrow and #owned
  let valid_src =
    #|#hol.wat
    #|#borrow(src)
    #|#owned(view)
    #|extern "wasm" fn transfer(src : Bytes, view : FixedArray[Byte], n : Int) -> Int =
    #|  #|(func (param i32 i32 i32) (result i32) local.get 2)
  let lifted = lift_wat_inputs([("valid.mbt", valid_src)], "p_", false) catch {
    LiftError(msg) => fail(msg)
  }
  assert_eq(lifted.length(), 1)
  assert_eq(lifted[0].binding_name, "p_transfer_func")
  assert_eq(lifted[0].params[0].ownership, Borrow)
  assert_eq(lifted[0].params[1].ownership, Owned)
  assert_eq(lifted[0].params[2].ownership, Scalar)

  // 1. Reject `#hol.wat` on normal MoonBit function
  expect_lift_err(
    () => {
      ignore(
        lift_wat_inputs(
          [("bad.mbt", "#hol.wat\npub fn add(x : Int) -> Int { x + 1 }\n")],
          "",
          false,
        ),
      )
    },
    "only valid on embedded `extern \"wasm\"` functions",
  )

  // 2. Reject `#hol.wat` on type declaration
  expect_lift_err(
    () => {
      ignore(
        lift_wat_inputs(
          [("bad.mbt", "#hol.wat\nstruct S { x : Int }\n")],
          "",
          false,
        ),
      )
    },
    "only valid on embedded `extern \"wasm\"` functions",
  )

  // 3. Reject `#hol.wat` on intrinsic `%identity` stub
  expect_lift_err(
    () => {
      ignore(
        lift_wat_inputs(
          [
            (
              "bad.mbt", "#hol.wat\nfn cast(x : FixedArray[Byte]) -> Bytes = \"%identity\"\n",
            ),
          ],
          "",
          false,
        ),
      )
    },
    "only valid on embedded `extern \"wasm\"` functions",
  )

  // 4. Reject `#hol.wat(foo)` with arguments
  expect_lift_err(
    () => {
      ignore(
        lift_wat_inputs(
          [
            (
              "bad.mbt", "#hol.wat(name=\"f\")\nextern \"wasm\" fn f(x : Int) -> Int =\n  #|(func (param i32) (result i32) local.get 0)\n",
            ),
          ],
          "",
          false,
        ),
      )
    },
    "does not accept arguments",
  )

  // 5. Reject `#hol.wat` combined with `#hol.spec`
  expect_lift_err(
    () => {
      ignore(
        lift_wat_inputs(
          [
            (
              "bad.mbt", "#hol.wat\n#hol.spec\nextern \"wasm\" fn f(x : Int) -> Int =\n  #|(func (param i32) (result i32) local.get 0)\n",
            ),
          ],
          "",
          false,
        ),
      )
    },
    "cannot combine `#hol.wat` with `#hol.spec`",
  )

  // 6. Reject `#hol.wat` combined with `#hol.rename`
  expect_lift_err(
    () => {
      ignore(
        lift_wat_inputs(
          [
            (
              "bad.mbt", "#hol.wat\n#hol.rename(\"g\")\nextern \"wasm\" fn f(x : Int) -> Int =\n  #|(func (param i32) (result i32) local.get 0)\n",
            ),
          ],
          "",
          false,
        ),
      )
    },
    "cannot combine `#hol.wat` with `#hol.rename`",
  )

  // 7. Reject missing `#borrow` / `#owned` on `Bytes`
  expect_lift_err(
    () => {
      ignore(
        lift_wat_inputs(
          [
            (
              "bad.mbt", "#hol.wat\nextern \"wasm\" fn f(src : Bytes) -> Int =\n  #|(func (param i32) (result i32) local.get 0)\n",
            ),
          ],
          "",
          false,
        ),
      )
    },
    "missing explicit `#borrow(src)` or `#owned(src)`",
  )

  // 8. Reject missing `#borrow` / `#owned` on `FixedArray[Byte]`
  expect_lift_err(
    () => {
      ignore(
        lift_wat_inputs(
          [
            (
              "bad.mbt", "#hol.wat\nextern \"wasm\" fn f(work : FixedArray[Byte]) -> Int =\n  #|(func (param i32) (result i32) local.get 0)\n",
            ),
          ],
          "",
          false,
        ),
      )
    },
    "missing explicit `#borrow(work)` or `#owned(work)`",
  )

  // 9. Reject ambiguous `#borrow(src)` + `#owned(src)` on same parameter
  expect_lift_err(
    () => {
      ignore(
        lift_wat_inputs(
          [
            (
              "bad.mbt", "#hol.wat\n#borrow(src)\n#owned(src)\nextern \"wasm\" fn f(src : Bytes) -> Int =\n  #|(func (param i32) (result i32) local.get 0)\n",
            ),
          ],
          "",
          false,
        ),
      )
    },
    "ambiguous ownership",
  )

  // 10. Reject `#borrow` on scalar `Int` parameter or unknown parameter
  expect_lift_err(
    () => {
      ignore(
        lift_wat_inputs(
          [
            (
              "bad.mbt", "#hol.wat\n#borrow(x)\nextern \"wasm\" fn f(x : Int) -> Int =\n  #|(func (param i32) (result i32) local.get 0)\n",
            ),
          ],
          "",
          false,
        ),
      )
    },
    "not valid on scalar parameter",
  )
  expect_lift_err(
    () => {
      ignore(
        lift_wat_inputs(
          [
            (
              "bad.mbt", "#hol.wat\n#borrow(ghost)\nextern \"wasm\" fn f(x : Int) -> Int =\n  #|(func (param i32) (result i32) local.get 0)\n",
            ),
          ],
          "",
          false,
        ),
      )
    },
    "unknown parameter `ghost`",
  )

  // 11. Reject duplicate lifted binding names
  expect_lift_err(
    () => {
      let s = "#hol.wat\nextern \"wasm\" fn same(x : Int) -> Int =\n  #|(func (param i32) (result i32) local.get 0)\n"
      ignore(lift_wat_inputs([("a.mbt", s), ("b.mbt", s)], "", false))
    },
    "duplicate lifted binding name `same_func`",
  )

  // 12. Reject WAT vs MoonBit FFI signature mismatch
  expect_lift_err(
    () => {
      ignore(
        lift_wat_inputs(
          [
            (
              "bad.mbt", "#hol.wat\nextern \"wasm\" fn f(x : Int) -> Int =\n  #|(func (param i64) (result i32) i32.const 0)\n",
            ),
          ],
          "",
          false,
        ),
      )
    },
    "do not match MoonBit FFI parameters",
  )
}

///|
async test "rejects unsupported Wasm instructions, invalid types/alignments, and disabled proposals (call, globals, unsupported SIMD, relaxed SIMD, memidx != 0)" {
  let fe = default_wat_frontend()

  // Reject `call`
  expect_lift_err(
    () => {
      ignore(
        (fe.assemble)(
          "(func (param i32) (result i32) local.get 0 call 0)", "test.mbt:1:1", "bad_call",
        ),
      )
    },
    "unsupported instruction `call`",
  )

  // Reject smuggled `(global ...)` + `global.get`
  expect_lift_err(
    () => {
      ignore(
        (fe.assemble)(
          "(global i32 (i32.const 0)) (func (result i32) global.get 0)", "test.mbt:1:1",
          "bad_global",
        ),
      )
    },
    "globals are not permitted",
  )

  // Reject SIMD opcode outside WasmCert subset (`i8x16.swizzle`)
  expect_lift_err(
    () => {
      ignore(
        (fe.assemble)(
          "(func (param v128 v128) (result v128) local.get 0 local.get 1 i8x16.swizzle)",
          "test.mbt:1:1", "bad_simd",
        ),
      )
    },
    "unsupported SIMD opcode",
  )

  // Reject disabled proposal (`relaxed-simd` opcode `i8x16.relaxed_swizzle`)
  expect_lift_err(
    () => {
      ignore(
        (fe.assemble)(
          "(func (param v128 v128) (result v128) local.get 0 local.get 1 i8x16.relaxed_swizzle)",
          "test.mbt:1:1", "bad_relaxed_simd",
        ),
      )
    },
    "`wasm-tools validate` failed",
  )

  // Reject stack type mismatch (`i64.const 0` for `(result i32)`)
  expect_lift_err(
    () => {
      ignore(
        (fe.assemble)(
          "(func (result i32) i64.const 0)", "test.mbt:1:1", "bad_type",
        ),
      )
    },
    "`wasm-tools validate` failed",
  )

  // Reject over-aligned load (`i32.load align=8`)
  expect_lift_err(
    () => {
      ignore(
        (fe.assemble)(
          "(func (result i32) i32.const 0 i32.load align=8)", "test.mbt:1:1", "bad_align",
        ),
      )
    },
    "`wasm-tools validate` failed",
  )

  // Reject out-of-range SIMD lane index (`i32x4.extract_lane 4`)
  expect_lift_err(
    () => {
      ignore(
        (fe.assemble)(
          "(func (param v128) (result i32) local.get 0 i32x4.extract_lane 4)", "test.mbt:1:1",
          "bad_lane",
        ),
      )
    },
    "`wasm-tools validate` failed",
  )

  // Reject `memidx != 0` in binary memarg (multi-memory bit 0x40 with memidx = 1)
  // Minimal Wasm binary with 1 memory, type () -> i32, body: i32.const 0; i32.load (align=0x42, memidx=1, offset=0); end
  let bad_mem_bin = Bytes::from_array([
    b'\x00', b'a', b's', b'm', b'\x01', b'\x00', b'\x00', b'\x00',
    // Type section (id=1, len=5): 1 type () -> (i32)
     b'\x01', b'\x05', b'\x01', b'\x60', b'\x00', b'\x01', b'\x7F',
    // Function section (id=3, len=2): 1 func of type 0
     b'\x03', b'\x02', b'\x01', b'\x00',
    // Memory section (id=5, len=3): 1 memory (min=1)
     b'\x05', b'\x03', b'\x01', b'\x00', b'\x01',
    // Code section (id=10, len=10): 1 body (len=8): 0 locals, i32.const 0, i32.load (0x42, mem=1, off=0), end
     b'\x0A', b'\x0A', b'\x01', b'\x08', b'\x00', b'\x41', b'\x00', b'\x28', b'\x42',
    b'\x01', b'\x00', b'\x0B',
  ])
  expect_lift_err(
    () => {
      ignore(decode_wasm_func_binary(bad_mem_bin, "test.mbt:1:1", "bad_memidx"))
    },
    "unsupported non-zero memory index `1`",
  )
}

///|
async test "binary decoding and emission round-trip across scalar, bulk-memory, and WasmCert SIMD instructions" {
  let wasm_tools = resolve_wasm_tools_bin()
  let wat =
    #|(func (param i32 i64 f32 f64 v128 funcref externref) (result i32 v128)
    #|  (local i32 i64 f32 f64 v128)
    #|  nop
    #|  i32.const 0
    #|  if
    #|    unreachable
    #|  end
    #|  i32.const 0
    #|  drop
    #|  i32.const 10
    #|  i32.const 20
    #|  i32.const 1
    #|  select
    #|  drop
    #|  local.get 4
    #|  local.get 4
    #|  i32.const 1
    #|  select (result v128)
    #|  drop
    #|  ref.null func
    #|  ref.is_null
    #|  drop
    #|  ref.null extern
    #|  ref.is_null
    #|  drop
    #|  (block
    #|    (loop (result i32)
    #|      local.get 0
    #|      local.get 0
    #|      (if (param i32) (result i32)
    #|        (then
    #|          local.get 0
    #|          br_if 0
    #|          drop
    #|          br 2)
    #|        (else
    #|          drop
    #|          i32.const 0
    #|          br_table 1 2 1))
    #|      drop
    #|      i32.const 7)
    #|    drop)
    #|  (if (local.get 0) (then (return (i32.const 0) (local.get 4))))
    #|  ;; Scalar loads & stores
    #|  i32.const 0
    #|  i32.load offset=1024 align=4
    #|  drop
    #|  i32.const 0
    #|  i64.load offset=8 align=8
    #|  drop
    #|  i32.const 0
    #|  f32.load offset=4 align=4
    #|  drop
    #|  i32.const 0
    #|  f64.load offset=16 align=8
    #|  drop
    #|  i32.const 0
    #|  i32.load8_s
    #|  i32.const 0
    #|  i32.load8_u
    #|  i32.add
    #|  i32.const 0
    #|  i32.load16_s
    #|  i32.const 0
    #|  i32.load16_u
    #|  i32.add
    #|  i32.add
    #|  local.tee 7
    #|  local.set 7
    #|  i32.const 0
    #|  i64.load8_s
    #|  i32.const 0
    #|  i64.load8_u
    #|  i64.add
    #|  i32.const 0
    #|  i64.load16_s
    #|  i32.const 0
    #|  i64.load16_u
    #|  i64.add
    #|  i64.add
    #|  i32.const 0
    #|  i64.load32_s
    #|  i32.const 0
    #|  i64.load32_u
    #|  i64.add
    #|  i64.add
    #|  local.set 8
    #|  i32.const 0
    #|  local.get 7
    #|  i32.store offset=4
    #|  i32.const 0
    #|  local.get 8
    #|  i64.store offset=8
    #|  i32.const 0
    #|  local.get 2
    #|  f32.store
    #|  i32.const 0
    #|  local.get 3
    #|  f64.store
    #|  i32.const 0
    #|  local.get 7
    #|  i32.store8
    #|  i32.const 0
    #|  local.get 7
    #|  i32.store16
    #|  i32.const 0
    #|  local.get 8
    #|  i64.store8
    #|  i32.const 0
    #|  local.get 8
    #|  i64.store16
    #|  i32.const 0
    #|  local.get 8
    #|  i64.store32
    #|  ;; Bulk memory
    #|  memory.size
    #|  memory.grow
    #|  drop
    #|  i32.const 0
    #|  i32.const 0
    #|  i32.const 16
    #|  memory.fill
    #|  i32.const 16
    #|  i32.const 0
    #|  i32.const 16
    #|  memory.copy
    #|  ;; Boundary constants, arithmetic, comparisons, conversions, sign-ext, reinterpret, trunc_sat
    #|  f32.const 0x1.5p+2
    #|  f32.abs
    #|  f32.neg
    #|  f32.ceil
    #|  f32.floor
    #|  f32.trunc
    #|  f32.nearest
    #|  f32.sqrt
    #|  local.get 2
    #|  f32.add
    #|  local.get 2
    #|  f32.sub
    #|  local.get 2
    #|  f32.mul
    #|  local.get 2
    #|  f32.div
    #|  local.get 2
    #|  f32.min
    #|  local.get 2
    #|  f32.max
    #|  local.get 2
    #|  f32.copysign
    #|  local.set 9
    #|  f64.const -0x1.25p+3
    #|  f64.abs
    #|  f64.neg
    #|  f64.ceil
    #|  f64.floor
    #|  f64.trunc
    #|  f64.nearest
    #|  f64.sqrt
    #|  local.get 3
    #|  f64.add
    #|  local.get 3
    #|  f64.sub
    #|  local.get 3
    #|  f64.mul
    #|  local.get 3
    #|  f64.div
    #|  local.get 3
    #|  f64.min
    #|  local.get 3
    #|  f64.max
    #|  local.get 3
    #|  f64.copysign
    #|  local.set 10
    #|  i32.const -2147483648
    #|  i32.const -1
    #|  i32.const -306674912
    #|  i32.xor
    #|  i32.or
    #|  i32.clz
    #|  i32.ctz
    #|  i32.popcnt
    #|  i32.const 3
    #|  i32.div_s
    #|  i32.const 3
    #|  i32.div_u
    #|  i32.const 3
    #|  i32.rem_s
    #|  i32.const 3
    #|  i32.rem_u
    #|  i32.const 1
    #|  i32.shr_s
    #|  i32.const 1
    #|  i32.rotl
    #|  i32.const 1
    #|  i32.rotr
    #|  i32.extend8_s
    #|  i32.extend16_s
    #|  f32.reinterpret_i32
    #|  i32.reinterpret_f32
    #|  f32.convert_i32_s
    #|  i32.trunc_sat_f32_s
    #|  f32.convert_i32_u
    #|  i32.trunc_sat_f32_u
    #|  f64.convert_i32_s
    #|  i32.trunc_sat_f64_s
    #|  f64.convert_i32_u
    #|  i32.trunc_sat_f64_u
    #|  local.set 7
    #|  i64.const -9223372036854775808
    #|  i64.const -1
    #|  i64.xor
    #|  i64.clz
    #|  i64.ctz
    #|  i64.popcnt
    #|  i64.extend8_s
    #|  i64.extend16_s
    #|  i64.extend32_s
    #|  f64.reinterpret_i64
    #|  i64.reinterpret_f64
    #|  f32.convert_i64_s
    #|  i64.trunc_sat_f32_s
    #|  f32.convert_i64_u
    #|  i64.trunc_sat_f32_u
    #|  f64.convert_i64_s
    #|  i64.trunc_sat_f64_s
    #|  f64.convert_i64_u
    #|  i64.trunc_sat_f64_u
    #|  i32.wrap_i64
    #|  i64.extend_i32_s
    #|  i32.wrap_i64
    #|  i64.extend_i32_u
    #|  local.set 8
    #|  ;; SIMD loads, stores, lane ops, splats, and WasmCert vector arithmetic
    #|  v128.const i8x16 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    #|  drop
    #|  v128.const i8x16 32 0 31 0 30 0 29 0 28 0 27 0 26 0 25 255
    #|  i16x8.extend_low_i8x16_u
    #|  local.get 4
    #|  i16x8.extend_high_i8x16_u
    #|  i16x8.add
    #|  local.get 4
    #|  i16x8.extadd_pairwise_i8x16_u
    #|  i16x8.add
    #|  local.tee 11
    #|  i32x4.extadd_pairwise_i16x8_u
    #|  local.get 11
    #|  local.get 11
    #|  i32x4.extmul_low_i16x8_u
    #|  local.get 11
    #|  local.get 11
    #|  i32x4.extmul_high_i16x8_u
    #|  i32x4.add
    #|  i32x4.add
    #|  local.set 11
    #|  i32.const 0
    #|  v128.load offset=16
    #|  drop
    #|  i32.const 0
    #|  v128.load8x8_s
    #|  drop
    #|  i32.const 0
    #|  v128.load8x8_u
    #|  drop
    #|  i32.const 0
    #|  v128.load16x4_s
    #|  drop
    #|  i32.const 0
    #|  v128.load16x4_u
    #|  drop
    #|  i32.const 0
    #|  v128.load32x2_s
    #|  drop
    #|  i32.const 0
    #|  v128.load32x2_u
    #|  drop
    #|  i32.const 0
    #|  v128.load8_splat
    #|  drop
    #|  i32.const 0
    #|  v128.load16_splat
    #|  drop
    #|  i32.const 0
    #|  v128.load32_splat
    #|  drop
    #|  i32.const 0
    #|  v128.load64_splat
    #|  drop
    #|  i32.const 0
    #|  v128.load32_zero
    #|  drop
    #|  i32.const 0
    #|  v128.load64_zero
    #|  drop
    #|  i32.const 0
    #|  local.get 11
    #|  v128.load8_lane 3
    #|  local.set 11
    #|  i32.const 0
    #|  local.get 11
    #|  v128.load16_lane 2
    #|  local.set 11
    #|  i32.const 0
    #|  local.get 11
    #|  v128.load32_lane 1
    #|  local.set 11
    #|  i32.const 0
    #|  local.get 11
    #|  v128.load64_lane 0
    #|  local.set 11
    #|  i32.const 0
    #|  local.get 11
    #|  v128.store
    #|  i32.const 0
    #|  local.get 11
    #|  v128.store8_lane 7
    #|  i32.const 0
    #|  local.get 11
    #|  v128.store16_lane 5
    #|  i32.const 0
    #|  local.get 11
    #|  v128.store32_lane 2
    #|  i32.const 0
    #|  local.get 11
    #|  v128.store64_lane 1
    #|  local.get 0
    #|  i8x16.splat
    #|  i8x16.extract_lane_s 1
    #|  i8x16.splat
    #|  i8x16.extract_lane_u 2
    #|  i16x8.splat
    #|  i16x8.extract_lane_s 1
    #|  i16x8.splat
    #|  i16x8.extract_lane_u 2
    #|  i32x4.splat
    #|  i32x4.extract_lane 3
    #|  local.set 7
    #|  local.get 11
    #|  local.get 7
    #|  i8x16.replace_lane 4
    #|  local.get 7
    #|  i16x8.replace_lane 3
    #|  local.get 7
    #|  i32x4.replace_lane 1
    #|  local.set 11
    #|  local.get 1
    #|  i64x2.splat
    #|  local.get 1
    #|  i64x2.replace_lane 0
    #|  i64x2.extract_lane 1
    #|  drop
    #|  local.get 2
    #|  f32x4.splat
    #|  local.get 2
    #|  f32x4.replace_lane 2
    #|  f32x4.extract_lane 2
    #|  drop
    #|  local.get 3
    #|  f64x2.splat
    #|  local.get 3
    #|  f64x2.replace_lane 1
    #|  f64x2.extract_lane 1
    #|  drop
    #|  local.get 7
    #|  local.get 11)
  let fn_ = assemble_validate_and_decode_wat(
    wasm_tools, wat, "roundtrip.wat:1:1", "all_families",
  ) catch {
    LiftError(msg) => fail(msg)
  }
  assert_eq(fn_.params, [I32, I64, F32, F64, V128, FuncRef, ExternRef])
  assert_eq(fn_.results, [I32, V128])
  assert_eq(fn_.locals, [I32, I64, F32, F64, V128])
  assert_true(fn_.body.contains(I32Const(0x8000_0000U)))
  assert_true(fn_.body.contains(I32Const(0xFFFF_FFFFU)))
  assert_true(fn_.body.contains(I32Const(0xEDB8_8320U)))
  assert_true(fn_.body.contains(I64Const(0x8000_0000_0000_0000UL)))
  assert_true(fn_.body.contains(I64Const(0xFFFF_FFFF_FFFF_FFFFUL)))
  assert_true(fn_.body.contains(MemoryCopy(dst_mem=0, src_mem=0)))
  assert_true(fn_.body.contains(MemoryFill(0)))

  // Emit as MoonBit and verify `moonbitlang/parser` parses the emitted code with 0 errors
  let emitted = emit_moonbit(
    [
      {
        source_label: "roundtrip.mbt",
        fn_name: "all_families",
        binding_name: "all_families_func",
        params: [],
        return_mbt_ty: "(Int, V128)",
        func: fn_,
      },
    ],
    is_private=true,
  )
  let (_, reports) = @parser.parse_string(emitted, name="emitted.mbt")
  assert_true(reports.is_empty())
}

///|
async test "corpus smoke test: all 60 extern wasm functions across all 8 zlib.wasm packages are annotated #hol.wat and decode cleanly" {
  let pkgs = [
    "../../zlib.wasm/gzip/internal/kernel", "../../zlib.wasm/internal/zlib_kernel",
    "../../zlib.wasm/raw/adler32", "../../zlib.wasm/raw/crc32", "../../zlib.wasm/raw/deflate",
    "../../zlib.wasm/raw/inflate", "../../zlib.wasm/raw/stream_decode", "../../zlib.wasm/raw/stream_encode",
  ]
  let mut total_funcs = 0
  for pkg in pkgs {
    let expanded = expand_input_paths([pkg], None, None) catch {
      LiftError(msg) => fail("expand \{pkg}: \{msg}")
    }
    let inputs : Array[(String, String)] = []
    for triple in expanded {
      inputs.push((triple.2, @fs.read_text(triple.0)))
    }
    let annotated = lift_wat_inputs(inputs, "", false) catch {
      LiftError(msg) => fail("lift #hol.wat \{pkg}: \{msg}")
    }
    let all_funcs = lift_wat_inputs(inputs, "", true) catch {
      LiftError(msg) => fail("lift --all \{pkg}: \{msg}")
    }
    assert_eq(annotated.length(), all_funcs.length())
    total_funcs += annotated.length()
    let code = emit_moonbit(annotated, is_private=true)
    let (_, reports) = @parser.parse_string(code, name="\{pkg}/lifted_wat.mbt")
    assert_true(reports.is_empty())
  }
  assert_eq(total_funcs, 60)
}

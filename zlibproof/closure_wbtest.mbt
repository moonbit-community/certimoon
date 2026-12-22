///|
/// The two exported programs both call the increment helper. The outer
/// one also calls the other export. Store slots deliberately run backwards.
test "sparse module indices and shared callee reach the actual Wasm call rule" {
  @logic.load()
  fn make(
    ordinal : Int,
    index : Int,
    exports : Array[String],
    callees : Array[Int],
    wat : String,
  ) -> ZlibFunction {
    { ordinal, index, exports, callees, wat, params: ["i32"], results: ["i32"], locals: [] }
  }
  let closure : ZlibClosure = {
    ..zlib_manifest,
    functions: [
      make(0, 9, ["twice"], [2, 5], "local.get 0\ncall 2\ncall 5"),
      make(1, 5, ["once"], [2], "local.get 0\ncall 2"),
      make(2, 2, [], [], "local.get 0\ni32.const 1\ni32.add"),
    ],
  }
  assert_eq(closure.bottom_up().map(f => f.index), [2, 5, 9])
  let inst = witness_instance(closure)
  let fs = hol_list(closure.functions.map(f => {
    let code = @term_syntax.print_term(@wasm.code_of_wat(f.wat))
    "Func_native(\{inst},Tf([T_num(T_i32)],[T_num(T_i32)]),NIL,\{code})"
  }))
  let store = "Wstore(\{fs},NIL,[(Limit_t(0,NONE),NIL)],NIL,NIL,NIL)"
  let frame = "Wframe(NIL,\{inst})"
  let value = (n : Int) => "Basic(EConstNum(ConstInt32(word(\{n}))))"
  for (name, result) in [("once", 42), ("twice", 43)] {
    let entry = closure.exported(name)
    let start = tm("(\{store},\{frame},[\{value(41)},Basic(Call(\{entry.index}))])")
    let run = @wasm.run(start)
    assert_true(@kernel.hyp(run).is_empty())
    assert_true(@basics.aconv(
      @kernel.rand(@kernel.concl(run)),
      tm("(\{store},\{frame},[\{value(result)}])"),
    ))
  }
  @testkit.check_axioms()
}

///|
/// Renumber only the in-memory fixture. Cross-check each call operand
/// against the manifest while translating the bodies to sparse indices.
test "release roles survive sparse renumbering and a different definition order" {
  @logic.load()
  let index = (i : Int) => 4 * zlib_manifest.function(i).ordinal + 2
  let fs = zlib_manifest.functions.rev().mapi((slot, f) => {
    let lines = []
    let mut site = 0
    for line in f.wat.split("\n") {
      let op = line.trim().to_owned()
      if op.has_prefix("call ") {
        let callee = f.callees[site]
        assert_eq(op, "call \{callee}")
        lines.push("call \{index(callee)}")
        site += 1
      } else {
        lines.push(op)
      }
    }
    assert_eq(site, f.callees.length())
    { ..f, ordinal: slot, index: index(f.index), callees: f.callees.map(index), wat: lines.join("\n") }
  })
  let sparse = ZlibClosure::{ ..zlib_manifest, functions: fs }
  let roles = sparse.roles()
  for name, f in zlib_manifest.roles() {
    assert_eq(roles[name].index, index(f.index))
    assert_eq(roles[name].params, f.params)
  }
  let entry = roles["inflate"].index
  let order = sparse.bottom_up().map(f => f.index)
  for i, v in order {
    for k in sparse.function(v).callees { assert_true(order[:i].to_owned().contains(k)) }
  }
  assert_eq(order.length(), fs.length())

  // All three length reads use the same static header. A short workspace
  // must return -4 with the complete store unchanged.
  let inst = witness_instance(sparse)
  let specs = functions()
  specs.sort_by_key(f => roles[f.name].ordinal)
  let native = hol_list(specs.map(f => {
    let code = @wasm.code_of_wat(roles[f.name].wat)
    f.native(inst, @term_syntax.print_term(code))
  }))
  let store = "Wstore(\{native},NIL,[(Limit_t(0,NONE),\{byte_terms(le(0))})],NIL,NIL,NIL)"
  let frame = "Wframe(NIL,\{inst})"
  let ptr = "Basic(EConstNum(ConstInt32(word(4))))"
  let cfg = tm("(\{store},\{frame},[\{ptr},\{ptr},\{ptr},Basic(Call(\{entry}))])")
  let run = @wasm.run(cfg)
  let result = "Basic(EConstNum(ConstInt32(word(4294967292))))"
  assert_true(@kernel.hyp(run).is_empty())
  assert_true(@basics.aconv(
    @kernel.rand(@kernel.concl(run)),
    tm("(\{store},\{frame},[\{result}])"),
  ))
  @testkit.check_axioms()
}

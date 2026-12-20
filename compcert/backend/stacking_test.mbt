// Closed function translations for CompCert v3.18. See stacking.mbt.

///|
fn stacking_eval(extra : Array[@kernel.Thm]) -> @equal.Conv raise {
  let th = @compcert_backend.thm
  let rules = stacklayout_rules() + [
    "stacking_transf_function", "stacking_transl_body", "stacking_transl_code_nil",
    "stacking_transl_code_eq", "stacking_transl_instr", "stacking_save_callee_save",
    "stacking_save_callee_save_rec", "stacking_restore_callee_save", "stacking_restore_callee_save_rec",
    "stacking_offset_local", "stacking_offset_arg", "stacking_simplify_store", "stacking_simplify_load",
    "stacking_transl_op", "stacking_transl_addr", "stacking_transl_builtin_arg", "shift_stack_operation",
    "shift_stack_addressing", "linear_fn_sig", "integers_add_zero_l", "integers_add_zero", "two_power_nat",
  ].map(th) + [@equal.gsym(th("integers_zero")), @lists.thm("MAP")] + extra
  @equal.top_depth_conv(@equal.first_conv(@list.List([
    @equal.changed_conv(@simp.rewrite_conv(@list.List(rules))),
    @int.int_red_conv, @calc_num.num_red_conv,
  ])))
}

///|
fn stacking_check_function(f : String, result : String) -> @kernel.Thm raise {
  let tm = @common.tm
  let eval = stacking_eval([])
  let typed = lineartyping_eval(lineartyping_function_rules())(tm("lineartyping_wt_function(\{f})"))
  // Compute the layout once and share it across all frame projections.
  let frame = eval(tm("stacklayout_make_env(bounds_function_bounds(\{f}))"))
  let specialize = @simp.rewrite_conv(@list.List([@compcert_backend.thm("stacking_transf_function"), typed, frame]))
  let check = tm("stacking_transf_function(\{f}) == \{result}")
  let proof = @tactics.prove(check, @tactics.conv_tac(@equal.thenc(specialize, eval)))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  proof
}

///|
fn stacking_mach_function(code : String, size : String) -> String {
  "Mach_Mkfunction(signature_main, \{code}, \{size}, integers_repr(int_of_num(0)), integers_repr(int_of_num(8)))"
}

///|
// The link and return address occupy the first 16 bytes. The main
// function also has four bytes of data, with padding to a 32-byte frame.
fn compiler_mach_functions() -> Array[String] {
  let id = compiler_rtl_id
  let stack = "Ainstack(integers_repr(int_of_num(16)))"
  let constant = (n : Int) => "Mach_Mop(Ointconst(word(\{n})), NIL, R10)"
  let main = [
    constant(42), "Mach_Mstore(Mint32, \{stack}, NIL, R10)", "Mach_Mload(Mint32, \{stack}, NIL, R10)",
    "Mach_Mcond(Ccompimm(Cne, word(42)), [R10], \{id(4)})", "Mach_Mcall(signature_main, INR(\{id(2)}))",
    "Mach_Mgoto(XH)", "Mach_Mlabel(\{id(4)})", constant(1), "Mach_Mlabel(XH)", "Mach_Mreturn",
  ]
  [
    stacking_mach_function("[\{main.join(", ")}]", "int_of_num(32)"),
    stacking_mach_function("[\{constant(0)}, Mach_Mreturn]", "int_of_num(16)"),
  ]
}

///|
fn compiler_stacking_fixture(clean : Array[String]) -> (Array[String], Array[@kernel.Thm]) raise {
  @compcert_backend.load()
  let mach = compiler_mach_functions()
  let proofs = []
  for i, f in clean {
    proofs.push(stacking_check_function(f, "OK(\{mach[i]})"))
  }
  (mach, proofs)
}

///|
test "Stacking checks typing before overflow and accepts the largest aligned RV64 frame" {
  @compcert_backend.load()
  let ill_formed = @lib.coq_string("Ill-formed Linear code")
  let overflow = @lib.coq_string("Too many spilled variables, stack size exceeded")
  let source = (size : String, code : String) => "Linear_Mkfunction(signature_main, \{size}, \{code})"
  let good = "[Linear_Lreturn]"
  let bad = "[Linear_Lsetstack(R10, Incoming, int_of_num(0), Tint), Linear_Lreturn]"
  // The largest aligned frame is 2^64 - 16 bytes. After the link and
  // return address, 2^64 - 32 bytes remain. One more byte rounds up to 2^64.
  let limit = "two_power_nat(64) - int_of_num(32)"
  let larger = "two_power_nat(64) - int_of_num(31)"
  let frame = stacking_mach_function("[Mach_Mreturn]", "two_power_nat(64) - int_of_num(16)")
  let _ = stacking_check_function(source(limit, good), "OK(\{frame})")
  let _ = stacking_check_function(source(larger, good), "Error(msg(\{overflow}))")
  for size in ["int_of_num(0)", larger] {
    let _ = stacking_check_function(source(size, bad), "Error(msg(\{ill_formed}))")
  }
}

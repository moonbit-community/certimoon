// CompCert v3.18, riscV/Asmgen.v. See asmgen.mbt for the license.
// Closed instruction translations and error propagation.

///|
test "Asmgen tracks the parent stack pointer in X30 across Mgetparam" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let word = (n : Int) => "(integers_repr(int_of_num(\{n})) : Word[64])"
  let get = "Mach_Mgetparam(\{word(8)}, Tint, R10)"
  let overwrite = "Mach_Mgetparam(\{word(24)}, Tlong, R30)"
  let store = "Mach_Msetstack(R10, \{word(0)}, Tint)"
  let copy_reg = "Mach_Mop(Omove, [R10], R11)"
  let flags = @tactics.prove(@common.tm((
    $|asmgen_it1_is_parent(F, \{get}) &&
    $|!asmgen_it1_is_parent(T, \{overwrite}) &&
    $|asmgen_it1_is_parent(T, \{store}) &&
    $|!asmgen_it1_is_parent(F, \{store}) &&
    $|asmgen_it1_is_parent(T, \{copy_reg}) &&
    $|!asmgen_it1_is_parent(F, \{copy_reg}) &&
    #|!asmgen_it1_is_parent(T, Mach_Mop(Omove, [R10], R30)) &&
    #|!asmgen_it1_is_parent(T, Mach_Mlabel(XH))
  )), @simp.rewrite_tac(@list.List([th("asmgen_it1_is_parent"), @ind_types.distinctness("mreg")])))
  // The first parameter needs the saved parent SP from this frame's
  // link slot. The second reuses it, overwriting X30 with the result.
  // The final load must fetch the link again.
  let code = "[\{get}, \{overwrite}, Mach_Mgetparam(\{word(32)}, Tfloat, F11)]"
  let f = "Mach_Mkfunction(signature_main, \{code}, int_of_num(32), \{word(16)}, \{word(24)})"
  let reload = "Asm_Pld(Asm_X30, Asm_X2, Asm_Ofsimm(\{word(16)}))"
  let output = [
    reload,
    "Asm_Plw(Asm_X10, Asm_X30, Asm_Ofsimm(\{word(8)}))",
    "Asm_Pld(Asm_X30, Asm_X30, Asm_Ofsimm(\{word(24)}))",
    reload,
    "Asm_Pfld(Asm_F11, Asm_X30, Asm_Ofsimm(\{word(32)}))",
  ]
  let translate = "(id : Positive) => F, \{f}"
  let error = @lib.coq_string("Asmgen.loadind")
  let run = @tactics.prove(@common.tm((
    $|asmgen_transl_code(\{translate}, \{code}, F) == OK([\{output.join(", ")}]) &&
    $|asmgen_transl_instr(\{translate}, Mach_Mgetparam(\{word(8)}, Tint, F11), F, NIL) ==
    $|  Error(msg(\{error}))
  )), @tactics.conv_tac(asmgen_eval([
    th("asmgen_transl_code"), th("asmgen_transl_instr"), th("asmgen_it1_is_parent"),
    th("asmgen_loadind"), th("asmgen_loadind_ptr"), th("asmgen_indexed_memory_access"),
    th("mach_fn_link_ofs"), th("ptrofs_to_int64"), th("ptrofs_of_int64"), @ind_types.distinctness("mreg"),
  ])))
  for proof in [flags, run] {
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
}

///|
test "Asmgen preserves nested builtin operands and restores the frame before tail calls" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let f = stacking_mach_function("NIL", "int_of_num(32)")
  let args = "(id : Positive) => F, \{f}"
  let k = "Asm_Plabel(XH)"
  let restore = "Asm_Pld(Asm_X1, Asm_X2, Asm_Ofsimm(word(8))), Asm_Pfreeframe(int_of_num(32), word(0))"
  let ef = "EF_builtin(NIL, Mksignature([Xlong], Xint, cc_default))"
  let run = @tactics.conv_tac(asmgen_eval(asmgen_op_rules() + [
    "asmgen_transl_instr", "asmgen_make_epilogue", "mach_fn_stacksize", "mach_fn_link_ofs",
    "mach_fn_retaddr_ofs", "map_builtin_arg", "map_builtin_res",
  ].map(th) + [@lists.thm("MAP")]))
  for (src, code) in [
    ("Mach_Mcall(signature_main, INL(R12))", "Asm_Pjal_r(Asm_X12, signature_main)"),
    ("Mach_Mtailcall(signature_main, INL(R12))", "\{restore}, Asm_Pj_r(Asm_X12, signature_main)"),
    ("Mach_Mtailcall(signature_main, INR(XH))", "\{restore}, Asm_Pj_s(XH, signature_main)"),
    ("Mach_Mjumptable(R12, [XH, XO(XH)])", "Asm_Pbtbl(Asm_X12, [XH, XO(XH)])"),
    ("Mach_Mbuiltin(\{ef}, [BA_splitlong(BA(R11), BA(R12))], BR(R10))",
      "Asm_Pbuiltin(\{ef}, [BA_splitlong(BA(Asm_IR(Asm_X11)), BA(Asm_IR(Asm_X12)))], BR(Asm_IR(Asm_X10)))"),
  ] {
    let goal = @common.tm("asmgen_transl_instr(\{args}, \{src}, F, [\{k}]) == OK([\{code}, \{k}])")
    let proof = @tactics.prove(goal, run)
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
}

///|
/// Both operands are invalid. Each traversal checks the suffix first
/// and propagates its register error through the enclosing function.
test "Asmgen reports the same suffix error from both code translators" {
  @compcert_backend.load()
  let code = "[Mach_Mgetstack(word(0), Tint, F11), Mach_Mcall(signature_main, INL(F12))]"
  let f = stacking_mach_function(code, "int_of_num(32)")
  let args = "(id : Positive) => F, \{f}"
  let error = @lib.coq_string("Asmgen.ireg_of")
  let proof = @tactics.prove(@common.tm((
    $|asmgen_transl_code(\{args}, \{code}, T) == Error(msg(\{error})) &&
    $|asmgen_transl_code'(\{args}, \{code}, T) == Error(msg(\{error})) &&
    $|asmgen_transf_function(\{args}) == Error(msg(\{error}))
  )), @tactics.conv_tac(asmgen_program_eval(f)))
  assert_true(@kernel.hyp(proof).is_empty())
  assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
}

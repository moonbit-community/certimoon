// Kernel checks for CompCert v3.18, backend/Stacking.v. See stacking.mbt.

///|
fn stacking_mixed_fixture() -> (String, String) {
  // The padded 96-byte frame in stacklayout_test.mbt has a local
  // area at 48, two saved registers at 32 and 40, and data at 72.
  let src = (
    #|Linear_Mkfunction(signature_main, int_of_num(13),
    #| [Linear_Lsetstack(F8, Local, int_of_num(2), Tfloat),
    #|  Linear_Lgetstack(Local, int_of_num(4), Tint, R10),
    #|  Linear_Lsetstack(R18, Outgoing, int_of_num(2), Tint),
    #|  Linear_Lreturn])
  )
  let dest = (
    #|Mach_Mkfunction(signature_main,
    #| [Mach_Msetstack(R18, integers_repr(int_of_num(32)), Tany64),
    #|  Mach_Msetstack(F8, integers_repr(int_of_num(40)), Tany64),
    #|  Mach_Msetstack(F8, integers_repr(int_of_num(56)), Tfloat),
    #|  Mach_Mgetstack(integers_repr(int_of_num(64)), Tint, R10),
    #|  Mach_Msetstack(R18, integers_repr(int_of_num(8)), Tint),
    #|  Mach_Mgetstack(integers_repr(int_of_num(32)), Tany64, R18),
    #|  Mach_Mgetstack(integers_repr(int_of_num(40)), Tany64, F8), Mach_Mreturn],
    #| int_of_num(96), integers_repr(int_of_num(16)), integers_repr(int_of_num(24)))
  )
  (src, dest)
}

///|
test "Stacking saves integer and float registers and restores them before returning" {
  @compcert_backend.load()
  let (src, dest) = stacking_mixed_fixture()
  let ok = stacking_check_function(src, "OK(\{dest})")
  for name in ["stacking_transf_function_well_typed", "stacking_size_no_overflow", "stacking_unfold_transf_function"] {
    let proof = @drule.match_mp(@compcert_backend.thm(name))(ok)
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
}

///|
test "Stacking distinguishes parameters, slots and stack data and restores before a tail call" {
  @compcert_backend.load()
  let tm = @common.tm
  let th = @compcert_backend.thm
  let fe = (
    #|Mk_frame_env(int_of_num(96), int_of_num(16), int_of_num(24), int_of_num(48),
    #|  int_of_num(32), int_of_num(72), [R18, F8])
  )
  let ofs = (n : Int) => "integers_repr(int_of_num(\{n}))"
  let src = (
    #|[Linear_Lgetstack(Incoming, int_of_num(2), Tlong, R10),
    #| Linear_Lgetstack(Outgoing, int_of_num(2), Tint, R11),
    $| Linear_Lop(Oaddrstack(\{ofs(4)}), NIL, R12),
    $| Linear_Lload(Mbool, Ainstack(\{ofs(1)}), NIL, R10),
    $| Linear_Lstore(Mint16signed, Ainstack(\{ofs(2)}), NIL, R11),
    #| Linear_Ljumptable(R10, [XH]), Linear_Llabel(XH), Linear_Ltailcall(signature_main, INR(XH))]
  )
  let dest = (
    $|[Mach_Mgetparam(\{ofs(8)}, Tlong, R10),
    $| Mach_Mgetstack(\{ofs(8)}, Tint, R11),
    $| Mach_Mop(Oaddrstack(\{ofs(76)}), NIL, R12),
    $| Mach_Mload(Mint8unsigned, Ainstack(\{ofs(73)}), NIL, R10),
    $| Mach_Mstore(Mint16unsigned, Ainstack(\{ofs(74)}), NIL, R11),
    #| Mach_Mjumptable(R10, [XH]), Mach_Mlabel(XH),
    $| Mach_Mgetstack(\{ofs(32)}, Tany64, R18), Mach_Mgetstack(\{ofs(40)}, Tany64, F8),
    #| Mach_Mtailcall(signature_main, INR(XH))]
  )
  let sum = @tactics.prove(tm((
    #|∀ x : Int, ∀ y : Int, (integers_add(integers_repr(x), integers_repr(y)) : Word[64]) ==
    #|  integers_repr(x + y)
  )), @simp.rewrite_tac(@list.List([th("integers_add_word"), th("integers_repr"), @words.thm("IWORD_INT_ADD")])))
  let eval = stacking_eval([sum, th("chunk_of_type")])
  let ef = "EF_builtin(NIL, Mksignature([Xptr, Xlong], Xvoid, cc_default))"
  let a = "BA_addptr(BA_addrstack(\{ofs(4)}), BA_loadstack(Mint32, \{ofs(8)}))"
  let b = "BA_splitlong(BA(R(R10)), BA(S(Local, int_of_num(4), Tint)))"
  let ta = "BA_addptr(BA_addrstack(\{ofs(76)}), BA_loadstack(Mint32, \{ofs(80)}))"
  let tb = "BA_splitlong(BA(R10), BA_loadstack(Mint32, \{ofs(64)}))"
  for (lhs, rhs) in [
    ("stacking_transl_code(\{fe}, \{src})", dest),
    ("stacking_transl_instr(\{fe}, Linear_Lbuiltin(\{ef}, [\{a}, \{b}], BR_none), NIL)",
      "[Mach_Mbuiltin(\{ef}, [\{ta}, \{tb}], BR_none)]"),
    ("stacking_simplify_load(Mint8signed)", "Mint8signed"),
    ("stacking_simplify_store(Mbool)", "Mint8unsigned"),
    ("stacking_simplify_store(Mint8signed)", "Mint8unsigned"),
  ] {
    let proof = @tactics.prove(tm("\{lhs} == \{rhs}"), @tactics.conv_tac(eval))
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
}

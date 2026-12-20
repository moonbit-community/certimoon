// CompCert v3.18, riscV/Asmgen.v. See asmgen.mbt for the license.
// Expected RV64 instructions for the same two Mach functions used in
// compiler_linear_test. The return address counts instructions, including
// the prologue and the two instructions for the comparison against 42.

///|
fn compiler_asm_functions() -> (Array[String], String) {
  let prologue = (size : Int) => [
    "Asm_Pallocframe(int_of_num(\{size}), word(0))",
    "Asm_Psd(Asm_X1, Asm_X2, Asm_Ofsimm(word(8)))", "Asm_Pcfi_rel_offset(word(8))",
  ]
  let epilogue = (size : Int) => [
    "Asm_Pld(Asm_X1, Asm_X2, Asm_Ofsimm(word(8)))",
    "Asm_Pfreeframe(int_of_num(\{size}), word(0))", "Asm_Pj_r(Asm_X1, signature_main)",
  ]
  let function = (body : Array[String]) => "Asm_Mkfunction(signature_main, [\{body.join(", ")}])"
  let constant = (n : Int) => "Asm_Paddiw(Asm_X10, Asm_X0, word(\{n}))"
  let label = compiler_rtl_id(4)
  let before = prologue(32) + [
    constant(42), "Asm_Psw(Asm_X10, Asm_X2, Asm_Ofsimm(word(16)))",
    "Asm_Plw(Asm_X10, Asm_X2, Asm_Ofsimm(word(16)))", "Asm_Paddiw(Asm_X31, Asm_X0, word(42))",
    "Asm_Pbnew(Asm_X(Asm_X10), Asm_X(Asm_X31), \{label})", "Asm_Pjal_s(XO(XH), signature_main)",
  ]
  let after = ["Asm_Pj_l(XH)", "Asm_Plabel(\{label})", constant(1), "Asm_Plabel(XH)"] + epilogue(32)
  let helper = prologue(16) + [constant(0)] + epilogue(16)
  ([function(before + after), function(helper)], "[\{after.join(", ")}]")
}

///|
fn asmgen_program_eval(f : String) -> @equal.Conv raise {
  let th = @compcert_backend.thm
  let step = asmgen_eval(asmgen_op_rules() + [
    "asmgen_transl_instr", "asmgen_make_epilogue", "mach_fn_sig", "mach_fn_stacksize",
    "mach_fn_link_ofs", "mach_fn_retaddr_ofs",
  ].map(th))
  // Reduce each instruction with a symbolic continuation. Rewriting the
  // entire program with all of the immediate rules at once duplicates
  // the rest of the code at every undecided conditional.
  let code = @basics.strip_comb(@common.tm(f)).1.unsafe_nth(1)
  let instructions = @basics.dest_list(code).to_array().map(i => step(@common.tm((
    $|asmgen_transl_instr((id : Positive) => F, \{f}, \{@common.show(i)}, (ep : Bool), (k : Asm_code))
  ))))
  let expand = @simp.rewrite_conv(@list.List(instructions + [
    "asmgen_transf_function", "asmgen_transl_function", "asmgen_transl_code'", "asmgen_transl_code_rec",
    "asmgen_transl_code", "asmgen_it1_is_parent", "mach_fn_code", "bind",
  ].map(th) + [@ind_types.distinctness("mreg")]))
  let finish = asmgen_eval(asmgen_op_rules() + [
    "mach_fn_sig", "mach_fn_code", "mach_fn_stacksize", "mach_fn_link_ofs", "mach_fn_retaddr_ofs",
    "ptrofs_to_int", "asm_fn_code", "list_length_z", "list_length_z_aux",
  ].map(th))
  @equal.thenc(expand, finish)
}

///|
fn compiler_asm_fixture() -> (Array[String], Array[@kernel.Thm]) raise {
  let mach = compiler_mach_functions()
  let (target, _) = compiler_asm_functions()
  let proofs = []
  for i, f in mach {
    let run = @tactics.conv_tac(asmgen_program_eval(f))
    let goal = @common.tm("asmgen_transf_function((id : Positive) => F, \{f}) == OK(\{target[i]})")
    let proof = @tactics.prove(goal, run) catch {
      e => raise Failure("RV64 function \{i}: " + e.to_string())
    }
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
    proofs.push(proof)
  }
  (target, proofs)
}

///|
test "Asmgen locates the call at PC 8 and its translated continuation at PC 9" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let f = compiler_mach_functions()[0]
  let (target, suffix) = compiler_asm_functions()
  let (_, proofs) = compiler_asm_fixture()
  let reloc = "(id : Positive) => F"
  let rest = (
    $|[Mach_Mgoto(XH), Mach_Mlabel(\{compiler_rtl_id(4)}),
    #| Mach_Mop(Ointconst(word(1)), NIL, R10), Mach_Mlabel(XH), Mach_Mreturn]
  )
  let run = @tactics.conv_tac(asmgen_program_eval(f))
  let cont = @tactics.prove(tm("asmgen_transl_code(\{reloc}, \{f}, \{rest}, F) == OK(\{suffix})"), run)
  // Compute both traversals independently, without their equivalence lemma.
  let both = @tactics.prove(tm((
    $|asmgen_transl_code'(\{reloc}, \{f}, mach_fn_code(\{f}), T) ==
    $|asmgen_transl_code(\{reloc}, \{f}, mach_fn_code(\{f}), T)
  )), run)
  let body = "asm_fn_code(\{target[0]})"
  let lookup = @tactics.prove(tm((
    $|asm_find_instr(int_of_num(8), \{body}) == SOME(Asm_Pjal_s(XO(XH), signature_main)) &&
    $|asm_find_instr(int_of_num(9), \{body}) == SOME(Asm_Pj_l(XH))
  )), @tactics.conv_tac(asmgen_eval(["asm_find_instr", "list_nth_z", "asm_fn_code"].map(th))))
  // Obtain the address from the general existence theorem and calculate
  // its exact value from the lengths of the translated body and suffix.
  let (refl, step) = @bool.conj_pair(th("is_tail_rules"))
  let call = @tactics.prove(tm((
    $|is_tail(CONS(Mach_Mcall(signature_main, INR(XO(XH))), \{rest}), mach_fn_code(\{f}))
  )), @tactics.every(@list.List([
    @simp.rewrite_tac(@list.List([th("mach_fn_code")])),
    @tactics.every(@list.List(Array::make(4, @tactics.match_mp_tac(step)))),
    @tactics.match_accept_tac(refl),
  ])))
  let exists = @drule.match_mp(@bool.spec(tm("(\{reloc})"), th("asmgen_return_address_exists")))(call)
  let addr = @tactics.prove(tm("asmgen_return_address_offset(\{reloc}, \{f}, \{rest}, word(9))"),
    @tactics.choose_then(h => {
      let offset = @simp.rewrite_rule(@list.List([th("asmgen_return_address_offset")]))(h)
      let tail = @drule.match_mp(@drule.match_mp(offset)(proofs[0]))(cont)
      let length = @drule.match_mp(th("asmgen_code_tail_length"))(tail)
      let lengths = @simp.rewrite_rule(@list.List([
        th("asm_fn_code"), th("list_length_z"), th("list_length_z_aux"),
      ]))(length)
      let calc = @equal.conv_rule(@equal.depth_conv(@int.int_red_conv), lengths)
      let nine = @int.int_arith(tm("∀ n : Int, int_of_num(16) == n + int_of_num(7) → n == int_of_num(9)"))
      let eq = @equal.ap_term(tm("(integers_repr : (Int) -> Word[64])"), @drule.match_mp(nine)(calc))
      let exact = @simp.rewrite_rule(@list.List([th("integers_repr_unsigned")]))(eq)
      let literal = @tactics.prove(tm("(integers_repr(int_of_num(9)) : Word[64]) == word(9)"), run)
      @tactics.accept_tac(@simp.rewrite_rule(@list.List([@kernel.trans(exact, literal)]))(h))
    })(exists))
  for proof in [cont, both, lookup, addr] {
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
}

///|
/// Specialize the actual guard at both sides of the boundary, without
/// allocating a list of 2^64 instructions in the test process.
test "Asmgen accepts 2^64 minus one instructions and rejects 2^64" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let error = "Error(msg(\{@lib.coq_string("code size exceeded")}))"
  for (n, result) in [("18446744073709551615", "OK(tf)"), ("18446744073709551616", error)] {
    let goal = @common.tm((
      #|∀ reloc : (Positive) -> Bool, ∀ f : Mach_function, ∀ tf : Asm_function,
      #|asmgen_transl_function(reloc, f) == OK(tf) →
      $|list_length_z(asm_fn_code(tf)) == int_of_num(\{n}) →
      $|asmgen_transf_function(reloc, f) == \{result}
    ))
    let proof = @tactics.prove(goal, @tactics.every(@list.List([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.asm_rewrite_tac(@list.List([th("asmgen_transf_function"), th("bind")])),
      @tactics.conv_tac(asmgen_eval([])),
    ])))
    assert_true(@kernel.hyp(proof).is_empty())
    assert_true(@kernel.frees(@kernel.concl(proof)).is_empty())
  }
}

// Closed computations through Cshmgen, Cminorgen and Selection.
// See compiler_clight.mbt for the license and input semantics.

///|
// Recover the same external identifiers and machine signatures as the
// Selection fixture. Cshmgen also checks each declared C prototype.
fn compiler_selection_declarations(hf : String) -> Array[String] raise {
  let ids = @basics.strip_comb(@common.tm(hf)).1.to_array()
  let long = "Ctypes_Tlong(Ctypes_Signed, ctypes_noattr)"
  let ulong = "Ctypes_Tlong(Ctypes_Unsigned, ctypes_noattr)"
  let double = "Ctypes_Tfloat(Ctypes_F64, ctypes_noattr)"
  let single = "Ctypes_Tfloat(Ctypes_F32, ctypes_noattr)"
  let defs = []
  for i, item in selection_helper_specs() {
    let (op, sg) = item
    let (args, result) = match op {
      "dtos" => ([double], long)
      "dtou" => ([double], ulong)
      "stod" => ([long], double)
      "utod" => ([ulong], double)
      "stof" => ([long], single)
      "utof" => ([ulong], single)
      "sdiv" | "smod" | "smulh" => ([long, long], long)
      "udiv" | "umod" | "umulh" => ([ulong, ulong], ulong)
      "shl" | "shr" => ([ulong, "ctypes_type_int32s"], ulong)
      "sar" => ([long, "ctypes_type_int32s"], long)
      _ => raise Failure("unexpected runtime helper " + op)
    }
    let ef = "EF_runtime(selection_name_i64_\{op}, \{sg})"
    let func = "Ctypes_External(\{ef}, [\{args.join(", ")}], \{result}, cc_default)"
    defs.push("(\{@common.show(ids[i])}, Gfun(\{func}))")
  }
  defs
}

///|
test "Clight through Selection checks fifteen helpers and translates main returning 42" {
  @compcert_backend.load()
  let th = @compcert_backend.thm
  let tm = @common.tm
  let opts = selection_test_options()
  let (helpers, hf) = selection_helper_fixture()
  let main = "XO(XO(XO(XO(XH))))"
  let src_body = "Clight_Sreturn(SOME(Clight_Econst_int(word(42), ctypes_type_int32s)))"
  let func = "Clight_Mkfunction(ctypes_type_int32s, cc_default, NIL, NIL, NIL, \{src_body})"
  let src_defs = compiler_selection_declarations(hf) + ["(\{main}, Gfun(Ctypes_Internal(\{func})))"]
  let src = "(Ctypes_Build_program([\{src_defs.join(", ")}], [\{main}], \{main}, NIL, ptree_empty) : Clight_program)"
  let (cm, dst, third) = selection_test_main(main, helpers, hf)
  let sm_body = "Csharpminor_Sreturn(SOME(Csharpminor_Econst(Csharpminor_Ointconst(word(42)))))"
  let main_fn = "Csharpminor_Mkfunction(signature_main, NIL, NIL, NIL, \{sm_body})"
  let defs = helpers + ["(\{main}, Gfun(Internal(\{main_fn})))"]
  let sm = "(Mkprogram([\{defs.join(", ")}], [\{main}], \{main}) : Csharpminor_program)"

  // Reduce the program fields and main separately before checking
  // the external declarations against their prototypes.
  let eval = cshmgen_test_eval()
  let fields = [
    eval(tm("ctypes_program_of_program(\{src})")), eval(tm("ctypes_prog_comp_env(\{src})")),
  ]
  let main_result = @tactics.prove(tm("cshmgen_transl_function(ptree_empty, \{func}) == OK(\{main_fn})"),
    @tactics.conv_tac(eval))
  let externals = [
    "cshmgen_transl_program", "cshmgen_transl_fundef", "transform_partial_program2", "transf_globdefs",
    "prog_defs", "prog_public", "prog_main", "bind", "ef_sig", "ctypes_signature_of_type",
    "ctypes_type_int32s", "ctypes_noattr", "ctypes_argtype_of_type", "ctypes_rettype_of_type", "cc_default",
  ].map(th)
  let main_result = @simp.rewrite_rule(@list.List(externals))(main_result)
  let first = @tactics.prove(tm("cshmgen_transl_program(\{src}) == OK(\{sm})"),
    @simp.rewrite_tac(@list.List(fields + externals + [main_result, @lists.thm("MAP")])))
  let second = cminorgen_test_eq("cminorgen_transl_program(\{sm})", "OK(\{cm})")
  let translation = @tactics.prove(tm("compiler_clight_to_cminorsel(\{opts}, \{src}) == OK(\{dst})"),
    @simp.rewrite_tac(@list.List([
      th("compiler_clight_to_cminorsel"), th("compiler_clight_to_cminor"), th("bind"), first, second, third,
    ])))
  let simulation = @drule.match_mp(th("compiler_clight_to_cminorsel_correct"))(translation)
  let expected = tm("smallstep_forward_simulation(clight_semantics2(\{src}), cminorsel_semantics(\{dst}))")
  assert_true(@basics.aconv(@kernel.concl(simulation), expected))
  assert_true(@kernel.hyp(simulation).is_empty())
  assert_true(@kernel.frees(@kernel.concl(simulation)).is_empty())
}

///|
/// Both early passes succeed on this program. It has no runtime
/// declarations, so the first Selection error must reach the caller.
test "Clight through Selection reports the first missing runtime declaration" {
  let (src, sm) = cshmgen_test_fixture()
  let (_, cm) = cminorgen_test_fixture()
  let first = cshmgen_test_translation(src, "OK(\{sm})")
  let second = cminorgen_test_eq("cminorgen_transl_program(\{sm})", "OK(\{cm})")
  let th = @compcert_backend.thm
  let tm = @common.tm
  let opts = selection_test_options()
  let missing = @lib.coq_string(": missing or incorrect declaration")
  let err = "Error([MSG(selection_name_i64_dtos), MSG(\{missing})])"
  let absent = @tactics.prove(tm("selection_get_helpers(prog_defmap(\{cm})) == \{err}"), selection_helper_reduce())
  let result = @tactics.prove(tm("compiler_clight_to_cminorsel(\{opts}, \{src}) == \{err}"),
    @simp.rewrite_tac(@list.List([
      th("compiler_clight_to_cminorsel"), th("compiler_clight_to_cminor"), th("selection_sel_program"),
      th("bind"), first, second, absent,
    ])))
  assert_true(@kernel.hyp(result).is_empty())
  assert_true(@kernel.frees(@kernel.concl(result)).is_empty())
}

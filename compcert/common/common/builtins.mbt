// CompCert v3.18, common/Builtins0.v and common/Builtins.v. On RISC-V
// (riscV/Builtins1.v), platform_builtin has no constructors and its
// lookup table is empty. Every reachable builtin_function is BI_standard.
// The result and injection obligations of Coq's builtin_sem record are
// theorems about its semantics on List[Val].
//
// Not ported: Builtins0.v's inj_num_wt, inj_num_inject, inj_num_opt_wt,
// inj_num_opt_inject, proj_num_wt, proj_num_inject, proj_num_opt_wt and
// proj_num_opt_inject. They are about the combinators inj_num and
// proj_num, which the port does not define: it states each standard
// builtin's semantics directly and proves its obligations
// (builtins_sem.mbt).

///|
fn builtin_list(items : Array[String]) -> String {
  let mut result = "NIL"
  for i = items.length() - 1; i >= 0; i = i - 1 {
    result = "CONS(\{items[i]}, \{result})"
  }
  result
}

///|
fn define_builtins() -> Unit raise {
  let constructors = [
    "BI_select(Typ)", "BI_fabs", "BI_fabsf", "BI_fsqrt", "BI_negl", "BI_addl", "BI_subl", "BI_mull",
    "BI_i16_bswap", "BI_i32_bswap", "BI_i64_bswap", "BI_unreachable", "BI_i64_umulh", "BI_i64_smulh",
    "BI_i64_sdiv", "BI_i64_udiv", "BI_i64_smod", "BI_i64_umod", "BI_i64_shl", "BI_i64_shr",
    "BI_i64_sar", "BI_i64_dtos", "BI_i64_dtou", "BI_i64_stod", "BI_i64_utod", "BI_i64_stof", "BI_i64_utof",
  ]
  let _ = datatype("standard_builtin", "enum Standard_builtin { " + constructors.join("; ") + " }")
  let _ = datatype("builtin_function", "enum Builtin_function { BI_standard(Standard_builtin) }")
  let _ = def("val_opt_has_rettype", "∀ ov : Option[Val], ∀ t : Xtype, val_opt_has_rettype(ov, t) == (match ov { SOME(v) => val_has_rettype(v, t); NONE => T })")
  let _ = def("val_opt_inject", "∀ f : \{injection_type}, ∀ ov : Option[Val], ∀ ov' : Option[Val], val_opt_inject(f, ov, ov') == (match (ov, ov') { (NONE, other) => T; (SOME(v), SOME(v')) => val_inject(f, v, v'); (SOME(v), NONE) => F })")
  let _ = def("builtin_apply1", "∀ op : (Val) -> Option[Val], ∀ args : List[Val], builtin_apply1(op, args) == (match args { CONS(a, NIL) => op(a); rest => NONE })")
  let _ = def("builtin_apply2", "∀ op : (Val, Val) -> Option[Val], ∀ args : List[Val], builtin_apply2(op, args) == (match args { CONS(a, CONS(b, NIL)) => op(a, b); rest => NONE })")
  let xt = "inj_type(t)"
  let total1 = (op : String) => "builtin_apply1((a : Val) => SOME(\{op}), args)"
  let total2 = (op : String) => "builtin_apply2((a : Val) => (b : Val) => SOME(\{op}), args)"
  let partial1 = (op : String) => "builtin_apply1(\{op}, args)"
  let partial2 = (op : String) => "builtin_apply2(\{op}, args)"
  let unary = (pat : String, value : String) => "match a { \{pat} => \{value}; w => Vundef }"
  let bswap = (ctor : String, n : Int) => unary("\{ctor}(i)", "\{ctor}(integers_repr(decode_int(REVERSE(encode_int(\{n}, integers_unsigned(i))))))")
  let select = "match args { CONS(Vint(n), CONS(a, CONS(b, NIL))) => SOME(val_normalize(if n == integers_zero { b } else { a }, t)); rest => NONE }"
  // Each row carries the source constructor, argument types, result type
  // and operation. Total numeric builtins return SOME(Vundef) when an
  // argument has the wrong value constructor, at the expected arity.
  let rows = [
    ("BI_select(t)", ["Xint", xt, xt], xt, select),
    ("BI_fabs", ["Xfloat"], "Xfloat", total1("val_absf(a)")),
    ("BI_fabsf", ["Xsingle"], "Xsingle", total1("val_absfs(a)")),
    ("BI_fsqrt", ["Xfloat"], "Xfloat", total1(unary("Vfloat(n)", "Vfloat(float_sqrt(n))"))),
    ("BI_negl", ["Xlong"], "Xlong", total1("val_negl(a)")),
    ("BI_addl", ["Xlong", "Xlong"], "Xlong", total2("val_addl(a, b)")),
    ("BI_subl", ["Xlong", "Xlong"], "Xlong", total2("val_subl(a, b)")),
    ("BI_mull", ["Xint", "Xint"], "Xlong", total2("val_mull'(a, b)")),
    ("BI_i16_bswap", ["Xint16unsigned"], "Xint16unsigned", total1(bswap("Vint", 2))),
    ("BI_i32_bswap", ["Xint"], "Xint", total1(bswap("Vint", 4))),
    ("BI_i64_bswap", ["Xlong"], "Xlong", total1(bswap("Vlong", 8))),
    ("BI_unreachable", [], "Xvoid", "NONE"),
    ("BI_i64_umulh", ["Xlong", "Xlong"], "Xlong", total2("val_mullhu(a, b)")),
    ("BI_i64_smulh", ["Xlong", "Xlong"], "Xlong", total2("val_mullhs(a, b)")),
    ("BI_i64_sdiv", ["Xlong", "Xlong"], "Xlong", partial2("val_divls")),
    ("BI_i64_udiv", ["Xlong", "Xlong"], "Xlong", partial2("val_divlu")),
    ("BI_i64_smod", ["Xlong", "Xlong"], "Xlong", partial2("val_modls")),
    ("BI_i64_umod", ["Xlong", "Xlong"], "Xlong", partial2("val_modlu")),
    ("BI_i64_shl", ["Xlong", "Xint"], "Xlong", total2("val_shll(a, b)")),
    ("BI_i64_shr", ["Xlong", "Xint"], "Xlong", total2("val_shrlu(a, b)")),
    ("BI_i64_sar", ["Xlong", "Xint"], "Xlong", total2("val_shrl(a, b)")),
    ("BI_i64_dtos", ["Xfloat"], "Xlong", partial1("val_longoffloat")),
    ("BI_i64_dtou", ["Xfloat"], "Xlong", partial1("val_longuoffloat")),
    ("BI_i64_stod", ["Xlong"], "Xfloat", total1(unary("Vlong(n)", "Vfloat(float_of_long(n))"))),
    ("BI_i64_utod", ["Xlong"], "Xfloat", total1(unary("Vlong(n)", "Vfloat(float_of_longu(n))"))),
    ("BI_i64_stof", ["Xlong"], "Xsingle", total1(unary("Vlong(n)", "Vsingle(float32_of_long(n))"))),
    ("BI_i64_utof", ["Xlong"], "Xsingle", total1(unary("Vlong(n)", "Vsingle(float32_of_longu(n))"))),
  ]
  let signatures = rows.map(row => { let (ctor, args, result, _) = row; "\{ctor} => Mksignature(\{builtin_list(args)}, \{result}, cc_default)" })
  let semantics = rows.map(row => { let (ctor, _, _, sem) = row; "\{ctor} => \{sem}" })
  let _ = def("standard_builtin_sig", "∀ b : Standard_builtin, standard_builtin_sig(b) == (match b { " + signatures.join("; ") + " })")
  let _ = def("standard_builtin_sem", "∀ b : Standard_builtin, ∀ args : List[Val], standard_builtin_sem(b, args) == (match b { " + semantics.join("; ") + " })")
  let _ = def("builtin_function_sig", "∀ b : Standard_builtin, builtin_function_sig(BI_standard(b)) == standard_builtin_sig(b)")
  let _ = def("builtin_function_sem", "∀ b : Standard_builtin, ∀ args : List[Val], builtin_function_sem(BI_standard(b), args) == standard_builtin_sem(b, args)")
  let entries : Array[(String, String)] = []
  for typ in ["Tint", "Tlong", "Tfloat", "Tsingle"] {
    entries.push(("__builtin_sel", "BI_select(\{typ})"))
  }
  for entry in [
    ("fabs", "BI_fabs"), ("fabsf", "BI_fabsf"), ("fsqrt", "BI_fsqrt"), ("sqrt", "BI_fsqrt"),
    ("negl", "BI_negl"), ("addl", "BI_addl"), ("subl", "BI_subl"), ("mull", "BI_mull"),
    ("bswap16", "BI_i16_bswap"), ("bswap", "BI_i32_bswap"), ("bswap32", "BI_i32_bswap"),
    ("bswap64", "BI_i64_bswap"), ("unreachable", "BI_unreachable"),
  ] {
    entries.push(("__builtin_" + entry.0, entry.1))
  }
  for suffix in ["umulh", "smulh", "sdiv", "udiv", "smod", "umod", "shl", "shr", "sar", "dtos", "dtou", "stod", "utod", "stof", "utof"] {
    entries.push(("__compcert_i64_" + suffix, "BI_i64_" + suffix))
  }
  let table = builtin_list(entries.map(e => "(\{@lib.coq_string(e.0)}, \{e.1})"))
  // A closed list is a simple constant definition. Passing every ASCII
  // bit through the recursive-equations simplifier would build an
  // unnecessarily deep discrimination net.
  record("standard_builtin_table", @kernel.new_basic_definition(tm("(standard_builtin_table : List[(List[Char], Standard_builtin)]) == \{table}")), kind="definition")
  let _ = def("lookup_builtin", "(lookup_builtin : ((A) -> Signature, List[Char], Signature, List[(List[Char], A)]) -> Option[A])(signature, name, sg, NIL) == NONE && lookup_builtin(signature, name, sg, CONS(h, tail)) == (if name == FST(h) && sg == signature(SND(h)) { SOME(SND(h)) } else { lookup_builtin(signature, name, sg, tail) })")
  let _ = def("lookup_builtin_function", "∀ name : List[Char], ∀ sg : Signature, lookup_builtin_function(name, sg) == option_map(BI_standard, lookup_builtin(standard_builtin_sig, name, sg, standard_builtin_table))")
}

///|
fn prove_builtins_lookup() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let lookup = lemma(
    "lookup_builtin_sig",
    "∀ signature : (A) -> Signature, ∀ name : List[Char], ∀ sg : Signature, ∀ b : A, ∀ entries : List[(List[Char], A)], lookup_builtin(signature, name, sg, entries) == SOME(b) → signature(b) == sg",
    seq([@tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, @lists.list_induct_tac,
      rw([thm("lookup_builtin"), @ind_types.distinctness("option")]), gens, @class.cond_cases_tac,
      asm_rw([@ind_types.injectivity("option")]), meson([])]),
  )
  let _ = lemma(
    "lookup_builtin_function_sig",
    "∀ name : List[Char], ∀ sg : Signature, ∀ b : Builtin_function, lookup_builtin_function(name, sg) == SOME(b) → builtin_function_sig(b) == sg",
    seq([gens, rw([thm("lookup_builtin_function")]),
      @tactics.mp_tac(@tactics.prove(tm("∀ b : Standard_builtin, lookup_builtin(standard_builtin_sig, (name : List[Char]), (sg : Signature), standard_builtin_table) == SOME(b) → standard_builtin_sig(b) == sg"), meson([lookup]))),
      @tactics.struct_cases_tac(@bool.ispec(tm("lookup_builtin(standard_builtin_sig, (name : List[Char]), (sg : Signature), standard_builtin_table)"), @ind_types.cases("option"))),
      rw([thm("option_map"), @ind_types.distinctness("option"), @ind_types.injectivity("option")]),
      strip(), subst_vars(), rw([thm("builtin_function_sig")]), meson([lookup])]),
  )
}

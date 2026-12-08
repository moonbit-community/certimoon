// CompCert's cfrontend/Clight.v (v3.18), by Xavier Leroy, INRIA
// Paris-Rocquencourt. Copyright INRIA. Distributed under the LGPL
// version 2.1 or later and the INRIA Non-Commercial License Agreement.
//
// All of Clight.v is ported. Constructors use Clight_. Other names use
// clight_. Records are datatypes with projections. The type
// aliases, including the Ctypes specializations, follow Csyntax.
// Coq coercions use the explicit projections clight_genv_genv,
// clight_genv_cenv, genv_to_senv and ctypes_program_of_program.
// Section parameters lead the ordinary arguments. HOL equality replaces
// decidable equality, and NIL is the empty trace. The mutual evaluation
// definition in clight_eval.mbt supplies the induction schemes.
// The receptiveness proof names its two parts clight_step_receptive and
// clight_step_trace_length, as in Cminor.

///|
fn define_clight() -> Unit raise {
  let constructors = [
    ("Econst_int", ["Word[32]"]), ("Econst_float", ["Word[64]"]),
    ("Econst_single", ["Word[32]"]), ("Econst_long", ["Word[64]"]),
    ("Evar", ["Positive"]), ("Etempvar", ["Positive"]),
    ("Ederef", ["Clight_expr"]), ("Eaddrof", ["Clight_expr"]),
    ("Eunop", ["Cop_unary_operation", "Clight_expr"]),
    ("Ebinop", ["Cop_binary_operation", "Clight_expr", "Clight_expr"]),
    ("Ecast", ["Clight_expr"]), ("Efield", ["Clight_expr", "Positive"]),
    ("Esizeof", ["Ctypes_type"]), ("Ealignof", ["Ctypes_type"]),
  ]
  let annotated = constructors.map(row => {
    let (name, args) = row
    "Clight_\{name}(" + (args + ["Ctypes_type"]).join(", ") + ")"
  })
  datatype("clight_expr", "enum Clight_expr { " + annotated.join("; ") + " }")
  rec_def("clight_typeof", thm("clight_expr_recursion"), constructors.map(row => {
    let (name, args) = row
    let fields = Array::makei(args.length(), i => "a_\{name}_\{i}") + ["ty"]
    "clight_typeof(Clight_\{name}(" + fields.join(", ") + ")) == ty"
  }).join(" && "))
  type_alias("clight_label", "Positive")
  datatype(
    "clight_statement",
    (
      #|enum Clight_statement {
      #|  Clight_Sskip; Clight_Sassign(Clight_expr, Clight_expr);
      #|  Clight_Sset(Positive, Clight_expr);
      #|  Clight_Scall(Option[Positive], Clight_expr, List[Clight_expr]);
      #|  Clight_Sbuiltin(Option[Positive], External_function, List[Ctypes_type], List[Clight_expr]);
      #|  Clight_Ssequence(Clight_statement, Clight_statement);
      #|  Clight_Sifthenelse(Clight_expr, Clight_statement, Clight_statement);
      #|  Clight_Sloop(Clight_statement, Clight_statement);
      #|  Clight_Sbreak; Clight_Scontinue; Clight_Sreturn(Option[Clight_expr]);
      #|  Clight_Sswitch(Clight_expr, Clight_labeled_statements);
      #|  Clight_Slabel(Clight_label, Clight_statement); Clight_Sgoto(Clight_label)
      #|}
      #|enum Clight_labeled_statements {
      #|  Clight_LSnil;
      #|  Clight_LScons(Option[Int], Clight_statement, Clight_labeled_statements)
      #|}
    ),
  )
  def(
    "clight_swhile",
    (
      #|∀ e : Clight_expr, ∀ s : Clight_statement,
      #|clight_swhile(e, s) ==
      #|  Clight_Sloop(Clight_Ssequence(Clight_Sifthenelse(e, Clight_Sskip, Clight_Sbreak), s), Clight_Sskip)
    ),
  )
  def(
    "clight_sdowhile",
    (
      #|∀ s : Clight_statement, ∀ e : Clight_expr,
      #|clight_sdowhile(s, e) == Clight_Sloop(s, Clight_Sifthenelse(e, Clight_Sskip, Clight_Sbreak))
    ),
  )
  def(
    "clight_sfor",
    (
      #|∀ s1 : Clight_statement, ∀ e2 : Clight_expr, ∀ s3 : Clight_statement, ∀ s4 : Clight_statement,
      #|clight_sfor(s1, e2, s3, s4) ==
      #|  Clight_Ssequence(s1, Clight_Sloop(Clight_Ssequence(Clight_Sifthenelse(e2, Clight_Sskip, Clight_Sbreak), s3), s4))
    ),
  )
  datatype(
    "clight_function",
    (
      #|enum Clight_function {
      #|  Clight_Mkfunction(Ctypes_type, Calling_convention,
      #|    List[(Positive, Ctypes_type)], List[(Positive, Ctypes_type)],
      #|    List[(Positive, Ctypes_type)], Clight_statement)
      #|}
    ),
  )
  for (field, value) in [
    ("return", "res"), ("callconv", "cc"), ("params", "ps"), ("vars", "vs"), ("temps", "ts"), ("body", "body"),
  ] {
    def("clight_fn_" + field, "clight_fn_\{field}(Clight_Mkfunction(res, cc, ps, vs, ts, body)) == \{value}")
  }
  def("clight_var_names", "∀ vars : List[(Positive, Ctypes_type)], clight_var_names(vars) == MAP(FST, vars)")
  type_alias("clight_fundef", "Ctypes_fundef[Clight_function]")
  def(
    "clight_type_of_function",
    (
      #|∀ f : Clight_function, clight_type_of_function(f) ==
      #|  Ctypes_Tfunction(ctypes_type_of_params(clight_fn_params(f)), clight_fn_return(f), clight_fn_callconv(f))
    ),
  )
  def(
    "clight_type_of_fundef",
    (
      #|(clight_type_of_fundef : (Clight_fundef) -> Ctypes_type)(Ctypes_Internal(f)) == clight_type_of_function(f) &&
      #|clight_type_of_fundef(Ctypes_External(ef, args, res, cc)) == Ctypes_Tfunction(args, res, cc)
    ),
  )
  type_alias("clight_program", "Ctypes_program[Clight_function]")
}

///|
fn define_clight_environments() -> Unit raise {
  datatype(
    "clight_genv",
    "enum Clight_genv { Clight_Mkgenv(Genv[Clight_fundef, Ctypes_type], Ctypes_composite_env) }",
  )
  def("clight_genv_genv", "clight_genv_genv(Clight_Mkgenv(ge, ce)) == ge")
  def("clight_genv_cenv", "clight_genv_cenv(Clight_Mkgenv(ge, ce)) == ce")
  def(
    "clight_globalenv",
    (
      #|∀ p : Clight_program, clight_globalenv(p) ==
      #|  Clight_Mkgenv(genv_globalenv(ctypes_program_of_program(p)), ctypes_prog_comp_env(p))
    ),
  )
  type_alias("clight_env", "Ptree_tree[(Positive, Ctypes_type)]")
  def("clight_empty_env", "(clight_empty_env : Clight_env) == ptree_empty")
  type_alias("clight_temp_env", "Ptree_tree[Val]")
}

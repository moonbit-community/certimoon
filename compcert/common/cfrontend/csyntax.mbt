// CompCert's cfrontend/Csyntax.v (v3.18), by Xavier Leroy, INRIA
// Paris-Rocquencourt. Copyright INRIA. Distributed under the LGPL
// version 2.1 or later and the INRIA Non-Commercial License Agreement.
//
// All syntax declarations are ported. Constructors use Csyntax_ to keep
// HOL's global constructor names distinct from Clight's. Other names use
// csyntax_. HOL mutual datatypes supply joint induction and recursion.
// The function record is a datatype with projections, and label, fundef
// and program are type abbreviations. The latter two specialize Ctypes.

///|
fn define_csyntax() -> Unit raise {
  let constructors = [
    ("Eval", ["Val"]), ("Evar", ["Positive"]),
    ("Efield", ["Csyntax_expr", "Positive"]), ("Evalof", ["Csyntax_expr"]),
    ("Ederef", ["Csyntax_expr"]), ("Eaddrof", ["Csyntax_expr"]),
    ("Eunop", ["Cop_unary_operation", "Csyntax_expr"]),
    ("Ebinop", ["Cop_binary_operation", "Csyntax_expr", "Csyntax_expr"]),
    ("Ecast", ["Csyntax_expr"]), ("Eseqand", ["Csyntax_expr", "Csyntax_expr"]),
    ("Eseqor", ["Csyntax_expr", "Csyntax_expr"]),
    ("Econdition", ["Csyntax_expr", "Csyntax_expr", "Csyntax_expr"]),
    ("Esizeof", ["Ctypes_type"]), ("Ealignof", ["Ctypes_type"]),
    ("Eassign", ["Csyntax_expr", "Csyntax_expr"]),
    ("Eassignop", ["Cop_binary_operation", "Csyntax_expr", "Csyntax_expr", "Ctypes_type"]),
    ("Epostincr", ["Cop_incr_or_decr", "Csyntax_expr"]),
    ("Ecomma", ["Csyntax_expr", "Csyntax_expr"]),
    ("Ecall", ["Csyntax_expr", "Csyntax_exprlist"]),
    ("Ebuiltin", ["External_function", "List[Ctypes_type]", "Csyntax_exprlist"]),
    ("Eloc", ["Positive", "Word[64]", "Ctypes_bitfield"]),
    ("Eparen", ["Csyntax_expr", "Ctypes_type"]),
  ]
  let annotated = constructors.map(row => {
    let (name, args) = row
    "Csyntax_\{name}(" + (args + ["Ctypes_type"]).join(", ") + ")"
  })
  datatype(
    "csyntax_expr",
    "enum Csyntax_expr { " + annotated.join("; ") +
    " } enum Csyntax_exprlist { Csyntax_Enil; Csyntax_Econs(Csyntax_expr, Csyntax_exprlist) }",
  )
  def(
    "csyntax_eindex",
    (
      #|∀ r1 : Csyntax_expr, ∀ r2 : Csyntax_expr, ∀ ty : Ctypes_type,
      #|csyntax_eindex(r1, r2, ty) ==
      #|  Csyntax_Ederef(Csyntax_Ebinop(Cop_Oadd, r1, r2, Ctypes_Tpointer(ty, ctypes_noattr)), ty)
    ),
  )
  def(
    "csyntax_epreincr",
    (
      #|∀ id : Cop_incr_or_decr, ∀ l : Csyntax_expr, ∀ ty : Ctypes_type,
      #|csyntax_epreincr(id, l, ty) ==
      #|  Csyntax_Eassignop((match id { Cop_Incr => Cop_Oadd; Cop_Decr => Cop_Osub }),
      #|    l, Csyntax_Eval(Vint(integers_one), ctypes_type_int32s), ctypes_typeconv(ty), ty)
    ),
  )
  let select = @lib.coq_string("__builtin_sel")
  def(
    "csyntax_eselection",
    (
      $|∀ r1 : Csyntax_expr, ∀ r2 : Csyntax_expr, ∀ r3 : Csyntax_expr, ∀ ty : Ctypes_type,
      $|csyntax_eselection(r1, r2, r3, ty) ==
      $|  ((t : Xtype) => Csyntax_Ebuiltin(EF_builtin(\{select}, Mksignature([Xint, t, t], t, cc_default)),
      $|    [ctypes_type_bool, ty, ty], Csyntax_Econs(r1, Csyntax_Econs(r2, Csyntax_Econs(r3, Csyntax_Enil))), ty))
      $|  (inj_type(ctypes_typ_of_type(ty)))
    ),
  )
  rec_def("csyntax_typeof", thm("csyntax_expr_recursion"), constructors.map(row => {
    let (name, args) = row
    let fields = Array::makei(args.length(), i => "a_\{name}_\{i}") + ["ty"]
    "csyntax_typeof(Csyntax_\{name}(" + fields.join(", ") + ")) == ty"
  }).join(" && "))
  type_alias("csyntax_label", "Positive")
  datatype(
    "csyntax_statement",
    (
      #|enum Csyntax_statement {
      #|  Csyntax_Sskip; Csyntax_Sdo(Csyntax_expr);
      #|  Csyntax_Ssequence(Csyntax_statement, Csyntax_statement);
      #|  Csyntax_Sifthenelse(Csyntax_expr, Csyntax_statement, Csyntax_statement);
      #|  Csyntax_Swhile(Csyntax_expr, Csyntax_statement);
      #|  Csyntax_Sdowhile(Csyntax_expr, Csyntax_statement);
      #|  Csyntax_Sfor(Csyntax_statement, Csyntax_expr, Csyntax_statement, Csyntax_statement);
      #|  Csyntax_Sbreak; Csyntax_Scontinue; Csyntax_Sreturn(Option[Csyntax_expr]);
      #|  Csyntax_Sswitch(Csyntax_expr, Csyntax_labeled_statements);
      #|  Csyntax_Slabel(Csyntax_label, Csyntax_statement); Csyntax_Sgoto(Csyntax_label)
      #|}
      #|enum Csyntax_labeled_statements {
      #|  Csyntax_LSnil;
      #|  Csyntax_LScons(Option[Int], Csyntax_statement, Csyntax_labeled_statements)
      #|}
    ),
  )
  datatype(
    "csyntax_function",
    (
      #|enum Csyntax_function {
      #|  Csyntax_Mkfunction(Ctypes_type, Calling_convention,
      #|    List[(Positive, Ctypes_type)], List[(Positive, Ctypes_type)], Csyntax_statement)
      #|}
    ),
  )
  for (field, value) in [
    ("return", "res"), ("callconv", "cc"), ("params", "ps"), ("vars", "vs"), ("body", "body"),
  ] {
    def("csyntax_fn_" + field, "csyntax_fn_\{field}(Csyntax_Mkfunction(res, cc, ps, vs, body)) == \{value}")
  }
  def("csyntax_var_names", "∀ vars : List[(Positive, Ctypes_type)], csyntax_var_names(vars) == MAP(FST, vars)")
  type_alias("csyntax_fundef", "Ctypes_fundef[Csyntax_function]")
  def(
    "csyntax_type_of_function",
    (
      #|∀ f : Csyntax_function, csyntax_type_of_function(f) ==
      #|  Ctypes_Tfunction(ctypes_type_of_params(csyntax_fn_params(f)), csyntax_fn_return(f), csyntax_fn_callconv(f))
    ),
  )
  def(
    "csyntax_type_of_fundef",
    (
      #|(csyntax_type_of_fundef : (Csyntax_fundef) -> Ctypes_type)(Ctypes_Internal(f)) == csyntax_type_of_function(f) &&
      #|csyntax_type_of_fundef(Ctypes_External(ef, args, res, cc)) == Ctypes_Tfunction(args, res, cc)
    ),
  )
  type_alias("csyntax_program", "Ctypes_program[Csyntax_function]")
}

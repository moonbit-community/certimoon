// CompCert v3.18, Cminorgenproof.v, operator evaluation. See
// cminorgen.mbt for the license. State the compatibility properties
// first for option results and then specialize to successful evaluation.
// Comparisons use the pointer side conditions of the shared Values theory.

///|
fn prove_cminorgen_comparisons() -> Unit raise {
  let inj = "∀ f : \{op_injection_type}, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let ints = [thm("val_of_bool"), thm("vtrue"), thm("vfalse"), thm("val_inject_int_l")]
  lemma("cminorgen_val_inject_val_of_bool",
    inj + "∀ b : Bool, val_inject(f, val_of_bool(b), val_of_bool(b))",
    seq([gens, rw(ints), @class.cond_cases_tac, rw(ints)]))
  lemma("cminorgen_val_inject_val_of_optbool",
    inj + "∀ b : Option[Bool], val_inject(f, val_of_optbool(b), val_of_optbool(b))",
    seq([gens, @tactics.match_mp_tac(thm("op_of_optbool_inject")), rw([])]))
  lemma("cminorgen_cmp_option",
    inj + (
      #|∀ x : Option[Bool], ∀ y : Option[Bool], (∀ b : Bool, x == SOME(b) → y == SOME(b)) →
      #|  val_opt_inject(f, option_map(val_of_bool, x), option_map(val_of_bool, y))
    ),
    seq([
      gens, cases_on("x", "Option[Bool]", "option"), cases_on("y", "Option[Bool]", "option"),
      rw([thm("val_opt_inject"), thm("option_map"), @ind_types.distinctness("option"),
          @ind_types.injectivity("option")]),
      strip, op_meson([thm("cminorgen_val_inject_val_of_bool")]),
    ]))
  lemma("cminorgen_cmp_value",
    inj + (
      #|∀ x : Option[Bool], ∀ y : Option[Bool], (∀ b : Bool, x == SOME(b) → y == SOME(b)) →
      #|  val_inject(f, val_of_optbool(x), val_of_optbool(y))
    ),
    seq([
      gens, cases_on("x", "Option[Bool]", "option"), @tactics.disch_tac,
      @tactics.match_mp_tac(thm("op_of_optbool_inject")), op_meson([]),
    ]))
}

///|
/// Splitting only the source operands is enough. The injection lemmas
/// determine every non-pointer target except when the source is Vundef.
fn prove_cminorgen_eval_ops() -> Unit raise {
  let f = "∀ f : \{op_injection_type}, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let inj = ["undef", "int", "long", "float", "single", "ptr"].map(k => thm("val_inject_" + k + "_l"))
  let opts = thm("val_opt_inject")
  let none = @tactics.prove(@common.tm(f + "∀ r : Option[Val], val_opt_inject(f, NONE, r)"),
    seq([gens, cases_on("r", "Option[Val]", "option"), rw([opts])]))
  let some = @tactics.prove(@common.tm(
    f + "∀ x : Val, ∀ y : Val, val_opt_inject(f, SOME(x), SOME(y)) == val_inject(f, x, y)"), rw([opts]))
  let lifts = [("Vint", "Word[32]"), ("Vlong", "Word[64]")].map(pair => {
    let (ctor, ty) = pair
    let cast = "option_map(\{ctor}, r)"
    @tactics.prove(@common.tm(f + "∀ r : Option[\{ty}], val_opt_inject(f, \{cast}, \{cast})"),
      seq([gens, cases_on("r", "Option[\{ty}]", "option"), rw(inj + [none, some, thm("option_map")])]))
  })
  let strong = ["add", "sub", "addl", "subl", "loword"]
  let compare = ["cmp", "cmpu", "cmpf", "cmpfs", "cmpl", "cmplu"]
  let scalar : @tactics.Tactic = g => {
    let mut body = g.1
    while @basics.is_imp(body) {
      body = @basics.dest_imp(body).1
    }
    let src = @basics.strip_comb(body).1.unsafe_nth(1)
    let op = @kernel.dest_const(@basics.strip_comb(src).0).0
    for s in strong {
      if op == "val_" + s {
        return seq([strip, op_meson([thm(s + "_inject")])])(g)
      }
    }
    for s in compare {
      if op == "val_" + s {
        let lift = if s == "cmpl" || s == "cmplu" { "cminorgen_cmp_option" } else { "cminorgen_cmp_value" }
        return seq([
          rw([thm(op)]), strip, @tactics.match_mp_tac(thm(lift)), strip,
          op_meson([thm(s + "_bool_inject"), thm("op_pointers_inject")]),
        ])(g)
      }
    }
    let vars = @kernel.frees(src).to_array().filter(v => @kernel.type_of(v) == @kernel.type_of(@common.tm("Vundef")))
    let split = vars.map(v => @tactics.struct_cases_tac(@bool.ispec(v, @ind_types.cases("val"))))
    let rules = inj + lifts + op_scalar_rules(src) + [some, none, thm("archi_ptr64")]
    seq(split + [rw(inj), strip, subst_vars(), rw(rules), @tactics.repeat_tac(@class.cond_cases_tac),
      @simp.asm_rewrite_tac(@list.List(rules))])(g)
  }
  let u = f + "∀ op : Cminor_unary_operation, ∀ a : Val, ∀ ta : Val, "
  let b = f + "∀ op : Cminor_binary_operation, ∀ a : Val, ∀ ta : Val, ∀ b : Val, ∀ tb : Val, ∀ m : Mem, ∀ tm : Mem, "
  for (kind, args, premises, source, target) in [
    ("unop", u, "val_inject(f, a, ta) → ", "op, a", "op, ta"),
    ("binop", b, "val_inject(f, a, ta) → val_inject(f, b, tb) → mem_inject(f, m, tm) → ", "op, a, b, m", "op, ta, tb, tm"),
  ] {
    let ty = if kind == "unop" { "unary_operation" } else { "binary_operation" }
    let eval = "cminor_eval_" + kind
    let name = "cminorgen_eval_" + kind
    lemma(name + "_opt_inject", args + premises + "val_opt_inject(f, \{eval}(\{source}), \{eval}(\{target}))",
      seq([
        gens, cases_on("op", "Cminor_" + ty, "cminor_" + ty), rw([thm(eval)]),
        @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv)), rw([some]), scalar,
      ]))
    let rule = @simp.rewrite_rule(@list.List([thm("val_opt_inject_result")]))(thm(name + "_opt_inject"))
    lemma(name + "_compat",
      args + "∀ v : Val, \{eval}(\{source}) == SOME(v) → " + premises +
      "(∃ tv : Val, \{eval}(\{target}) == SOME(tv) && val_inject(f, v, tv))",
      seq([strip, op_meson([rule])]))
  }
}

// SelectOp.vp and SelectLong.vp, bitwise operations on RV64.
// See selectop.mbt and selectlong.mbt for the licenses. The immediate
// forms share the same folding rules for 32-bit and 64-bit words.

///|
fn selectop_width(long : Bool) -> (String, String, String, String, String) {
  if long {
    ("selectlong_", "l", "Word[64]", "Vlong", "Olongconst")
  } else {
    ("selectop_", "", "Word[32]", "Vint", "Ointconst")
  }
}

///|
fn define_selectop_bitwise() -> Unit raise {
  for long in [false, true] {
    let (prefix, suffix, word, _, constant) = selectop_width(long)
    let literal = (v : String) => "CminorSel_Eop(\{constant}(\{v}), CminorSel_Enil)"
    for kind in ["and", "or", "xor"] {
      let name = kind + suffix
      let imm = prefix + name + "imm"
      let op = "O" + name + "imm"
      let apply = (n : String, a : String) => "CminorSel_Eop(\{op}(\{n}), CminorSel_Econs(\{a}, CminorSel_Enil))"
      let mask = "integers_\{kind}(n, k)"
      let both = apply(mask, "t")
      let nested = if kind == "xor" { "if \{mask} == integers_zero { t } else { \{both} }" } else { both }
      let fold = (
        $|match a {
        $|  \{literal("k")} => \{literal(mask)};
        $|  \{apply("k", "t")} => \{nested};
        $|  other => \{apply("n", "a")}
        #|}
      )
      let zero = if kind == "and" { literal("integers_zero") } else { "a" }
      let ones = match kind {
        "and" => "if n == integers_mone { a } else { \{fold} }"
        "or" => "if n == integers_mone { \{literal("integers_mone")} } else { \{fold} }"
        _ => fold
      }
      def(imm, "∀ n : \{word}, ∀ a : Cminorsel_expr, \{imm}(n, a) == (if n == integers_zero { \{zero} } else { \{ones} })")
      def(prefix + name, (
        $|∀ a : Cminorsel_expr, ∀ b : Cminorsel_expr, \{prefix}\{name}(a, b) == (match a {
        $|  \{literal("n")} => \{imm}(n, b);
        #|  other => match b {
        $|    \{literal("n")} => \{imm}(n, a);
        $|    rest => CminorSel_Eop(O\{name}, CminorSel_Econs(a, CminorSel_Econs(b, CminorSel_Enil)))
        #|  }
        #|})
      ))
    }
    let neg = if long { "notl" } else { "notint" }
    def(prefix + neg, "∀ a : Cminorsel_expr, \{prefix}\{neg}(a) == \{prefix}xor\{suffix}imm(integers_mone, a)")
  }
}

///|
/// Use the source value as the witness of constructor soundness when
/// the selected operation gives exactly that value.
fn selectop_exact() -> @tactics.Tactic raise {
  let refl = rw([thm("val_lessdef_iff")])
  g => {
    let (_, less) = @basics.dest_conj(@basics.dest_exists(g.1).1)
    let (head, args) = @basics.strip_comb(less)
    guard head is Const("val_lessdef", _) else { raise Failure("expected constructor result") }
    seq([@tactics.exists_tac(args.unsafe_nth(0)), refl])(g)
  }
}

///|
fn prove_selectop_bitwise_immediate() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let unary = thm("selectop_unary_constructor_sound")
  let eval = selectop_eval_rules()
  let less = thm("val_lessdef_iff")
  let values = cases_on("x", "Val", "val")
  for long in [false, true] {
    let (prefix, suffix, word, ctor, _) = selectop_width(long)
    for kind in ["and", "or", "xor"] {
      let name = kind + suffix
      let imm = prefix + name + "imm"
      let valop = "val_" + name
      let op = "integers_" + kind
      let sem = thm(valop)
      let comm = thm(op + "_commut")
      let assoc = @tactics.prove(@common.tm((
        $|∀ x : Val, ∀ k : \{word}, ∀ n : \{word},
        $|\{valop}(\{valop}(x, \{ctor}(k)), \{ctor}(n)) == \{valop}(x, \{ctor}(\{op}(n, k)))
      )), seq([gens, values, rw([sem, thm(op + "_assoc"), comm])]))
      let boundary = (mask : String, identity : Bool) => {
        let value = "\{ctor}(integers_\{mask})"
        let result = if identity { "x" } else { value }
        let law = @tactics.prove(@common.tm("∀ x : Val, val_lessdef(\{valop}(x, \{value}), \{result})"),
          seq([gens, values, rw([sem, thm(op + "_" + mask), less])]))
        seq([
          subst_vars(), @tactics.disch_tac, @tactics.exists_tac(@common.tm("(\{result} : Val)")),
          @simp.asm_rewrite_tac(@list.List([law] + eval)),
        ])
      }
      let fold = seq([
        rw(eval), @tactics.strip_tac, subst_vars(), selectop_exact(), rw([sem, comm]),
      ])
      let normal = seq([@tactics.disch_tac, selectop_exact(), rw(eval), op_meson([])])
      let merge = seq([
        rw(eval), @tactics.strip_tac, subst_vars(), rw([assoc]),
        if kind == "xor" {
          @tactics.thenl(@class.cond_cases_tac, @list.List([
            seq([@simp.asm_rewrite_tac(@list.List([])),
              @tactics.exists_tac(@common.tm("(x' : Val)")), @simp.asm_rewrite_tac(@list.List([])),
              cases_on("x'", "Val", "val"), rw([sem, less, thm("integers_xor_zero")])]),
            seq([selectop_exact(), rw(eval), op_meson([])]),
          ]))
        } else { seq([selectop_exact(), op_meson([])]) },
      ])
      let arms = selectop_match([fold, merge, normal])
      let nonzero = if kind == "xor" { arms } else {
        @tactics.thenl(@class.cond_cases_tac, @list.List([boundary("mone", kind == "and"), arms]))
      }
      lemma(prefix + "eval_" + name + "imm", selectop_ctx + (
        $|∀ n : \{word}, selectop_unary_constructor_sound(ge, sp, e, m, \{imm}(n), (x : Val) => \{valop}(x, \{ctor}(n)))
      ), seq([
        rw([unary, thm(imm)]), gens,
        @tactics.thenl(@class.cond_cases_tac, @list.List([boundary("zero", kind != "and"), nonzero])),
      ]))
    }
  }
}

///|
fn prove_selectop_bitwise() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let unary = thm("selectop_unary_constructor_sound")
  let binary = thm("selectop_binary_constructor_sound")
  let expand = @simp.rewrite_rule(@list.List([unary]))
  let eval = selectop_eval_rules()
  let direct = seq([@tactics.disch_tac, @tactics.disch_tac, selectop_exact(), rw(eval), op_meson([])])
  for long in [false, true] {
    let (prefix, suffix, word, ctor, _) = selectop_width(long)
    for kind in ["and", "or", "xor"] {
      let name = kind + suffix
      let sem = "val_" + name
      let imm = expand(thm(prefix + "eval_" + name + "imm"))
      let comm = @tactics.prove(@common.tm((
        $|∀ n : \{word}, ∀ x : Val, \{sem}(\{ctor}(n), x) == \{sem}(x, \{ctor}(n))
      )), seq([gens, cases_on("x", "Val", "val"), rw([thm(sem), thm("integers_" + kind + "_commut")])]))
      let constant = (left : Bool) => seq([
        rw(eval), @tactics.disch_tac, @tactics.disch_tac, subst_vars(),
        if left { rw([comm]) } else { @tactics.all_tac },
        @tactics.match_mp_tac(imm), @simp.asm_rewrite_tac(@list.List([])),
      ])
      lemma(prefix + "eval_" + name, selectop_ctx +
        "selectop_binary_constructor_sound(ge, sp, e, m, \{prefix}\{name}, \{sem})", seq([
        rw([binary, thm(prefix + name)]), gens,
        selectop_match([constant(true), selectop_match([constant(false), direct])]),
      ]))
    }
    let neg = if long { "notl" } else { "notint" }
    let sem = "val_" + neg
    let not_xor = @tactics.prove(@common.tm(
      "∀ x : Val, \{sem}(x) == val_xor\{suffix}(x, \{ctor}(integers_mone))"),
      seq([gens, cases_on("x", "Val", "val"), rw([thm(sem), thm("val_xor" + suffix), thm("integers_not")])]))
    let xor = expand(thm(prefix + "eval_xor" + suffix + "imm"))
    lemma(prefix + "eval_" + neg, selectop_ctx +
      "selectop_unary_constructor_sound(ge, sp, e, m, \{prefix}\{neg}, \{sem})",
      seq([rw([unary, thm(prefix + neg), not_xor]), gens, @tactics.match_accept_tac(xor)]))
  }
}

// CompCert v3.18, common/Values.v, section VAL_INJ_OPS. These are the
// pointer hypotheses shared by the RISC-V comparisons and evaluators.

///|
fn prove_values_pointer_comparisons() -> Unit raise {
  let env = "∀ f : \{injection_type}, ∀ p : (Positive, Int) -> Bool, ∀ q : (Positive, Int) -> Bool, "
  let wp = (p : String, b : String, x : String) => "val_weak_valid_ptr(\{p}, \{b}, integers_unsigned(\{x}))"
  let vp = (p : String, b : String, x : String) => "\{p}(\{b}, integers_unsigned(\{x}))"
  let add = (x : String, d : String) => "integers_add(\{x}, integers_repr(\{d}))"
  let map = (b : String, t : String, d : String) => "f(\{b}) == SOME((\{t}, \{d}))"
  let x = add("x", "d")
  let y = add("y", "e")
  let a = map("a", "a'", "d")
  let b = map("b", "b'", "e")
  let ab = "∀ a : Positive, ∀ x : Word[64], ∀ a' : Positive, ∀ d : Int, "
  let both = ab + "∀ b : Positive, ∀ y : Word[64], ∀ b' : Positive, ∀ e : Int, "
  let range = "integers_unsigned(x) + integers_unsigned((integers_repr(d) : Word[64]))"
  let valid = ab + "\{a} → \{vp("p", "a", "x")} → \{vp("q", "a'", x)}"
  let weak = ab + "\{a} → \{wp("p", "a", "x")} → \{wp("q", "a'", x)}"
  let bounds = ab + "\{a} → \{wp("p", "a", "x")} → int_of_num(0) <= \{range} && \{range} <= \{ptr_max}"
  let diff = both + "!(a == b) → \{vp("p", "a", "x")} → \{vp("p", "b", "y")} → \{a} → \{b} → !(a' == b') || !(integers_unsigned(\{x}) == integers_unsigned(\{y}))"
  let hyp = "val_inject_pointers(f, p, q)"
  let laws = [("valid", valid), ("weak", weak), ("bounds", bounds), ("distinct", diff)]
  let group = def("val_inject_pointers", env + hyp + " == (" + laws.map(l => "(\{l.1})").join(" && ") + ")")
  let proj = laws.map(l => lemma("val_inject_pointers_" + l.0, env + hyp + " → (" + l.1 + ")", seq([rw([group]), meson([])])))
  let cases_on = (v : String, ty : String, name : String) => @tactics.struct_cases_tac(@bool.ispec(tm("(\{v} : \{ty})"), @ind_types.cases(name)))
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let none = @ind_types.distinctness("option")
  let some = @ind_types.injectivity("option")
  let guard_some = lemma("val_compare_guard_some",
    "∀ p : Bool, ∀ opt : Option[A], ∀ r : A, ((if p { opt } else { NONE }) == SOME(r)) == (p && opt == SOME(r))",
    seq([gens, @class.cond_cases_tac, asm_rw([none])]))
  let at = ["undef", "int", "long", "float", "single", "ptr"].map(n => thm("val_inject_" + n + "_l"))
  let xy = "∀ c : Comparison, ∀ v1 : Val, ∀ v2 : Val, ∀ v1' : Val, ∀ v2' : Val, ∀ r : Bool, val_inject(f, v1, v1') → val_inject(f, v2, v2') → "
  for n in ["cmpl", "cmpf", "cmpfs", "cmpu"] {
    let op = "val_" + n + "_bool"
    let (p, q) = if n == "cmpu" { ("p, ", "q, ") } else { ("", "") }
    let pre = if n == "cmpu" { env } else { "∀ f : \{injection_type}, " }
    let _ = lemma(n + "_bool_inject", pre + xy + "\{op}(\{p}c, v1, v2) == SOME(r) → \{op}(\{q}c, v1', v2') == SOME(r)",
      seq([gens, cases_on("v1", "Val", "val"), cases_on("v2", "Val", "val"), rw(at), strip(), subst_vars(),
        @tactics.pop_assum(h => @tactics.mp_tac(h)), rw([thm(op), none, thm("archi_ptr64")])]))
  }
  let valid_weak = lemma("val_valid_weak", "∀ p : (Positive, Int) -> Bool, ∀ b : Positive, ∀ ofs : Int, p(b, ofs) → val_weak_valid_ptr(p, b, ofs)", seq([rw([thm("val_weak_valid_ptr")]), meson([])]))
  let translated = @bool.gen_all(@simp.rewrite_rule(ths([@words.thm("DIMINDEX_64")]))(@bool.ispecl(
    @list.List(["(c : Comparison)", "(x : Word[64])", "(y : Word[64])", "(integers_repr(d) : Word[64])"].map(tm)),
    thm("integers_translate_cmpu"))))
  let cp = "val_cmplu_bool"
  let cpp = (p : String, a : String, x : String, b : String, y : String) => "\{cp}(\{p}, c, Vptr(\{a}, \{x}), Vptr(\{b}, \{y})) == SOME(r)"
  let cr = "∀ c : Comparison, ∀ r : Bool, "
  let red = [thm(cp), thm("archi_ptr64"), guard_some, some, none]
  let same = lemma("val_cmplu_same_block_inject", env + ab + "∀ y : Word[64], " + cr + "\{hyp} → \{a} → \{cpp("p", "a", "x", "a", "y")} → \{cpp("q", "a'", x, "a'", add("y", "d"))}",
    seq([gens, rw(red), strip(), @tactics.repeat_tac(@tactics.conj_tac), meson([proj[1], proj[2], translated])]))
  let cmp_diff = lemma("val_cmplu_different_offsets", cr + "∀ x : Word[64], ∀ y : Word[64], !(integers_unsigned(x) == integers_unsigned(y)) → val_cmp_different_blocks(c) == SOME(r) → integers_cmpu(c, x, y) == r",
    seq([gens, cases_on("c", "Comparison", "comparison"), rw([thm("val_cmp_different_blocks"), thm("integers_cmpu"), thm("integers_eq"), some, none]), meson([])]))
  let different = lemma("val_cmplu_different_blocks_inject", env + both + cr + "\{hyp} → !(a == b) → \{a} → \{b} → \{cpp("p", "a", "x", "b", "y")} → \{cpp("q", "a'", x, "b'", y)}",
    seq([gens, @tactics.disch_tac, @tactics.disch_tac,
      @class.asm_cases_tac(tm("(a' : Positive) == b'")), asm_rw(red), strip(), @tactics.repeat_tac(@tactics.conj_tac),
      meson([proj[0], proj[1], proj[3], valid_weak, cmp_diff])]))
  let ptrs = lemma("val_cmplu_pointers_inject", env + both + cr + "\{hyp} → \{a} → \{b} → \{cpp("p", "a", "x", "b", "y")} → \{cpp("q", "a'", x, "b'", y)}",
    seq([gens, @class.asm_cases_tac(tm("(a : Positive) == b")), strip(), same_injection(), meson([same, different])]))
  let _ = lemma("cmplu_bool_inject", env + "\{hyp} → (" + xy + "\{cp}(p, c, v1, v2) == SOME(r) → \{cp}(q, c, v1', v2') == SOME(r))",
    seq([gens, @tactics.disch_tac, gens, cases_on("v1", "Val", "val"), cases_on("v2", "Val", "val"), rw(at), strip(), subst_vars(),
      @tactics.pop_assum(h => @tactics.mp_tac(h)), @tactics.try_tac(seq([rw(red), @tactics.no_tac])),
      g => {
        let left = @basics.dest_imp(g.1).0
        let args = @basics.strip_comb(@kernel.dest_eq(left).0).1.to_array()
        let is_ptr = (v : @kernel.Term) => {
          let head = @basics.strip_comb(v).0
          @kernel.is_const(head) && @kernel.dest_const(head).0 == "Vptr"
        }
        if is_ptr(args[2]) && is_ptr(args[3]) { meson([ptrs])(g) } else { seq([rw(red), meson([proj[1]])])(g) }
      }]))
}

// Value identities for multiplication in SelectOpproof.v and
// SelectLongproof.v. See selectop.mbt and selectlong.mbt for the licenses.

///|
fn prove_selectop_mul_values() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let split = cases_on("x", "Val", "val")
  for long in [false, true] {
    let (prefix, suffix, word, ctor, _) = selectop_width(long)
    let (shl, shift, bound) = selectop_shift_ops(long, "shl", "shll")
    let name = prefix + "mul" + suffix
    let mul = "val_mul" + suffix
    let add = "val_add" + suffix
    let imm = (k : String) => "\{mul}(x, \{ctor}(\{k}))"
    let rules = [thm(mul), thm(add), thm("archi_ptr64")]
    let ctx = "∀ x : Val, "
    let const_n = "∀ n : \{word}, "
    let comm = thm("integers_mul_commut")
    lemma(name + "_const", ctx + const_n + "\{mul}(\{ctor}(n), x) == \{imm("n")}",
      seq([gens, split, rw([thm(mul), comm])]))
    lemma(name + "_offset", ctx + const_n + (
      $|∀ k : \{word}, \{mul}(\{add}(x, \{ctor}(k)), \{ctor}(n)) ==
      $|  \{add}(\{imm("n")}, \{ctor}(integers_mul(n, k)))
    ), seq([gens, split, rw(rules + [thm("integers_mul_add_distr_l"), comm])]))
    let bit = (i : String) => "\{shift}(integers_one, \{i})"
    let shifted = (i : String) => "val_\{shl}(x, Vint(\{i}))"
    let shifts = seq([
      gens, @tactics.strip_tac, split, @simp.asm_rewrite_tac(@list.List(rules + [
        thm("val_" + shl), thm("integers_mul_add_distr_r"), @equal.gsym(thm(shift + "_mul")),
      ])),
    ])
    let count = ctx + "∀ i : Word[32], "
    lemma(name + "_shift", count +
      "integers_ltu(i, \{bound}) → \{imm(bit("i"))} == \{shifted("i")}", shifts)
    let sum = "integers_add(\{bit("i")}, \{bit("j")})"
    lemma(name + "_shifts", count + (
      #|∀ j : Word[32],
      $|integers_ltu(i, \{bound}) && integers_ltu(j, \{bound}) →
      $|  \{imm(sum)} == \{add}(\{shifted("i")}, \{shifted("j")})
    ), shifts)
  }
}

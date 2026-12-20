// Value identities used by SelectOpproof.v and SelectLongproof.v.
// See selectop.mbt and selectlong.mbt for the licenses. At RV64 the
// 32-bit operators on pointers produce Vundef. The 64-bit subtraction
// cases also distinguish pointers to the same and different blocks.

///|
fn selectop_add_arith() -> @tactics.Tactic raise {
  let laws = [
    "archi_ptr64", "val_add", "val_addl", "val_sub", "val_subl", "val_offset_ptr",
    "ptrofs_of_int64", "ptrofs_to_int64", "integers_repr_unsigned", "integers_add_word",
    "integers_sub_word", "integers_neg_word", "val_lessdef_iff", "integers_zero_word",
  ].map(thm) + [@ind_types.injectivity("val"), @ind_types.distinctness("val")]
  seq([
    rw(laws), @tactics.try_tac(@class.cond_cases_tac), rw(laws),
    @tactics.repeat_tac(@tactics.conj_tac),
    g => @tactics.accept_tac(@words.word_rule(g.1))(g),
  ])
}

///|
fn prove_selectop_add_values() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let arith = selectop_add_arith()
  let one = seq([gens, cases_on("x", "Val", "val"), arith])
  let two = seq([gens, cases_on("x", "Val", "val"), cases_on("y", "Val", "val"), arith])
  for long in [false, true] {
    let (prefix, suffix, word, ctor, _) = selectop_width(long)
    let add = "val_add" + suffix
    let sub = "val_sub" + suffix
    let ofs = if long { "ptrofs_of_int64" } else { "ptrofs_of_int" }
    let inc = (x : String, i : String) => "\{add}(\{x}, \{ctor}(\{i}))"
    let left = inc("x", "i")
    let right = inc("y", "j")
    let ctx = "∀ x : Val, ∀ y : Val, "
    let a = "∀ i : \{word}, "
    let b = "∀ j : \{word}, "
    let name = prefix + "add" + suffix
    lemma(name + "_const", "∀ x : Val, " + a + "\{add}(\{ctor}(i), x) == \{left}", one)
    lemma(name + "_imm", "∀ x : Val, " + a + b +
      "\{inc(left, "j")} == \{inc("x", "integers_add(j, i)")}", one)
    lemma(name + "_zero", "∀ x : Val, val_lessdef(\{inc("x", "integers_zero")}, x)", one)
    for (op, base, combine, rhs) in [
      (add, name, "integers_add(i, j)", "j"),
      (sub, prefix + "sub" + suffix, "integers_sub(i, j)", "integers_neg(j)"),
    ] {
      let raw = "\{op}(x, y)"
      lemma(base + "_both", ctx + a + b + "\{op}(\{left}, \{right}) == \{inc(raw, combine)}", two)
      lemma(base + "_left", ctx + a + "\{op}(\{left}, y) == \{inc(raw, "i")}", two)
      lemma(base + "_right", ctx + b + "\{op}(x, \{right}) == \{inc(raw, rhs)}", two)
    }
    lemma(prefix + "sub" + suffix + "_const", "∀ x : Val, " + b +
      "\{sub}(x, \{ctor}(j)) == \{inc("x", "integers_neg(j)")}", one)
    let stack = "val_offset_ptr(y, n)"
    let index = "∀ n : Word[64], "
    lemma(name + "_stack_left", ctx + index + a +
      "\{add}(\{left}, \{stack}) == \{add}(val_offset_ptr(y, integers_add(\{ofs}(i), n)), x)", two)
    lemma(name + "_stack_right", ctx + index + a +
      "\{add}(\{stack}, \{left}) == \{add}(val_offset_ptr(y, integers_add(n, \{ofs}(i))), x)", two)
  }
}

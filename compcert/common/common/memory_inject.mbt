// CompCert's common/Memory.v (v3.18), memory injections. The Prop record
// inject' and its alias inject are a conjunction with all seven projections.
// Ptrofs.max_unsigned is the 64-bit modulus minus one. The HOL Bool
// predicates valid_pointer and weak_valid_pointer express Coq's = true.
// mem_flat_inj_some spells out the result of Coq's option inversion.

///|
let ptr_max : String = "(two_power_nat(64) - int_of_num(1))"

///|
let inject_fields : Array[(String, String)] = [
  ("mi_inj", "mem_mem_inj(f, m1, m2)"),
  ("mi_freeblocks", "(∀ b : Positive, !mem_valid_block(m1, b) → f(b) == NONE)"),
  ("mi_mappedblocks", "(∀ b : Positive, ∀ b' : Positive, ∀ delta : Int, f(b) == SOME((b', delta)) → mem_valid_block(m2, b'))"),
  ("mi_no_overlap", "mem_meminj_no_overlap(f, m1)"),
  ("mi_representable", "(∀ b : Positive, ∀ b' : Positive, ∀ delta : Int, ∀ ofs : Word[64], f(b) == SOME((b', delta)) → mem_perm(m1, b, integers_unsigned(ofs), Max, Nonempty) || mem_perm(m1, b, integers_unsigned(ofs) - int_of_num(1), Max, Nonempty) → delta >= int_of_num(0) && int_of_num(0) <= integers_unsigned(ofs) + delta && integers_unsigned(ofs) + delta <= \{ptr_max})"),
  ("mi_perm_inv", "(∀ b1 : Positive, ∀ ofs : Int, ∀ b2 : Positive, ∀ delta : Int, ∀ k : Perm_kind, ∀ p : Permission, f(b1) == SOME((b2, delta)) → mem_perm(m2, b2, ofs + delta, k, p) → mem_perm(m1, b1, ofs, k, p) || !mem_perm(m1, b1, ofs, Max, Nonempty))"),
  ("mi_metadata", "(∀ b : Positive, ∀ b' : Positive, ∀ delta : Int, ∀ ofs : Int, f(b) == SOME((b', delta)) → mem_perm(m1, b, ofs, Max, Nonempty) → ofs < int_of_num(0) → delta == int_of_num(0))"),
]

///|
fn define_memory_inject() -> Unit raise {
  let _ = def("mem_inject", inj_env + "mem_inject(f, m1, m2) == (" + inject_fields.map(field => field.1).join(" && ") + ")")
  let _ = def("mem_flat_inj", "∀ thr : Positive, ∀ b : Positive, mem_flat_inj(thr, b) == (if plt(b, thr) { SOME((b, int_of_num(0))) } else { NONE })")
  let _ = def("mem_inject_neutral", "∀ thr : Positive, ∀ m : Mem, mem_inject_neutral(thr, m) == mem_mem_inj(mem_flat_inj(thr), m, m)")
}

///|
fn prove_memory_inject() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  for i, field in inject_fields {
    let _ = lemma(
      "mem_" + field.0, inj_env + "mem_inject(f, m1, m2) → " + field.1,
      seq([gens, rw([thm("mem_inject")]), @tactics.disch_then(h => @tactics.accept_tac(@bool.conjuncts_rule(h).to_array()[i]))]),
    )
  }
  let inject = "mem_inject(f, m1, m2)"
  let mapping = "f(b1) == SOME((b2, delta))"
  let bbd = "∀ b1 : Positive, ∀ b2 : Positive, ∀ delta : Int, "
  let access = "∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, "
  let inj = thm("mem_mi_inj")
  let _ = lemma(
    "mem_valid_block_inject_1",
    inj_env + bbd + "\{mapping} → \{inject} → mem_valid_block(m1, b1)",
    meson([thm("mem_mi_freeblocks"), @ind_types.distinctness("option")]),
  )
  let _ = lemma(
    "mem_valid_block_inject_2",
    inj_env + bbd + "\{mapping} → \{inject} → mem_valid_block(m2, b2)",
    meson([thm("mem_mi_mappedblocks")]),
  )
  let perm = lemma(
    "mem_perm_inject",
    inj_env + bbd + access + "\{mapping} → \{inject} → mem_perm(m1, b1, ofs, k, p) → mem_perm(m2, b2, ofs + delta, k, p)",
    meson([inj, thm("mem_perm_inj")]),
  )
  let _ = lemma(
    "mem_perm_inject_inv",
    inj_env + "∀ b1 : Positive, ∀ ofs : Int, ∀ b2 : Positive, ∀ delta : Int, ∀ k : Perm_kind, ∀ p : Permission, \{inject} → \{mapping} → mem_perm(m2, b2, ofs + delta, k, p) → mem_perm(m1, b1, ofs, k, p) || !mem_perm(m1, b1, ofs, Max, Nonempty)",
    meson([thm("mem_mi_perm_inv")]),
  )
  let _ = lemma(
    "mem_range_perm_inject",
    inj_env + bbd + "∀ lo : Int, ∀ hi : Int, ∀ k : Perm_kind, ∀ p : Permission, \{mapping} → \{inject} → mem_range_perm(m1, b1, lo, hi, k, p) → mem_range_perm(m2, b2, lo + delta, hi + delta, k, p)",
    meson([inj, thm("mem_range_perm_inj")]),
  )
  let _ = lemma(
    "mem_valid_access_inject",
    inj_env + "∀ chunk : Memory_chunk, ∀ b1 : Positive, ∀ ofs : Int, ∀ b2 : Positive, ∀ delta : Int, ∀ p : Permission, \{mapping} → \{inject} → mem_valid_access(m1, chunk, b1, ofs, p) → mem_valid_access(m2, chunk, b2, ofs + delta, p)",
    meson([inj, thm("mem_valid_access_inj")]),
  )
  let ptr = "∀ b1 : Positive, ∀ ofs : Int, ∀ b2 : Positive, ∀ delta : Int, "
  let vp = lemma(
    "mem_valid_pointer_inject",
    inj_env + ptr + "\{mapping} → \{inject} → mem_valid_pointer(m1, b1, ofs) → mem_valid_pointer(m2, b2, ofs + delta)",
    seq([rw([thm("mem_valid_pointer")]), meson([perm])]),
  )
  let _ = lemma(
    "mem_weak_valid_pointer_inject",
    inj_env + ptr + "\{mapping} → \{inject} → mem_weak_valid_pointer(m1, b1, ofs) → mem_weak_valid_pointer(m2, b2, ofs + delta)",
    seq([rw([thm("mem_weak_valid_pointer"), int_arith_rule("∀ x : Int, ∀ d : Int, x + d - int_of_num(1) == (x - int_of_num(1)) + d")]), meson([vp])]),
  )
  let _ = lemma(
    "mem_inject_no_overlap",
    inj_env + "∀ b1 : Positive, ∀ b2 : Positive, ∀ b1' : Positive, ∀ b2' : Positive, ∀ delta1 : Int, ∀ delta2 : Int, ∀ ofs1 : Int, ∀ ofs2 : Int, \{inject} → !(b1 == b2) → f(b1) == SOME((b1', delta1)) → f(b2) == SOME((b2', delta2)) → mem_perm(m1, b1, ofs1, Max, Nonempty) → mem_perm(m1, b2, ofs2, Max, Nonempty) → !(b1' == b2') || !(ofs1 + delta1 == ofs2 + delta2)",
    meson([@simp.rewrite_rule(ths([thm("mem_meminj_no_overlap")]))(thm("mem_mi_no_overlap"))]),
  )
  let _ = lemma(
    "mem_load_inject",
    inj_env + "∀ chunk : Memory_chunk, " + ptr + "∀ v1 : Val, \{inject} → mem_load(chunk, m1, b1, ofs) == SOME(v1) → \{mapping} → (∃ v2 : Val, mem_load(chunk, m2, b2, ofs + delta) == SOME(v2) && val_inject(f, v1, v2))",
    meson([inj, thm("mem_load_inj")]),
  )
  let _ = lemma(
    "mem_loadbytes_inject",
    inj_env + "∀ b1 : Positive, ∀ ofs : Int, ∀ len : Int, ∀ b2 : Positive, ∀ delta : Int, ∀ bytes1 : List[Memval], \{inject} → mem_loadbytes(m1, b1, ofs, len) == SOME(bytes1) → \{mapping} → (∃ bytes2 : List[Memval], mem_loadbytes(m2, b2, ofs + delta, len) == SOME(bytes2) && list_forall2((x : Memval) => (y : Memval) => memval_inject(f, x, y), bytes1, bytes2))",
    meson([inj, thm("mem_loadbytes_inj")]),
  )
  let flat = thm("mem_flat_inj")
  let flat_some = lemma(
    "mem_flat_inj_some",
    "∀ thr : Positive, ∀ b : Positive, ∀ b' : Positive, ∀ delta : Int, (mem_flat_inj(thr, b) == SOME((b', delta))) == (plt(b, thr) && b' == b && delta == int_of_num(0))",
    seq([gens, rw([flat]), @class.cond_cases_tac, asm_rw([@ind_types.distinctness("option"), @ind_types.injectivity("option"), @pair.thm("PAIR_EQ")]), meson([])]),
  )
  let flat_none = @tactics.prove(
    tm("∀ thr : Positive, ∀ b : Positive, (mem_flat_inj(thr, b) == NONE) == !plt(b, thr)"),
    seq([gens, rw([flat]), @class.cond_cases_tac, asm_rw([@ind_types.distinctness("option")])]),
  )
  let flat_no_overlap = lemma(
    "mem_flat_inj_no_overlap",
    "∀ thr : Positive, ∀ m : Mem, mem_meminj_no_overlap(mem_flat_inj(thr), m)",
    seq([rw([thm("mem_meminj_no_overlap"), flat_some]), strip(), subst_vars(), asm_rw([])]),
  )
  let unsigned_range = @simp.rewrite_rule(ths([@words.thm("DIMINDEX_64")]))(@bool.ispec(tm("(ofs : Word[64])"), thm("integers_unsigned_range_2")))
  let _ = lemma(
    "mem_neutral_inject",
    "∀ m : Mem, mem_inject_neutral(mem_nextblock(m), m) → mem_inject(mem_flat_inj(mem_nextblock(m)), m, m)",
    seq([
      rw([thm("mem_inject_neutral"), thm("mem_inject"), flat_no_overlap, thm("mem_valid_block"), flat_some, flat_none]),
      strip(), subst_vars(), asm_rw([@int.thm("INT_ADD_RID"), int_arith_rule("int_of_num(0) >= int_of_num(0)"), @bool.gen_all(unsigned_range)]),
      @tactics.disj1_tac,
      @tactics.first_assum(h => @tactics.accept_tac(@simp.rewrite_rule(ths([@int.thm("INT_ADD_RID")]))(h))),
    ]),
  )
  let _ = lemma(
    "mem_empty_inject_neutral",
    "∀ thr : Positive, mem_inject_neutral(thr, mem_empty)",
    seq([
      rw([thm("mem_inject_neutral"), thm("mem_mem_inj"), flat_some, thm("mem_perm_empty")]),
      strip(), subst_vars(), rw([@int.integer_rule(tm("∀ n : Int, divides(n, int_of_num(0))"))]),
    ]),
  )
}

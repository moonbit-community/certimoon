// CompCert's Operation and Asm_instruction have 94 and 168 constructors.
// The standard HOL datatype builder recurses through the pairwise
// inequalities when adding match rewrites. Split that conjunction
// iteratively on wasm-gc and store it as a balanced tree so the .holi
// printer and the importer's rewrite index can traverse it too. The
// construction, injectivity and distinctness theorems come from HOL's
// datatype package. These types have no recursive or nested-recursive fields.

///|
fn large_backend_type(name : String, spec : String) -> (@kernel.Thm, @kernel.Thm) raise {
  let (induction, recursion) = @ind_types.define_type_raw_v2(
    @term_syntax.parse_type_definition(spec),
  )
  let types = @class.inductive_type_store()
  types.val = types.val.prepend((name, (1L, induction, recursion)))
  let distinct = @ind_types.prove_constructors_distinct(recursion)
  let injective = @ind_types.prove_constructors_injective(recursion)
  let net = @ind_types.basic_rectype_net()
  let pairs = @bool.conjuncts_rule(distinct)
  for group in [@bool.conjuncts_rule(injective), pairs] {
    for th in group {
      for rule in @simp.mk_rewrites(false, th, @list.List([])) {
        net.val = @simp.net_of_thm(true, rule, net.val)
      }
    }
  }
  let inequalities = pairs.to_array()
  fn balanced(lo : Int, hi : Int) -> @kernel.Thm raise {
    if hi - lo == 1 {
      return inequalities[lo]
    }
    let mid = (lo + hi) / 2
    @bool.conj(balanced(lo, mid), balanced(mid, hi))
  }
  let distinct_store = @ind_types.distinctness_store()
  let theorem = balanced(0, inequalities.length())
  distinct_store.val = distinct_store.val.prepend((name, theorem))
  let injective_store = @ind_types.injectivity_store()
  injective_store.val = injective_store.val.prepend((name, injective))
  let defined = @ind_types.the_inductive_types()
  defined.val = defined.val.prepend((spec, (induction, recursion)))
  (induction, recursion)
}

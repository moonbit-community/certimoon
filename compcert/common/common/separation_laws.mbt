// CompCert v3.18, common/Separation.v, by Xavier Leroy, INRIA Paris.
// Copyright INRIA. Distributed under the GNU Lesser General Public
// License, version 2.1 or later. See LICENSE.
//
// Rearrangement and projection of separating conjunctions. HOL uses
// extensional equality for rewriting under m_pred, sepconj and mconj.

///|
fn prove_separation_laws() -> Unit raise {
  let pq = "∀ p : Massert, ∀ q : Massert, "
  let pqr = pq + "∀ r : Massert, "
  let mem = "∀ m : Mem, "
  let imp = thm("massert_imp")
  let eqv = thm("massert_eqv")
  let refl = lemma("massert_imp_refl", "∀ p : Massert, massert_imp(p, p)", rw([imp]))
  let trans = lemma("massert_imp_trans", pqr +
    "massert_imp(p, q) → massert_imp(q, r) → massert_imp(p, r)", seq([rw([imp]), meson([])]))
  let _ = lemma("massert_eqv_refl", "∀ p : Massert, massert_eqv(p, p)", rw([eqv, refl]))
  let _ = lemma("massert_eqv_sym", pq + "massert_eqv(p, q) → massert_eqv(q, p)",
    seq([rw([eqv]), meson([])]))
  let _ = lemma("massert_eqv_trans", pqr +
    "massert_eqv(p, q) → massert_eqv(q, r) → massert_eqv(p, r)", seq([rw([eqv]), meson([trans])]))
  // The predicate AND the footprint must agree. The type bijection
  // makes this exactly equality of the two assertions.
  let fields = @tactics.prove(tm(pq + (
    #|massert_eqv(p, q) == (m_pred(p) == m_pred(q) && m_footprint(p) == m_footprint(q))
  )), seq([rw([eqv, imp, @class.thm("FUN_EQ_THM")]), meson([])]))
  let inj = @tactics.prove(tm(pq +
    "m_pred(p) == m_pred(q) && m_footprint(p) == m_footprint(q) → p == q"), seq([
    strip(),
    have("∀ a : Massert, dest_massert(a) == (m_pred(a), m_footprint(a))",
      rw([thm("m_pred"), thm("m_footprint"), @pair.thm("PAIR")])),
    @simp.once_rewrite_tac(ths([@equal.gsym(@bool.conjunct1(thm("massert_tybij")))])),
    @tactics.ap_term_tac,
    asm_rw([@pair.thm("PAIR_EQ")]),
  ]))
  let ext = lemma("massert_eqv_eq", pq + "massert_eqv(p, q) == (p == q)",
    seq([rw([fields]), meson([inj])]))
  let pred = lemma("m_pred_morph_1", pq + "massert_imp(p, q) → (" + mem +
    "m_pred(p, m) → m_pred(q, m))", seq([rw([imp]), meson([])]))
  let _ = lemma("m_pred_morph_2", pq + "massert_eqv(p, q) → (" + mem +
    "m_pred(p, m) == m_pred(q, m))", seq([rw([ext]), strip(), asm_rw([])]))
  let sp = thm("sepconj_pred")
  let sf = thm("sepconj_footprint")
  let disj = thm("disjoint_footprint")
  let pairs = "∀ p : Massert, ∀ p' : Massert, ∀ q : Massert, ∀ q' : Massert, "
  for name in ["sepconj", "mconj"] {
    let both = "(\{name}(p, q), \{name}(p', q'))"
    let _ = lemma(name + "_morph_1", pairs +
      "massert_imp(p, p') → massert_imp(q, q') → massert_imp" + both,
      seq([rw([imp, thm(name + "_pred"), disj, thm(name + "_footprint")]), meson([])]))
    let _ = lemma(name + "_morph_2", pairs +
      "massert_eqv(p, p') → massert_eqv(q, q') → massert_eqv" + both,
      seq([rw([ext]), strip(), asm_rw([])]))
  }
  let _ = lemma("sep_imp", pairs + mem + (
    #|m_pred(sepconj(p, q), m) → massert_imp(p, p') → massert_imp(q, q') →
    #|m_pred(sepconj(p', q'), m)
  ), meson([pred, thm("sepconj_morph_1")]))
  let commute = lemma("sep_comm_1", pq + "massert_imp(sepconj(p, q), sepconj(q, p))",
    seq([rw([imp, sp, disj, sf]), meson([])]))
  let _ = lemma("sep_comm", pq + "massert_eqv(sepconj(p, q), sepconj(q, p))", rw([eqv, commute]))
  let assoc = seq([rw([imp, sp, disj, sf]), meson([])])
  let a1 = lemma("sep_assoc_1", pqr +
    "massert_imp(sepconj(sepconj(p, q), r), sepconj(p, sepconj(q, r)))", assoc)
  let a2 = lemma("sep_assoc_2", pqr +
    "massert_imp(sepconj(p, sepconj(q, r)), sepconj(sepconj(p, q), r))", assoc)
  let _ = lemma("sep_assoc", pqr +
    "massert_eqv(sepconj(sepconj(p, q), r), sepconj(p, sepconj(q, r)))", rw([eqv, a1, a2]))
  let swap = lemma("sep_swap", pqr +
    "massert_eqv(sepconj(p, sepconj(q, r)), sepconj(q, sepconj(p, r)))",
    seq([rw([eqv]), @tactics.repeat_tac(@tactics.gen_tac), @tactics.conj_tac, assoc]))
  record("sep_swap12", swap)
  record("sep_swap2", swap)

  // Apply a swap only at the indicated depth in the left-hand chain.
  let swap_at = (depth : Int, rule : @kernel.Thm) => {
    let eq = @simp.rewrite_rule(ths([ext]))(rule)
    let mut conv = @simp.rewr_conv(eq)
    for i = 0; i < depth; i = i + 1 {
      conv = @equal.rand_conv(conv)
    }
    @tactics.conv_tac(@equal.land_conv(conv))
  }
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let swap_pair = (i : Int, j : Int, name : String, proof : @tactics.Tactic) => {
    let vars = ["p", "q", "r", "s", "t", "u"]
    let args = vars[:j + 2].to_owned().map(x => "∀ \{x} : Massert, ").join("")
    let chain = () => {
      let mut result = vars[j + 1]
      for k = j; k >= 0; k = k - 1 {
        result = "sepconj(\{vars[k]}, \{result})"
      }
      result
    }
    let original = chain()
    let tmp = vars[i]
    vars[i] = vars[j]
    vars[j] = tmp
    let _ = lemma(name, args + "massert_eqv(\{original}, \{chain()})", seq([gens, rw([ext]), proof, rw([])]))
    if i == 0 {
      let _ = lemma("sep_pick\{j + 1}", args + mem +
        "m_pred(\{original}, m) → m_pred(\{vars[0]}, m)", seq([rw([sp]), meson([])]))
    }
  }
  for j in [2, 3, 4] {
    swap_pair(j - 1, j, "sep_swap\{j}\{j + 1}", swap_at(j - 1, swap))
    swap_pair(0, j, "sep_swap\{j + 1}", seq([
      swap_at(0, swap), swap_at(1, thm("sep_swap\{j}")), swap_at(0, swap),
    ]))
  }
  let drop = lemma("sep_drop", pq + mem + "m_pred(sepconj(p, q), m) → m_pred(q, m)",
    seq([rw([sp]), meson([])]))
  let _ = lemma("sep_drop2", pqr + mem +
    "m_pred(sepconj(p, sepconj(q, r)), m) → m_pred(sepconj(p, r), m)",
    seq([rw([sp, disj, sf]), meson([])]))
  let first = lemma("sep_proj1", "∀ q : Massert, ∀ p : Massert, " + mem +
    "m_pred(sepconj(p, q), m) → m_pred(p, m)", seq([rw([sp]), meson([])]))
  record("sep_proj2", drop)
  record("sep_pick1", first)
  let _ = lemma("sep_pick2", pqr + mem + "m_pred(sepconj(p, sepconj(q, r)), m) → m_pred(q, m)",
    seq([rw([sp]), meson([])]))
  let _ = lemma("sep_preserved", mem + "∀ m' : Mem, " + pq + (
    #|m_pred(sepconj(p, q), m) → (m_pred(p, m) → m_pred(p, m')) →
    #|(m_pred(q, m) → m_pred(q, m')) → m_pred(sepconj(p, q), m')
  ), seq([rw([sp]), meson([])]))
  let _ = lemma("sep_pure", "∀ fact : Bool, ∀ q : Massert, " + mem +
    "m_pred(sepconj(sep_pure_assert(fact), q), m) == (fact && m_pred(q, m))",
    rw([sp, disj, thm("sep_pure_assert_pred"), thm("sep_pure_assert_footprint")]))

  let conj = seq([rw([sp, thm("mconj_pred"), disj, thm("mconj_footprint")]), meson([])])
  let left = "m_pred(sepconj(p, r), m)"
  let right = "m_pred(sepconj(q, r), m)"
  let both = "m_pred(sepconj(mconj(p, q), r), m)"
  let _ = lemma("mconj_intro", pqr + mem + "\{left} → \{right} → \{both}", conj)
  let _ = lemma("mconj_proj1", pqr + mem + "\{both} → \{left}", conj)
  let _ = lemma("mconj_proj2", pqr + mem + "\{both} → \{right}", conj)
  let _ = lemma("frame_mconj", "∀ p : Massert, ∀ p' : Massert, ∀ q : Massert, ∀ r : Massert, " +
    mem + "∀ m' : Mem, \{both} → m_pred(sepconj(p', r), m') → m_pred(q, m') → " +
    "m_pred(sepconj(mconj(p', q), r), m')", conj)
}

// CompCert v3.18, common/Separation.v, by Xavier Leroy, INRIA Paris.
// Copyright INRIA. Distributed under the GNU Lesser General Public
// License, version 2.1 or later. See LICENSE.
//
// An Massert pairs a predicate with its footprint. The subtype
// invariant massert_wf states that the footprint contains only valid
// blocks when the predicate holds and that changes outside it preserve
// the predicate. sep_assertion proves both obligations before exposing
// the predicate and footprint equations for each Program Definition.
// Coq's m |= P is m_pred(P, m), and P ** Q is sepconj(P, Q).
// The constants pure, range, contains and hasvalue use the HOL names
// sep_pure_assert, sep_range, sep_contains and sep_hasvalue.
// The morphism lemmas replace Coq's setoid registrations. The single
// constructor of globalenv_preserved is a conjunction with an intro rule.

///|
fn define_massert() -> Unit raise {
  let pred = "(Mem) -> Bool"
  let fp = "(Positive, Int) -> Bool"
  let wf = def("massert_wf", (
    $|∀ pred : \{pred}, ∀ fp : \{fp}, massert_wf(pred, fp) ==
    #|  ((∀ m : Mem, ∀ m' : Mem, pred(m) → mem_unchanged_on(fp, m, m') → pred(m')) &&
    #|   (∀ m : Mem, ∀ blk : Positive, ∀ pos : Int, pred(m) → fp(blk, pos) → mem_valid_block(m, blk)))
  ))
  let inhabited = @tactics.prove(tm("∃ r : (\{pred}, \{fp}), massert_wf(FST(r), SND(r))"), seq([
    @tactics.exists_tac(tm("(((m : Mem) => T), ((b : Positive) => (i : Int) => F))")),
    rw([wf, @pair.thm("FST"), @pair.thm("SND")]),
  ]))
  let bij = @class.new_type_definition("massert", ("mk_massert", "dest_massert"), inhabited)
  record("massert_tybij", bij, kind="datatype")
  let mp = def("m_pred", "∀ p : Massert, m_pred(p) == FST(dest_massert(p))")
  let mf = def("m_footprint", "∀ p : Massert, m_footprint(p) == SND(dest_massert(p))")
  let fields = lemma("massert_wf_fields", "∀ p : Massert, massert_wf(m_pred(p), m_footprint(p))",
    seq([rw([mp, mf]), meson([bij])]))
  let laws = @simp.rewrite_rule(ths([wf]))(fields)
  let _ = lemma("m_invar", (
    #|∀ p : Massert, ∀ m : Mem, ∀ m' : Mem, m_pred(p, m) →
    #|  mem_unchanged_on(m_footprint(p), m, m') → m_pred(p, m')
  ), meson([laws]))
  let _ = lemma("m_valid", (
    #|∀ p : Massert, ∀ m : Mem, ∀ b : Positive, ∀ ofs : Int,
    #|  m_pred(p, m) → m_footprint(p, b, ofs) → mem_valid_block(m, b)
  ), meson([laws]))
  let _ = def("massert_imp", (
    #|∀ p : Massert, ∀ q : Massert, massert_imp(p, q) ==
    #|  ((∀ m : Mem, m_pred(p, m) → m_pred(q, m)) &&
    #|   (∀ b : Positive, ∀ ofs : Int, m_footprint(q, b, ofs) → m_footprint(p, b, ofs)))
  ))
  let _ = def("massert_eqv", (
    #|∀ p : Massert, ∀ q : Massert, massert_eqv(p, q) == (massert_imp(p, q) && massert_imp(q, p))
  ))
  let _ = def("disjoint_footprint", (
    #|∀ p : Massert, ∀ q : Massert, disjoint_footprint(p, q) ==
    #|  (∀ b : Positive, ∀ ofs : Int, m_footprint(p, b, ofs) → m_footprint(q, b, ofs) → F)
  ))
}

///|
fn sep_assertion(
  name : String, params : String, lhs : String, pred : String, footprint : String,
  invar : @tactics.Tactic, valid : @tactics.Tactic,
) -> Unit raise {
  let p = "(\{pred})"
  let fp = "(\{footprint})"
  let beta = @tactics.conv_tac(@equal.depth_conv(@equal.beta_conv))
  let prove = (goal : String, tac : @tactics.Tactic, kind : String) =>
    @tactics.prove(tm(params + goal), seq([beta, tac])) catch {
      e => raise Failure(name + " " + kind + ": " + e.to_string())
    }
  let inv = prove((
    $|∀ m : Mem, ∀ m' : Mem, \{p}(m) → mem_unchanged_on(\{fp}, m, m') → \{p}(m')
  ), invar, "invariance")
  let blocks = prove((
    $|∀ m : Mem, ∀ blk : Positive, ∀ pos : Int, \{p}(m) → \{fp}(blk, pos) → mem_valid_block(m, blk)
  ), valid, "validity")
  let wf = lemma(name + "_wf", params + "massert_wf(\{p}, \{fp})", seq([
    @tactics.repeat_tac(@tactics.gen_tac), @tactics.conv_tac(@simp.rewr_conv(thm("massert_wf"))),
    beta, @tactics.thenl(@tactics.conj_tac, @list.List([
      @tactics.match_accept_tac(@equal.beta_rule(inv)), @tactics.match_accept_tac(@equal.beta_rule(blocks)),
    ])),
  ]))
  let ctor = def(name, params + "\{lhs} == mk_massert((\{p}, \{fp}))")
  let rep = lemma(name + "_fields", params + "dest_massert(\{lhs}) == (\{p}, \{fp})",
    rw([ctor, @equal.gsym(@bool.conjunct2(thm("massert_tybij"))), @pair.thm("FST"), @pair.thm("SND"), wf]))
  let project = (tag : String, eq : String, rules : Array[@kernel.Thm]) => {
    let goal = @kernel.rand(@kernel.concl(@equal.depth_conv(@equal.beta_conv)(tm(params + eq))))
    let th = @tactics.prove(goal, rw([rep] + rules))
    record(name + tag, th)
  }
  project("_pred", "∀ m : Mem, m_pred(\{lhs}, m) == \{p}(m)", [thm("m_pred"), @pair.thm("FST")])
  project("_footprint", "∀ blk : Positive, ∀ pos : Int, m_footprint(\{lhs}, blk, pos) == \{fp}(blk, pos)",
    [thm("m_footprint"), @pair.thm("SND")])
}

///|
fn define_sepconj() -> Unit raise {
  let pq = "∀ p : Massert, ∀ q : Massert, "
  let fp = "(b : Positive) => (i : Int) => m_footprint(p, b, i) || m_footprint(q, b, i)"
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let preserve = @tactics.prove(tm(pq + (
    $|∀ m : Mem, ∀ m' : Mem, mem_unchanged_on(\{fp}, m, m') →
    #|  mem_unchanged_on(m_footprint(p), m, m') && mem_unchanged_on(m_footprint(q), m, m')
  )), seq([
    gens, @tactics.disch_then(h => {
      let restrict = @drule.match_mp(thm("mem_unchanged_on_implies"))(h)
      seq([@tactics.conj_tac, @tactics.match_mp_tac(restrict), rw([]), meson([])])
    }),
  ]))
  for (name, extra) in [("sepconj", " && disjoint_footprint(p, q)"), ("mconj", "")] {
    sep_assertion(name, pq, name + "(p, q)", "(m : Mem) => m_pred(p, m) && m_pred(q, m)" + extra, fp,
      seq([
        gens, @tactics.disch_tac, @tactics.disch_then(h =>
          @tactics.strip_assume_tac(@drule.match_mp(preserve)(h))), meson([thm("m_invar")]),
      ]), meson([thm("m_valid")]))
  }
  sep_assertion("sep_pure_assert", "∀ fact : Bool, ", "sep_pure_assert(fact)",
    "(m : Mem) => fact", "(b : Positive) => (ofs : Int) => F", meson([]), meson([]))
}

// CompCert's lib/UnionFind.v (v3.18), by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the LGPL, version 2.1 or later,
// and the INRIA Non-Commercial License Agreement.
//
// MAP is stated at the element payload type used by UF. The subtype
// carries the map's lookup alongside the map so the well-foundedness
// predicate can refer to the lookup with no free term parameters.
// elt_eq uses HOL equality, and getlink uses Option. unionfind_fix
// supplies well-founded recursion for the bodies of F_repr, F_pathlen
// and find_x. find_post carries find_x's dependent postcondition, with
// an added lookup-preservation fact for recursive compression.
// unionfind_wf_add_edge replaces the local Acc proofs with two HOL
// inductions. The projection equations expose the data behind the
// subtype. The *_cases and pathlen_identify lemmas factor the union
// and merge proofs. The PTree subtype fixes lookup to ptree_get, and
// lower/lift transfer the generic operations and their signature laws.

///|
let unionfind_t = "Unionfind_unionfind[E, M]"

///|
let unionfind_get_type = "(E, M) -> Option[E]"

///|
let unionfind_set_type = "(E, E, M) -> M"

///|
let unionfind_rep_type = "(\{unionfind_get_type}, M)"

///|
fn unionfind_unroll(th : @kernel.Thm) -> @tactics.Tactic raise {
  @tactics.conv_tac(@equal.land_conv(@simp.once_rewrite_conv(ths([th]))))
}

///|
fn unionfind_option_cases(expr : String) -> @tactics.Tactic raise {
  @tactics.strip_assume_tac(@bool.ispec(tm(expr), @ind_types.cases("option")))
}

///|
fn define_unionfind_base() -> Unit raise {
  let get = unionfind_get_type
  let set = unionfind_set_type
  let rep = unionfind_rep_type
  let uf = unionfind_t
  let _ = def("unionfind_set_ok",
    "∀ get : \{get}, ∀ set : \{set}, unionfind_set_ok(get, set) == (∀ x : E, ∀ y : E, ∀ v : E, ∀ m : M, get(x, set(y, v, m)) == (if x == y { SOME(v) } else { get(x, m) }))")
  let _ = def("unionfind_map",
    "∀ empty : M, ∀ get : \{get}, ∀ set : \{set}, unionfind_map(empty, get, set) == ((∀ x : E, get(x, empty) == NONE) && unionfind_set_ok(get, set))")
  let _ = def("unionfind_order",
    "∀ get : \{get}, ∀ m : M, unionfind_order(get, m) == ((a : E) => (a' : E) => get(a', m) == SOME(a))")
  let _ = def("unionfind_valid",
    "∀ r : \{rep}, unionfind_valid(r) == WF(unionfind_order(FST(r), SND(r)))")
  let inhabited = @tactics.prove(tm("∃ r : \{rep}, unionfind_valid(r)"), seq([
    @tactics.exists_tac(tm("(((x : E) => (m : M) => (NONE : Option[E])), select((m : M) => T))")),
    rw([thm("unionfind_valid"), @pair.thm("FST"), @pair.thm("SND"),
      @wf.thm("WF_IND"), thm("unionfind_order"), @ind_types.distinctness("option")]),
  ]))
  let bij = @class.new_type_definition("unionfind_unionfind", ("unionfind_abs", "unionfind_rep"), inhabited)
  record("unionfind_tybij", bij, kind="datatype")
  let _ = def("unionfind_m",
    "∀ uf : \{uf}, unionfind_m(uf) == SND(unionfind_rep(uf))")
  let _ = def("unionfind_lookup",
    "∀ uf : \{uf}, unionfind_lookup(uf) == FST(unionfind_rep(uf))")
  let _ = def("unionfind_getlink",
    "∀ uf : \{uf}, ∀ a : E, unionfind_getlink(uf, a) == unionfind_lookup(uf)(a, unionfind_m(uf))")
  let _ = def("unionfind_path_ord",
    "∀ uf : \{uf}, unionfind_path_ord(uf) == unionfind_order(unionfind_lookup(uf), unionfind_m(uf))")
  let _ = def("unionfind_fix",
    (
      $|∀ next : (E) -> Option[E], ∀ root : (E) -> B, ∀ step : (E, B) -> B, ∀ a : E,
      $| unionfind_fix(next, root, step, a) ==
      $| select((rec : (E) -> B) => ∀ x : E,
      $|   rec(x) == (match next(x) { NONE => root(x); SOME(y) => step(x, rec(y)) }))(a)
    ))
  let _ = def("unionfind_repr",
    "∀ uf : \{uf}, ∀ a : E, unionfind_repr(uf, a) == unionfind_fix(unionfind_getlink(uf), (x : E) => x, (x : E) => (r : E) => r, a)")
  let _ = def("unionfind_sameclass",
    "∀ uf : \{uf}, ∀ a : E, ∀ b : E, unionfind_sameclass(uf, a, b) == (unionfind_repr(uf, a) == unionfind_repr(uf, b))")
  let _ = def("unionfind_empty",
    "∀ get : \{get}, ∀ empty : M, unionfind_empty(get, empty) == unionfind_abs((get, empty))")
  let _ = def("unionfind_pathlen",
    "∀ uf : \{uf}, ∀ a : E, unionfind_pathlen(uf, a) == unionfind_fix(unionfind_getlink(uf), (x : E) => 0, (x : E) => (n : Num) => SUC(n), a)")
}

///|
fn prove_unionfind_base() -> Unit raise {
  let uf = unionfind_t
  let rep = unionfind_rep_type
  let get = unionfind_get_type
  let order = thm("unionfind_order")
  let path = thm("unionfind_path_ord")
  let getlink = thm("unionfind_getlink")
  let valid = thm("unionfind_valid")
  let distinct = @ind_types.distinctness("option")
  let pair = [@pair.thm("FST"), @pair.thm("SND")]
  let _ = lemma("unionfind_rep_abs",
    "∀ r : \{rep}, unionfind_valid(r) → unionfind_rep(unionfind_abs(r)) == r",
    meson([thm("unionfind_tybij")]))
  let _ = lemma("unionfind_mwf",
    "∀ uf : \{uf}, unionfind_valid(unionfind_rep(uf))",
    meson([thm("unionfind_tybij")]))
  let _ = lemma("unionfind_path_ord_wellfounded",
    "∀ uf : \{uf}, WF(unionfind_path_ord(uf))",
    rw([path, thm("unionfind_lookup"), thm("unionfind_m"),
      @equal.gsym(valid), thm("unionfind_mwf")]))
  let _ = lemma("unionfind_path_ord_get",
    "∀ uf : \{uf}, ∀ x : E, ∀ y : E, unionfind_path_ord(uf, x, y) == (unionfind_getlink(uf, y) == SOME(x))",
    rw([path, order, getlink]))
  let body = (f : String) => "(match (next : (E) -> Option[E])(x) { NONE => (root : (E) -> B)(x); SOME(y) => (step : (E, B) -> B)(x, (\{f})(y)) })"
  let wf = "WF((y : E) => (x : E) => next(x) == SOME(y))"
  let _ = lemma("unionfind_fix_unroll",
    "∀ next : (E) -> Option[E], ∀ root : (E) -> B, ∀ step : (E, B) -> B, \{wf} → (∀ x : E, unionfind_fix(next, root, step, x) == \{body("(y1 : E) => unionfind_fix(next, root, step, y1)")})",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(h => {
        let functional = tm("(f : (E) -> B) => (x : E) => \{body("f")}")
        let rec = @bool.ispec(functional, @drule.match_mp(@wf.thm("WF_REC"))(h))
        @tactics.thenl(@tactics.subgoal_then(
          tm("∃ f : (E) -> B, ∀ x : E, f(x) == \{body("f")}"),
          ex => seq([rw([thm("unionfind_fix")]), @tactics.match_accept_tac(@class.select_rule(ex))]),
        ), ths_tactics([
          seq([@tactics.mp_tac(rec), rw([]),
            @tactics.thenl(@tactics.ants_tac, ths_tactics([
              seq([strip(), unionfind_option_cases("(next : (E) -> Option[E])(x)"),
                asm_rw([]), meson([])]),
              @tactics.disch_then(h => @tactics.accept_tac(h)),
            ])),
          ]),
        ]))
      }),
    ]))
  let _ = lemma("unionfind_fix_unroll_uf",
    (
      $|∀ uf : \{uf}, ∀ root : (E) -> B, ∀ step : (E, B) -> B, ∀ a : E,
      $| unionfind_fix(unionfind_getlink(uf), root, step, a) ==
      $|  (match unionfind_getlink(uf, a) {
      $|    NONE => root(a); SOME(y) => step(a, unionfind_fix(unionfind_getlink(uf), root, step, y))
      $|  })
    ),
    seq([
      @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac,
      have("WF((y : E) => (x : E) => unionfind_getlink((uf : \{uf}), x) == SOME(y))",
        rw([getlink, @simp.rewrite_rule(ths([path, order]))(thm("unionfind_path_ord_wellfounded"))])),
      @tactics.pop_assum(wf => {
        let equation = @bool.ispecl(@list.List([
          tm("unionfind_getlink((uf : \{uf}))"),
          tm("(root : (E) -> B)"),
          tm("(step : (E, B) -> B)"),
        ]), thm("unionfind_fix_unroll"))
        seq([@tactics.mp_tac(@bool.mp(equation, wf)), rw([])])
      }),
    ]))
  let _ = lemma("unionfind_repr_unroll",
    "∀ uf : \{uf}, ∀ a : E, unionfind_repr(uf, a) == (match unionfind_getlink(uf, a) { NONE => a; SOME(b) => unionfind_repr(uf, b) })",
    seq([@tactics.repeat_tac(@tactics.gen_tac), rw([thm("unionfind_repr")]), unionfind_unroll(thm("unionfind_fix_unroll_uf")), rw([])]))
  let _ = lemma("unionfind_pathlen_unroll",
    "∀ uf : \{uf}, ∀ a : E, unionfind_pathlen(uf, a) == (match unionfind_getlink(uf, a) { NONE => 0; SOME(b) => SUC(unionfind_pathlen(uf, b)) })",
    seq([@tactics.repeat_tac(@tactics.gen_tac), rw([thm("unionfind_pathlen")]), unionfind_unroll(thm("unionfind_fix_unroll_uf")), rw([])]))
  for (name, rhs_none, rhs_some) in [
    ("repr", "a", "unionfind_repr(uf, b)"),
    ("pathlen", "0", "SUC(unionfind_pathlen(uf, b))"),
  ] {
    let unroll = thm("unionfind_" + name + "_unroll")
    let _ = lemma("unionfind_" + name + "_none",
      "∀ uf : \{uf}, ∀ a : E, unionfind_getlink(uf, a) == NONE → unionfind_\{name}(uf, a) == \{rhs_none}",
      seq([strip(), unionfind_unroll(unroll), asm_rw([])]))
    let _ = lemma("unionfind_" + name + "_some",
      "∀ uf : \{uf}, ∀ a : E, ∀ b : E, unionfind_getlink(uf, a) == SOME(b) → unionfind_\{name}(uf, a) == \{rhs_some}",
      seq([strip(), unionfind_unroll(unroll), asm_rw([])]))
  }
  let _ = lemma("unionfind_repr_res_none",
    "∀ uf : \{uf}, ∀ a : E, unionfind_getlink(uf, unionfind_repr(uf, a)) == NONE",
    seq([
      @tactics.gen_tac, unionfind_induct("uf"),
      unionfind_option_cases("unionfind_getlink((uf : \{uf}), x)"),
      asm_simp([thm("unionfind_repr_none"), thm("unionfind_repr_some")]),
      meson([thm("unionfind_repr_some")]),
    ]))
  let repr_facts = [thm("unionfind_repr_none"), thm("unionfind_repr_some"), thm("unionfind_repr_res_none"), distinct]
  let _ = lemma("unionfind_repr_canonical",
    "∀ uf : \{uf}, ∀ a : E, unionfind_repr(uf, unionfind_repr(uf, a)) == unionfind_repr(uf, a)",
    seq([strip(), @tactics.match_mp_tac(thm("unionfind_repr_none")), rw([thm("unionfind_repr_res_none")])]))
  let _ = lemma("unionfind_repr_some_diff",
    "∀ uf : \{uf}, ∀ a : E, ∀ b : E, unionfind_getlink(uf, a) == SOME(b) → !(a == unionfind_repr(uf, b))",
    meson(repr_facts))
  let same = thm("unionfind_sameclass")
  for (name, body) in [
    ("refl", "∀ a : E, unionfind_sameclass(uf, a, a)"),
    ("sym", "∀ a : E, ∀ b : E, unionfind_sameclass(uf, a, b) → unionfind_sameclass(uf, b, a)"),
    ("trans", "∀ a : E, ∀ b : E, ∀ c : E, unionfind_sameclass(uf, a, b) → unionfind_sameclass(uf, b, c) → unionfind_sameclass(uf, a, c)"),
    ("repr", "∀ a : E, unionfind_sameclass(uf, a, unionfind_repr(uf, a))"),
  ] {
    let _ = lemma("unionfind_sameclass_" + name, "∀ uf : \{uf}, " + body,
      seq([rw([same, thm("unionfind_repr_canonical")]), meson([])]))
  }
  let _ = lemma("unionfind_path_ord_canonical",
    "∀ uf : \{uf}, ∀ x : E, ∀ y : E, unionfind_repr(uf, x) == x → !unionfind_path_ord(uf, y, x)",
    seq([rw([thm("unionfind_path_ord_get")]), meson(repr_facts)]))
  let _ = lemma("unionfind_pathlen_zero",
    "∀ uf : \{uf}, ∀ a : E, (unionfind_repr(uf, a) == a) == (unionfind_pathlen(uf, a) == 0)",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      unionfind_option_cases("unionfind_getlink((uf : \{uf}), (a : E))"),
      asm_simp([thm("unionfind_repr_none"), thm("unionfind_pathlen_none")]),
      meson(repr_facts + [thm("unionfind_pathlen_some"), @nums.thm("NOT_SUC")]),
    ]))
  let empty_law = "(∀ x : E, get(x, empty) == NONE)"
  let _ = lemma("unionfind_wf_empty",
    "∀ get : \{get}, ∀ empty : M, \{empty_law} → WF(unionfind_order(get, empty))",
    seq([@tactics.gen_tac, @tactics.gen_tac, @tactics.disch_tac, asm_rw([@wf.thm("WF_IND"), order, distinct])]))
  let _ = lemma("unionfind_empty_rep",
    "∀ get : \{get}, ∀ empty : M, \{empty_law} → unionfind_rep(unionfind_empty(get, empty)) == (get, empty)",
    seq([rw([thm("unionfind_empty")]), strip(), @tactics.match_mp_tac(thm("unionfind_rep_abs")),
      asm_simp([valid, thm("unionfind_wf_empty")] + pair)]))
  let _ = lemma("unionfind_repr_empty",
    "∀ get : \{get}, ∀ empty : M, \{empty_law} → (∀ a : E, unionfind_repr(unionfind_empty(get, empty), a) == a)",
    seq([strip(), @tactics.match_mp_tac(thm("unionfind_repr_none")),
      asm_simp([getlink, thm("unionfind_lookup"), thm("unionfind_m"), thm("unionfind_empty_rep")] + pair)]))
  let _ = lemma("unionfind_sameclass_empty",
    "∀ get : \{get}, ∀ empty : M, \{empty_law} → (∀ a : E, ∀ b : E, unionfind_sameclass(unionfind_empty(get, empty), a, b) → a == b)",
    seq([rw([same]), @tactics.gen_tac, @tactics.gen_tac, @tactics.disch_tac, asm_simp([thm("unionfind_repr_empty")])]))
}

///|
fn ths_tactics(tactics : Array[@tactics.Tactic]) -> @list.List[@tactics.Tactic] {
  @list.List(tactics)
}

///|
fn unionfind_induct(uf : String) -> @tactics.Tactic raise {
  let wf = @bool.ispec(tm("(\{uf} : \{unionfind_t})"), thm("unionfind_path_ord_wellfounded"))
  seq([
    @tactics.match_mp_tac(@simp.rewrite_rule(ths([@wf.thm("WF_IND")]))(wf)),
    @tactics.x_gen_tac(tm("(x : E)")),
    @tactics.disch_tac,
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("unionfind_path_ord_get")]))),
  ])
}

///|
fn define_unionfind_updates() -> Unit raise {
  let uf = unionfind_t
  let set = unionfind_set_type
  let update = "unionfind_abs((unionfind_lookup(uf), set(a, b, unionfind_m(uf))))"
  for name in ["identify", "compress"] {
    let _ = def("unionfind_" + name,
      "∀ set : \{set}, ∀ uf : \{uf}, ∀ a : E, ∀ b : E, unionfind_\{name}(set, uf, a, b) == \{update}")
  }
  for (name, dst) in [("union", "unionfind_repr(uf, b)"), ("merge", "b")] {
    let _ = def("unionfind_" + name,
      (
        $|∀ set : \{set}, ∀ uf : \{uf}, ∀ a : E, ∀ b : E,
        $| unionfind_\{name}(set, uf, a, b) ==
        $|  (if unionfind_repr(uf, a) == unionfind_repr(uf, b) { uf }
        $|   else { unionfind_identify(set, uf, unionfind_repr(uf, a), \{dst}) })
      ))
  }
  let _ = def("unionfind_find",
    (
      $|∀ set : \{set}, ∀ uf : \{uf}, ∀ a : E,
      $| unionfind_find(set, uf, a) ==
      $| unionfind_fix(unionfind_getlink(uf), (x : E) => (x, uf),
      $|   (x : E) => (r : (E, \{uf})) =>
      $|     (FST(r), unionfind_compress(set, SND(r), x, FST(r))), a)
    ))
}

///|
fn unionfind_specialize_ih(
  at : String,
  edge : String,
  next : @tactics.ThmTactic,
) -> @tactics.Tactic raise {
  @tactics.find_assum(
    edge_th => @tactics.first_x_assum(ih => next(@bool.mp(@bool.spec(tm(at), ih), edge_th))),
    tm(edge),
  )
}

///|
fn unionfind_root_from_repr() -> @tactics.Tactic raise {
  let uf = unionfind_t
  @tactics.find_assum(eq => {
    let root = @bool.ispecl(@list.List([tm("(uf : \{uf})"), tm("(a : E)")]), thm("unionfind_repr_res_none"))
    @tactics.accept_tac(@simp.rewrite_rule(ths([eq]))(root))
  }, tm("unionfind_repr((uf : \{uf}), (a : E)) == (b : E)"))
}

///|
fn prove_unionfind_update_wf() -> Unit raise {
  let uf = unionfind_t
  let set = unionfind_set_type
  let set_hyp = "unionfind_set_ok(unionfind_lookup(uf), set)"
  let get = "unionfind_lookup((uf : \{uf}))"
  let m = "unionfind_m((uf : \{uf}))"
  let old = "unionfind_path_ord((uf : \{uf}))"
  let new = "unionfind_order(\{get}, set((a : E), (b : E), \{m}))"
  let distinct = @ind_types.distinctness("option")
  let inject = @ind_types.injectivity("option")
  let path_get = thm("unionfind_path_ord_get")
  let setup = [thm("unionfind_order"), thm("unionfind_path_ord"), thm("unionfind_getlink")]
  let _ = lemma("unionfind_wf_add_edge",
    (
      $|∀ old : (E, E) -> Bool, ∀ newer : (E, E) -> Bool, ∀ a : E, ∀ b : E, ∀ safe : (E) -> Bool,
      $| WF(old) → (∀ x : E, ∀ y : E, newer(y, x) → old(y, x) || (x == a && y == b)) →
      $| safe(b) → !safe(a) → (∀ x : E, ∀ y : E, safe(x) → old(y, x) → safe(y)) → WF(newer)
    ),
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(wf => seq([
        @tactics.repeat_tac(@tactics.disch_tac),
        rw([@wf.thm("WF_IND")]), @tactics.gen_tac, @tactics.disch_tac,
        have("∀ x : E, safe(x) → P(x)", seq([
          @tactics.match_mp_tac(@simp.rewrite_rule(ths([@wf.thm("WF_IND")]))(wf)),
          meson([]),
        ])),
        @tactics.match_mp_tac(@simp.rewrite_rule(ths([@wf.thm("WF_IND")]))(wf)),
        meson([]),
      ])),
    ]))
  let _ = lemma("unionfind_identify_order",
    (
      $|∀ set : \{set}, ∀ uf : \{uf}, ∀ a : E, ∀ b : E,
      $| \{set_hyp} → unionfind_getlink(uf, a) == NONE →
      $| (∀ x : E, ∀ y : E, \{new}(y, x) == (\{old}(y, x) || (x == a && y == b)))
    ),
    seq([rw([thm("unionfind_set_ok")] + setup), strip(),
      asm_simp([]), @class.cond_cases_tac, subst_vars(), asm_rw([distinct, inject]),
      meson([])]))
  let _ = lemma("unionfind_compress_order",
    (
      $|∀ set : \{set}, ∀ uf : \{uf}, ∀ a : E, ∀ b : E,
      $| \{set_hyp} → (∀ x : E, ∀ y : E, \{new}(y, x) → \{old}(y, x) || (x == a && y == b))
    ),
    seq([
      rw([thm("unionfind_set_ok")] + setup),
      @tactics.repeat_tac(@tactics.gen_tac), @tactics.disch_tac,
      @tactics.repeat_tac(@tactics.gen_tac), asm_simp([]),
      @class.cond_cases_tac, subst_vars(), asm_rw([inject]), meson([]),
    ]))
  let wf = thm("unionfind_path_ord_wellfounded")
  for (name, premise, safe) in [
    ("identify", "unionfind_getlink(uf, a) == NONE → !(unionfind_repr(uf, b) == a)",
      "(x : E) => !(unionfind_repr((uf : \{uf}), x) == (a : E))"),
    ("compress", "!(a == b) → unionfind_repr(uf, a) == b", "(x : E) => x == b"),
  ] {
    let update_order = thm("unionfind_" + name + "_order")
    let edge = "(∀ x : E, ∀ y : E, \{new}(y, x) → \{old}(y, x) || (x == a && y == b))"
    let repr_a = "unionfind_repr((uf : \{uf}), (a : E))"
    let safe_b = if name == "identify" { "!(unionfind_repr((uf : \{uf}), (b : E)) == (a : E))" } else { "T" }
    let unsafe_a = if name == "identify" { "\{repr_a} == a" } else { "!((a : E) == (b : E))" }
    let closes = if name == "identify" {
      "∀ x : E, ∀ y : E, !(unionfind_repr((uf : \{uf}), x) == (a : E)) → \{old}(y, x) → !(unionfind_repr(uf, y) == a)"
    } else {
      "∀ x : E, ∀ y : E, x == (b : E) → \{old}(y, x) → y == b"
    }
    let _ = lemma("unionfind_" + name + "_wf",
      "∀ set : \{set}, ∀ uf : \{uf}, ∀ a : E, ∀ b : E, \{set_hyp} → \{premise} → WF(\{new})",
      seq([
        strip(),
        have(edge, if name == "identify" {
          asm_simp([update_order])
        } else {
          seq([
            @tactics.gen_tac, @tactics.gen_tac, @tactics.disch_tac,
            meson([update_order]),
          ])
        }),
        have(safe_b, asm_rw([])),
        have(unsafe_a, asm_simp([thm("unionfind_repr_none")])),
        have(closes, if name == "identify" {
          seq([
            rw([path_get]), @tactics.gen_tac, @tactics.gen_tac, @tactics.disch_tac,
            @tactics.disch_then(link => {
              let eq = @drule.match_mp(thm("unionfind_repr_some"))(link)
              asm_rw([@equal.gsym(eq)])
            }),
          ])
        } else {
          seq([
            have("unionfind_getlink((uf : \{uf}), (b : E)) == NONE", unionfind_root_from_repr()),
            rw([path_get]), @tactics.gen_tac, @tactics.gen_tac,
            @tactics.disch_then(eq => seq([
              @tactics.disch_then(link => seq([@tactics.mp_tac(link), asm_rw([eq, distinct])])),
            ])),
          ])
        }),
        @tactics.mp_tac(@bool.ispecl(@list.List([tm("(\{old} : (E, E) -> Bool)"),
          tm("(\{new} : (E, E) -> Bool)"), tm("(a : E)"), tm("(b : E)"), tm(safe)]),
          thm("unionfind_wf_add_edge"))),
        asm_rw([wf]),
      ]))
    let updated = "unionfind_\{name}(set, (uf : \{uf}), a, b)"
    let assumptions = "∀ set : \{set}, ∀ uf : \{uf}, ∀ a : E, ∀ b : E, \{set_hyp} → \{premise} → "
    let _ = lemma("unionfind_" + name + "_rep",
      assumptions + "unionfind_rep(\{updated}) == (\{get}, set(a, b, \{m}))",
      seq([rw([thm("unionfind_" + name)]), strip(),
        @tactics.match_mp_tac(thm("unionfind_rep_abs")),
        asm_simp([thm("unionfind_valid"), thm("unionfind_" + name + "_wf"), @pair.thm("FST"), @pair.thm("SND")])]))
    let projected = "unionfind_rep(\{updated}) == (\{get}, set(a, b, \{m}))"
    let project = have(projected, asm_simp([thm("unionfind_" + name + "_rep")]))
    let _ = lemma("unionfind_" + name + "_lookup",
      assumptions + "unionfind_lookup(\{updated}) == \{get}",
      seq([strip(), project, rw([thm("unionfind_lookup")]),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("unionfind_lookup")]))),
        asm_rw([@pair.thm("FST")])]))
    let _ = lemma("unionfind_" + name + "_get",
      assumptions + "(∀ x : E, unionfind_getlink(\{updated}, x) == (if x == a { SOME(b) } else { unionfind_getlink(uf, x) }))",
      seq([strip(), project,
        have("∀ x : E, \{get}(x, set(a, b, \{m})) == (if x == a { SOME(b) } else { \{get}(x, \{m}) })",
          seq([@tactics.first_x_assum(h => {
            let law = @simp.rewrite_rule(ths([thm("unionfind_set_ok")]))(h)
            @tactics.match_accept_tac(law)
          })])),
        rw([thm("unionfind_getlink"), thm("unionfind_lookup"), thm("unionfind_m")]),
        @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("unionfind_lookup"), thm("unionfind_m")]))),
        asm_rw([@pair.thm("FST"), @pair.thm("SND")])]))
  }
}

///|
fn prove_unionfind_union() -> Unit raise {
  let uf = unionfind_t
  let set = unionfind_set_type
  let args = "∀ set : \{set}, ∀ uf : \{uf}, ∀ a : E, ∀ b : E, unionfind_set_ok(unionfind_lookup(uf), set) → "
  let assumptions = args + "unionfind_getlink(uf, a) == NONE → !(unionfind_repr(uf, b) == a) → "
  let updated = "unionfind_identify(set, (uf : \{uf}), a, b)"
  let repr_none = thm("unionfind_repr_none")
  let repr_some = thm("unionfind_repr_some")
  let repr_root = thm("unionfind_repr_res_none")
  let repr_canon = thm("unionfind_repr_canonical")
  let identify_get = thm("unionfind_identify_get")
  let distinct = @ind_types.distinctness("option")
  let current = "unionfind_getlink((uf : \{uf}), (x : E)) == SOME((a' : E))"
  let linked = "unionfind_getlink(\{updated}, (x : E)) == SOME((a' : E))"
  let repr_step = have("unionfind_repr((uf : \{uf}), (x : E)) == unionfind_repr(uf, (a' : E))",
    @tactics.find_assum(edge => @tactics.accept_tac(@drule.match_mp(repr_some)(edge)), tm(current)))
  let repr_update = have("unionfind_repr(\{updated}, (x : E)) == unionfind_repr(\{updated}, (a' : E))",
    @tactics.find_assum(edge => @tactics.accept_tac(@drule.match_mp(repr_some)(edge)), tm(linked)))
  let _ = lemma("unionfind_repr_identify_1",
    assumptions + "(∀ x : E, !(unionfind_repr(uf, x) == a) → unionfind_repr(\{updated}, x) == unionfind_repr(uf, x))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac), @tactics.repeat_tac(@tactics.disch_tac),
      unionfind_induct("uf"), @tactics.disch_tac,
      have("!((x : E) == a)", meson([repr_none])),
      have("unionfind_getlink(\{updated}, x) == unionfind_getlink(uf, x)", asm_simp([identify_get])),
      unionfind_option_cases("unionfind_getlink((uf : \{uf}), x)"),
      asm_simp([repr_some, repr_none]),
      have(linked, asm_rw([])), repr_step, repr_update,
      unionfind_specialize_ih("(a' : E)", current, rule => seq([
        have("!(unionfind_repr((uf : \{uf}), (a' : E)) == (a : E))", meson([])),
        @tactics.mp_tac(rule), asm_rw([]),
      ])),
    ]))
  let _ = lemma("unionfind_repr_identify_2",
    assumptions + "(∀ x : E, unionfind_repr(uf, x) == a → unionfind_repr(\{updated}, x) == unionfind_repr(uf, b))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac), @tactics.repeat_tac(@tactics.disch_tac),
      unionfind_induct("uf"), @tactics.disch_tac,
      @tactics.thenl(@class.asm_cases_tac(tm("(x : E) == a")), @list.List([
        seq([
          subst_vars(),
          have("unionfind_getlink(\{updated}, a) == SOME(b)", asm_simp([identify_get])),
          have("unionfind_repr(\{updated}, a) == unionfind_repr(\{updated}, (b : E))",
            @tactics.find_assum(edge => @tactics.accept_tac(@drule.match_mp(repr_some)(edge)),
              tm("unionfind_getlink(\{updated}, a) == SOME((b : E))"))),
          asm_rw([]),
          @tactics.find_assum(map_law => @tactics.find_assum(root => @tactics.find_assum(neq => {
            let prefix = @bool.ispecl(@list.List([
              tm("(set : \{set})"), tm("(uf : \{uf})"), tm("(a : E)"), tm("(b : E)"),
            ]), thm("unionfind_repr_identify_1"))
            let law = @bool.mp(@bool.mp(@bool.mp(prefix, map_law), root), neq)
            @tactics.accept_tac(@bool.mp(@bool.spec(tm("(b : E)"), law), neq))
          }, tm("!(unionfind_repr((uf : \{uf}), (b : E)) == (a : E))")),
            tm("unionfind_getlink((uf : \{uf}), (a : E)) == NONE")),
            tm("unionfind_set_ok(unionfind_lookup((uf : \{uf})), (set : \{set}))")),
        ]),
        seq([
          have("unionfind_getlink(\{updated}, x) == unionfind_getlink(uf, x)", asm_simp([identify_get])),
          unionfind_option_cases("unionfind_getlink((uf : \{uf}), x)"),
          @tactics.try_tac(seq([
            have("unionfind_repr((uf : \{uf}), (x : E)) == x",
              @tactics.find_assum(edge => @tactics.accept_tac(@drule.match_mp(repr_none)(edge)),
                tm("unionfind_getlink((uf : \{uf}), (x : E)) == NONE"))),
            meson([]),
          ])),
          have(linked, asm_rw([])), repr_step, repr_update,
          unionfind_specialize_ih("(a' : E)", current, rule => seq([
            have("unionfind_repr((uf : \{uf}), (a' : E)) == (a : E)", meson([])),
            @tactics.find_assum(h => asm_rw([@bool.mp(rule, h)]),
              tm("unionfind_repr((uf : \{uf}), (a' : E)) == (a : E)")),
          ])),
        ]),
      ])),
    ]))
  let _ = lemma("unionfind_union_not_same_class",
    "∀ uf : \{uf}, ∀ a : E, ∀ b : E, !(unionfind_repr(uf, a) == unionfind_repr(uf, b)) → !(unionfind_repr(uf, unionfind_repr(uf, b)) == unionfind_repr(uf, a))",
    seq([rw([repr_canon]), meson([])]))
  let repr = (x : String) => "unionfind_repr((uf : \{uf}), \{x})"
  let up = (name : String, x : String) => "unionfind_repr(unionfind_\{name}(set, uf, a, b), \{x})"
  let identify_rules = [repr_root, repr_canon, thm("unionfind_repr_identify_1"), thm("unionfind_repr_identify_2")]
  for name in ["union", "merge"] {
    let _ = lemma("unionfind_repr_" + name + "_cases",
      args + (
        $|(∀ x : E, \{up(name, "x")} ==
        $| (if \{repr("x")} == \{repr("a")} { \{repr("b")} } else { \{repr("x")} }))
      ),
      seq([
        rw([thm("unionfind_" + name)]),
        @tactics.repeat_tac(@tactics.gen_tac), @tactics.disch_tac, @tactics.gen_tac,
        @tactics.thenl(@class.asm_cases_tac(tm("\{repr("a")} == \{repr("b")}")), @list.List([
          seq([asm_rw([]), @class.cond_cases_tac, asm_rw([])]),
          seq([
            have("!(\{repr("b")} == \{repr("a")})", meson([])),
            @class.asm_cases_tac(tm("\{repr("x")} == \{repr("a")}")),
            asm_simp(identify_rules),
          ]),
        ])),
      ]))
  }
  let union_cases = thm("unionfind_repr_union_cases")
  for (suffix, stmt) in [
    ("1", "∀ x : E, !(\{repr("x")} == \{repr("a")}) → \{up("union", "x")} == \{repr("x")}"),
    ("2", "∀ x : E, \{repr("x")} == \{repr("a")} → \{up("union", "x")} == \{repr("b")}"),
    ("3", "\{up("union", "b")} == \{repr("b")}"),
  ] {
    let _ = lemma("unionfind_repr_union_" + suffix, args + "(" + stmt + ")",
      seq([strip(), asm_simp([union_cases]), @tactics.try_tac(@class.cond_cases_tac), asm_rw([])]))
  }
  let _ = lemma("unionfind_repr_merge",
    args + "(∀ x : E, \{up("merge", "x")} == \{up("union", "x")})",
    seq([strip(), asm_simp([union_cases, thm("unionfind_repr_merge_cases")])]))
  let same = thm("unionfind_sameclass")
  let u = "unionfind_union(set, uf, a, b)"
  for (suffix, stmt) in [
    ("1", "unionfind_sameclass(\{u}, a, b)"),
    ("2", "∀ x : E, ∀ y : E, unionfind_sameclass(uf, x, y) → unionfind_sameclass(\{u}, x, y)"),
    ("3", (
      $|∀ x : E, ∀ y : E, unionfind_sameclass(\{u}, x, y) →
      $| unionfind_sameclass(uf, x, y) ||
      $| (unionfind_sameclass(uf, x, a) && unionfind_sameclass(uf, y, b)) ||
      $| (unionfind_sameclass(uf, x, b) && unionfind_sameclass(uf, y, a))
    )),
  ] {
    let generators = seq([rw([same]), @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_tac, @tactics.repeat_tac(@tactics.gen_tac), asm_simp([union_cases])])
    let _ = lemma("unionfind_sameclass_union_" + suffix, args + "(" + stmt + ")",
      seq([generators, @tactics.repeat_tac(@class.cond_cases_tac), asm_rw([]), meson([])]))
  }
  let _ = lemma("unionfind_sameclass_merge",
    args + "(∀ x : E, ∀ y : E, unionfind_sameclass(unionfind_merge(set, uf, a, b), x, y) == unionfind_sameclass(\{u}, x, y))",
    seq([rw([same]), strip(), asm_simp([thm("unionfind_repr_merge")])]))
  let merge = "unionfind_merge(set, uf, a, b)"
  let merge_rules = [thm("unionfind_merge"), identify_get, repr_root, thm("unionfind_path_ord_get")]
  let _ = lemma("unionfind_path_ord_merge_1",
    args + "(∀ x : E, ∀ y : E, unionfind_path_ord(uf, x, y) → unionfind_path_ord(\{merge}, x, y))",
    seq([
      rw([thm("unionfind_path_ord_get")]), strip(),
      @tactics.thenl(@class.asm_cases_tac(tm("\{repr("a")} == \{repr("b")}")), @list.List([
        asm_rw([thm("unionfind_merge")]),
        seq([
          have("!(\{repr("b")} == \{repr("a")})", meson([])),
          have("!((y : E) == \{repr("a")})", meson([repr_root, distinct])),
          asm_simp(merge_rules),
        ]),
      ])),
    ]))
  let _ = lemma("unionfind_path_ord_merge_2",
    args + "!(\{repr("a")} == \{repr("b")}) → unionfind_path_ord(\{merge}, b, \{repr("a")})",
    seq([strip(), asm_simp(merge_rules), meson([])]))
}

///|
fn prove_unionfind_paths() -> Unit raise {
  let uf = unionfind_t
  let set = unionfind_set_type
  let args = "∀ set : \{set}, ∀ uf : \{uf}, ∀ a : E, ∀ b : E, unionfind_set_ok(unionfind_lookup(uf), set) → "
  let repr = (x : String) => "unionfind_repr((uf : \{uf}), \{x})"
  let length = (x : String) => "unionfind_pathlen((uf : \{uf}), \{x})"
  let updated = "unionfind_identify(set, (uf : \{uf}), a, b)"
  let canonical = "unionfind_getlink(uf, a) == NONE"
  let none = thm("unionfind_repr_none")
  let some = thm("unionfind_repr_some")
  let no_edge = thm("unionfind_repr_res_none")
  let path_none = thm("unionfind_pathlen_none")
  let path_some = thm("unionfind_pathlen_some")
  let identify_get = thm("unionfind_identify_get")
  let increment = arith_rule("∀ i : Num, ∀ j : Num, SUC(i + j + 1) == SUC(i) + j + 1")
  let _ = lemma("unionfind_pathlen_identify",
    args + "\{canonical} → !(\{repr("b")} == a) → " + (
      $|(∀ x : E, unionfind_pathlen(\{updated}, x) ==
      $|  (if \{repr("x")} == a { \{length("x")} + \{length("b")} + 1 } else { \{length("x")} }))
    ),
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.repeat_tac(@tactics.disch_tac),
      unionfind_induct(updated),
      @tactics.thenl(@class.asm_cases_tac(tm("(x : E) == a")), @list.List([
        seq([
          subst_vars(),
          have("unionfind_getlink(\{updated}, a) == SOME(b)", asm_simp([identify_get])),
          have("unionfind_pathlen(\{updated}, b) == \{length("b")}", asm_simp([])),
          asm_simp([path_some, path_none, none, arith_rule("∀ n : Num, SUC(n) == 0 + n + 1")]),
        ]),
        seq([
          have("unionfind_getlink(\{updated}, x) == unionfind_getlink(uf, x)", asm_simp([identify_get])),
          unionfind_option_cases("unionfind_getlink((uf : \{uf}), x)"),
          asm_simp([none, some, path_none, path_some]),
          have("unionfind_getlink(\{updated}, (x : E)) == SOME((a' : E))", asm_rw([])),
          have("unionfind_repr((uf : \{uf}), (x : E)) == unionfind_repr(uf, (a' : E))",
            @tactics.find_assum(edge => @tactics.accept_tac(@drule.match_mp(some)(edge)),
              tm("unionfind_getlink((uf : \{uf}), (x : E)) == SOME((a' : E))"))),
          have("\{length("x")} == SUC(\{length("a'")})",
            @tactics.find_assum(edge => @tactics.accept_tac(@drule.match_mp(path_some)(edge)),
              tm("unionfind_getlink((uf : \{uf}), (x : E)) == SOME((a' : E))"))),
          have("unionfind_pathlen(\{updated}, x) == SUC(unionfind_pathlen(\{updated}, (a' : E)))",
            @tactics.find_assum(edge => @tactics.accept_tac(@drule.match_mp(path_some)(edge)),
              tm("unionfind_getlink(\{updated}, (x : E)) == SOME((a' : E))"))),
          unionfind_specialize_ih("(a' : E)", "unionfind_getlink(\{updated}, (x : E)) == SOME((a' : E))",
            rule => seq([
              asm_rw([rule]),
              @tactics.try_tac(@class.cond_cases_tac), asm_rw([increment]),
            ])),
        ]),
      ])),
    ]))
  let merge = "unionfind_merge(set, uf, a, b)"
  let _ = lemma("unionfind_pathlen_merge",
    args + (
      $|(∀ x : E, unionfind_pathlen(\{merge}, x) ==
      $| (if \{repr("a")} == \{repr("b")} { \{length("x")} }
      $|  else { if \{repr("x")} == \{repr("a")} { \{length("x")} + \{length("b")} + 1 } else { \{length("x")} } }))
    ),
    seq([strip(), rw([thm("unionfind_merge")]), @class.cond_cases_tac,
      asm_simp([thm("unionfind_pathlen_identify"), no_edge]), meson([])]))
  let _ = lemma("unionfind_pathlen_gt_merge",
    args + (
      $|(∀ x : E, ∀ y : E, \{repr("x")} == \{repr("y")} → \{length("y")} < \{length("x")} →
      $| unionfind_pathlen(\{merge}, y) < unionfind_pathlen(\{merge}, x))
    ),
    seq([strip(), asm_simp([thm("unionfind_pathlen_merge")]),
      @tactics.repeat_tac(@class.cond_cases_tac), asm_rw([]),
      meson([arith_rule("∀ i : Num, ∀ j : Num, ∀ k : Num, i < j → i + k + 1 < j + k + 1")])]))
  let compressed = "unionfind_compress(set, (uf : \{uf}), a, b)"
  let _ = lemma("unionfind_repr_compress",
    args + "!(a == b) → \{repr("a")} == b → (∀ x : E, unionfind_repr(\{compressed}, x) == \{repr("x")})",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.repeat_tac(@tactics.disch_tac),
      unionfind_induct(compressed),
      @tactics.thenl(@class.asm_cases_tac(tm("(x : E) == a")), @list.List([
        seq([
          have("unionfind_getlink((uf : \{uf}), (b : E)) == NONE", unionfind_root_from_repr()),
          have("unionfind_getlink(\{compressed}, x) == SOME(b)", asm_simp([thm("unionfind_compress_get")])),
          have("unionfind_repr(\{compressed}, (b : E)) == b",
            unionfind_specialize_ih("(b : E)", "unionfind_getlink(\{compressed}, (x : E)) == SOME((b : E))",
              h => seq([@tactics.mp_tac(h), asm_simp([none])]))),
          asm_simp([some, none]),
        ]),
        seq([
          have("unionfind_getlink(\{compressed}, x) == unionfind_getlink(uf, x)", asm_simp([thm("unionfind_compress_get")])),
          unionfind_option_cases("unionfind_getlink((uf : \{uf}), x)"),
          asm_simp([none, some]),
          have("unionfind_getlink(\{compressed}, (x : E)) == SOME((a' : E))", asm_rw([])),
          have("\{repr("x")} == \{repr("a'")}",
            @tactics.find_assum(edge => @tactics.accept_tac(@drule.match_mp(some)(edge)),
              tm("unionfind_getlink((uf : \{uf}), (x : E)) == SOME((a' : E))"))),
          have("unionfind_repr(\{compressed}, x) == unionfind_repr(\{compressed}, (a' : E))",
            @tactics.find_assum(edge => @tactics.accept_tac(@drule.match_mp(some)(edge)),
              tm("unionfind_getlink(\{compressed}, (x : E)) == SOME((a' : E))"))),
          unionfind_specialize_ih("(a' : E)", "unionfind_getlink(\{compressed}, (x : E)) == SOME((a' : E))",
            h => asm_rw([h])),
        ]),
      ])),
    ]))
}

///|
fn prove_unionfind_find() -> Unit raise {
  let uf = unionfind_t
  let set = unionfind_set_type
  let args = "∀ set : \{set}, ∀ uf : \{uf}, unionfind_set_ok(unionfind_lookup(uf), set) → "
  let find = (x : String) => "unionfind_find(set, (uf : \{uf}), \{x})"
  let pair = [@pair.thm("FST"), @pair.thm("SND")]
  let _ = lemma("unionfind_find_unroll",
    (
      $|∀ set : \{set}, ∀ uf : \{uf}, ∀ a : E, \{find("a")} ==
      $| (match unionfind_getlink(uf, a) { NONE => (a, uf); SOME(b) =>
      $|  (FST(\{find("b")}), unionfind_compress(set, SND(\{find("b")}), a, FST(\{find("b")}))) })
    ),
    seq([@tactics.repeat_tac(@tactics.gen_tac), rw([thm("unionfind_find")]), unionfind_unroll(thm("unionfind_fix_unroll_uf")), rw([])]))
  let find_unroll = thm("unionfind_find_unroll")
  let _ = lemma("unionfind_find_none",
    "∀ set : \{set}, ∀ uf : \{uf}, ∀ a : E, unionfind_getlink(uf, a) == NONE → \{find("a")} == (a, uf)",
    seq([strip(), unionfind_unroll(find_unroll), asm_rw([])]))
  let _ = lemma("unionfind_find_some",
    (
      $|∀ set : \{set}, ∀ uf : \{uf}, ∀ a : E, ∀ b : E, unionfind_getlink(uf, a) == SOME(b) →
      $| \{find("a")} == (FST(\{find("b")}), unionfind_compress(set, SND(\{find("b")}), a, FST(\{find("b")})))
    ),
    seq([strip(), unionfind_unroll(find_unroll), asm_rw([])]))
  let repr = (x : String) => "unionfind_repr((uf : \{uf}), \{x})"
  let post = (x : String) => (
    $|FST(\{find(x)}) == \{repr(x)} &&
    $| (∀ y : E, unionfind_repr(SND(\{find(x)}), y) == \{repr("y")}) &&
    $| unionfind_lookup(SND(\{find(x)})) == unionfind_lookup(uf)
  )
  let _ = lemma("unionfind_find_post",
    args + "(∀ x : E, \{post("x")})",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac), @tactics.disch_tac,
      unionfind_induct("uf"),
      unionfind_option_cases("unionfind_getlink((uf : \{uf}), (x : E))"),
      asm_simp([thm("unionfind_find_none"), thm("unionfind_repr_none")] + pair),
      @tactics.first_x_assum(edge => {
        let (left, right) = @kernel.dest_eq(@kernel.concl(edge))
        let (head, values) = @basics.strip_comb(right)
        guard @kernel.dest_const(head).0 == "SOME" else { raise Failure("expected a link") }
        let child = values.to_array()[0]
        guard @basics.aconv(left, tm("unionfind_getlink((uf : \{uf}), (x : E))")) else {
          raise Failure("expected the outgoing link")
        }
        @tactics.first_x_assum(ih => {
          let facts = @drule.match_mp(@bool.spec(child, ih))(edge)
          let find_eq = @bool.mp(@bool.ispecl(@list.List([
            tm("(set : \{set})"), tm("(uf : \{uf})"), tm("(x : E)"), child,
          ]), thm("unionfind_find_some")), edge)
          let repr_eq = @drule.match_mp(thm("unionfind_repr_some"))(edge)
          seq([
            @tactics.strip_assume_tac(edge),
            @tactics.strip_assume_tac(facts),
            rw([find_eq, repr_eq] + pair),
            have("!((x : E) == FST(\{find(show(child))}))",
              meson([thm("unionfind_repr_some_diff")])),
            have("unionfind_set_ok(unionfind_lookup(SND(\{find(show(child))})), (set : \{set}))",
              asm_rw([])),
            have("unionfind_repr(SND(\{find(show(child))}), x) == FST(\{find(show(child))})",
              meson([thm("unionfind_repr_some")])),
            asm_simp([thm("unionfind_repr_compress"), thm("unionfind_compress_lookup")]),
          ])
        })
      }),
    ]))
  let post_thm = thm("unionfind_find_post")
  for (name, stmt) in [
    ("repr", "∀ a : E, FST(\{find("a")}) == \{repr("a")}"),
    ("unchanged", "∀ a : E, ∀ x : E, unionfind_repr(SND(\{find("a")}), x) == \{repr("x")}"),
    ("lookup", "∀ a : E, unionfind_lookup(SND(\{find("a")})) == unionfind_lookup(uf)"),
  ] {
    let _ = lemma("unionfind_find_" + name, args + "(" + stmt + ")", meson([post_thm]))
  }
  let same = thm("unionfind_sameclass")
  for (suffix, stmt) in [
    ("1", "∀ a : E, ∀ x : E, ∀ y : E, unionfind_sameclass(SND(\{find("a")}), x, y) == unionfind_sameclass(uf, x, y)"),
    ("2", "∀ a : E, unionfind_sameclass(uf, a, FST(\{find("a")}))"),
    ("3", "∀ a : E, unionfind_sameclass(SND(\{find("a")}), a, FST(\{find("a")}))"),
  ] {
    let _ = lemma("unionfind_sameclass_find_" + suffix, args + "(" + stmt + ")",
      seq([rw([same]), strip(), asm_simp([thm("unionfind_find_repr"), thm("unionfind_find_unchanged"), thm("unionfind_repr_canonical")])]))
  }
}

///|
fn prove_unionfind_lookup_updates() -> Unit raise {
  let uf = unionfind_t
  let set = unionfind_set_type
  for name in ["union", "merge"] {
    let _ = lemma("unionfind_" + name + "_lookup",
      (
        $|∀ set : \{set}, ∀ uf : \{uf}, ∀ a : E, ∀ b : E,
        $| unionfind_set_ok(unionfind_lookup(uf), set) →
        $| unionfind_lookup(unionfind_\{name}(set, uf, a, b)) == unionfind_lookup(uf)
      ),
      seq([
        strip(), rw([thm("unionfind_" + name)]), @class.cond_cases_tac,
        asm_simp([thm("unionfind_identify_lookup"), thm("unionfind_repr_res_none"),
          thm("unionfind_repr_canonical")]),
        meson([]),
      ]))
  }
}

///|
fn define_unionfind_signature() -> Unit raise {
  let repr = "repr"
  let find = "(SND(find(uf, a)))"
  let union = "union(uf, a, b)"
  let merge = "merge(uf, a, b)"
  let same = (s : String, a : String, b : String) => "(\{repr}(\{s}, \{a}) == \{repr}(\{s}, \{b}))"
  let _ = def("unionfind_signature",
    (
      $|∀ repr : (U, E) -> E, ∀ empty : U, ∀ find : (U, E) -> (E, U),
      $|∀ union : (U, E, E) -> U, ∀ merge : (U, E, E) -> U,
      $|∀ path_ord : (U, E, E) -> Bool, ∀ pathlen : (U, E) -> Num,
      $| unionfind_signature(repr, empty, find, union, merge, path_ord, pathlen) ==
      $| ((∀ uf : U, ∀ a : E, repr(uf, repr(uf, a)) == repr(uf, a)) &&
      $|  (∀ uf : U, ∀ a : E, \{same("uf", "a", "a")}) &&
      $|  (∀ uf : U, ∀ a : E, ∀ b : E, \{same("uf", "a", "b")} → \{same("uf", "b", "a")}) &&
      $|  (∀ uf : U, ∀ a : E, ∀ b : E, ∀ c : E, \{same("uf", "a", "b")} → \{same("uf", "b", "c")} → \{same("uf", "a", "c")}) &&
      $|  (∀ uf : U, ∀ a : E, \{same("uf", "a", "repr(uf, a)")}) &&
      $|  (∀ a : E, repr(empty, a) == a) &&
      $|  (∀ a : E, ∀ b : E, \{same("empty", "a", "b")} → a == b) &&
      $|  (∀ uf : U, ∀ a : E, FST(find(uf, a)) == repr(uf, a)) &&
      $|  (∀ uf : U, ∀ a : E, ∀ x : E, repr(\{find}, x) == repr(uf, x)) &&
      $|  (∀ uf : U, ∀ a : E, ∀ x : E, ∀ y : E, \{same(find, "x", "y")} == \{same("uf", "x", "y")}) &&
      $|  (∀ uf : U, ∀ a : E, \{same("uf", "a", "FST(find(uf, a))")}) &&
      $|  (∀ uf : U, ∀ a : E, \{same(find, "a", "FST(find(uf, a))")}) &&
      $|  (∀ uf : U, ∀ a : E, ∀ b : E, ∀ x : E, !\{same("uf", "x", "a")} → repr(\{union}, x) == repr(uf, x)) &&
      $|  (∀ uf : U, ∀ a : E, ∀ b : E, ∀ x : E, \{same("uf", "x", "a")} → repr(\{union}, x) == repr(uf, b)) &&
      $|  (∀ uf : U, ∀ a : E, ∀ b : E, repr(\{union}, b) == repr(uf, b)) &&
      $|  (∀ uf : U, ∀ a : E, ∀ b : E, \{same(union, "a", "b")}) &&
      $|  (∀ uf : U, ∀ a : E, ∀ b : E, ∀ x : E, ∀ y : E, \{same("uf", "x", "y")} → \{same(union, "x", "y")}) &&
      $|  (∀ uf : U, ∀ a : E, ∀ b : E, ∀ x : E, ∀ y : E, \{same(union, "x", "y")} →
      $|    \{same("uf", "x", "y")} || (\{same("uf", "x", "a")} && \{same("uf", "y", "b")}) ||
      $|    (\{same("uf", "x", "b")} && \{same("uf", "y", "a")})) &&
      $|  (∀ uf : U, ∀ a : E, ∀ b : E, ∀ x : E, repr(\{merge}, x) == repr(\{union}, x)) &&
      $|  (∀ uf : U, ∀ a : E, ∀ b : E, ∀ x : E, ∀ y : E, \{same(merge, "x", "y")} == \{same(union, "x", "y")}) &&
      $|  (∀ uf : U, WF(path_ord(uf))) &&
      $|  (∀ uf : U, ∀ x : E, ∀ y : E, repr(uf, x) == x → !path_ord(uf, y, x)) &&
      $|  (∀ uf : U, ∀ a : E, ∀ b : E, ∀ x : E, ∀ y : E, path_ord(uf, x, y) → path_ord(\{merge}, x, y)) &&
      $|  (∀ uf : U, ∀ a : E, ∀ b : E, !\{same("uf", "a", "b")} → path_ord(\{merge}, b, repr(uf, a))) &&
      $|  (∀ uf : U, ∀ a : E, (repr(uf, a) == a) == (pathlen(uf, a) == 0)) &&
      $|  (∀ uf : U, ∀ a : E, ∀ b : E, ∀ x : E, pathlen(\{merge}, x) ==
      $|   (if \{same("uf", "a", "b")} { pathlen(uf, x) } else {
      $|    if \{same("uf", "x", "a")} { pathlen(uf, x) + pathlen(uf, b) + 1 } else { pathlen(uf, x) } })) &&
      $|  (∀ uf : U, ∀ a : E, ∀ b : E, ∀ x : E, ∀ y : E, \{same("uf", "x", "y")} →
      $|   pathlen(uf, y) < pathlen(uf, x) → pathlen(\{merge}, y) < pathlen(\{merge}, x)))
    ))
}

///|
fn define_unionfind_ptree() -> Unit raise {
  let tree = "Ptree_tree[Positive]"
  let uf = "Unionfind_unionfind[Positive, \{tree}]"
  let _ = def("unionfind_ptree_valid",
    "∀ m : \{tree}, unionfind_ptree_valid(m) == WF(unionfind_order(ptree_get, m))")
  let empty_wf = @tactics.prove(tm("WF(unionfind_order(ptree_get, (ptree_empty : \{tree})))"),
    rw([@wf.thm("WF_IND"), thm("unionfind_order"), thm("ptree_empty"), thm("ptree_get"),
      @ind_types.distinctness("option")]))
  let inhabited = @tactics.prove(tm("∃ m : \{tree}, unionfind_ptree_valid(m)"),
    seq([@tactics.exists_tac(tm("(ptree_empty : \{tree})")), rw([thm("unionfind_ptree_valid"), empty_wf])]))
  let bij = @class.new_type_definition("unionfind_ptree", ("unionfind_ptree_abs", "unionfind_ptree_rep"), inhabited)
  record("unionfind_ptree_tybij", bij, kind="datatype")
  let _ = def("unionfind_ptree_lower",
    "∀ u : Unionfind_ptree, unionfind_ptree_lower(u) == unionfind_abs((ptree_get, unionfind_ptree_rep(u)))")
  let _ = def("unionfind_ptree_lift",
    "∀ u : \{uf}, unionfind_ptree_lift(u) == unionfind_ptree_abs(unionfind_m(u))")
  let _ = def("unionfind_ptree_empty",
    "unionfind_ptree_empty == unionfind_ptree_lift(unionfind_empty(ptree_get, (ptree_empty : \{tree})))")
  for (name, arg, arity) in [("repr", ", a", "∀ a : Positive, "), ("pathlen", ", a", "∀ a : Positive, "), ("path_ord", "", "")] {
    let _ = def("unionfind_ptree_" + name,
      "∀ u : Unionfind_ptree, \{arity}unionfind_ptree_\{name}(u\{arg}) == unionfind_\{name}(unionfind_ptree_lower(u)\{arg})")
  }
  for name in ["union", "merge"] {
    let _ = def("unionfind_ptree_" + name,
      "∀ u : Unionfind_ptree, ∀ a : Positive, ∀ b : Positive, unionfind_ptree_\{name}(u, a, b) == unionfind_ptree_lift(unionfind_\{name}(ptree_set, unionfind_ptree_lower(u), a, b))")
  }
  let _ = def("unionfind_ptree_find",
    (
      $|∀ u : Unionfind_ptree, ∀ a : Positive, unionfind_ptree_find(u, a) ==
      $| LET((r : (Positive, \{uf})) => (FST(r), unionfind_ptree_lift(SND(r))),
      $|   unionfind_find(ptree_set, unionfind_ptree_lower(u), a))
    ))
}

///|
fn prove_unionfind_ptree() -> Unit raise {
  let tree = "Ptree_tree[Positive]"
  let uf = "Unionfind_unionfind[Positive, \{tree}]"
  let lt = thm("unionfind_ptree_lower")
  let lift = thm("unionfind_ptree_lift")
  let bij = thm("unionfind_ptree_tybij")
  let pvalid = thm("unionfind_ptree_valid")
  let set_ok = thm("unionfind_set_ok")
  let lookup = thm("unionfind_lookup")
  let m = thm("unionfind_m")
  let pair = [@pair.thm("FST"), @pair.thm("SND")]
  let _ = lemma("unionfind_ptree_map",
    "unionfind_map((ptree_empty : \{tree}), ptree_get, ptree_set)",
    rw([thm("unionfind_map"), set_ok, thm("ptree_gempty"), thm("ptree_gsspec")]))
  let _ = lemma("unionfind_ptree_set_ok",
    "unionfind_set_ok((ptree_get : (Positive, \{tree}) -> Option[Positive]), ptree_set)",
    rw([set_ok, thm("ptree_gsspec")]))
  let _ = lemma("unionfind_ptree_lower_rep",
    "∀ u : Unionfind_ptree, unionfind_rep(unionfind_ptree_lower(u)) == (ptree_get, unionfind_ptree_rep(u))",
    seq([rw([lt]), strip(), @tactics.match_mp_tac(thm("unionfind_rep_abs")),
      rw([thm("unionfind_valid"), @equal.gsym(pvalid)] + pair), meson([bij])]))
  let _ = lemma("unionfind_ptree_lower_lookup",
    "∀ u : Unionfind_ptree, unionfind_lookup(unionfind_ptree_lower(u)) == (ptree_get : (Positive, \{tree}) -> Option[Positive])",
    rw([lookup, thm("unionfind_ptree_lower_rep")] + pair))
  let _ = lemma("unionfind_ptree_lower_lift",
    "∀ u : \{uf}, unionfind_lookup(u) == ptree_get → unionfind_ptree_lower(unionfind_ptree_lift(u)) == u",
    seq([
      @tactics.gen_tac, @tactics.disch_then(get_eq => {
        let u = tm("(u : \{uf})")
        let data = tm("unionfind_m((u : \{uf}))")
        let wf = @simp.rewrite_rule(ths([thm("unionfind_path_ord"), get_eq]))(
          @bool.ispec(u, thm("unionfind_path_ord_wellfounded")))
        let valid_m = @simp.rewrite_rule(ths([@equal.gsym(pvalid)]))(wf)
        let abs_rep = @kernel.eq_mp(@bool.spec(data, @bool.conjunct2(bij)), valid_m)
        let pairs = @bool.ispec(tm("unionfind_rep((u : \{uf}))"), @pair.thm("PAIR"))
        let pair = @basics.strip_comb(@equal.lhand(@kernel.concl(pairs))).0
        let first = @kernel.trans(@equal.sym(@bool.ispec(u, lookup)), get_eq)
        let second = @equal.sym(@bool.ispec(u, m))
        let rebuilt = @kernel.mk_comb_rule(@kernel.mk_comb_rule(@kernel.refl(pair), first), second)
        let representation = @kernel.trans(@equal.sym(rebuilt), pairs)
        rw([lt, lift, abs_rep, representation, @bool.conjunct1(thm("unionfind_tybij"))])
      }),
    ]))
  let lower_lift = thm("unionfind_ptree_lower_lift")
  let lower_get = thm("unionfind_ptree_lower_lookup")
  let uf_set = thm("unionfind_ptree_set_ok")
  let _ = lemma("unionfind_ptree_lower_empty",
    "unionfind_ptree_lower(unionfind_ptree_empty) == unionfind_empty(ptree_get, (ptree_empty : \{tree}))",
    seq([rw([thm("unionfind_ptree_empty")]), @tactics.match_mp_tac(lower_lift),
      @tactics.subgoal_then(
        tm("unionfind_rep(unionfind_empty(ptree_get, (ptree_empty : \{tree}))) == (ptree_get, ptree_empty)"),
        h => rw([lookup, h] + pair)),
      @tactics.match_mp_tac(thm("unionfind_empty_rep")), rw([thm("ptree_gempty")]),
    ]))
  for (name, extra) in [("union", ", (b : Positive)"), ("merge", ", (b : Positive)"), ("find", "")] {
    let generic = "unionfind_\{name}(ptree_set, unionfind_ptree_lower(u), (a : Positive)\{extra})"
    let concrete = "unionfind_ptree_\{name}(u, (a : Positive)\{extra})"
    let project = (s : String) => if name == "find" { "SND(\{s})" } else { s }
    let _ = lemma("unionfind_ptree_lower_" + name,
      "∀ u : Unionfind_ptree, ∀ a : Positive, " +
      (if name == "find" { "" } else { "∀ b : Positive, " }) +
      "unionfind_ptree_lower(\{project(concrete)}) == \{project(generic)}",
      seq([
        rw([thm("unionfind_ptree_" + name), @pair.thm("LET_DEF")] + pair), strip(),
        @tactics.match_mp_tac(lower_lift),
        rw([lower_get, thm("unionfind_" + name + "_lookup"), uf_set]),
        asm_simp([lower_get, thm("unionfind_" + name + "_lookup"), uf_set]),
      ]))
  }
  let repr = thm("unionfind_ptree_repr")
  let _ = lemma("unionfind_ptree_repr_empty",
    "∀ a : Positive, unionfind_ptree_repr(unionfind_ptree_empty, a) == a",
    seq([rw([repr, thm("unionfind_ptree_lower_empty")]),
      @tactics.match_accept_tac(@bool.mp(
        @bool.ispecl(@list.List([tm("(ptree_get : (Positive, \{tree}) -> Option[Positive])"),
          tm("(ptree_empty : \{tree})")]), thm("unionfind_repr_empty")),
        @kernel.inst_type(@list.List([(@term_syntax.parse_type("Positive"), @kernel.mk_vartype("A"))]), thm("ptree_gempty")),
      ))]))
  let _ = lemma("unionfind_ptree_repr_union_cases",
    (
      $|∀ u : Unionfind_ptree, ∀ a : Positive, ∀ b : Positive, ∀ x : Positive,
      $| unionfind_ptree_repr(unionfind_ptree_union(u, a, b), x) ==
      $| (if unionfind_ptree_repr(u, x) == unionfind_ptree_repr(u, a) {
      $|   unionfind_ptree_repr(u, b) } else { unionfind_ptree_repr(u, x) })
    ),
    seq([rw([repr, thm("unionfind_ptree_lower_union")]), strip(),
      asm_simp([thm("unionfind_repr_union_cases"), lower_get, uf_set])]))
}

///|
fn prove_unionfind_ptree_signature() -> Unit raise {
  let set_ok = thm("unionfind_ptree_set_ok")
  let lower = thm("unionfind_ptree_lower_lookup")
  let same = thm("unionfind_sameclass")
  let _ = lemma("unionfind_ptree_find_fst",
    "∀ u : Unionfind_ptree, ∀ a : Positive, FST(unionfind_ptree_find(u, a)) == FST(unionfind_find(ptree_set, unionfind_ptree_lower(u), a))",
    rw([thm("unionfind_ptree_find"), @pair.thm("LET_DEF"), @pair.thm("FST")]))
  let _ = lemma("unionfind_ptree_signature",
    (
      $|unionfind_signature(unionfind_ptree_repr, unionfind_ptree_empty, unionfind_ptree_find,
      $| unionfind_ptree_union, unionfind_ptree_merge, unionfind_ptree_path_ord, unionfind_ptree_pathlen)
    ),
    @tactics.thenl(
      seq([
        @simp.once_rewrite_tac(ths([thm("unionfind_signature")])),
        @tactics.repeat_tac(@tactics.conj_tac),
      ]),
      @list.List([
        "repr_canonical", "sameclass_refl", "sameclass_sym", "sameclass_trans",
        "sameclass_repr", "repr_empty", "sameclass_empty", "find_repr", "find_unchanged",
        "sameclass_find_1", "sameclass_find_2", "sameclass_find_3",
        "repr_union_1", "repr_union_2", "repr_union_3", "sameclass_union_1",
        "sameclass_union_2", "sameclass_union_3", "repr_merge", "sameclass_merge",
        "path_ord_wellfounded", "path_ord_canonical", "path_ord_merge_1", "path_ord_merge_2",
        "pathlen_zero", "pathlen_merge", "pathlen_gt_merge",
      ].map(name => {
        let law = @simp.rewrite_rule(ths([same]))(thm("unionfind_" + name))
        seq([
          rw([thm("unionfind_ptree_find_fst"), thm("unionfind_ptree_repr_empty"), thm("unionfind_ptree_repr"),
            thm("unionfind_ptree_path_ord"), thm("unionfind_ptree_pathlen"), thm("unionfind_ptree_lower_empty"),
            thm("unionfind_ptree_lower_find"), thm("unionfind_ptree_lower_union"), thm("unionfind_ptree_lower_merge")]),
          strip(), meson([law, lower, set_ok, thm("ptree_gempty")]),
        ])
      })),
    ))
}

///|
fn prove_unionfind_lookup_equations() -> Unit raise {
  let uf = unionfind_t
  let get = unionfind_get_type
  let set = unionfind_set_type
  let _ = lemma("unionfind_empty_lookup",
    "∀ get : \{get}, ∀ empty : M, (∀ x : E, get(x, empty) == NONE) → unionfind_lookup(unionfind_empty(get, empty)) == get",
    seq([strip(), asm_simp([thm("unionfind_lookup"), thm("unionfind_empty_rep"), @pair.thm("FST")])]))
  let _ = lemma("unionfind_empty_get",
    "∀ get : \{get}, ∀ empty : M, (∀ x : E, get(x, empty) == NONE) → (∀ x : E, unionfind_getlink(unionfind_empty(get, empty), x) == NONE)",
    seq([strip(), asm_simp([thm("unionfind_getlink"), thm("unionfind_m"), thm("unionfind_lookup"),
      thm("unionfind_empty_rep"), @pair.thm("FST"), @pair.thm("SND")])]))
  let _ = lemma("unionfind_union_get",
    (
      $|∀ set : \{set}, ∀ uf : \{uf}, ∀ a : E, ∀ b : E, unionfind_set_ok(unionfind_lookup(uf), set) →
      $| (∀ x : E, unionfind_getlink(unionfind_union(set, uf, a, b), x) ==
      $|  (if unionfind_repr(uf, a) == unionfind_repr(uf, b) { unionfind_getlink(uf, x) }
      $|   else { if x == unionfind_repr(uf, a) { SOME(unionfind_repr(uf, b)) } else { unionfind_getlink(uf, x) } }))
    ),
    seq([
      strip(), rw([thm("unionfind_union")]), @class.cond_cases_tac,
      asm_simp([thm("unionfind_identify_get"), thm("unionfind_repr_res_none"), thm("unionfind_repr_canonical")]),
      meson([]),
    ]))
}

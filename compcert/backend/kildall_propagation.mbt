// Reachability and the worklist propagation laws from backend/Kildall.v.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License Agreement.

///|
let kildall_lat : String = "semilattice(eq, beq, ge, bot, lub)"

///|
let kildall_ns : String = "kildall_node_set(empty, add, pick, all_nodes, isin)"

///|
let kildall_structures : String =
  kildall_lat_args + kildall_ns_args + kildall_lat + " → " + kildall_ns + " → "

///|
fn kildall_asm_rw(rules : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.asm_rewrite_tac(@list.List(rules))
}

///|
fn kildall_split(expression : String, ty : String) -> @tactics.Tactic raise {
  @tactics.struct_cases_then(h => @tactics.assume_tac(h))(
    @bool.ispec(@common.tm(expression), @ind_types.cases(ty)),
  )
}

///|
fn kildall_label_fields(prefix : String, fact : @kernel.Thm) -> @tactics.Tactic raise {
  let normalized = @equal.conv_rule(@equal.depth_conv(@equal.beta_conv), fact)
  let fields = @bool.conjuncts_rule(normalized).to_array()
  seq(fields.mapi((i, field) => @tactics.label_tac(prefix + (i + 1).to_string(), field)))
}

///|
fn kildall_only(labels : Array[String]) -> @tactics.Tactic {
  g => {
    let selected = g.0.to_array().filter(entry => labels.contains(entry.0))
    @tactics.pop_assum_list(_ => seq(selected.map(entry => @tactics.assume_tac(entry.1))))(g)
  }
}

///|
fn prove_kildall_reachable() -> Unit raise {
  let reachable = "kildall_reachable(code, successors"
  let rules = thm("kildall_reachable_rules")
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  lemma("kildall_reachable_trans",
    "\{kildall_code_args} ∀ n1 : Positive, ∀ n2 : Positive, \{reachable}, n1, n2) → (∀ n3 : Positive, \{reachable}, n2, n3) → \{reachable}, n1, n3))",
    seq([
      @tactics.gen_tac, @tactics.gen_tac,
      @tactics.match_mp_tac(thm("kildall_reachable_induct")),
      op_meson([rules]),
    ]))
  lemma("kildall_reachable_right",
    "\{kildall_code_args} ∀ n1 : Positive, ∀ n2 : Positive, ∀ n3 : Positive, ∀ i : I, \{reachable}, n1, n2) → ptree_get(n2, code) == SOME(i) → MEM(n3, successors(i)) → \{reachable}, n1, n3)",
    seq([gens, op_meson([rules, thm("kildall_reachable_trans")])]))
}

///|
fn prove_kildall_optge() -> Unit raise {
  let optge = "kildall_optge(ge"
  let option = [@ind_types.injectivity("option"), @ind_types.distinctness("option")]
  let cases = thm("kildall_optge_cases")
  let opt = "Option[A]"
  let lhs = "∀ ge : (A, A) -> Bool, "
  let law = thm("semilattice")
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  lemma("kildall_optge_some_iff",
    "\{lhs} ∀ p : \{opt}, ∀ y : A, \{optge}, p, SOME(y)) == (∃ x : A, p == SOME(x) && ge(x, y))",
    seq([@tactics.gen_tac, rw([cases] + option), op_meson([])]))
  lemma("kildall_optge_none",
    "\{lhs} ∀ p : \{opt}, \{optge}, p, NONE)",
    seq([@tactics.gen_tac, @tactics.match_accept_tac(@bool.gen_all(@bool.conjunct2(@bool.spec_all(thm("kildall_optge_rules")))))]))
  let some = thm("kildall_optge_some_iff")
  let none = thm("kildall_optge_none")
  lemma("kildall_optge_refl",
    "\{kildall_lat_args} \{kildall_lat} → (∀ p : \{opt}, \{optge}, p, p))",
    seq([
      gens, rw([law]), @tactics.strip_tac, @tactics.gen_tac,
      cases_on("p", opt, "option"), rw([none, some] + option), op_meson([]),
    ]))
  lemma("kildall_optge_trans",
    "\{kildall_lat_args} \{kildall_lat} → (∀ p : \{opt}, ∀ q : \{opt}, ∀ r : \{opt}, \{optge}, p, q) → \{optge}, q, r) → \{optge}, p, r))",
    seq([
      gens, rw([law]), @tactics.strip_tac, gens,
      cases_on("r", opt, "option"), cases_on("q", opt, "option"),
      cases_on("p", opt, "option"), rw([none, some] + option),
      op_meson([]),
    ]))
  let st = kildall_state
  lemma("kildall_optge_abstr_value",
    (
      $|\{kildall_lat_args} \{kildall_lat} →
      $| (∀ st : \{st}, ∀ st' : \{st}, ∀ n : Positive,
      $|  \{optge}, ptree_get(n, kildall_aval(st)), ptree_get(n, kildall_aval(st'))) →
      $|  ge(kildall_abstr_value(bot, n, st), kildall_abstr_value(bot, n, st')))
    ),
    seq([
      gens, rw([law]), @tactics.strip_tac, gens,
      kildall_split("ptree_get((n : Positive), kildall_aval((st' : \{st})))", "option"),
      kildall_split("ptree_get((n : Positive), kildall_aval((st : \{st})))", "option"),
      kildall_asm_rw([thm("kildall_abstr_value"), none, some] + option),
      op_meson([]),
    ]))
}

///|
fn prove_kildall_propagation() -> Unit raise {
  let st = kildall_state
  let aval = (s : String, k : String) => "ptree_get(\{k}, kildall_aval(\{s}))"
  let work = (s : String, k : String) => "isin(\{k}, kildall_worklist(\{s}))"
  let seen = (s : String, k : String) => "kildall_visited(\{s})(\{k})"
  let ge = (p : String, q : String) => "kildall_optge(ge, \{p}, \{q})"
  let charact = (one : Bool) => {
    let inside = (k : String) => if one { "\{k} == n" } else { "MEM(\{k}, l)" }
    let out_ge = (k : String) => ge(aval("st'", k), "SOME(out)")
    let upper = if one { out_ge("n") } else { "(∀ n : Positive, \{inside("n")} → \{out_ge("n")})" }
    let index = if one { "s" } else { "n" }
    let updated = (k : String) => "\{work("st'", k)} || \{aval("st'", k)} == \{aval("st", k)}"
    let pending = if one { "(\{updated("n")})" } else { "(∀ n : Positive, \{updated("n")})" }
    (
      $| \{upper} &&
      $| (∀ \{index} : Positive, !(\{inside(index)}) → \{aval("st'", index)} == \{aval("st", index)}) &&
      $| (∀ \{index} : Positive, \{ge(aval("st'", index), aval("st", index))}) &&
      $| \{pending} &&
      $| (∀ p : Positive, \{work("st", "p")} → \{work("st'", "p")}) &&
      $| (∀ p : Positive, \{work("st'", "p")} → \{inside("p")} || \{work("st", "p")}) &&
      $| (∀ p : Positive, \{seen("st", "p")} → \{seen("st'", "p")}) &&
      $| (∀ p : Positive, \{seen("st'", "p")} → \{work("st'", "p")} || \{seen("st", "p")}) &&
      $| (∀ p : Positive, \{aval("st", "p")} == NONE → !(\{aval("st'", "p")} == NONE) → \{seen("st'", "p")})
    )
  }
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let unfold = [
    thm("kildall_update"), thm("kildall_aval"), thm("kildall_worklist"), thm("kildall_visited"),
    thm("ptree_gss"), thm("ptree_gsspec"),
  ]
  let prop = thm("kildall_propagate_succ")
  let prop_list = thm("kildall_propagate_succ_list")
  let refl = thm("kildall_optge_refl")
  let trans = thm("kildall_optge_trans")
  let some = thm("kildall_optge_some_iff")
  let none = thm("kildall_optge_none")
  let options = [@ind_types.injectivity("option"), @ind_types.distinctness("option")]
  let interfaces = [thm("kildall_node_set"), thm("semilattice")]
  lemma("kildall_propagate_succ_charact",
    (
      $|\{kildall_structures} (∀ st : \{st}, ∀ out : A, ∀ n : Positive,
      $| ((st' : \{st}) => \{charact(true)})(kildall_propagate_succ(beq, lub, add, st, out, n)))
    ),
    seq([
      gens, @tactics.disch_tac, @tactics.disch_tac, gens,
      @tactics.first_assum(lat => @tactics.assume_tac(@drule.match_mp(refl)(lat))),
      @tactics.rule_assum_tac(@simp.rewrite_rule(@list.List(interfaces))),
      kildall_split(aval("(st : \{st})", "(n : Positive)"), "option"),
      kildall_asm_rw([prop] + unfold),
      @tactics.try_tac(@class.cond_cases_tac),
      kildall_asm_rw(unfold),
      @tactics.repeat_tac(@tactics.conj_tac),
      gens, @tactics.try_tac(@class.cond_cases_tac),
      kildall_asm_rw(options + [some, none]),
      op_meson([refl]),
    ]))
  let intermediate = "(kildall_propagate_succ(beq, lub, add, (st : \{st}), (out : A), (hd : Positive)) : \{st})"
  let ordered = @tactics.first_assum(lat => @tactics.label_tac("trans", @drule.match_mp(trans)(lat)))
  let fields = [
    ["head1", "tail1", "tail3", "trans"],
    ["head2", "tail2"],
    ["head3", "tail3", "trans"],
    ["head2", "head4", "tail4", "tail5"],
    ["head5", "tail5"],
    ["head6", "tail6"],
    ["head7", "tail7"],
    ["head8", "tail5", "tail8"],
    ["head9", "tail7", "tail9"],
  ]
  lemma("kildall_propagate_succ_list_charact",
    (
      $|\{kildall_structures} (∀ out : A, ∀ l : List[Positive], ∀ st : \{st},
      $| ((st' : \{st}) => \{charact(false)})(kildall_propagate_succ_list(beq, lub, add, st, out, l)))
    ),
    seq([
      gens, @tactics.disch_tac, @tactics.disch_tac, @tactics.gen_tac,
      @tactics.match_mp_tac(@ind_types.thm("list_INDUCT")),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([rw([prop_list, @lists.thm("MEM")]), op_meson([refl])]),
        seq([
          @tactics.x_gen_tac(@common.tm("(hd : Positive)")),
          @tactics.x_gen_tac(@common.tm("(tail : List[Positive])")),
          @tactics.disch_tac, @tactics.x_gen_tac(@common.tm("(st : \{st})")),
          @tactics.pop_assum(ih => kildall_label_fields("tail", @bool.spec(@common.tm(intermediate), ih))),
          kildall_apply_structures("kildall_propagate_succ_charact"),
          @tactics.disch_then(fact => kildall_label_fields("head", kildall_spec_at(fact, [
            "(st : \{st})", "(out : A)", "(hd : Positive)",
          ]))),
          ordered,
          rw([prop_list, @lists.thm("MEM")]),
          @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List(fields.map(labels =>
            seq([kildall_only(labels), gens, op_meson([])])))),
        ]),
      ])),
    ]))
}

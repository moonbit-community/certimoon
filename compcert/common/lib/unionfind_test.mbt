// Kernel computation of the PTree-backed union-find over a three-node path.

///|
test "UnionFind find shortens a path built by union" {
  @lib.load()
  let tm = @lib.tm
  let thm = @lib.thm
  let tree = "Ptree_tree[Positive]"
  let get = tm("(ptree_get : (Positive, \{tree}) -> Option[Positive])")
  let set = tm("(ptree_set : (Positive, Positive, \{tree}) -> \{tree})")
  let empty_map = tm("(ptree_empty : \{tree})")
  let empty = "unionfind_empty(ptree_get, (ptree_empty : \{tree}))"
  let a = "XH"
  let b = "XO(XH)"
  let c = "XI(XH)"
  let join = (u : String, from : String, to : String) => "unionfind_union(ptree_set, \{u}, \{from}, \{to})"
  let with_first_link = join(empty, a, b)
  let forest = join(with_first_link, b, c)
  let algebra = [@pair.thm("FST"), @pair.thm("SND"), thm("positive_distinct"), @equal.gsym(thm("positive_distinct"))]
  let apply = (name : String, parameters : Array[@kernel.Term], hypotheses : Array[@kernel.Thm]) => {
    let rule = @bool.ispecl(@list.List(parameters), thm(name))
    hypotheses.fold(init=rule, (current, hypothesis) => @bool.mp(current, hypothesis))
  }
  let rewrite = (facts : Array[@kernel.Thm], law : @kernel.Thm) =>
    @simp.rewrite_rule(@list.List(facts + algebra))(law)
  let prove = (statement : String, facts : Array[@kernel.Thm]) =>
    @tactics.prove(tm(statement), @tactics.every(@list.List([
      @simp.rewrite_tac(@list.List(facts + algebra)),
      @tactics.try_tac(@tactics.conv_tac(@calc_num.num_reduce_conv)),
    ])))
  let gempty = @kernel.inst_type(@list.List([
    (@kernel.type_of(tm(a)), @kernel.mk_vartype("A")),
  ]), thm("ptree_gempty"))
  let root_lookup = apply("unionfind_empty_lookup", [get, empty_map], [gempty])
  let root_get = apply("unionfind_empty_get", [get, empty_map], [gempty])
  let root_repr = apply("unionfind_repr_empty", [get, empty_map], [gempty])
  let map_ok = (lookup : @kernel.Thm) => {
    let accepts = tm("(get : (Positive, \{tree}) -> Option[Positive]) => unionfind_set_ok(get, ptree_set)")
    let law = @equal.beta_rule(@equal.ap_term(accepts, lookup))
    @kernel.eq_mp(@equal.sym(law), thm("unionfind_ptree_set_ok"))
  }
  let first_args = [set, tm(empty), tm(a), tm(b)]
  let first_ok = [map_ok(root_lookup)]
  let first_lookup = rewrite([root_lookup], apply("unionfind_union_lookup", first_args, first_ok))
  let first_get = rewrite([root_get, root_repr], apply("unionfind_union_get", first_args, first_ok))
  let first_repr = rewrite([root_repr], apply("unionfind_repr_union_cases", first_args, first_ok))
  let second_args = [set, tm(with_first_link), tm(b), tm(c)]
  let second_ok = [map_ok(first_lookup)]
  let lookup = rewrite([first_lookup], apply("unionfind_union_lookup", second_args, second_ok))
  let links = rewrite([first_get, first_repr], apply("unionfind_union_get", second_args, second_ok))
  let edges = [a, b, c].map(node => rewrite([], @bool.spec(tm(node), links)))
  let path_rules = (steps : Array[@kernel.Thm], name : String) => steps.mapi((i, edge) =>
    @drule.match_mp(thm("unionfind_" + name + (if i + 1 == steps.length() { "_none" } else { "_some" })))(edge))
  let repr_rules = path_rules(edges, "repr")
  let repr_a = prove("unionfind_repr(\{forest}, \{a}) == \{c}", repr_rules)
  let repr_b = prove("unionfind_repr(\{forest}, \{b}) == \{c}", repr_rules)
  let before = prove("unionfind_pathlen(\{forest}, \{a}) == 2", path_rules(edges, "pathlen"))

  let mid = "unionfind_compress(ptree_set, \{forest}, \{b}, \{c})"
  let compressed = "unionfind_compress(ptree_set, \{mid}, \{a}, \{c})"
  let root = apply("unionfind_find_none", [set, tm(forest), tm(c)], [edges[2]])
  let follow_b = apply("unionfind_find_some", [set, tm(forest), tm(b), tm(c)], [edges[1]])
  let follow_a = apply("unionfind_find_some", [set, tm(forest), tm(a), tm(b)], [edges[0]])
  let found = rewrite([rewrite([root], follow_b)], follow_a)

  let mid_args = [set, tm(forest), tm(b), tm(c)]
  let mid_hyps = [map_ok(lookup), prove("!(\{b} == \{c})", []), repr_b]
  let mid_lookup = rewrite([lookup], apply("unionfind_compress_lookup", mid_args, mid_hyps))
  let mid_get = rewrite([links], apply("unionfind_compress_get", mid_args, mid_hyps))
  let mid_repr = rewrite([repr_a], @bool.spec(tm(a), apply("unionfind_repr_compress", mid_args, mid_hyps)))
  let short_args = [set, tm(mid), tm(a), tm(c)]
  let short_hyps = [map_ok(mid_lookup), prove("!(\{a} == \{c})", []), mid_repr]
  let short_get = rewrite([mid_get], apply("unionfind_compress_get", short_args, short_hyps))
  let short_edges = [a, c].map(node => rewrite([], @bool.spec(tm(node), short_get)))
  let after = prove("unionfind_pathlen(\{compressed}, \{a}) == 1", path_rules(short_edges, "pathlen"))
  let unchanged = prove("unionfind_repr(\{compressed}, \{a}) == \{c}", path_rules(short_edges, "repr"))
  let expected = tm("unionfind_find(ptree_set, \{forest}, \{a}) == (\{c}, \{compressed})")
  assert_true(@basics.aconv(@kernel.concl(found), expected))
  for checked in [repr_a, before, found, after, unchanged] {
    assert_true(@kernel.hyp(checked).is_empty())
  }
}

///|
/// Node 1 is a self-loop and node 2 is unreachable. The numbering maps
/// node 1 to 3. Check both the renamed edge and the absence of node 2
/// by reducing the entire output tree, including its key structure.
test "Renumber rewrites a loop and removes an unnumbered node" {
  @compcert_backend.load()
  let goal = @common.tm(
    "renumber_renum_cfg(Nodes(Node010(XI(XH))), Nodes(Node110(Node010(Ireturn(NONE)), Inop(XH)))) == Nodes(Node001(Node010(Inop(XI(XH)))))",
  )
  let rules = [
    "renumber_renum_cfg", "renumber_renum_node", "renumber_renum_instr", "renumber_renum_pc",
    "ptree_fold", "ptree_fold'", "ptree_empty", "ptree_set", "ptree_set0", "ptree_get",
    "ptree_get'", "prev", "prev_append",
  ]
  let _ = @decl.prove(
    goal,
    @decl.rewrite_tac(@list.List(rules.map(@compcert_backend.thm))),
  )
}

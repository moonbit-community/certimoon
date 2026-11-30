// Use the same rule, induction and inversion theorem convention as common.
// Each source rule is generalized over its arguments, leaving the relation
// variable free for HOL's inductive-definition package.

///|
#callsite(autofill(loc))
fn relation(
  name : String,
  ty : String,
  clauses : Array[String],
  loc~ : SourceLoc,
) -> Unit raise {
  let rules = []
  for clause in clauses {
    let pattern = @common.tm("(\{name} : \{ty}) => (\{clause})")
    let (rel, body) = @kernel.dest_abs(pattern)
    rules.push(
      @bool.list_mk_forall(@kernel.frees(body).filter(v => v != rel), body),
    )
  }
  let (intro, induction, cases) = @ind_defs.new_inductive_definition(
    @bool.list_mk_conj(@list.List(rules)),
  ) catch {
    e =>
      raise Failure("compcert/backend: defining " + name + ": " + e.to_string())
  }
  record(name + "_rules", intro, "relation", loc~)
  record(name + "_induct", induction, "relation", listed=false, loc~)
  record(name + "_cases", cases, "relation", listed=false, loc~)
}

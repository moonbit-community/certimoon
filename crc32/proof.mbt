// Shared proof tactics and syntax come from the core logic.

///|
using @logic {
  def,
  have,
  heap,
  program,
  rty,
  section,
  seq,
  solve,
  subst_vars,
  ths,
  tm,
  w8,
  w32,
}

///|
/// A lemma, its statement parsed now and its tactics built when its proof
/// runs.
#callsite(autofill(loc))
fn lemma(
  name : String,
  stmt : String,
  tactic : () -> @tactics.Tactic raise,
  kind~ : String = "lemma",
  doc~ : String = "",
  loc~ : SourceLoc,
) -> @kernel.Thm raise {
  let goal = tm(stmt)
  @logic.lemma_term(name, goal, tactic(), kind~, doc~, loc~)
}

///|
/// sym_prove with its condition tactics built when the proof runs.
#callsite(autofill(loc))
fn sym_prove(
  name : String,
  stmt : String,
  invs : Array[String],
  vcs : () -> Array[@tactics.Tactic] raise,
  afters~ : Array[String] = [],
  rules~ : Array[String] = @logic.step_rules,
  rws~ : Array[@kernel.Thm] = [],
  kind~ : String = "example",
  doc~ : String = "",
  loc~ : SourceLoc,
) -> @kernel.Thm raise {
  let goal = tm(stmt)
  @logic.sym_prove_term(
    name,
    goal,
    invs,
    vcs(),
    afters~,
    rules~,
    rws~,
    kind~,
    doc~,
    loc~,
  )
}

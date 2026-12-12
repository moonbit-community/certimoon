// Conditional checks of single lemmas, across packages. A session collects
// every declaration of a development in order: definitions run as usual,
// and each lemma's statement is supplied by the kernel's assumption rule
// (`ASSUME`) while its proof is kept unrun. A check then runs one proof
// against those assumed statements, and reports the closed implication
// `⊢ premises ⇒ goal`. Nothing here adds an axiom or a theorem to any
// registry: full replay is still the only way a lemma is proved.
//
// Outside a session every function here behaves exactly like the hol_light
// function it stands for.

///|
priv struct Declaration {
  key : String
  name : String
  goal : @kernel.Term
  // what the session assumes: the goal, closed over its free variables
  premise : @kernel.Term
  th : @kernel.Thm
  kind : String
  loc : String
  proof : (() -> @kernel.Thm raise)?
}

///|
/// The declarations a session collected, in order.
struct Plan {
  declarations : Array[Declaration]
  indices : Map[String, Int]
  by_name : Map[String, Array[Int]]
  premises : Map[@kernel.Term, Int]
  // hypotheses already classified by `Plan::is_assumption`
  assumptions : Map[@kernel.Term, Bool]
  until : String?
}

///|
priv enum Mode {
  Collecting(Plan)
  Checking(Plan, Int)
}

///|
let mode : Ref[Mode?] = Ref::{ val: None }

///|
let sessions : Ref[Int] = Ref::{ val: 0 }

///|
priv suberror Collected {
  Collected
}

///|
/// A successful conditional check.
struct Check {
  name : String
  statement : @kernel.Term
  conditional : @kernel.Thm
  premises : Array[String]
}

///|
/// The checked lemma's name, as `Plan::names` writes it.
pub fn Check::name(self : Check) -> String {
  self.name
}

///|
/// The checked lemma's statement.
pub fn Check::statement(self : Check) -> @kernel.Term {
  self.statement
}

///|
/// The closed implication from the premises the proof used to the
/// statement.
pub fn Check::theorem(self : Check) -> @kernel.Thm {
  self.conditional
}

///|
/// The premises the proof used, as `Plan::names` writes them.
pub fn Check::premises(self : Check) -> Array[String] {
  self.premises.copy()
}

///|
/// Whether a session (collecting or checking) is running.
pub fn active() -> Bool {
  mode.val is Some(_)
}

///|
/// Whether a session is collecting declarations.
pub fn collecting() -> Bool {
  mode.val is Some(Collecting(_))
}

///|
/// Whether a single proof is being checked.
pub fn checking() -> Bool {
  mode.val is Some(Checking(_, _))
}

///|
/// Whether any session has started in this process. Kernel definitions
/// can't be rolled back, so a package that a session loaded with assumed
/// lemmas must refuse full replay afterwards.
pub fn started() -> Bool {
  sessions.val > 0
}

///|
/// Start a full replay: every theory loaded from now on is proved from
/// scratch, none fast-loaded from its `.holi` interface.
pub fn prove_from_scratch() -> Unit {
  @theory.fast_load.val = false
}

///|
/// The end of a full replay: raise if any theory was fast-loaded from its
/// `.holi` interface (`@kernel.trusted_theories()`), whose text the replay
/// would then trust instead of proving.
pub fn require_no_trusted(who : String) -> Unit raise {
  let trusted = @kernel.trusted_theories()
  if !trusted.is_empty() {
    raise Failure(
      who +
      ": full replay fast-loaded theory interfaces: " +
      [for name in trusted => name].join(", "),
    )
  }
}

///|
fn key_of(registry : String, name : String) -> String {
  registry + ":" + name
}

///|
fn show(t : @kernel.Term) -> String {
  @term_syntax.print_term(t) catch {
    _ => @printer.string_of_term(t) catch { _ => "?" }
  }
}

///|
fn Plan::insert(self : Plan, d : Declaration) -> Unit raise {
  if self.indices.contains(d.key) {
    raise Failure("certimoon/decl: declared twice: " + d.key)
  }
  let index = self.declarations.length()
  self.indices[d.key] = index
  match self.by_name.get(d.name) {
    Some(xs) => xs.push(index)
    None => self.by_name[d.name] = [index]
  }
  if d.proof is Some(_) && !self.premises.contains(d.premise) {
    self.premises[d.premise] = index
  }
  self.declarations.push(d)
}

///|
fn Plan::stops_at(self : Plan, d : Declaration) -> Bool {
  self.until == Some(d.key) || self.until == Some(d.name)
}

///|
/// The declaration `name` names: a key `registry:name`, or a bare name
/// that only one registry declares.
fn Plan::resolve(self : Plan, name : String) -> Int? raise {
  if self.indices.get(name) is Some(i) {
    return Some(i)
  }
  match self.by_name.get(name) {
    Some([i]) => Some(i)
    Some(xs) =>
      raise Failure(
        "certimoon/decl: ambiguous name " +
        name +
        ": " +
        xs.map(i => self.declarations[i].key).join(", "),
      )
    None => None
  }
}

///|
/// A declaration's name as `names` writes it: bare when it is unique.
fn Plan::display(self : Plan, i : Int) -> String {
  let d = self.declarations[i]
  match self.by_name.get(d.name) {
    Some([_]) => d.name
    _ => d.key
  }
}

///|
/// Declare the lemma `name` of `registry`: `goal`, proved by `proof`.
///
/// Outside a session this runs `proof` and returns its theorem, which must
/// have no hypotheses and conclude `goal`. While collecting, it returns
/// `ASSUME goal` and keeps `proof` unrun. A proof being checked may not
/// declare lemmas.
#callsite(autofill(loc))
pub fn lemma(
  registry : String,
  name : String,
  goal : @kernel.Term,
  proof : () -> @kernel.Thm raise,
  kind~ : String = "lemma",
  loc~ : SourceLoc,
) -> @kernel.Thm raise {
  match mode.val {
    None => {
      let th = proof()
      if !@kernel.hyp(th).is_empty() ||
        !@basics.aconv(@kernel.concl(th), goal) {
        raise Failure(
          "certimoon/decl: the proof of " +
          key_of(registry, name) +
          " does not prove its statement",
        )
      }
      th
    }
    Some(Checking(_, _)) =>
      raise Failure(
        "certimoon/decl: cannot declare a lemma inside a check: " +
        key_of(registry, name),
      )
    Some(Collecting(plan)) => {
      // A statement with free variables is assumed closed, and specialized
      // back: a hypothesis with free variables would block abstraction
      // over them (ABS) where the proved theorem would not.
      let fvs = @kernel.frees(goal)
      let premise = if fvs.is_empty() {
        goal
      } else {
        @bool.list_mk_forall(fvs, goal)
      }
      let th = if fvs.is_empty() {
        @kernel.assume_rule(goal)
      } else {
        @bool.specl(fvs, @kernel.assume_rule(premise))
      }
      let d : Declaration = {
        key: key_of(registry, name),
        name,
        goal,
        premise,
        th,
        kind,
        loc: loc.to_string(),
        proof: Some(proof),
      }
      plan.insert(d)
      if plan.stops_at(d) {
        raise Collected
      }
      th
    }
  }
}

///|
/// Record a theorem that is not a declared lemma: a definition, or a
/// theorem derived outside a lemma (whose hypotheses, if any, are assumed
/// statements). Returns whether a session took it, in which case the caller
/// must not publish a lemma (`kind` other than "definition", "program",
/// "datatype" or "relation") in its own registry.
#callsite(autofill(loc))
pub fn record(
  registry : String,
  name : String,
  th : @kernel.Thm,
  kind~ : String = "lemma",
  loc~ : SourceLoc,
) -> Bool {
  match mode.val {
    None => false
    Some(Checking(_, _)) => true
    Some(Collecting(plan)) => {
      plan.insert({
        key: key_of(registry, name),
        name,
        goal: @kernel.concl(th),
        premise: @kernel.concl(th),
        th,
        kind,
        loc: loc.to_string(),
        proof: None,
      }) catch {
        e => abort(e.to_string())
      }
      true
    }
  }
}

///|
/// The theorem a session holds for `name` in `registry`: an assumed lemma,
/// a definition, or a derived theorem. None outside a session, and for
/// names the session doesn't know. While checking, a reference to the
/// checked lemma or a later declaration is an error.
pub fn lookup(registry : String, name : String) -> @kernel.Thm? raise {
  match mode.val {
    None => None
    Some(Collecting(plan)) =>
      plan.indices.get(key_of(registry, name)).map(i => plan.declarations[i].th)
    Some(Checking(plan, target)) =>
      match plan.indices.get(key_of(registry, name)) {
        None => None
        Some(i) =>
          if i >= target {
            raise Failure(
              "certimoon/decl: self or forward reference while checking " +
              plan.declarations[target].key +
              ": " +
              key_of(registry, name),
            )
          } else {
            Some(plan.declarations[i].th)
          }
      }
  }
}

///|
/// Start a session: run `builds` in order (each package's build, earliest
/// dependency first), collecting every declaration and running no lemma's
/// proof. With `until`, stop right after that lemma is declared.
pub fn prepare(
  builds : Array[() -> Unit raise],
  until~ : String? = None,
) -> Plan raise {
  if mode.val is Some(_) {
    raise Failure("certimoon/decl: a session is already running")
  }
  let plan : Plan = {
    declarations: [],
    indices: Map([]),
    by_name: Map([]),
    premises: Map([]),
    assumptions: Map([]),
    until,
  }
  sessions.val += 1
  mode.val = Some(Collecting(plan))
  defer {
    mode.val = None
  }
  (fn() raise {
    for build in builds {
      build()
    }
  })() catch {
    Collected => ()
    e => raise e
  }
  if until is Some(name) && plan.resolve(name) is None {
    raise Failure("certimoon/decl: unknown lemma " + name)
  }
  plan
}

///|
/// The lemmas collected, in order (definitions and derived theorems are
/// left out). A name is bare unless two registries declare it.
pub fn Plan::names(self : Plan) -> Array[String] {
  let out = []
  for i, d in self.declarations {
    if d.proof is Some(_) {
      out.push(self.display(i))
    }
  }
  out
}

///|
/// The listing kind of a declaration.
pub fn Plan::kind(self : Plan, name : String) -> String? {
  (self.resolve(name) catch { _ => None }).map(i => self.declarations[i].kind)
}

///|
/// The source location of a declaration.
pub fn Plan::location(self : Plan, name : String) -> String? {
  (self.resolve(name) catch { _ => None }).map(i => self.declarations[i].loc)
}

///|
/// Whether `hyp` is an assumed statement or a type instance of one: a
/// hypothesis whose remaining type variables a match must not instantiate.
fn Plan::is_assumption(self : Plan, hyp : @kernel.Term) -> Bool {
  if self.premises.contains(hyp) {
    return true
  }
  if self.assumptions.get(hyp) is Some(known) {
    return known
  }
  let mut found = false
  for premise, _ in self.premises {
    let inst = Some(@drule.term_match(@list.List([]), premise, hyp)) catch {
      _ => None
    }
    if inst is Some(inst) && inst.0.is_empty() && inst.1.is_empty() {
      found = true
      break
    }
  }
  self.assumptions[hyp] = found
  found
}

///|
/// The earliest lemma before `limit` whose statement `hyp` is an instance
/// of, if any.
fn Plan::premise_index(self : Plan, hyp : @kernel.Term, limit : Int) -> Int? {
  if self.premises.get(hyp) is Some(i) && i < limit {
    return Some(i)
  }
  // Rules may instantiate type variables or rename bound variables: accept
  // an actual instance of an earlier lemma's whole statement.
  for i in 0..<limit {
    let d = self.declarations[i]
    if d.proof is None {
      continue
    }
    let inst = Some(@drule.term_match(@list.List([]), d.premise, hyp)) catch {
      _ => None
    }
    if inst is Some(inst) &&
      (@basics.aconv(@drule.instantiate(inst, d.premise), hyp) catch {
        _ => false
      }) {
      return Some(i)
    }
  }
  None
}

///|
/// Run the proof of lemma `name`, with the statements of the lemmas before
/// it as premises.
pub fn Plan::check(self : Plan, name : String) -> Check raise {
  if mode.val is Some(_) {
    raise Failure("certimoon/decl: a session is already running")
  }
  guard self.resolve(name) is Some(index) else {
    raise Failure("certimoon/decl: unknown lemma " + name)
  }
  let d = self.declarations[index]
  guard d.proof is Some(proof) else {
    raise Failure("certimoon/decl: not a lemma: " + name)
  }
  mode.val = Some(Checking(self, index))
  defer {
    mode.val = None
  }
  let th = proof()
  if !@basics.aconv(@kernel.concl(th), d.goal) {
    raise Failure(
      "certimoon/decl: the proof of " + d.key + " proves another statement",
    )
  }
  let used : Array[String] = []
  for h in @kernel.hyp(th) {
    guard self.premise_index(h, index) is Some(i) else {
      raise Failure(
        "certimoon/decl: a premise of " +
        d.key +
        " is not an earlier lemma: " +
        show(h),
      )
    }
    let premise = self.display(i)
    if !used.contains(premise) {
      used.push(premise)
    }
  }
  {
    name: self.display(index),
    statement: d.goal,
    conditional: @bool.disch_all(th),
    premises: used,
  }
}

///|
/// `prove(goal, tac)`, except that during a session the theorem keeps its
/// hypotheses (assumed statements), which a check then audits.
pub fn prove(goal : @kernel.Term, tac : @tactics.Tactic) -> @kernel.Thm raise {
  if mode.val is None {
    return @tactics.prove(goal, tac)
  }
  let th = @tactics.tac_proof((@list.List([]), goal), tac)
  if @kernel.concl(th) == goal {
    th
  } else {
    @kernel.eq_mp(@equal.alpha_rule(@kernel.concl(th), goal), th)
  }
}

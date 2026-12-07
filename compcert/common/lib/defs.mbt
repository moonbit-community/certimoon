// Plumbing for the port of CompCert's lib/: every definition and lemma is
// recorded under its CompCert name (lowercased, with a module prefix where
// CompCert qualifies it: Int.add is int_add) and read back with `thm`.

///|
let thms : Map[String, @kernel.Thm] = Map([])

///|
/// One entry of the theory listing: what load() defines and proves, in
/// order.
priv struct Entry {
  kind : String
  name : String
  text : String
}

///|
let entries : Array[Entry] = []

///|
/// Whether load() is running: the theorems it records are the listing.
let in_load : Ref[Bool] = Ref::{ val: false }

///|
/// A definition or lemma of the port, by name.
pub fn thm(name : String) -> @kernel.Thm {
  load()
  // in a check session, the session's theorems (assumed lemmas) come first
  let session = @decl.lookup("compcert/lib", name) catch {
    e => abort(e.to_string())
  }
  if session is Some(th) {
    return th
  }
  match thms.get(name) {
    Some(th) => th
    None => abort("compcert/lib: no theorem " + name)
  }
}

///|
/// The names `thm` knows, in no particular order.
pub fn names() -> Array[String] {
  load()
  thms.keys().collect()
}

///|
fn record(
  name : String,
  th : @kernel.Thm,
  kind~ : String = "lemma",
  listed~ : Bool = true,
) -> Unit {
  if @decl.record("compcert/lib", name, th, kind~) &&
    (@decl.checking() || kind == "lemma") {
    // a session keeps lemmas (assumed or derived from assumptions) to
    // itself; definitions go to the registry as well
    return
  }
  if thms.contains(name) {
    abort("compcert/lib: " + name + " recorded twice")
  }
  thms[name] = th
  if in_load.val && listed {
    entries.push({ kind, name, text: show(@kernel.concl(th)) })
  }
}

///|
/// The term `s`, in hol_light's term syntax.
pub fn tm(s : String) -> @kernel.Term raise {
  @term_syntax.parse_term(s)
}

///|
/// `t` in the term syntax (or HOL Light's syntax, if the term syntax
/// cannot print it).
pub fn show(t : @kernel.Term) -> String {
  @term_syntax.print_term(t) catch {
    _ => @printer.string_of_term(t) catch { _ => "?" }
  }
}

///|
/// A definition by equations (`define`), recorded as `name`.
fn def(name : String, s : String) -> @kernel.Thm raise {
  let th = @define.define_(tm(s)) catch {
    e => raise Failure("compcert/lib: defining " + name + ": " + e.to_string())
  }
  record(name, th, kind="definition")
  th
}

///|
/// An uninterpreted constant `name` of type `t` (in the term syntax),
/// declared with new_constant: it adds no axiom.
fn constant(name : String, t : String) -> Unit raise {
  @kernel.new_constant(name, @term_syntax.parse_type(t)) catch {
    e => raise Failure("compcert/lib: declaring " + name + ": " + e.to_string())
  }
  if in_load.val {
    entries.push({ kind: "constant", name, text: name + " : " + t })
  }
}

///|
/// Debugging: when set, `lemma` prints each lemma's name before proving it.
pub let trace_lemmas : Ref[Bool] = Ref::{ val: false }

///|
/// A lemma proved by `tac`, recorded as `name`.
fn lemma(name : String, stmt : String, tac : @tactics.Tactic) -> @kernel.Thm raise {
  let goal = tm(stmt) catch {
    e => raise Failure("compcert/lib: stating " + name + ": " + e.to_string())
  }
  // the proof runs now, or (in a check session) only when it is checked
  @decl.lemma("compcert/lib", name, goal, () => {
    if trace_lemmas.val {
      println("proving " + name)
    }
    let th = @decl.prove(goal, tac) catch {
      e => raise Failure("compcert/lib: proving " + name + ": " + e.to_string())
    }
    record(name, th)
    th
  })
}

///|
/// The datatypes the enums `spec` define (as `define_type` takes them),
/// recorded as `name_induct` and `name_recursion`.
fn datatype(name : String, spec : String) -> (@kernel.Thm, @kernel.Thm) raise {
  let (induct, recursion) = @ind_types.define_type(spec) catch {
    e => raise Failure("compcert/lib: datatype " + name + ": " + e.to_string())
  }
  record(name + "_induct", induct, kind="datatype")
  record(name + "_recursion", recursion, listed=false)
  (induct, recursion)
}

///|
/// An inductive relation: `rels` (name, type in the term syntax), one rule
/// per string, recorded as `name_rules`, `name_induct` and `name_cases`.
/// As in Coq, each rule is quantified over its own free variables. A
/// rule's premises are a conjunction (`p && q → r`), as HOL requires.
fn inductive(
  name : String,
  rels : Array[(String, String)],
  rules : Array[String],
) -> (@kernel.Thm, @kernel.Thm, @kernel.Thm) raise {
  let binders = rels.map(r => "(\{r.0} : \{r.1}) => ").join("")
  let clauses = []
  for i, r in rules {
    let parsed = tm(binders + "(" + r + ")") catch {
      e =>
        raise Failure(
          "compcert/lib: " + name + " rule " + i.to_string() + ": " + e.to_string(),
        )
    }
    let (relvars, body) = @basics.strip_abs(parsed)
    let fvs = @kernel.frees(body).filter(v => !relvars.iter().any(w => w == v))
    clauses.push(@bool.list_mk_forall(fvs, body))
  }
  let spec = @bool.list_mk_conj(@list.List(clauses))
  let (rules, induct, cases) = @ind_defs.new_inductive_definition(spec) catch {
    e => raise Failure("compcert/lib: defining " + name + ": " + e.to_string())
  }
  record(name + "_rules", rules, kind="relation")
  record(name + "_induct", induct, listed=false)
  record(name + "_cases", cases, listed=false)
  (rules, induct, cases)
}

///|
/// The theory listing: what load() defines and proves, in order, one entry
/// per line.
pub fn listing() -> String {
  load()
  let buf = StringBuilder()
  for e in entries {
    buf.write_string(e.kind + " " + e.name + ": " + e.text + "\n")
  }
  buf.to_string()
}

// Tactic shorthands.

///|
fn seq(tacs : Array[@tactics.Tactic]) -> @tactics.Tactic {
  @tactics.every(@list.List(tacs))
}

///|
fn ths(xs : Array[@kernel.Thm]) -> @list.List[@kernel.Thm] {
  @list.List(xs)
}

///|
fn rw(xs : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @decl.rewrite_tac(ths(xs))
}

///|
fn asm_rw(xs : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @decl.asm_rewrite_tac(ths(xs))
}

///|
fn asm_simp(xs : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @decl.asm_simp_tac(ths(xs))
}

///|
fn meson(xs : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @decl.asm_meson_tac(ths(xs))
}

///|
fn strip() -> @tactics.Tactic {
  @tactics.repeat_tac(@tactics.strip_tac)
}

///|
/// Linear arithmetic over num (and int, through num's embedding).
fn arith() -> @tactics.Tactic {
  @int.arith_tac
}

///|
/// Linear arithmetic over int.
fn int_arith() -> @tactics.Tactic {
  @int.int_arith_tac
}

///|
/// The linear arithmetic fact `s` over num.
fn arith_rule(s : String) -> @kernel.Thm raise {
  @int.arith_rule(tm(s))
}

///|
/// The linear arithmetic fact `s` over int.
fn int_arith_rule(s : String) -> @kernel.Thm raise {
  @int.int_arith(tm(s))
}

///|
/// Induction with the induction theorem `th` of a datatype or relation.
fn induct(th : @kernel.Thm) -> @tactics.Tactic raise {
  seq([@decl.match_mp_tac(th), strip()])
}

///|
/// Debugging: prints the goal (and its assumptions) and leaves it.
pub fn show_goal(label : String) -> @tactics.Tactic {
  g => {
    println(label + ": " + show(g.1))
    for a in g.0 {
      println("    assume " + show(@kernel.concl(a.1)))
    }
    @tactics.all_tac(g)
  }
}

///|
/// Linear arithmetic over int, with the assumptions (which it consumes).
fn asm_int_arith() -> @tactics.Tactic {
  seq([@tactics.repeat_tac(@tactics.first_x_assum(th => @tactics.mp_tac(th))), int_arith()])
}

///|
/// Proves `stmt` with `tac` and adds it to the assumptions.
fn have(stmt : String, tac : @tactics.Tactic) -> @tactics.Tactic raise {
  @tactics.thenl(
    @tactics.subgoal_then(tm(stmt), th => @tactics.assume_tac(th)),
    @list.List([tac, @tactics.all_tac]),
  )
}

///|
/// The int variable `v`, nonnegative by the assumptions, written as
/// int_of_num(num_of_int(v)) everywhere (in the goal and the assumptions).
fn nonneg(v : String) -> @tactics.Tactic raise {
  @tactics.thenl(
    @tactics.subgoal_then(tm("int_of_num(0) <= (" + v + " : Int)"), th => @tactics.mp_tac(
      @decl.match_mp(@int.thm("INT_OF_NUM_OF_INT"))(th),
    )),
    @list.List([
      asm_int_arith(),
      @tactics.disch_then(th => @tactics.subst_all_tac(@equal.sym(th))),
    ]),
  )
}

///|
/// Proves the goal (without its assumptions) with the decision procedure
/// `rule`, such as @int.integer_rule or @int.int_ring.
fn by_rule(rule : (@kernel.Term) -> @kernel.Thm raise) -> @tactics.Tactic {
  g => @tactics.accept_tac(rule(g.1))(g)
}

///|
/// Substitutes away the assumptions `v == t` and `t == v` with v a
/// variable not free in t, repeatedly.
fn subst_vars() -> @tactics.Tactic {
  let one = @tactics.first_x_assum(th => {
    let (l, r) = @kernel.dest_eq(@kernel.concl(th))
    if @kernel.is_var(l) && !@basics.free_in(l, r) {
      @tactics.subst_all_tac(th)
    } else if @kernel.is_var(r) && !@basics.free_in(r, l) {
      @tactics.subst_all_tac(@equal.sym(th))
    } else {
      raise Failure("subst_vars: not a variable equation")
    }
  })
  @tactics.repeat_tac(one)
}

///|
/// For a goal `∃ v, f(..) == SOME(v) && ...`: the witness w of an
/// assumption `f(..) == SOME(w)` with the same left-hand side.
fn witness_from_assum() -> @tactics.Tactic {
  g => {
    let (_, body) = @basics.dest_exists(g.1)
    let first = if @basics.is_conj(body) { @basics.dest_conj(body).0 } else { body }
    let (lhs, _) = @kernel.dest_eq(first)
    for a in g.0 {
      let c = @kernel.concl(a.1)
      let (l, r) = @kernel.dest_eq(c) catch { _ => continue }
      if @basics.aconv(l, lhs) {
        let w = @kernel.rand(r) catch { _ => continue }
        return @tactics.exists_tac(w)(g)
      }
    }
    raise Failure("witness_from_assum: no witness")
  }
}

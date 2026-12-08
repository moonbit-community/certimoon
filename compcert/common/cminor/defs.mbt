// The Cminor theory uses common's declaration and check-session protocol.
// The listing contains the declarations made in this package.

///|
let thms : Map[String, @kernel.Thm] = Map([])

///|
let entries : Array[(String, String, @kernel.Thm)] = []

///|
#callsite(autofill(loc))
fn record(name : String, th : @kernel.Thm, kind : String, listed? : Bool = true, loc~ : SourceLoc) -> Unit {
  if @decl.record("compcert/cminor", name, th, kind~, loc~) &&
    (@decl.checking() || kind == "lemma") {
    return
  }
  if thms.contains(name) {
    abort("compcert/cminor: duplicate declaration " + name)
  }
  thms[name] = th
  if listed {
    entries.push((kind, name, th))
  }
}

///|
pub fn thm(name : String) -> @kernel.Thm {
  load()
  let session = @decl.lookup("compcert/cminor", name) catch {
    e => abort(e.to_string())
  }
  if session is Some(th) {
    return th
  }
  match thms.get(name) {
    Some(th) => th
    None => @common.thm(name)
  }
}

///|
#callsite(autofill(loc))
fn def(name : String, statement : String, loc~ : SourceLoc) -> Unit raise {
  let th = @define.define_(tm(statement)) catch {
    e => raise Failure("compcert/cminor: defining " + name + ": " + e.to_string())
  }
  record(name, th, "definition", loc~)
}

///|
#callsite(autofill(loc))
fn lemma(name : String, statement : String, tac : @tactics.Tactic, loc~ : SourceLoc) -> Unit raise {
  let goal = tm(statement) catch {
    e => raise Failure("compcert/cminor: stating " + name + ": " + e.to_string())
  }
  let _ = @decl.lemma("compcert/cminor", name, goal, () => {
    let th = @decl.prove(goal, tac) catch {
      e => raise Failure("compcert/cminor: proving " + name + ": " + e.to_string())
    }
    record(name, th, "lemma", loc~)
    th
  }, loc~)
}

///|
pub fn listing() -> String {
  load()
  let buf = StringBuilder()
  for entry in entries {
    let (kind, name, th) = entry
    buf.write_string(kind + " " + name + ": " + @common.show(@kernel.concl(th)) + "\n")
  }
  buf.to_string()
}

///|
fn seq(tactics : Array[@tactics.Tactic]) -> @tactics.Tactic {
  @tactics.every(@list.List(tactics))
}

///|
fn rw(rules : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @decl.rewrite_tac(@list.List(rules))
}

///|
fn subst_vars() -> @tactics.Tactic {
  @tactics.repeat_tac(
    @tactics.first_x_assum(h => {
      let (l, r) = @kernel.dest_eq(@kernel.concl(h))
      if @kernel.is_var(l) && !@basics.free_in(l, r) {
        @tactics.subst_all_tac(h)
      } else if @kernel.is_var(r) && !@basics.free_in(r, l) {
        @tactics.subst_all_tac(@equal.sym(h))
      } else {
        raise Failure("not a variable equation")
      }
    }),
  )
}

///|
fn tm(s : String) -> @kernel.Term raise {
  @common.tm(s)
}

///|
fn type_alias(name : String, expansion : String) -> Unit raise {
  @preterm.new_type_abbrev(name, @term_syntax.parse_type(expansion))
}

///|
#callsite(autofill(loc))
fn datatype(name : String, spec : String, loc~ : SourceLoc) -> Unit raise {
  let (induct, recursion) = @ind_types.define_type(spec) catch {
    e => raise Failure("compcert/cminor: datatype " + name + ": " + e.to_string())
  }
  record(name + "_induct", induct, "datatype", loc~)
  record(name + "_recursion", recursion, "datatype", listed=false, loc~)
}

///|
#callsite(autofill(loc))
fn relation(name : String, ty : String, clauses : Array[String], loc~ : SourceLoc) -> Unit raise {
  let spec = clauses.map(clause => {
    let (rel, body) = @kernel.dest_abs(tm("(\{name} : \{ty}) => (\{clause})"))
    @bool.list_mk_forall(@kernel.frees(body).filter(v => v != rel), body)
  })
  let (rules, induct, cases) = @ind_defs.new_inductive_definition(
    @bool.list_mk_conj(@list.List(spec)),
  ) catch {
    e => raise Failure("compcert/cminor: defining " + name + ": " + e.to_string())
  }
  record(name + "_rules", rules, "relation", loc~)
  record(name + "_induct", induct, "relation", listed=false, loc~)
  record(name + "_cases", cases, "relation", listed=false, loc~)
}

// The C front-end theory uses Cminor's declaration and check-session protocol.
// The listing contains the declarations made in this package.

///|
let thms : Map[String, @kernel.Thm] = Map([])

///|
let entries : Array[(String, String, @kernel.Thm)] = []

///|
#callsite(autofill(loc))
fn record(name : String, th : @kernel.Thm, kind : String, listed? : Bool = true, loc~ : SourceLoc) -> Unit {
  if @decl.record("compcert/cfrontend", name, th, kind~, loc~) &&
    (@decl.checking() || kind == "lemma") {
    return
  }
  if thms.contains(name) {
    abort("compcert/cfrontend: duplicate declaration " + name)
  }
  thms[name] = th
  if listed {
    entries.push((kind, name, th))
  }
}

///|
pub fn thm(name : String) -> @kernel.Thm {
  load()
  let session = @decl.lookup("compcert/cfrontend", name) catch {
    e => abort(e.to_string())
  }
  if session is Some(th) {
    return th
  }
  match thms.get(name) {
    Some(th) => th
    None => @cminor.thm(name)
  }
}

///|
#callsite(autofill(loc))
fn def(name : String, statement : String, loc~ : SourceLoc) -> Unit raise {
  let th = @define.define_(tm(statement)) catch {
    e => raise Failure("compcert/cfrontend: defining " + name + ": " + e.to_string())
  }
  record(name, th, "definition", loc~)
}

///|
#callsite(autofill(loc))
fn lemma(name : String, statement : String, tac : @tactics.Tactic, loc~ : SourceLoc) -> Unit raise {
  let goal = tm(statement) catch {
    e => raise Failure("compcert/cfrontend: stating " + name + ": " + e.to_string())
  }
  let _ = @decl.lemma("compcert/cfrontend", name, goal, () => {
    let th = @decl.prove(goal, tac) catch {
      e => raise Failure("compcert/cfrontend: proving " + name + ": " + e.to_string())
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
    e => raise Failure("compcert/cfrontend: datatype " + name + ": " + e.to_string())
  }
  record(name + "_induct", induct, "datatype", loc~)
  record(name + "_recursion", recursion, "datatype", listed=false, loc~)
}

///|
#callsite(autofill(loc))
fn rec_def(
  name : String,
  recursion : @kernel.Thm,
  statement : String,
  loc~ : SourceLoc,
) -> Unit raise {
  let th = @recursion.new_recursive_definition(recursion)(tm(statement)) catch {
    e => raise Failure("compcert/cfrontend: defining " + name + ": " + e.to_string())
  }
  record(name, th, "definition", loc~)
}

///|
fn asm_rw(rules : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @decl.asm_rewrite_tac(@list.List(rules))
}

///|
fn asm_simp(rules : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @decl.asm_simp_tac(@list.List(rules))
}

///|
fn meson(rules : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @decl.asm_meson_tac(@list.List(rules))
}

///|
fn strip() -> @tactics.Tactic {
  @tactics.repeat_tac(@tactics.strip_tac)
}

///|
fn cases_on(term : String, datatype_name : String) -> @tactics.Tactic raise {
  @tactics.struct_cases_tac(@bool.ispec(tm(term), @ind_types.cases(datatype_name)))
}

///|
fn have(statement : String, tactic : @tactics.Tactic) -> @tactics.Tactic raise {
  @tactics.thenl(
    @tactics.subgoal_then(tm(statement), th => @tactics.assume_tac(th)),
    @list.List([tactic, @tactics.all_tac]),
  )
}

///|
fn specialize(th : @kernel.Thm, args : Array[String]) -> @kernel.Thm raise {
  @bool.specl(@list.List(args.map(s => tm(s))), th)
}

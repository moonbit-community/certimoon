// The Cminor theory uses common's declaration protocol.
// The listing contains the declarations made in this package.

///|
let port : @holi.Theory = @holi.Theory::new("CompCert/cminor")

///|
fn record(name : String, th : @kernel.Thm, kind : String, listed? : Bool = true) -> Unit {
  port.store.set(name, th)
  if listed {
    port.list_entry(kind, name)
  }
}

///|
pub fn thm(name : String) -> @kernel.Thm {
  load()
  match port.store.get_opt(name) {
    Some(th) => th
    None => @common.thm(name)
  }
}

///|
fn def(name : String, statement : String) -> Unit raise {
  let th = @define.define_(tm(statement)) catch {
    e => raise Failure("compcert/cminor: defining " + name + ": " + e.to_string())
  }
  record(name, th, "definition")
}

///|
fn lemma(name : String, statement : String, tac : @tactics.Tactic) -> Unit raise {
  let goal = tm(statement) catch {
    e => raise Failure("compcert/cminor: stating " + name + ": " + e.to_string())
  }
  let th = @tactics.prove(goal, tac) catch {
    e => raise Failure("compcert/cminor: proving " + name + ": " + e.to_string())
  }
  record(name, th, "lemma")
}

///|
pub fn listing() -> String {
  load()
  port.listing(@common.show)
}

///|
fn seq(tactics : Array[@tactics.Tactic]) -> @tactics.Tactic {
  @tactics.every(@list.List(tactics))
}

///|
fn rw(rules : Array[@kernel.Thm]) -> @tactics.Tactic raise {
  @simp.rewrite_tac(@list.List(rules))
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
fn datatype(name : String, spec : String) -> Unit raise {
  let (induct, recursion) = @ind_types.define_type(spec) catch {
    e => raise Failure("compcert/cminor: datatype " + name + ": " + e.to_string())
  }
  record(name + "_induct", induct, "datatype")
  record(name + "_recursion", recursion, "datatype", listed=false)
}

///|
fn relation(name : String, ty : String, clauses : Array[String]) -> Unit raise {
  let spec = clauses.map(clause => {
    let (rel, body) = @kernel.dest_abs(tm("(\{name} : \{ty}) => (\{clause})"))
    @bool.list_mk_forall(@kernel.frees(body).filter(v => v != rel), body)
  })
  let (rules, induct, cases) = @ind_defs.new_inductive_definition(
    @bool.list_mk_conj(@list.List(spec)),
  ) catch {
    e => raise Failure("compcert/cminor: defining " + name + ": " + e.to_string())
  }
  record(name + "_rules", rules, "relation")
  record(name + "_induct", induct, "relation", listed=false)
  record(name + "_cases", cases, "relation", listed=false)
}

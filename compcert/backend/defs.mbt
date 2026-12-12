// The backend theory uses the same declaration/check-session protocol as
// common. The listing is limited to declarations made in this module.

///|
let port : @holi.Theory = @holi.Theory::new("CompCert/backend")

///|
#callsite(autofill(loc))
fn record(name : String, th : @kernel.Thm, kind : String, listed? : Bool = true, loc~ : SourceLoc) -> Unit {
  if @decl.record("compcert/backend", name, th, kind~, loc~) &&
    (@decl.checking() || kind == "lemma") {
    return
  }
  port.store.set(name, th)
  if listed {
    port.list_entry(kind, name)
  }
}

///|
pub fn thm(name : String) -> @kernel.Thm {
  load()
  let session = @decl.lookup("compcert/backend", name) catch {
    e => abort(e.to_string())
  }
  if session is Some(th) {
    return th
  }
  match port.store.get_opt(name) {
    Some(th) => th
    None => @cfrontend.thm(name)
  }
}

///|
#callsite(autofill(loc))
fn def(name : String, statement : String, loc~ : SourceLoc) -> Unit raise {
  let th = @define.define_(@common.tm(statement)) catch {
    e => raise Failure("compcert/backend: defining " + name + ": " + e.to_string())
  }
  record(name, th, "definition", loc~)
}

///|
#callsite(autofill(loc))
fn lemma(name : String, statement : String, tac : @tactics.Tactic, loc~ : SourceLoc) -> Unit raise {
  let goal = @common.tm(statement)
  let _ = @decl.lemma("compcert/backend", name, goal, () => {
    let th = @decl.prove(goal, tac) catch {
      e => raise Failure("compcert/backend: proving " + name + ": " + e.to_string())
    }
    record(name, th, "lemma", loc~)
    th
  }, loc~)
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
#callsite(autofill(loc))
fn rec_def(name : String, recursion : @kernel.Thm, statement : String, loc~ : SourceLoc) -> Unit raise {
  let equations = @recursion.new_recursive_definition(recursion)(@common.tm(statement)) catch {
    e => raise Failure("compcert/backend: defining " + name + ": " + e.to_string())
  }
  record(name, equations, "definition", loc~)
}

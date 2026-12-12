// The backend theory uses the same declaration protocol as common.

///|
let port : @holi.Theory = @holi.Theory::new("CompCert/backend")

///|
fn record(name : String, th : @kernel.Thm, kind : String) -> Unit {
  ignore(kind)
  port.store.set(name, th)
}

///|
pub fn thm(name : String) -> @kernel.Thm {
  load()
  match port.store.get_opt(name) {
    Some(th) => th
    None => @cfrontend.thm(name)
  }
}

///|
fn def(name : String, statement : String) -> Unit raise {
  let th = @define.define_(@common.tm(statement)) catch {
    e => raise Failure("compcert/backend: defining " + name + ": " + e.to_string())
  }
  record(name, th, "definition")
}

///|
fn lemma(name : String, statement : String, tac : @tactics.Tactic) -> Unit raise {
  let goal = @common.tm(statement)
  let th = @tactics.prove(goal, tac) catch {
    e => raise Failure("compcert/backend: proving " + name + ": " + e.to_string())
  }
  record(name, th, "lemma")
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
fn rec_def(name : String, recursion : @kernel.Thm, statement : String) -> Unit raise {
  let equations = @recursion.new_recursive_definition(recursion)(@common.tm(statement)) catch {
    e => raise Failure("compcert/backend: defining " + name + ": " + e.to_string())
  }
  record(name, equations, "definition")
}

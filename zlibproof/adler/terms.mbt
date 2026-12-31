// Common variables and term shapes for the generated Adler equations.

///|
fn num_var(name : String) -> Term raise {
  @kernel.mk_var(name, elab_type(qty("Num")))
}

///|
fn word_var(name : String) -> Term raise {
  @kernel.mk_var(name, elab_type(qty("Word[32]")))
}

///|
fn vec_var(name : String) -> Term raise {
  @kernel.mk_var(name, elab_type(qty("V128")))
}

///|
fn output() -> Term raise {
  @kernel.mk_var("out", elab_type(qty("List[Word[8]]")))
}

///|
fn all(vars : Array[Term], body : Term) -> Term raise {
  @bool.list_mk_forall(@list.List(vars), body)
}

///|
fn conjs(parts : Array[Term]) -> Term raise {
  @bool.list_mk_conj(@list.List(parts))
}

///|
fn add(x : Term, y : Term) -> Term raise {
  app("+", [x, y])
}

///|
fn mul(x : Term, y : Term) -> Term raise {
  app("*", [x, y])
}

///|
fn lt(x : Term, y : Term) -> Term raise {
  app("<", [x, y])
}

///|
fn fits32(x : Term) -> Term raise {
  lt(x, @nums.mk_small_numeral(4294967296L))
}

///|
/// Match the left association of a sequence of infix additions.
fn sum(xs : Array[Term]) -> Term raise {
  xs[1:].fold(init=xs[0], add)
}

///|
/// Infer the fresh head's curried type from the parameters and body.
#callsite(autofill(loc))
fn define_body(
  name : String,
  args : Array[Term],
  rhs : Term,
  loc~ : SourceLoc,
) -> Unit raise {
  let ty = args.rev_fold(init=@kernel.type_of(rhs), (t, v) => {
    @basics.mk_fun_ty(@kernel.type_of(v), t)
  })
  let lhs = @basics.list_mk_comb(@kernel.mk_var(name, ty), @list.List(args))
  def_term(name, mk_eq(lhs, rhs), loc~)
}

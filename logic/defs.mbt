// Shared plumbing for the program logic: every definition and lemma is
// recorded under a name, read back with `thm` (as in package wasm).

///|
let logic_store : @theory.Store = @theory.store("WasmLogic")

///|
let active_store : Ref[@theory.Store] = Ref::{ val: logic_store }

///|
let interface_matches : Ref[Bool?] = Ref::{ val: None }

///|
let thms : Map[String, @kernel.Thm] = Map([])

///|
/// A definition or lemma of the logic, by name.
pub fn thm(name : String) -> @kernel.Thm {
  load()
  match thms.get(name) {
    Some(th) => th
    None => abort("certimoon/logic: no theorem " + name)
  }
}

///|
/// The names `thm` knows, in no particular order.
pub fn names() -> Array[String] {
  load()
  thms.keys().collect()
}

///|
/// Records `th` as `name`, for `thm` (a name can be recorded once). The
/// theorems load() records are the theory listing (kind: "lemma",
/// "definition", "program" (a definition of code, `program`), "example", a triple of a verified program, or "theorem",
/// a closed theorem: about the program's runs, with no assertion or
/// triple); others are not listed.
#callsite(autofill(loc))
pub fn record(
  name : String,
  th : @kernel.Thm,
  kind~ : String = "lemma",
  doc~ : String = "",
  loc~ : SourceLoc,
) -> Unit {
  if thms.contains(name) {
    abort("certimoon/logic: " + name + " recorded twice")
  }
  thms[name] = th
  // what load() proves is the theory listing; a user's theorems are not
  if in_load.val {
    active_store.val.set(name, th)
    let defines = @wasm.defined_constants(kind, th)
    entries.push({ kind, name, th: Some(th), text: "", defines, loc: loc.to_string(), doc, })
  }
}

///|
/// The term `s`, in hol_light's term syntax (as the theory listing prints
/// terms).
pub fn tm(s : String) -> @kernel.Term raise {
  @term_syntax.parse_term(s)
}

///|
/// A definition by equations, recorded as `name`.
/// Optional `groups` splits curried applications for review rendering (checked
/// against the kernel term); optional `doc` attaches prose commentary.
#callsite(autofill(loc))
pub fn def(
  name : String,
  s : String,
  groups~ : Array[Int32] = [],
  doc~ : String = "",
  loc~ : SourceLoc,
) -> Unit raise {
  let th = define_equation(tm(s)) catch {
    e =>
      raise Failure("certimoon/logic: defining " + name + ": " + e.to_string())
  }
  if in_load.val && !groups.is_empty() {
    register_curry(name, th, groups)
  }
  record(name, th, kind="definition", doc~, loc~)
}

///|
/// The programs' definitions (`program`), for unfolding their names.
let programs : Array[@kernel.Thm] = []

///|
/// A program: the constant `name` defined as `code`, a list of basic
/// instructions (`List[B_e]`), recorded as `name` and listed in
/// WebAssembly's text format. Code with free variables (a constant `x` to
/// store, say) takes them as `params`, each with its type (`"(x : W)"`),
/// and defines `name(x, ...)`. Returns `name` (or `name(x, ...)`), so that
/// statements name the code; `sym_prove` and `call_free_tac` unfold it
/// (`program_defs`).
#callsite(autofill(loc))
pub fn program(
  name : String,
  code : String,
  params~ : Array[String] = [],
  doc~ : String = "",
  loc~ : SourceLoc,
) -> String raise {
  let lhs = if params.is_empty() {
    name
  } else {
    name + "(" + params.join(", ") + ")"
  }
  // Instruction lists are nonrecursive HOL definitions, even when their
  // Wasm instructions call a function recursively. Avoid the general
  // recursive-function processor and its deep rewrite net for long code.
  let th = @drule.new_definition(tm(lhs + " == (" + code + " : List[B_e])")) catch {
    e =>
      raise Failure("certimoon/logic: defining " + name + ": " + e.to_string())
  }
  programs.push(th)
  record(name, th, kind="program", doc~, loc~)
  lhs
}

///|
/// The definition of the program `code` names (`name` or `name(x, ...)`),
/// if it names one.
fn program_def(code : @kernel.Term) -> @kernel.Thm? raise {
  let head = @basics.strip_comb(code).0
  guard @kernel.is_const(head) else { return None }
  for d in programs {
    let lhs = @kernel.dest_eq(@basics.strip_forall(@kernel.concl(d)).1).0
    if @basics.aconv(@basics.strip_comb(lhs).0, head) {
      return Some(d)
    }
  }
  None
}

///|
/// The definitions of the programs made so far (`program`).
pub fn program_defs() -> Array[@kernel.Thm] {
  programs.copy()
}

///|
/// Debugging: when set, `lemma` names each lemma and prints the goals its
/// tactic leaves, and `show_goal` prints. See PLAN.md, "Debugging a proof".
let trace : Ref[Bool] = Ref::{ val: false, }

///|
/// Turns tracing on or off (see `trace`): for debugging a proof.
pub fn set_trace(on : Bool) -> Unit {
  trace.val = on
}

///|
/// A lemma proved by `tac`, recorded as `name`.
#callsite(autofill(loc))
pub fn lemma(
  name : String,
  stmt : String,
  tac : @tactics.Tactic,
  kind~ : String = "lemma",
  doc~ : String = "",
  loc~ : SourceLoc,
) -> @kernel.Thm raise {
  lemma_term(name, tm(stmt), tac, kind~, doc~, loc~)
}

///|
/// A lemma with an already parsed statement, preserving its inferred type
/// variables.
#callsite(autofill(loc))
pub fn lemma_term(
  name : String,
  goal : @kernel.Term,
  tac : @tactics.Tactic,
  kind~ : String = "lemma",
  doc~ : String = "",
  loc~ : SourceLoc,
) -> @kernel.Thm raise {
  let tac = if trace.val {
    println("proving " + name)
    @tactics.then_tac(tac, show_goal("left over"))
  } else {
    tac
  }
  let th = @tactics.prove(goal, tac) catch {
    e =>
      raise Failure("certimoon/logic: proving " + name + ": " + e.to_string())
  }
  record(name, th, kind~, doc~, loc~)
  th
}

///|
/// The theorem `proof` makes, which must be `goal` with no hypotheses: for
/// a lemma whose proof is not a single tactic (it records the theorem
/// itself, as `lemma_term` and `sym_prove_term` do).
pub fn lemma_by(
  name : String,
  goal : @kernel.Term,
  proof : () -> @kernel.Thm raise,
) -> @kernel.Thm raise {
  let th = proof()
  if !@kernel.hyp(th).is_empty() ||
    !@basics.aconv(@kernel.concl(th), goal) {
    raise Failure(
      "certimoon/logic: the proof of " + name + " does not prove its statement",
    )
  }
  th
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
/// The tactics in order, each on every goal the one before leaves.
pub fn seq(tacs : Array[@tactics.Tactic]) -> @tactics.Tactic {
  @tactics.every(@list.List(tacs))
}

///|
/// A list of theorems, for the rewriting and MESON tactics.
pub fn ths(xs : Array[@kernel.Thm]) -> @list.List[@kernel.Thm] {
  @list.List(xs)
}

///|
/// The type of bytes, as the term syntax writes it (as in package wasm).
pub let w8 : String = "Word[8]"

///|
/// The type of 32-bit words, as the term syntax writes it.
pub let w32 : String = "Word[32]"

///|
/// The type of 64-bit words, as the term syntax writes it.
pub let w64 : String = "Word[64]"

///|
/// A heap: what each address holds, NONE outside it.
pub let heap : String = "(Num) -> Option[\{w8}]"

///|
/// A heap assertion.
pub let hprop : String = "(\{heap}) -> Bool"

///|
/// WasmCert's memories: a limit and the bytes.
let mem_ty : String = "(Limit_t, List[\{w8}])"

///|
/// Define by primitive recursion only. Keep the original equations for
/// rewriting and the review listing, including constructor case splits.
#callsite(autofill(loc))
pub fn prim_q(
  name : String,
  eqs : @quote.Quote,
  on~ : String = "num",
  doc~ : String = "",
  loc~ : SourceLoc,
) -> Unit raise {
  let recursion = match on {
    "num" => @nums.thm("num_RECURSION")
    "list" => @ind_types.thm("list_RECURSION")
    "option" => @ind_types.thm("option_RECURSION")
    _ => thm(on + "_recursion")
  }
  prim_term(name, recursion, @quote.elab_def_eq(name, eqs), doc~, loc~)
}

///|
/// The lifter closes each constructor clause independently. Give the
/// recursion rule the same open equations as the quoted specifications.
#callsite(autofill(loc))
pub fn prim_term(
  name : String,
  recursion : @kernel.Thm,
  eqs : @kernel.Term,
  doc~ : String = "",
  loc~ : SourceLoc,
) -> Unit raise {
  let clauses = @basics.conjuncts(eqs).map(c => @basics.strip_forall(c).1)
  let th = @recursion.new_recursive_definition(recursion)(
    @bool.list_mk_conj(clauses),
  ) catch {
    e => raise Failure("defining " + name + ": " + e.to_string())
  }
  record(name, th, kind="definition", doc~, loc~)
}

///|
/// Keep the free-parameter form used by downstream rewrites. HOL's
/// new_definition universally closes the parameters of a direct equation.
#callsite(autofill(loc))
pub fn def_term(
  name : String,
  eq : @kernel.Term,
  doc~ : String = "",
  loc~ : SourceLoc,
) -> Unit raise {
  let th = direct_definition(eq)
  record(name, th, kind="definition", doc~, loc~)
}

///|
#callsite(autofill(loc))
pub fn def_q(
  name : String,
  eq : @quote.Quote,
  doc~ : String = "",
  loc~ : SourceLoc,
) -> Unit raise {
  def_term(name, @quote.elab_def_eq(name, eq), doc~, loc~)
}

///|
#callsite(autofill(loc))
pub fn lemma_q(
  name : String,
  stmt : @quote.Quote,
  tac : @tactics.Tactic,
  kind~ : String = "lemma",
  params~ : Array[@kernel.Term] = [],
  doc~ : String = "",
  loc~ : SourceLoc,
) -> @kernel.Thm raise {
  let goal = @quote.elab_term(stmt, ctx=params, expected_ty=@kernel.bool_ty)
  lemma_term(name, goal, tac, kind~, doc~, loc~)
}

///|
/// Define a program directly from a typed instruction list. As for program,
/// return the constant applied to its parameters, ready for use in triples.
#callsite(autofill(loc))
pub fn program_term(
  name : String,
  code : @kernel.Term,
  params~ : Array[@kernel.Term] = [],
  doc~ : String = "",
  loc~ : SourceLoc,
) -> @kernel.Term raise {
  let code_ty = @quote.elab_type(@quote.qty("List[B_e]"))
  let ty = params.rev_fold(init=code_ty, (t, v) => {
    @basics.mk_fun_ty(@kernel.type_of(v), t)
  })
  let args = @list.List(params)
  let lhs = @basics.list_mk_comb(@kernel.mk_var(name, ty), args)
  let th = @drule.new_definition(@basics.mk_eq(lhs, code)) catch {
    e =>
      raise Failure("certimoon/logic: defining " + name + ": " + e.to_string())
  }
  programs.push(th)
  record(name, th, kind="program", doc~, loc~)
  @basics.list_mk_comb(@basics.mk_mconst(name, ty), args)
}

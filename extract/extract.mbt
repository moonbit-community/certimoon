// HOL → MoonBit extraction (CompCert port, compcert/PLAN.md decision 6).
//
// The input is theorems, not how they were proved: a datatype's
// constructors, read from its recursion theorem, and a function's
// defining equations `|- !xs. f p1 ... pn = rhs`, whether `define` got
// them by primitive or by well-founded recursion. The output is MoonBit
// source: an enum per datatype, and per function a `match` with one arm
// per equation, in order.
//
// Why the output computes what HOL says (partial correctness): every arm
// is an instance of a theorem, so whichever arm matches gives the HOL
// value; equations that overlap agree, being theorems. An argument no
// equation covers aborts (`HD []` is unspecified in HOL). The code for
// constants that are not extracted comes from the table in mapping.mbt,
// the trusted part. The checks below make the rest mechanical: the
// equations have no hypotheses, are about the constant at its generic
// type, bind every variable of the right side on the left, and match only
// on constructors with distinct variables.

///|
priv struct Ctor {
  hol : String
  args : Array[@kernel.HolType]
}

///|
priv struct Datatype {
  hol : String
  // the type's parameters, HOL type variables
  params : Array[String]
  ctors : Array[Ctor]
}

///|
priv struct Clause {
  pats : Array[@kernel.Term]
  rhs : @kernel.Term
}

///|
priv struct Fun {
  hol : String
  ty : @kernel.HolType
  arity : Int
  clauses : Array[Clause]
}

///|
/// The datatypes and definitions to extract together into one MoonBit
/// file.
pub struct Extraction {
  priv types : Array[Datatype]
  priv funs : Array[Fun]
  priv renames : Map[String, String]
  priv type_renames : Map[String, String]
}

///|
pub fn Extraction::new() -> Extraction {
  { types: [], funs: [], renames: {}, type_renames: {} }
}

///|
fn fail(msg : String) -> Error {
  Failure("certimoon/extract: " + msg)
}

///|
fn show_term(t : @kernel.Term) -> String {
  @printer.string_of_term(t) catch {
    _ => "?"
  }
}

///|
fn show_type(t : @kernel.HolType) -> String {
  @printer.string_of_type(t) catch {
    _ => "?"
  }
}

///|
/// Extract HOL constant `hol` (a definition) as the MoonBit function
/// `name` instead of the default name.
pub fn Extraction::rename(
  self : Extraction,
  hol : String,
  name : String,
) -> Unit raise {
  if !is_plain(name, is_lower_start) || keywords.contains(name) {
    raise fail("rename " + hol + ": " + name + " is not a plain lower-case name")
  }
  for _, n in self.renames {
    if n == name {
      raise fail("rename " + hol + ": " + name + " is taken")
    }
  }
  self.renames[hol] = name
}

///|
/// Extract HOL type `hol` (a datatype) as the MoonBit type `name` instead
/// of the default name.
pub fn Extraction::rename_type(
  self : Extraction,
  hol : String,
  name : String,
) -> Unit raise {
  if !is_plain(name, is_upper_start) || reserved_upper.contains(name) {
    raise fail("rename_type " + hol + ": " + name + " is not a plain capitalised name")
  }
  for _, n in self.type_renames {
    if n == name {
      raise fail("rename_type " + hol + ": " + name + " is taken")
    }
  }
  self.type_renames[hol] = name
}

///|
/// Extract the datatype `name`, made by `define_type`.
pub fn Extraction::add_datatype(self : Extraction, name : String) -> Unit raise {
  if builtin_type_names.contains(name) {
    raise fail("datatype " + name + " is in the mapping table")
  }
  if self.types.iter().any(d => d.hol == name) {
    raise fail("datatype " + name + " added twice")
  }
  let store = @class.inductive_type_store().val
  guard store.iter().find_first(e => e.0 == name) is Some((_, (_, _, rec_th))) else {
    raise fail(name + " is not a datatype made by define_type")
  }
  // !f0 ... . ?fn ... . (!a. fn (C a) = ...) /\ ...
  let (_, body) = @basics.strip_forall(@kernel.concl(rec_th))
  let (_, body) = @basics.strip_exists(body)
  let ctors = []
  let mut params : Array[@kernel.HolType]? = None
  for c in @basics.conjuncts(body) {
    let (_, eq) = @basics.strip_forall(c)
    let (l, _) = @kernel.dest_eq(eq)
    guard l is Comb(_, app) else { raise fail(name + ": unexpected recursion theorem") }
    let (head, args) = @basics.strip_comb(app)
    guard head is Const(cname, cty) else {
      raise fail(name + ": unexpected recursion theorem")
    }
    guard split_fun(cty, args.length()) is Some((arg_tys, res)) else {
      raise fail(name + ": unexpected constructor type " + show_type(cty))
    }
    // a mutually recursive definition lists other types' constructors too
    guard res is Tyapp(tname, ps) && tname == name else { continue }
    if @kernel.get_const_type(cname) != cty {
      raise fail(name + ": constructor " + cname + " at an instance of its type")
    }
    let ps = ps.to_array()
    match params {
      None => params = Some(ps)
      Some(old) =>
        if old != ps {
          raise fail(name + ": constructors at different instances")
        }
    }
    ctors.push({ hol: cname, args: arg_tys })
  }
  guard params is Some(ps) && !ctors.is_empty() else {
    raise fail(name + ": no constructors found")
  }
  let names = []
  for p in ps {
    guard p is Tyvar(v) && !names.contains(v) else {
      raise fail(name + ": parameters are not distinct type variables")
    }
    names.push(v)
  }
  self.types.push({ hol: name, params: names, ctors })
}

///|
/// Extract the constants defined by `th`, a conjunction of equations
/// `!xs. f p1 ... pn = rhs` (as `define` returns them). The equations for
/// each constant become one function, its arms in this order.
pub fn Extraction::add_definition(
  self : Extraction,
  th : @kernel.Thm,
) -> Unit raise {
  if !@kernel.hyp(th).is_empty() {
    raise fail("a definition with hypotheses")
  }
  let group : Array[Fun] = []
  for c in @basics.conjuncts(@kernel.concl(th)) {
    let (_, eq) = @basics.strip_forall(c)
    let (l, r) = @kernel.dest_eq(eq) catch {
      _ => raise fail("not an equation: " + show_term(c))
    }
    let (head, pats) = @basics.strip_comb(l)
    guard head is Const(name, cty) else {
      raise fail("the left side is not a constant applied: " + show_term(c))
    }
    if @kernel.get_const_type(name) != cty {
      raise fail(name + ": an equation about an instance of its type")
    }
    let lfrees = @kernel.frees(l)
    for v in @kernel.frees(r) {
      if !lfrees.contains(v) {
        raise fail(name + ": the right side has a variable the left does not bind: " +
          show_term(c))
      }
    }
    let pats = pats.to_array()
    let mut r = r
    // `c = \x. ...` with no arguments: a function of x
    if pats.is_empty() {
      while r is Abs(v, b) {
        pats.push(v)
        r = b
      }
    }
    match group.iter().find_first(f => f.hol == name) {
      Some(f) => {
        if f.arity != pats.length() {
          raise fail(name + ": equations with different numbers of arguments")
        }
        f.clauses.push({ pats, rhs: r })
      }
      None => {
        if self.funs.iter().any(f => f.hol == name) {
          raise fail(name + " defined twice")
        }
        if builtin_op(name, cty) is Some(_) ||
          builtin_ctor(name, cty) is Some(_) ||
          special_consts.contains(name) ||
          self.types.iter().any(d => d.ctors.iter().any(k => k.hol == name)) {
          raise fail(name + " is a constructor or in the mapping table")
        }
        group.push({ hol: name, ty: cty, arity: pats.length(), clauses: [{ pats, rhs: r }] })
      }
    }
  }
  for f in group {
    // a nullary constant with several equations: they agree, take one
    if f.arity == 0 && f.clauses.length() > 1 {
      let first = f.clauses[0]
      f.clauses.clear()
      f.clauses.push(first)
    }
    self.funs.push(f)
  }
}

///|
/// Constants the emitter translates itself: `=` (on types with decidable
/// equality), `COND`, `LET`/`LET_END`, and the numeral constructors.
let special_consts : Array[String] = [
  "=", "COND", "LET", "LET_END", "NUMERAL", "BIT0", "BIT1", "_0",
]

///|
priv struct Emitter {
  ext : Extraction
  fun_names : Map[String, String]
  type_names : Map[String, String]
  // constructor → (its datatype, its index)
  ctor_of : Map[String, (Datatype, Int)]
  // the HOL type variables each function needs `Eq` on
  eq_req : Map[String, Array[String]]
  eqable_types : Map[String, Bool]
  helpers_used : Array[String]
  // the current function's or type's type parameters
  tyvars : Map[String, String]
  mut fresh : Int
}

///|
/// The MoonBit file for everything added: enums, then functions, then the
/// prelude helpers they call.
pub fn Extraction::to_moonbit(self : Extraction) -> String raise {
  let em : Emitter = {
    ext: self,
    fun_names: {},
    type_names: {},
    ctor_of: {},
    eq_req: {},
    eqable_types: {},
    helpers_used: [],
    tyvars: {},
    fresh: 0,
  }
  em.setup()
  let buf = StringBuilder()
  buf.write_string(
    "// Generated by certimoon/extract from HOL Light definitions. Do not edit.\n",
  )
  for d in self.types {
    buf.write_string("\n///|\n")
    em.emit_type(d, buf)
  }
  for f in self.funs {
    buf.write_string("\n///|\n")
    em.emit_fun(f, buf)
  }
  if em.helpers_used.contains("hol__int_div") &&
    !em.helpers_used.contains("hol__int_rem") {
    em.helpers_used.push("hol__int_rem")
  }
  for h in helpers {
    if em.helpers_used.contains(h.0) {
      buf.write_string("\n///|\n")
      buf.write_string(h.2)
      buf.write_string("\n")
    }
  }
  buf.to_string()
}

///|
fn Emitter::setup(self : Emitter) -> Unit raise {
  let taken = []
  for f in self.ext.funs {
    let n = match self.ext.renames.get(f.hol) {
      Some(n) => n
      None => fun_name(f.hol)
    }
    if taken.contains(n) {
      raise fail("two functions named " + n)
    }
    taken.push(n)
    self.fun_names[f.hol] = n
  }
  for h, _ in self.ext.renames {
    if !self.fun_names.contains(h) {
      raise fail("rename of " + h + ", which is not extracted")
    }
  }
  for h, _ in self.ext.type_renames {
    if !self.ext.types.iter().any(d => d.hol == h) {
      raise fail("rename_type of " + h + ", which is not extracted")
    }
  }
  let taken_types = []
  for d in self.ext.types {
    let n = match self.ext.type_renames.get(d.hol) {
      Some(n) => n
      None => type_name(d.hol)
    }
    if taken_types.contains(n) {
      raise fail("two types named " + n)
    }
    taken_types.push(n)
    self.type_names[d.hol] = n
    for i, c in d.ctors {
      self.ctor_of[c.hol] = (d, i)
    }
  }
  // which datatypes have decidable equality: the greatest fixpoint
  for d in self.ext.types {
    self.eqable_types[d.hol] = true
  }
  let mut changed = true
  while changed {
    changed = false
    for d in self.ext.types {
      if self.eqable_types[d.hol] &&
        d.ctors.iter().any(c => c.args.iter().any(a => !self.eqable(a))) {
        self.eqable_types[d.hol] = false
        changed = true
      }
    }
  }
  // which type variables each function needs `Eq` on: those of the types
  // it compares, and those its callees need, as instantiated: a fixpoint
  for f in self.ext.funs {
    self.eq_req[f.hol] = []
  }
  let grew = Ref::{ val: true }
  while grew.val {
    grew.val = false
    for f in self.ext.funs {
      let req = self.eq_req[f.hol]
      let add = (t : @kernel.HolType) => {
        for v in @kernel.tyvars(t) {
          if v is Tyvar(n) && !req.contains(n) {
            req.push(n)
            grew.val = true
          }
        }
      }
      for c in f.clauses {
        for k in consts_of(c.rhs) {
          guard k is Const(name, ty) else { continue }
          if name == "=" {
            guard split_fun(ty, 1) is Some((args, _)) else {
              raise fail("= at type " + show_type(ty))
            }
            if !self.eqable(args[0]) {
              raise fail(f.hol + ": compares values of type " + show_type(args[0]) +
                ", which has no decidable equality")
            }
            add(args[0])
          } else if self.eq_req.get(name) is Some(callee_req) &&
            !callee_req.is_empty() {
            let g = self.ext.funs.iter().find_first(g => g.hol == name).unwrap()
            let sub = []
            ty_match(g.ty, ty, sub)
            for v in callee_req {
              for p in sub {
                if p.0 == v {
                  add(p.1)
                }
              }
            }
          }
        }
      }
    }
  }
}

///|
/// The constants in `t`, with the types they occur at.
fn consts_of(t : @kernel.Term) -> Array[@kernel.Term] {
  let out = []
  fn go(t : @kernel.Term) {
    match t {
      Const(_, _) => out.push(t)
      Var(_, _) => ()
      Comb(f, x) => {
        go(f)
        go(x)
      }
      Abs(_, b) => go(b)
    }
  }
  go(t)
  out
}

///|
/// Extend `sub` (type variable name → type) so that `pat` instantiates to
/// `ty`; `ty` is known to be an instance.
fn ty_match(
  pat : @kernel.HolType,
  ty : @kernel.HolType,
  sub : Array[(String, @kernel.HolType)],
) -> Unit {
  match (pat, ty) {
    (Tyvar(v), _) => if !sub.iter().any(p => p.0 == v) { sub.push((v, ty)) }
    (Tyapp(_, ps), Tyapp(_, ts)) => {
      let ps = ps.to_array()
      let ts = ts.to_array()
      for i in 0..<ps.length() {
        ty_match(ps[i], ts[i], sub)
      }
    }
    _ => ()
  }
}

///|
/// Whether MoonBit's `==` on the type `ty` stands for HOL's `=`.
fn Emitter::eqable(self : Emitter, ty : @kernel.HolType) -> Bool {
  if word_bits(ty) is Some(_) {
    return true
  }
  match ty {
    Tyvar(_) => true
    Tyapp("bool" | "num" | "int", Empty) => true
    Tyapp("list" | "option" | "prod", args) => args.iter().all(a => self.eqable(a))
    Tyapp(name, args) =>
      self.eqable_types.get(name) == Some(true) && args.iter().all(a => self.eqable(a))
  }
}

///|
/// The MoonBit type for `ty`.
fn Emitter::ty(self : Emitter, ty : @kernel.HolType) -> String raise {
  match builtin_type(ty, t => self.ty(t)) {
    Some(s) => return s
    None => ()
  }
  match ty {
    Tyvar(v) =>
      match self.tyvars.get(v) {
        Some(n) => n
        None => raise fail("type variable " + v + " is not a parameter here")
      }
    Tyapp(name, args) =>
      match self.type_names.get(name) {
        Some(n) =>
          if args.is_empty() {
            n
          } else {
            let ss = []
            for a in args {
              ss.push(self.ty(a))
            }
            n + "[" + ss.join(", ") + "]"
          }
        None =>
          raise fail("type " + show_type(ty) + " is neither in the mapping table nor extracted")
      }
  }
}

///|
/// Set the type parameters in scope to `vs` (HOL type variable names), and
/// return their MoonBit names.
fn Emitter::set_tyvars(self : Emitter, vs : Array[String]) -> Array[String] {
  self.tyvars.clear()
  let types = self.type_names.values().collect()
  vs.map(v => {
    let n = tyvar_name(v, types)
    self.tyvars[v] = n
    n
  })
}

///|
/// The HOL type variables of `ty`, in order of first occurrence.
fn tyvar_names(ty : @kernel.HolType) -> Array[String] {
  let out = []
  fn go(t : @kernel.HolType) {
    match t {
      Tyvar(v) => if !out.contains(v) { out.push(v) }
      Tyapp(_, args) => for a in args { go(a) }
    }
  }
  go(ty)
  out
}

///|
fn Emitter::emit_type(self : Emitter, d : Datatype, buf : StringBuilder) -> Unit raise {
  let ps = self.set_tyvars(d.params)
  let name = self.type_names[d.hol]
  if self.eqable_types[d.hol] {
    buf.write_string("#derive(Eq)\n")
  }
  buf.write_string("pub(all) enum " + name)
  if !ps.is_empty() {
    buf.write_string("[" + ps.join(", ") + "]")
  }
  buf.write_string(" {\n")
  for c in d.ctors {
    buf.write_string("  " + ctor_name(c.hol))
    if !c.args.is_empty() {
      let ss = []
      for a in c.args {
        ss.push(self.ty(a))
      }
      buf.write_string("(" + ss.join(", ") + ")")
    }
    buf.write_string("\n")
  }
  buf.write_string("}\n")
}

///|
/// The variables in scope (a `Scope`): HOL variable → MoonBit name,
/// innermost last.
fn restore(scope : Array[(@kernel.Term, String)], n : Int) -> Unit {
  while scope.length() > n {
    scope.pop() |> ignore
  }
}

///|
/// Bind HOL variable `v` in `scope`, returning its MoonBit name: `_` when
/// it is unused, else its base name unless that names another variable in
/// scope (same name, other type), then a fresh one.
fn Emitter::bind(
  self : Emitter,
  v : @kernel.Term,
  scope : Array[(@kernel.Term, String)],
  used : Bool,
) -> String {
  if !used {
    return "_"
  }
  guard v is Var(hol, _) else { abort("bind: not a variable") }
  let base = var_base(hol, self.fun_names.values().collect())
  let clash = scope.iter().any(e => e.1 == base && e.0 != v)
  let name = if clash {
    self.fresh += 1
    "f__" + self.fresh.to_string() + "_" + escape(hol)
  } else {
    base
  }
  scope.push((v, name))
  name
}

///|
fn lookup(scope : Array[(@kernel.Term, String)], v : @kernel.Term) -> String raise {
  for i = scope.length() - 1; i >= 0; i = i - 1 {
    if scope[i].0 == v {
      return scope[i].1
    }
  }
  raise fail("free variable " + show_term(v))
}

///|
fn Emitter::emit_fun(self : Emitter, f : Fun, buf : StringBuilder) -> Unit raise {
  let vs = tyvar_names(f.ty)
  let ps = self.set_tyvars(vs)
  let req = self.eq_req[f.hol]
  let generics = ps.mapi((i, p) => if req.contains(vs[i]) { p + " : Eq" } else { p })
  guard split_fun(f.ty, f.arity) is Some((arg_tys, res_ty)) else {
    raise fail(f.hol + ": more arguments than its type has")
  }
  let name = self.fun_names[f.hol]
  buf.write_string("pub fn")
  if !generics.is_empty() {
    buf.write_string("[" + generics.join(", ") + "]")
  }
  buf.write_string(" " + name + "(")
  let scope : Array[(@kernel.Term, String)] = []
  let first = f.clauses[0]
  let direct = f.clauses.length() == 1 && distinct_vars(first.pats)
  let params = []
  if direct {
    let frees = @kernel.frees(first.rhs)
    for p in first.pats {
      params.push(self.bind(p, scope, frees.contains(p)))
    }
  } else {
    for i in 0..<f.arity {
      params.push("a__" + i.to_string())
    }
  }
  let decls = []
  for i, p in params {
    decls.push(p + " : " + self.ty(arg_tys[i]))
  }
  buf.write_string(decls.join(", ") + ") -> " + self.ty(res_ty) + " {\n")
  if direct {
    buf.write_string("  " + self.expr(first.rhs, scope) + "\n")
  } else {
    let scrutinee = if f.arity == 1 { params[0] } else { "(" + params.join(", ") + ")" }
    buf.write_string("  match " + scrutinee + " {\n")
    let rows = []
    for c in f.clauses {
      let cscope : Array[(@kernel.Term, String)] = []
      let frees = @kernel.frees(c.rhs)
      let seen = []
      let ps = []
      for p in c.pats {
        ps.push(self.pat(p, cscope, frees, seen))
      }
      rows.push(c.pats.map(shape))
      let lhs = if f.arity == 1 { ps[0] } else { "(" + ps.join(", ") + ")" }
      buf.write_string("    " + lhs + " => " + self.expr(c.rhs, cscope) + "\n")
    }
    if !self.exhaustive(rows, f.arity) {
      buf.write_string(
        "    _ => abort(\"" + name + ": no equation covers these arguments\")\n",
      )
    }
    buf.write_string("  }\n")
  }
  buf.write_string("}\n")
}

///|
fn[A] concat(a : Array[A], b : Array[A]) -> Array[A] {
  let out = a.copy()
  out.append(b)
  out
}

///|
fn distinct_vars(ps : Array[@kernel.Term]) -> Bool {
  for i, p in ps {
    if !(p is Var(_, _)) {
      return false
    }
    for j in 0..<i {
      if ps[j] == p {
        return false
      }
    }
  }
  true
}

///|
/// A pattern for the exhaustiveness check: a variable, or a constructor
/// (by HOL name) applied.
priv enum Shape {
  Any
  Con(String, Array[Shape])
}

///|
fn shape(p : @kernel.Term) -> Shape {
  match p {
    Var(_, _) => Any
    _ => {
      let (head, args) = @basics.strip_comb(p)
      guard head is Const(name, _) else { return Any }
      Con(name, args.to_array().map(shape))
    }
  }
}

///|
/// All constructors of the type of constructor `c`, with their arities.
fn Emitter::signature(self : Emitter, c : String) -> Array[(String, Int)] {
  match builtin_signature(c) {
    Some(s) => s
    None =>
      match self.ctor_of.get(c) {
        Some((d, _)) => d.ctors.map(k => (k.hol, k.args.length()))
        None => []
      }
  }
}

///|
/// Whether the pattern rows (each `n` wide) cover every value: whether a
/// row of `n` wildcards is useless after them. Only decides whether to
/// add an aborting catch-all arm, so it is not trusted.
fn Emitter::exhaustive(self : Emitter, rows : Array[Array[Shape]], n : Int) -> Bool {
  if n == 0 {
    return !rows.is_empty()
  }
  let heads = []
  for r in rows {
    if r[0] is Con(c, _) && !heads.contains(c) {
      heads.push(c)
    }
  }
  let sig = if heads.is_empty() { [] } else { self.signature(heads[0]) }
  let complete = !sig.is_empty() && sig.iter().all(k => heads.contains(k.0))
  if complete {
    for k in sig {
      let (c, arity) = k
      let spec = []
      for r in rows {
        match r[0] {
          Con(c2, args) =>
            if c2 == c {
              spec.push(concat(args, r[1:].to_owned()))
            }
          Any => spec.push(concat(Array::make(arity, Any), r[1:].to_owned()))
        }
      }
      if !self.exhaustive(spec, arity + n - 1) {
        return false
      }
    }
    true
  } else {
    let rest = []
    for r in rows {
      if r[0] is Any {
        rest.push(r[1:].to_owned())
      }
    }
    self.exhaustive(rest, n - 1)
  }
}

///|
/// The MoonBit pattern for HOL pattern `p`, binding its variables in
/// `scope`; `seen` collects them, to reject one used twice.
fn Emitter::pat(
  self : Emitter,
  p : @kernel.Term,
  scope : Array[(@kernel.Term, String)],
  frees : @list.List[@kernel.Term],
  seen : Array[@kernel.Term],
) -> String raise {
  if p is Var(_, _) {
    if seen.contains(p) {
      raise fail("a pattern uses variable " + show_term(p) + " twice")
    }
    seen.push(p)
    return self.bind(p, scope, frees.contains(p))
  }
  let (head, args) = @basics.strip_comb(p)
  let args = args.to_array()
  guard head is Const(name, ty) else {
    raise fail("unsupported pattern " + show_term(p))
  }
  let sub = []
  let builtin = builtin_ctor(name, ty)
  let arity = match (builtin, self.ctor_of.get(name)) {
    (Some(k), _) => k.arity
    (None, Some((d, i))) => d.ctors[i].args.length()
    (None, None) =>
      raise fail("unsupported pattern " + show_term(p) +
        " (only constructors and variables)")
  }
  if args.length() != arity {
    raise fail("a constructor in a pattern is not fully applied: " + show_term(p))
  }
  for a in args {
    sub.push(self.pat(a, scope, frees, seen))
  }
  match builtin {
    Some(k) => (k.pat)(sub)
    None => {
      let n = ctor_name(name)
      if sub.is_empty() { n } else { n + "(" + sub.join(", ") + ")" }
    }
  }
}

///|
/// The MoonBit expression for HOL term `t`.
fn Emitter::expr(self : Emitter, t : @kernel.Term, scope : Array[(@kernel.Term, String)]) -> String raise {
  let (head, args) = @basics.strip_comb(t)
  let args = args.to_array()
  match head {
    Var(_, _) => self.apply(lookup(scope, head), args, scope)
    Abs(v, b) => {
      let f = self.lambda(v, b, scope)
      if args.is_empty() {
        f
      } else {
        self.apply("(" + f + ")", args, scope)
      }
    }
    Const(name, ty) => self.const_app(t, name, ty, args, scope)
    Comb(_, _) => abort("strip_comb")
  }
}

///|
/// `f` applied to `args` one at a time (HOL's curried application).
fn Emitter::apply(
  self : Emitter,
  f : String,
  args : Array[@kernel.Term],
  scope : Array[(@kernel.Term, String)],
) -> String raise {
  let buf = StringBuilder()
  buf.write_string(f)
  for a in args {
    buf.write_string("(" + self.expr(a, scope) + ")")
  }
  buf.to_string()
}

///|
fn Emitter::lambda(
  self : Emitter,
  v : @kernel.Term,
  b : @kernel.Term,
  scope : Array[(@kernel.Term, String)],
) -> String raise {
  let n = scope.length()
  let name = self.bind(v, scope, @basics.free_in(v, b))
  let s = "fn(" + name + " : " + self.ty(@kernel.type_of(v)) + ") -> " +
    self.ty(@kernel.type_of(b)) + " { " + self.expr(b, scope) + " }"
  restore(scope, n)
  s
}

///|
/// Constant `name` at type `ty` applied to `args` (`t` is the whole term).
fn Emitter::const_app(
  self : Emitter,
  t : @kernel.Term,
  name : String,
  ty : @kernel.HolType,
  args : Array[@kernel.Term],
  scope : Array[(@kernel.Term, String)],
) -> String raise {
  match name {
    "NUMERAL" => {
      let n = @basics.dest_numeral(t) catch {
        _ => raise fail("not a numeral: " + show_term(t))
      }
      return @num.string_of_num(n) + "N"
    }
    "COND" =>
      return self.saturate(3, ty, args, scope, a => {
        "(if " + a[0] + " { " + a[1] + " } else { " + a[2] + " })"
      })
    "=" => return self.saturate(2, ty, args, scope, a => "(" + a[0] + " == " + a[1] + ")")
    "LET_END" => return self.saturate(1, ty, args, scope, a => a[0])
    "LET" => return self.let_(t, args, scope)
    "word" =>
      // a literal word(n): reduced modulo 2^k, as `word` is defined
      if args.length() == 1 &&
        (try Some(@basics.dest_numeral(args[0])) catch { _ => None }) is Some(n) &&
        split_fun(ty, 1) is Some((_, res)) &&
        word_bits(res) is Some(k) {
        return word_literal(@string.parse_bigint(@num.string_of_num(n)), k)
      }
    _ => ()
  }
  if builtin_ctor(name, ty) is Some(k) {
    guard split_fun(ty, k.arity) is Some((_, res)) else {
      raise fail(name + " at an unexpected type " + show_type(ty))
    }
    let rty = self.ty(res)
    return self.saturate(k.arity, ty, args, scope, a => (k.expr)(rty, a))
  }
  if builtin_op(name, ty) is Some(o) {
    for h in o.helpers {
      if !self.helpers_used.contains(h) {
        self.helpers_used.push(h)
      }
    }
    return self.saturate(o.arity, ty, args, scope, o.emit)
  }
  if self.ctor_of.get(name) is Some((d, i)) {
    let arity = d.ctors[i].args.length()
    let n = ctor_name(name)
    guard split_fun(ty, arity) is Some((_, res)) else {
      raise fail(name + " at an unexpected type " + show_type(ty))
    }
    let rty = self.ty(res)
    return self.saturate(arity, ty, args, scope, a => {
      if a.is_empty() {
        if d.params.is_empty() { n } else { "(" + n + " : " + rty + ")" }
      } else {
        n + "(" + a.join(", ") + ")"
      }
    })
  }
  if self.ext.funs.iter().find_first(f => f.hol == name) is Some(f) {
    let fname = self.fun_names[name]
    guard split_fun(f.ty, f.arity) is Some((gargs, _)) else {
      raise fail(name + " at an unexpected type " + show_type(ty))
    }
    guard split_fun(ty, f.arity) is Some((_, res)) else {
      raise fail(name + " at an unexpected type " + show_type(ty))
    }
    // a type parameter the arguments do not determine: annotate the result
    let determined = []
    for a in gargs {
      determined.append(tyvar_names(a))
    }
    let annotate = tyvar_names(f.ty).iter().any(v => !determined.contains(v))
    let rty = if annotate { self.ty(res) } else { "" }
    return self.saturate(f.arity, ty, args, scope, a => {
      let call = fname + "(" + a.join(", ") + ")"
      if annotate { "(" + call + " : " + rty + ")" } else { call }
    })
  }
  raise fail("constant " + name + " : " + show_type(ty) +
    " is neither in the mapping table nor extracted")
}

///|
/// A constant taking `arity` arguments (its type `ty`), whose code given
/// the arguments' code is `k`, applied to `args`: extra arguments are
/// applied to the result, missing ones are abstracted.
fn Emitter::saturate(
  self : Emitter,
  arity : Int,
  ty : @kernel.HolType,
  args : Array[@kernel.Term],
  scope : Array[(@kernel.Term, String)],
  k : (Array[String]) -> String,
) -> String raise {
  if args.length() >= arity {
    let codes = []
    for i in 0..<arity {
      codes.push(self.expr(args[i], scope))
    }
    let head = k(codes)
    if args.length() == arity {
      return head
    }
    return self.apply("(" + head + ")", args[arity:].to_owned(), scope)
  }
  guard split_fun(ty, arity) is Some((tys, res)) else {
    raise fail("a constant of an unexpected type " + show_type(ty))
  }
  let codes = []
  for a in args {
    codes.push(self.expr(a, scope))
  }
  // fn(x) -> ... { fn(y) -> ... { k(args, x, y) } }
  let missing = []
  for i in args.length()..<arity {
    self.fresh += 1
    missing.push(("f__" + self.fresh.to_string() + "_eta", tys[i]))
  }
  let mut body = k(concat(codes, missing.map(m => m.0)))
  let mut rty = res
  for i = missing.length() - 1; i >= 0; i = i - 1 {
    let (v, vty) = missing[i]
    body = "fn(" + v + " : " + self.ty(vty) + ") -> " + self.ty(rty) + " { " + body + " }"
    rty = @basics.mk_fun_ty(vty, rty)
  }
  body
}

///|
/// `LET (\x1 ... xk. LET_END b) a1 ... ak`: let-bindings, made at once.
fn Emitter::let_(
  self : Emitter,
  t : @kernel.Term,
  args : Array[@kernel.Term],
  scope : Array[(@kernel.Term, String)],
) -> String raise {
  let k = args.length() - 1
  guard k >= 1 else { raise fail("unsupported let: " + show_term(t)) }
  let vals = []
  for a in args[1:] {
    vals.push(self.expr(a, scope))
  }
  let mut body = args[0]
  let vars = []
  for _ in 0..<k {
    guard body is Abs(v, b) && v is Var(_, _) else {
      raise fail("unsupported let: " + show_term(t))
    }
    vars.push(v)
    body = b
  }
  if body is Comb(Const("LET_END", _), b) {
    body = b
  }
  let n = scope.length()
  let names = vars.map(v => self.bind(v, scope, @basics.free_in(v, body)))
  // a later binder with the same name as an earlier one hides it in HOL
  // too, so binding them in order is right
  let s = if k == 1 {
    "{ let " + names[0] + " = " + vals[0] + "; " + self.expr(body, scope) + " }"
  } else {
    "{ let (" + names.join(", ") + ") = (" + vals.join(", ") + "); " +
    self.expr(body, scope) + " }"
  }
  restore(scope, n)
  s
}

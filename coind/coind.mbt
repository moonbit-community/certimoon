// Coinductive definitions for HOL Light: the dual of ind_defs'
// new_inductive_definition. The rules have the same shape (a conjunction
// of clauses `∀ xs, H → R(ts)`); the relations they define are the
// greatest ones closed backwards under them, so that each `R(ys)` holds
// only if some rule's hypothesis holds for it, and may hold forever.
//
// The construction is Tarski's: with each relation's rules read as one
// body B (its cases: `R(ys) ⇔ B[R](ys)`),
//
//   R = λ ys. ∃ S. (∀ ys, S(ys) → B[S](ys)) ∧ S(ys)
//
// (all the relations at once, for mutual definitions). The coinduction
// rule follows from this definition alone; the cases theorem needs B to be
// monotone in the relations, which ind_defs' MONO_TAC proves (the same
// proof obligation an inductive definition has). The rules follow from the
// cases. Nothing is assumed: the result is three theorems about new
// constants defined by new_basic_definition.

///|
/// A rule, after the schematic parameters are taken out of its relations:
/// `∀ vars, hyp → rels[rel](args)`.
priv struct Clause {
  orig : @kernel.Term
  vars : Array[@kernel.Term]
  hyp : @kernel.Term?
  rel : Int
  args : Array[@kernel.Term]
  // its part of rels[rel]'s cases: ∃ exvars, ys == args ∧ hyp, with the
  // conclusion's distinct variable arguments renamed to ys (and so not
  // quantified) and equations for the other arguments
  exvars : Array[@kernel.Term]
  eqs : Array[Int]
  body : @kernel.Term
}

///|
/// The definitions made so far, with the rules each was made from (as
/// given, and with the new constants), so that making one again returns
/// the same theorems.
let made : Array[
  (Array[@kernel.Term], (@kernel.Thm, @kernel.Thm, @kernel.Thm)),
] = []

///|
/// The coinductive definitions made so far: (rules, coinduction, cases).
pub fn coinductive_definitions() -> Array[
  (@kernel.Thm, @kernel.Thm, @kernel.Thm),
] {
  made.map(m => m.1)
}

///|
fn fail(msg : String) -> Failure {
  Failure("coinductive_definition: " + msg)
}

///|
fn app(
  f : @kernel.Term,
  args : Array[@kernel.Term],
) -> @kernel.Term raise {
  @basics.list_mk_comb(f, @list.List(args))
}

///|
/// A name from `base`, `base1`, `base2`, ..., not in `avoid` (and added to
/// it).
fn fresh_name(base : String, avoid : Array[String]) -> String {
  let mut name = base
  let mut i = 1
  while avoid.contains(name) {
    name = base + i.to_string()
    i += 1
  }
  avoid.push(name)
  name
}

///|
fn var_name(v : @kernel.Term) -> String raise {
  @kernel.dest_var(v).0
}

///|
/// `t1 ∧ ... ∧ tn` (`T` if there are none), nested to the right.
fn conj_terms(ts : Array[@kernel.Term]) -> @kernel.Term raise {
  if ts.is_empty() {
    @kernel.concl(@bool.thm("TRUTH"))
  } else {
    @bool.list_mk_conj(@list.List(ts))
  }
}

///|
/// The theorems, as one conjunction nested to the right.
fn conj_thms(ths : Array[@kernel.Thm]) -> @kernel.Thm raise {
  let mut th = ths[ths.length() - 1]
  for i = ths.length() - 2; i >= 0; i = i - 1 {
    th = @bool.conj(ths[i], th)
  }
  th
}

///|
/// The `n` conjuncts of `th`, nested to the right (a last conjunct that is
/// itself a conjunction stays whole).
fn split_conj(th : @kernel.Thm, n : Int) -> Array[@kernel.Thm] raise {
  let out = []
  let mut t = th
  for _ in 0..<(n - 1) {
    let (a, b) = @bool.conj_pair(t)
    out.push(a)
    t = b
  }
  out.push(t)
  out
}

///|
fn specs(xs : Array[@kernel.Term], th : @kernel.Thm) -> @kernel.Thm raise {
  @bool.specl(@list.List(xs), th)
}

///|
fn gens(xs : Array[@kernel.Term], th : @kernel.Thm) -> @kernel.Thm raise {
  @bool.genl(@list.List(xs), th)
}

///|
/// `(λ x1 ... xn. b)(a1, ..., an) = b[a/x]`.
fn betas_conv(tm : @kernel.Term) -> @kernel.Thm raise {
  match tm {
    Comb(Abs(_, _), _) => @equal.beta_conv(tm)
    Comb(Comb(_, _), _) =>
      @equal.thenc(@equal.rator_conv(betas_conv), @equal.beta_conv)(tm)
    _ => raise fail("not a beta-redex")
  }
}

///|
/// Beta-reduces the applications of the abstractions `gs` (fully applied),
/// everywhere, and no other redex.
fn reduce(gs : Array[@kernel.Term]) -> @equal.Conv {
  let conv = fn(tm : @kernel.Term) -> @kernel.Thm raise {
    let (head, args) = @basics.strip_comb(tm)
    let n = @basics.strip_abs(head).0.length()
    if n > 0 && args.length() == n && gs.iter().any(g => @basics.aconv(g, head)) {
      betas_conv(tm)
    } else {
      raise fail("no redex")
    }
  }
  @equal.top_depth_conv(conv)
}

///|
/// Proves `target` (`∃ x1 ... xn. b`) from `th`, a theorem of `b` with
/// `ws` for the `xs`.
fn intro_exists(
  target : @kernel.Term,
  ws : Array[@kernel.Term],
  th : @kernel.Thm,
) -> @kernel.Thm raise {
  if ws.is_empty() {
    return th
  }
  let (bv, body) = @basics.dest_exists(target)
  let inner = @kernel.vsubst(@list.List([(ws[0], bv)]), body)
  @bool.exists_rule(target, ws[0], intro_exists(inner, ws[1:].to_owned(), th))
}

///|
/// Proves `t` from `exth` (`∃ x1 ... xn. b`) and `th` (`b[vs/xs] ⊢ t`).
fn choose_all(
  vs : Array[@kernel.Term],
  exth : @kernel.Thm,
  th : @kernel.Thm,
) -> @kernel.Thm raise {
  if vs.is_empty() {
    return @bool.prove_hyp(exth, th)
  }
  let (bv, body) = @basics.dest_exists(@kernel.concl(exth))
  let inner = @kernel.vsubst(@list.List([(vs[0], bv)]), body)
  let rest = choose_all(vs[1:].to_owned(), @kernel.assume_rule(inner), th)
  @bool.choose_rule(vs[0], exth, rest)
}

///|
/// The conclusion of a rule, without the parameters it shares with every
/// other rule (HOL Light's pare_comb): its leading arguments that are
/// variables free in the rules.
fn pare_comb(
  avs : Array[@kernel.Term],
  tm : @kernel.Term,
) -> @kernel.Term raise {
  let mut t = tm
  while true {
    let frees = @kernel.frees(t)
    let args = @basics.strip_comb(t).1
    if !frees.iter().any(v => avs.contains(v)) &&
      args.iter().all(a => @kernel.is_var(a)) {
      return t
    }
    t = @kernel.rator(t)
  }
  t
}

///|
/// The rules with each relation applied to its parameters replaced by a
/// variable of the same name, and the parameters (HOL Light's
/// unschematize_clauses).
fn unschematize(
  clauses : Array[@kernel.Term],
) -> (Array[@kernel.Term], Array[@kernel.Term]) raise {
  let schems = clauses.map(fn(cl) raise {
    let (avs, body) = @basics.strip_forall(cl)
    let c = if @basics.is_imp(body) { @basics.dest_imp(body).1 } else { body }
    pare_comb(avs.to_array(), c)
  })
  let params = @basics.strip_comb(schems[0]).1.to_array()
  for s in schems {
    let ps = @basics.strip_comb(s).1.to_array()
    guard ps.length() == params.length() &&
      ps.iter().zip(params.iter()).all(p => p.0 == p.1) else {
      raise fail("schematic variables not used consistently")
    }
  }
  if params.is_empty() {
    return (clauses, [])
  }
  let pairs : Array[(@kernel.Term, @kernel.Term)] = []
  for s in schems {
    if pairs.iter().any(p => p.1 == s) {
      continue
    }
    let head = @basics.strip_comb(s).0
    pairs.push((@kernel.mk_var(var_name(head), @kernel.type_of(s)), s))
  }
  let out = clauses.map(cl => @basics.subst(@list.List(pairs), cl))
  (out, params)
}

///|
/// The relations' types' argument types.
fn arg_types(ty : @kernel.HolType, n : Int) -> Array[@kernel.HolType] raise {
  let out = []
  let mut t = ty
  for _ in 0..<n {
    let (a, b) = @basics.dest_fun_ty(t)
    out.push(a)
    t = b
  }
  out
}

///|
/// Defines the relations `rules` describe (a conjunction of clauses
/// `∀ xs, H → R(ts)` or `∀ xs, R(ts)`) coinductively: as the greatest
/// relations closed backwards under them. Returns the rules, the
/// coinduction rule
///
///   ∀ ps, ∀ S1 ... Sn, (∀ ys, S1(ys) → B1[S](ys)) ∧ ... →
///     (∀ ys, S1(ys) → R1(ps, ys)) ∧ ...
///
/// and the cases `∀ ps, (∀ ys, R1(ps, ys) ⇔ B1[R](ys)) ∧ ...`, where Bi is
/// the disjunction of Ri's rules, `∃ xs, ys == ts ∧ H` (with the
/// equations for the conclusion's distinct variables left out), and `ps`
/// are the schematic parameters: the variables every relation is applied to
/// first in every conclusion. As new_inductive_definition, it fails if a
/// relation occurs negatively in a hypothesis (MONO_TAC cannot prove the
/// rules monotone), and returns the same theorems if called again with the
/// same rules.
pub fn new_coinductive_definition(
  rules : @kernel.Term,
) -> (@kernel.Thm, @kernel.Thm, @kernel.Thm) raise {
  for m in made {
    if m.0.iter().any(k => @basics.aconv(k, rules)) {
      return m.1
    }
  }
  let given = @basics.conjuncts(rules).to_array()
  let (plain, params) = unschematize(given)
  let avoid = @basics.variables(rules).to_array().map(var_name)
  // the relations and the rules
  let rels : Array[@kernel.Term] = []
  let parsed : Array[
    (@kernel.Term, Array[@kernel.Term], @kernel.Term?, Int, Array[@kernel.Term]),
  ] = []
  for cl in plain {
    let (avs, body) = @basics.strip_forall(cl)
    let (hyp, c) = if @basics.is_imp(body) {
      let (h, c) = @basics.dest_imp(body)
      (Some(h), c)
    } else {
      (None, body)
    }
    let (head, args) = @basics.strip_comb(c)
    guard @kernel.is_var(head) else {
      raise fail("a rule's conclusion is not a relation applied to arguments")
    }
    let idx = match rels.search(head) {
      Some(i) => i
      None => {
        rels.push(head)
        rels.length() - 1
      }
    }
    parsed.push((cl, avs.to_array(), hyp, idx, args.to_array()))
  }
  let arity = rels.map(_ => -1)
  for p in parsed {
    if arity[p.3] < 0 {
      arity[p.3] = p.4.length()
    }
  }
  for r in rels {
    avoid.push(var_name(r))
  }
  for p in params {
    avoid.push(var_name(p))
  }
  // each relation's arguments, a0, a1, ... (each relation's bound apart
  // from the others', so the names can repeat)
  let yss = rels.mapi(fn(i, r) raise {
    let tys = arg_types(@kernel.type_of(r), arity[i])
    let names = avoid.copy()
    tys.mapi((k, ty) => @kernel.mk_var(fresh_name("a" + k.to_string(), names), ty))
  })
  for ys in yss {
    for y in ys {
      avoid.push(var_name(y))
    }
  }
  let clauses = parsed.map(fn(p) raise {
    let (orig, vars, hyp, rel, args) = p
    let ys = yss[rel]
    let renamed : Array[(@kernel.Term, @kernel.Term)] = []
    let eqs = []
    for k, t in args {
      if @kernel.is_var(t) && vars.contains(t) && !renamed.iter().any(r => r.1 == t) {
        renamed.push((ys[k], t))
      } else {
        eqs.push(k)
      }
    }
    let sub = (t : @kernel.Term) => @kernel.vsubst(@list.List(renamed), t)
    let parts = eqs.map(k => @basics.mk_eq(ys[k], sub(args[k])))
    if hyp is Some(h) {
      parts.push(sub(h))
    }
    let conj = conj_terms(parts)
    let exvars = vars.filter(v => !renamed.iter().any(r => r.1 == v) &&
      @basics.free_in(v, conj))
    let body = @bool.list_mk_exists(@list.List(exvars), conj)
    { orig, vars, hyp, rel, args, exvars, eqs, body }
  })
  let bodies = rels.mapi(fn(i, _) raise {
    @bool.list_mk_disj(@list.List(clauses.filter(c => c.rel == i).map(c => c.body)))
  })
  let th = prove_core(rels, yss, bodies, clauses, avoid)
  let th = @ind_defs.prove_monotonicity_hyps(th)
  for h in @kernel.hyp(th) {
    guard @basics.is_eq(h) else {
      raise fail(
        "the rules are not monotone (a relation is used negatively?): " +
        show(h),
      )
    }
  }
  let th = generalize(rels, params, th)
  let th = make_definitions(th)
  let (r, rest) = @bool.conj_pair(th)
  let (co, cases) = @bool.conj_pair(rest)
  let result = (gens(params, r), gens(params, co), gens(params, cases))
  made.push(([rules, @kernel.concl(r)], result))
  result
}

///|
fn show(t : @kernel.Term) -> String {
  @term_syntax.print_term(t) catch {
    _ => @printer.string_of_term(t) catch { _ => "?" }
  }
}

///|
/// The core: rules ∧ coinduction ∧ cases for the relations `rels` (free
/// variables), with hypotheses the definitions `rels[i] = λ ys. ...` and
/// the monotonicity of the bodies.
fn prove_core(
  rels : Array[@kernel.Term],
  yss : Array[Array[@kernel.Term]],
  bodies : Array[@kernel.Term],
  clauses : Array[Clause],
  avoid : Array[String],
) -> @kernel.Thm raise {
  let n = rels.length()
  let fresh_rels = (base : String) => rels.mapi((i, r) => @kernel.mk_var(
    fresh_name(if n == 1 { base } else { base + (i + 1).to_string() }, avoid),
    @kernel.type_of(r),
  ))
  let ss = fresh_rels("S")
  let ps = fresh_rels("P")
  let qs = fresh_rels("Q")
  // B_i with the relations xs for rels
  let body_of = (i : Int, xs : Array[@kernel.Term]) => @kernel.vsubst(
    @list.List(xs.mapi((j, x) => (x, rels[j]))),
    bodies[i],
  )
  let each = (f : (Int) -> @kernel.Term raise) => conj_terms(
    Array::makei(n, i => f(i)),
  )
  // (∀ ys, X_i(ys) → B_i[X](ys)) ∧ ...: X is a post-fixpoint
  let post = (xs : Array[@kernel.Term]) => each(i => @bool.list_mk_forall(
    @list.List(yss[i]),
    @bool.mk_imp(app(xs[i], yss[i]), body_of(i, xs)),
  ))
  // (∀ ys, X_i(ys) → Y_i(ys)) ∧ ...
  let sub = (xs : Array[@kernel.Term], zs : Array[@kernel.Term]) => each(i => @bool.list_mk_forall(
    @list.List(yss[i]),
    @bool.mk_imp(app(xs[i], yss[i]), app(zs[i], yss[i])),
  ))
  let mono = @bool.list_mk_forall(
    @list.List(ps + qs),
    @bool.mk_imp(
      sub(ps, qs),
      each(i => @bool.list_mk_forall(
        @list.List(yss[i]),
        @bool.mk_imp(body_of(i, ps), body_of(i, qs)),
      )),
    ),
  )
  let post_s = post(ss)
  let defs = rels.mapi(fn(i, r) raise {
    let d = @bool.list_mk_exists(
      @list.List(ss),
      @bool.mk_conj(post_s, app(ss[i], yss[i])),
    )
    @basics.mk_eq(r, @basics.list_mk_abs(@list.List(yss[i]), d))
  })
  // R_i(ys) = ∃ S, post(S) ∧ S_i(ys)
  let unfold = defs.mapi(fn(i, d) raise {
    @ind_defs.right_betas(@list.List(yss[i]))(@kernel.assume_rule(d))
  })
  // coinduction: a post-fixpoint is below the relations
  let pth = @kernel.assume_rule(post_s)
  let coind_parts = Array::makei(n, fn(i) raise {
    let sy = app(ss[i], yss[i])
    let mut th = @bool.conj(pth, @kernel.assume_rule(sy))
    for j = n - 1; j >= 0; j = j - 1 {
      th = @bool.simple_exists(ss[j], th)
    }
    let r = @kernel.eq_mp(@equal.sym(unfold[i]), th)
    gens(yss[i], @bool.disch(sy, r))
  })
  let coind = gens(ss, @bool.disch(post_s, conj_thms(coind_parts)))
  // the relations are a post-fixpoint: R_i(ys) → B_i[R](ys)
  let mono_th = @kernel.assume_rule(mono)
  let below = @bool.mp(specs(ss, coind), pth)
  let lift = split_conj(@bool.mp(specs(ss + rels, mono_th), below), n)
  let destruct = Array::makei(n, fn(i) raise {
    let ry = app(rels[i], yss[i])
    let exth = @kernel.eq_mp(unfold[i], @kernel.assume_rule(ry))
    let inner = @kernel.assume_rule(@bool.mk_conj(post_s, app(ss[i], yss[i])))
    let (p, s) = @bool.conj_pair(inner)
    let bs = @bool.mp(specs(yss[i], split_conj(p, n)[i]), s)
    let br = @bool.prove_hyp(p, @bool.mp(specs(yss[i], lift[i]), bs))
    gens(yss[i], @bool.disch(ry, choose_all(ss, exth, br)))
  })
  // and so is B[R]: B_i[R](ys) → R_i(ys), by coinduction
  let gs = Array::makei(n, fn(i) raise {
    @basics.list_mk_abs(@list.List(yss[i]), bodies[i])
  })
  let norm = reduce(gs)
  let below_g = @kernel.eq_mp(
    @equal.sym(norm(sub(rels, gs))),
    conj_thms(destruct),
  )
  let lifted = @equal.conv_rule(
    norm,
    @bool.mp(specs(rels + gs, mono_th), below_g),
  )
  let post_g = @kernel.eq_mp(@equal.sym(norm(post(gs))), lifted)
  let construct = split_conj(
    @equal.conv_rule(norm, @bool.mp(specs(gs, coind), post_g)),
    n,
  )
  let cases = Array::makei(n, fn(i) raise {
    let d = specs(yss[i], destruct[i])
    let c = specs(yss[i], construct[i])
    gens(yss[i], @bool.imp_antisym_rule(d, c))
  })
  // the rules, from the cases
  let rule_ths = clauses.map(fn(c) raise {
    let mine = clauses.filter(d => d.rel == c.rel)
    let j = mine.search_by(d => @basics.aconv(d.orig, c.orig)).unwrap()
    let cs = specs(c.args, construct[c.rel])
    let ante = @basics.dest_imp(@kernel.concl(cs)).0
    // ante's disjuncts, and what follows each
    let parts = []
    let rests = []
    let mut t = ante
    for _ in 0..<(mine.length() - 1) {
      let (a, b) = @basics.dest_disj(t)
      parts.push(a)
      rests.push(b)
      t = b
    }
    parts.push(t)
    let facts = c.eqs.map(k => @kernel.refl(c.args[k]))
    if c.hyp is Some(h) {
      facts.push(@kernel.assume_rule(h))
    }
    let base = if facts.is_empty() { @bool.thm("TRUTH") } else { conj_thms(facts) }
    let mut th = intro_exists(parts[j], c.exvars, base)
    if j < mine.length() - 1 {
      th = @bool.disj1(th, rests[j])
    }
    for l = j - 1; l >= 0; l = l - 1 {
      th = @bool.disj2(parts[l], th)
    }
    let r = @bool.mp(cs, th)
    let r = match c.hyp {
      Some(h) => @bool.disch(h, r)
      None => r
    }
    let r = gens(c.vars, r)
    guard @basics.aconv(@kernel.concl(r), c.orig) else {
      raise fail("could not derive the rule " + show(c.orig))
    }
    r
  })
  @bool.conj(
    conj_thms(rule_ths),
    @bool.conj(coind, conj_thms(cases)),
  )
}

///|
/// Takes the parameters into the definitions: a hypothesis `R = λ ys. b`
/// becomes `R' = λ ps ys. b`, and `R` is `R'(ps)` (HOL Light's
/// generalize_schematic_variables).
fn generalize(
  rels : Array[@kernel.Term],
  params : Array[@kernel.Term],
  th : @kernel.Thm,
) -> @kernel.Thm raise {
  if params.is_empty() {
    return th
  }
  let mut th = th
  for r in rels {
    let d = @kernel.hyp(th)
      .to_array()
      .search_by(h => @basics.is_eq(h) && @kernel.dest_eq(h).0 == r)
    guard d is Some(k) else { raise fail("no definition of " + show(r)) }
    let d = @kernel.hyp(th).to_array()[k]
    let rhs = @kernel.dest_eq(d).1
    let mut ty = @kernel.type_of(r)
    for i = params.length() - 1; i >= 0; i = i - 1 {
      ty = @basics.mk_fun_ty(@kernel.type_of(params[i]), ty)
    }
    let r2 = @kernel.mk_var(var_name(r), ty)
    let gdef = @basics.mk_eq(r2, @basics.list_mk_abs(@list.List(params), rhs))
    let th0 = @ind_defs.right_betas(@list.List(params))(@kernel.assume_rule(gdef))
    let th1 = @kernel.inst_rule(
      @list.List([(app(r2, params), r)]),
      @bool.disch(d, th),
    )
    th = @bool.mp(th1, th0)
  }
  th
}

///|
/// Makes a constant of each hypothesis `R = t` (new_basic_definition) and
/// discharges it.
fn make_definitions(th : @kernel.Thm) -> @kernel.Thm raise {
  let mut th = th
  for d in @kernel.hyp(th).to_array() {
    let dth = @kernel.new_basic_definition(d) catch {
      e => raise fail("defining " + show(d) + ": " + e.to_string())
    }
    let c = @kernel.dest_eq(@kernel.concl(dth)).0
    let v = @kernel.dest_eq(d).0
    th = @bool.prove_hyp(dth, @kernel.inst_rule(@list.List([(c, v)]), th))
  }
  th
}

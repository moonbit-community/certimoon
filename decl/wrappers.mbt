// The hol_light rules and tactics that PART_MATCH sits under, made usable
// with assumed polymorphic lemmas.
//
// An assumed lemma is `L[α] ⊢ L[α]`. Using it at `α := num` would turn its
// hypothesis into `L[num]`, and PART_MATCH refuses any match that changes
// hypotheses. So each wrapper fixes the type itself, before hol_light sees
// the theorem: it matches the theorem's pattern against the term at hand,
// instantiates the theorem's types (`INST_TYPE`, a kernel rule), and passes
// the instance on. The instance's hypothesis `L[num]` is still audited at
// the end of the check.
//
// Outside a session, and for theorems without assumed polymorphic
// hypotheses, each wrapper is exactly the hol_light function of the same
// name. Proofs in certimoon call these instead of hol_light's
// (tools/check_decl_calls.py enforces it).

///|
using @equal {type Conv}

///|
using @tactics {type Tactic}

///|
using @kernel {type Thm, type Term}

///|
/// Whether `th` has a hypothesis that is an assumed lemma's polymorphic
/// statement, or a type instance of one that is still polymorphic: the
/// theorems a match can't instantiate.
fn assumed_polymorphic(th : Thm) -> Bool {
  let plan = match mode.val {
    None => return false
    Some(Collecting(plan)) | Some(Checking(plan, _)) => plan
  }
  for h in @kernel.hyp(th) {
    if !@kernel.type_vars_in_term(h).is_empty() && plan.is_assumption(h) {
      return true
    }
  }
  false
}

///|
fn any_assumed(thl : @list.List[Thm]) -> Bool {
  thl.iter().any(assumed_polymorphic)
}

///|
/// The type instantiation that matches `pattern` to `t`.
fn type_match(
  pattern : Term,
  t : Term,
) -> @list.List[(@kernel.HolType, @kernel.HolType)] raise {
  (@drule.term_match(@list.List([]), pattern, t) catch {
    _ => raise Failure("certimoon/decl: no match")
  }).2
}

///|
fn inst_type_to(th : Thm, pattern : Term, t : Term) -> Thm raise {
  @kernel.inst_type(type_match(pattern, t), th)
}

///|
fn body(th : Thm) -> Term {
  @basics.strip_forall(@kernel.concl(th)).1
}

// Matching modus ponens.

///|
/// `MATCH_MP_TAC th`.
pub fn match_mp_tac(th : Thm) -> Tactic raise {
  if !assumed_polymorphic(th) {
    return @tactics.match_mp_tac(th)
  }
  let consequent = @basics.dest_imp(body(th)).1
  g => {
    let inst = inst_type_to(th, consequent, g.1) catch {
      _ => th
    }
    @tactics.match_mp_tac(inst)(g)
  }
}

///|
/// `MATCH_ACCEPT_TAC th`.
pub fn match_accept_tac(th : Thm) -> Tactic {
  if !assumed_polymorphic(th) {
    return @tactics.match_accept_tac(th)
  }
  let pattern = body(th)
  g => {
    let goal = @basics.strip_forall(g.1).1
    let inst = inst_type_to(th, pattern, goal) catch { _ => th }
    @tactics.match_accept_tac(inst)(g)
  }
}

///|
/// `MATCH_MP ith`.
pub fn match_mp(ith : Thm) -> ((Thm) -> Thm raise) raise {
  if !assumed_polymorphic(ith) {
    return @drule.match_mp(ith)
  }
  let antecedent = @basics.dest_imp(body(ith)).0
  th => {
    let inst = inst_type_to(ith, antecedent, @kernel.concl(th)) catch {
      _ => ith
    }
    @drule.match_mp(inst)(th)
  }
}

// Rewriting.

///|
/// The rewrites of `ths` as net entries whose conversion instantiates the
/// rewrite's types at the subterm first.
fn assumed_net(
  rep : Bool,
  ths : Array[Thm],
  net : @nets.Net[@simp.Gconv],
) -> @nets.Net[@simp.Gconv] raise {
  let mut rewrites : @list.List[Thm] = @list.List([])
  for th in ths.rev() {
    rewrites = @simp.mk_rewrites(false, th, rewrites)
  }
  let mut net = net
  for r in rewrites {
    let lhs = @equal.lhs(@kernel.concl(r))
    let conv : Conv = t => {
      let inst = inst_type_to(r, lhs, t)
      @simp.rewrites_conv(@simp.net_of_thm(rep, inst, @nets.empty_net()))(t)
    }
    net = @simp.enter_gconv(@list.List([]), lhs, (1L, conv), net)
  }
  net
}

///|
fn general_rewrite_conv(
  rep : Bool,
  cnvl : (Conv) -> Conv raise?,
  builtin : @nets.Net[@simp.Gconv],
  thl : @list.List[Thm],
) -> Conv raise {
  let assumed = []
  let plain = []
  for th in thl {
    if assumed_polymorphic(th) {
      assumed.push(th)
    } else {
      plain.push(th)
    }
  }
  @simp.general_rewrite_conv(
    rep,
    cnvl,
    assumed_net(rep, assumed, builtin),
    @list.List(plain),
  )
}

///|
/// `REWRITE_CONV thl`.
pub fn rewrite_conv(thl : @list.List[Thm]) -> Conv raise {
  if !any_assumed(thl) {
    return @simp.rewrite_conv(thl)
  }
  general_rewrite_conv(true, @equal.top_depth_conv, @simp.basic_net(), thl)
}

///|
/// `PURE_REWRITE_CONV thl`.
pub fn pure_rewrite_conv(thl : @list.List[Thm]) -> Conv raise {
  if !any_assumed(thl) {
    return @simp.pure_rewrite_conv(thl)
  }
  general_rewrite_conv(true, @equal.top_depth_conv, @nets.empty_net(), thl)
}

///|
/// `ONCE_REWRITE_CONV thl`.
pub fn once_rewrite_conv(thl : @list.List[Thm]) -> Conv raise {
  if !any_assumed(thl) {
    return @simp.once_rewrite_conv(thl)
  }
  general_rewrite_conv(false, @equal.once_depth_conv, @simp.basic_net(), thl)
}

///|
/// `PURE_ONCE_REWRITE_CONV thl`.
pub fn pure_once_rewrite_conv(thl : @list.List[Thm]) -> Conv raise {
  if !any_assumed(thl) {
    return @simp.pure_once_rewrite_conv(thl)
  }
  general_rewrite_conv(false, @equal.once_depth_conv, @nets.empty_net(), thl)
}

///|
/// `REWR_CONV th`.
pub fn rewr_conv(th : Thm) -> Conv raise {
  if !assumed_polymorphic(th) {
    return @simp.rewr_conv(th)
  }
  let lhs = @equal.lhs(body(th))
  t => @simp.rewr_conv(inst_type_to(th, lhs, t))(t)
}

///|
/// `REWRITE_TAC thl`.
pub fn rewrite_tac(thl : @list.List[Thm]) -> Tactic raise {
  if !any_assumed(thl) {
    return @simp.rewrite_tac(thl)
  }
  @tactics.conv_tac(rewrite_conv(thl))
}

///|
/// `PURE_REWRITE_TAC thl`.
pub fn pure_rewrite_tac(thl : @list.List[Thm]) -> Tactic raise {
  if !any_assumed(thl) {
    return @simp.pure_rewrite_tac(thl)
  }
  @tactics.conv_tac(pure_rewrite_conv(thl))
}

///|
/// `ONCE_REWRITE_TAC thl`.
pub fn once_rewrite_tac(thl : @list.List[Thm]) -> Tactic raise {
  if !any_assumed(thl) {
    return @simp.once_rewrite_tac(thl)
  }
  @tactics.conv_tac(once_rewrite_conv(thl))
}

///|
/// `PURE_ONCE_REWRITE_TAC thl`.
pub fn pure_once_rewrite_tac(thl : @list.List[Thm]) -> Tactic raise {
  if !any_assumed(thl) {
    return @simp.pure_once_rewrite_tac(thl)
  }
  @tactics.conv_tac(pure_once_rewrite_conv(thl))
}

///|
/// `ASM_REWRITE_TAC thl`. The goal's assumptions are rewrites too, so the
/// wrapper decides per goal.
pub fn asm_rewrite_tac(thl : @list.List[Thm]) -> Tactic raise {
  if mode.val is None {
    return @simp.asm_rewrite_tac(thl)
  }
  g => {
    let all = g.0.map(p => p.1).concat(thl)
    if any_assumed(all) {
      rewrite_tac(all)(g)
    } else {
      @simp.asm_rewrite_tac(thl)(g)
    }
  }
}

///|
/// `REWRITE_RULE thl`.
pub fn rewrite_rule(thl : @list.List[Thm]) -> ((Thm) -> Thm raise) raise {
  if !any_assumed(thl) {
    return @simp.rewrite_rule(thl)
  }
  let conv = rewrite_conv(thl)
  th => @equal.conv_rule(conv, th)
}

///|
/// `PURE_REWRITE_RULE thl`.
pub fn pure_rewrite_rule(thl : @list.List[Thm]) -> ((Thm) -> Thm raise) raise {
  if !any_assumed(thl) {
    return @simp.pure_rewrite_rule(thl)
  }
  let conv = pure_rewrite_conv(thl)
  th => @equal.conv_rule(conv, th)
}

///|
/// `ONCE_REWRITE_RULE thl`.
pub fn once_rewrite_rule(thl : @list.List[Thm]) -> ((Thm) -> Thm raise) raise {
  if !any_assumed(thl) {
    return @simp.once_rewrite_rule(thl)
  }
  let conv = once_rewrite_conv(thl)
  th => @equal.conv_rule(conv, th)
}

// Simplification and MESON. These can't take a conversion per theorem,
// so the wrappers pass type instances of each assumed theorem instead:
// those that give one of its polymorphic constants a type that constant
// has in the goal or in the other theorems given (as HOL Light's MESON
// chooses instances itself). A type that only appears on the way
// otherwise is missed, and the check then fails (safely: a FAIL that full
// replay would pass).

///|
fn add_consts(t : Term, out : Map[String, Array[@kernel.HolType]]) -> Unit {
  match t {
    // equality and the binders occur at every type: they say nothing
    // about which instance a proof needs
    @kernel.Const("=" | "!" | "?" | "?!" | "@", _) => ()
    @kernel.Const(name, ty) =>
      match out.get(name) {
        Some(tys) => if !tys.contains(ty) { tys.push(ty) }
        None => out[name] = [ty]
      }
    @kernel.Comb(f, x) => {
      add_consts(f, out)
      add_consts(x, out)
    }
    @kernel.Abs(_, b) => add_consts(b, out)
    _ => ()
  }
}

///|
/// The type instances of `th` that the constants of `terms` call for, with
/// no type variables left but those in `fixed` (the goal's own, which a
/// polymorphic goal keeps throughout its proof); at most 32.
fn const_instances(
  th : Thm,
  terms : Array[Term],
  fixed : Array[@kernel.HolType],
) -> Array[Thm] {
  let wanted : Map[String, Array[@kernel.HolType]] = Map([])
  for t in terms {
    add_consts(t, wanted)
  }
  let out = []
  let seen : Map[Term, Bool] = Map([(@kernel.concl(th), true)])
  let work = [th]
  while work.pop() is Some(x) {
    if out.length() >= 32 || seen.length() >= 256 {
      break
    }
    let have : Map[String, Array[@kernel.HolType]] = Map([])
    add_consts(@kernel.concl(x), have)
    for name, tys in have {
      guard wanted.get(name) is Some(targets) else { continue }
      for ty in tys {
        if @kernel.tyvars(ty).is_empty() {
          continue
        }
        for target in targets {
          let inst = @basics.type_match(ty, target, @list.List([])) catch {
            _ => continue
          }
          let inst = inst.filter(p => p.0 != p.1)
          if inst.is_empty() {
            continue
          }
          let y = @kernel.inst_type(inst, x)
          if seen.contains(@kernel.concl(y)) {
            continue
          }
          seen[@kernel.concl(y)] = true
          if @kernel.type_vars_in_term(@kernel.concl(y)).iter().all(v => {
              fixed.contains(v)
            }) {
            out.push(y)
          } else {
            work.push(y)
          }
        }
      }
    }
  }
  out
}

///|
/// `thl` with each assumed theorem replaced by its instances for `terms`
/// (kept as well when `keep`, or when there are none).
fn instances_for(
  thl : @list.List[Thm],
  terms : Array[Term],
  fixed~ : Array[@kernel.HolType],
  keep~ : Bool,
) -> @list.List[Thm] {
  let out = []
  for th in thl {
    if !assumed_polymorphic(th) {
      out.push(th)
      continue
    }
    let insts = const_instances(th, terms, fixed)
    if keep || insts.is_empty() {
      out.push(th)
    }
    out.append(insts)
  }
  @list.List(out)
}

///|
/// The type variables of `terms`.
fn type_vars_of(terms : Array[Term]) -> Array[@kernel.HolType] {
  let out = []
  for t in terms {
    for v in @kernel.type_vars_in_term(t) {
      if !out.contains(v) {
        out.push(v)
      }
    }
  }
  out
}

///|
/// The type variables of the goal `g` and its assumptions.
fn goal_type_vars(g : @tactics.Goal) -> Array[@kernel.HolType] {
  type_vars_of(goal_terms(g, @list.List([])))
}

///|
/// The terms whose constants choose the instances for a tactic on `g`
/// with `thl`: the goal, its assumptions, and the other theorems given
/// (definitions to unfold bring the types the unfolded goal has).
fn goal_terms(g : @tactics.Goal, thl : @list.List[Thm]) -> Array[Term] {
  let out = [g.1]
  for p in g.0 {
    out.push(@kernel.concl(p.1))
  }
  for th in thl {
    if !assumed_polymorphic(th) {
      out.push(@kernel.concl(th))
    }
  }
  out
}

///|
/// `SIMP_TAC thl`.
pub fn simp_tac(thl : @list.List[Thm]) -> Tactic raise {
  if !any_assumed(thl) {
    return @simp.simp_tac(thl)
  }
  g => @simp.simp_tac(instances_for(
    thl,
    goal_terms(g, thl),
    fixed=goal_type_vars(g),
    keep=true,
  ))(g)
}

///|
/// `ASM_SIMP_TAC thl`.
pub fn asm_simp_tac(thl : @list.List[Thm]) -> Tactic raise {
  if !any_assumed(thl) {
    return @simp.asm_simp_tac(thl)
  }
  g => @simp.asm_simp_tac(instances_for(
    thl,
    goal_terms(g, thl),
    fixed=goal_type_vars(g),
    keep=true,
  ))(g)
}

///|
/// `SIMP_RULE thl`.
pub fn simp_rule(thl : @list.List[Thm]) -> ((Thm) -> Thm raise) raise {
  if !any_assumed(thl) {
    return @simp.simp_rule(thl)
  }
  th => @simp.simp_rule(
    instances_for(
      thl,
      goal_terms((@list.List([]), @kernel.concl(th)), thl),
      fixed=type_vars_of([@kernel.concl(th), ..@kernel.hyp(th)]),
      keep=true,
    ),
  )(th)
}

///|
/// MESON with `thl`, plus instances, as for SIMP. MESON instantiates the
/// types of the theorems it is given itself, and its proof reconstruction
/// then meets PART_MATCH; so an assumed theorem that is still polymorphic
/// goes into the goal as an antecedent instead (`MP_TAC`), where its type
/// variables are the goal's own.
fn meson_with(
  base : (@list.List[Thm]) -> Tactic raise,
  thl : @list.List[Thm],
) -> Tactic {
  g => {
    let given = []
    let antecedents = []
    for th in instances_for(
    thl,
    goal_terms(g, thl),
    fixed=goal_type_vars(g),
    keep=true,
  ) {
      if assumed_polymorphic(th) {
        antecedents.push(@tactics.mp_tac(th))
      } else {
        given.push(th)
      }
    }
    @tactics.then_tac(
      @tactics.every(@list.List(antecedents)),
      base(@list.List(given)),
    )(g)
  }
}

///|
/// `MESON_TAC thl`.
pub fn meson_tac(thl : @list.List[Thm]) -> Tactic raise {
  if !any_assumed(thl) {
    return @meson.meson_tac(thl)
  }
  meson_with(@meson.meson_tac, thl)
}

///|
/// `ASM_MESON_TAC thl`.
pub fn asm_meson_tac(thl : @list.List[Thm]) -> Tactic raise {
  if !any_assumed(thl) {
    return @meson.asm_meson_tac(thl)
  }
  meson_with(@meson.asm_meson_tac, thl)
}

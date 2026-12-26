// Each fragment carries a safety triple and a finite reduction bound.
// Only the latter uses the provisional table hypothesis. Discharge it
// once, in Calls::close, after checking all the safety triples.

///|
let native_fact = "sd_natives(\{inst},(fs : List[Cl]))"

///|
fn module_ok() -> @kernel.Thm raise {
  @kernel.assume_rule(
    tm(
      "∀ n : Num, specs_ok(n,sd_spec(\{inst}),(fs : List[Cl]),(tabs : List[(Tab_t,List[V_ref])]),inst)",
    ),
  )
}

///|
fn Piece::then_(a : Piece, b : Piece) -> Piece raise {
  a.join_with(b, module_ok())
}

///|
fn sd_stars() -> Array[@kernel.Thm] {
  ["star_assoc", "star_comm", "star_left_comm"].map(thm)
}

///|
fn ops_has_any(ops : Array[@kernel.Term], names : Array[String]) -> Bool {
  fn walk(t : @kernel.Term) -> Bool {
    match t {
      Const(n, _) => names.contains(n)
      Comb(f, x) => walk(f) || walk(x)
      Abs(_, b) => walk(b)
      Var(_, _) => false
    }
  }
  ops.iter().any(walk)
}

///|
fn scalar_safe(
  name : String,
  body : @kernel.Term,
  from : @kernel.Term,
  ops : Array[@kernel.Term],
  until : @kernel.Term,
  vcs~ : Array[@tactics.Tactic] = [],
  rws~ : Array[@kernel.Thm] = [],
  afters~ : Array[String] = [],
  extra_rules~ : Array[String] = [],
) -> @kernel.Thm raise {
  let (_, triple) = @basics.strip_forall(body)
  let a = parts(triple)
  let code = @lists.mk_list(@list.List(ops), @kernel.type_of(tm("Drop")))
  let base_insts : Array[(@kernel.Term, @kernel.Term)] = []
  let rp_t = if !ops_has_any(ops, ["Return"]) && !@kernel.is_var(a[4]) {
    let v = tm("(sd_abs_rp_ : \{@logic.sassn})")
    base_insts.push((a[4], v))
    v
  } else {
    a[4]
  }
  let ls_t = if !ops_has_any(ops, ["Br", "Br_if", "Br_table"]) &&
    !@kernel.is_var(a[8]) {
    let v = tm("(sd_abs_ls_ : List[\{@logic.sassn}])")
    base_insts.push((a[8], v))
    v
  } else {
    a[8]
  }
  let prove_with = (
    f_t : @kernel.Term,
    u_t : @kernel.Term,
    insts : Array[(@kernel.Term, @kernel.Term)],
  ) => {
    let target = @basics.list_mk_icomb(
      "sl_triple_g",
      @list.List(a[:4].to_owned() + [rp_t, f_t, code, u_t, ls_t]),
    )
    let qvars = @kernel.frees(target)
    let proof = @logic.sym_prove_term(
      "sd_" + name,
      @bool.list_mk_forall(qvars, target),
      [],
      vcs,
      rules=extra_rules + ["sd_select"] + @logic.step_rules,
      rws=sd_stars() + [@class.thm("ETA_AX")] + rws,
      afters~,
      kind="lemma",
    )
    let spec = @bool.specl(qvars, proof)
    let restored = if insts.is_empty() {
      spec
    } else {
      @kernel.inst_rule(@list.List(insts), spec)
    }
    normal(restored)
  }
  let pure_ops = vcs.is_empty() &&
    afters.is_empty() &&
    !ops_has_any(ops, [
      "Load", "Store", "Load_vec", "Load_lane_vec", "Store_vec", "Memory_size",
      "Memory_grow", "Memory_init", "Memory_fill", "Memory_copy", "Call",
      "Call_indirect", "Global_get", "Global_set", "Table_get", "Table_set",
      "Table_size", "Table_grow", "Table_init", "Table_copy", "Table_fill",
      "Br", "Br_if", "Br_table", "Return", "Block", "Loop", "If", "Unreachable",
    ])
  if pure_ops &&
    @logic.head_name(from) == "st" &&
    @logic.head_name(until) == "st" {
    let fa = parts(from)
    let ua = parts(until)
    if fa.length() == 3 && ua.length() == 3 && @basics.aconv(fa[2], ua[2]) {
      let pure_insts = base_insts.copy()
      let r_t = if !@kernel.is_var(fa[2]) {
        let rv = tm("(sd_abs_r_ : \{rty})")
        pure_insts.push((fa[2], rv))
        rv
      } else {
        fa[2]
      }
      let (lc1_t, lc2_t) = if @basics.is_list(fa[1]) && @basics.is_list(ua[1]) {
        let l1 = @basics.dest_list(fa[1]).to_array()
        let l2 = @basics.dest_list(ua[1]).to_array()
        if l1.length() == l2.length() {
          let touched : Array[@kernel.Term] = []
          for op in ops {
            let h = @logic.head_name(op)
            if h == "Local_get" || h == "Local_set" || h == "Local_tee" {
              touched.push(parts(op)[0])
            }
          }
          let n1 = l1.copy()
          let n2 = l2.copy()
          for k = 0; k < l1.length(); k = k + 1 {
            let kt = tm(k.to_string())
            if !touched.iter().any(x => x == kt) &&
              @basics.aconv(l1[k], l2[k]) &&
              !@kernel.is_var(l1[k]) {
              let lv = tm("(sd_abs_v\{k}_ : Value)")
              pure_insts.push((l1[k], lv))
              n1[k] = lv
              n2[k] = lv
            }
          }
          let vty = @kernel.type_of(tm("(sd_abs_v0_ : Value)"))
          (@lists.mk_list(@list.List(n1), vty), @lists.mk_list(@list.List(n2), vty))
        } else {
          (fa[1], ua[1])
        }
      } else {
        (fa[1], ua[1])
      }
      let f_abs = @basics.list_mk_icomb("st", @list.List([fa[0], lc1_t, r_t]))
      let u_abs = @basics.list_mk_icomb("st", @list.List([ua[0], lc2_t, r_t]))
      try {
        return prove_with(f_abs, u_abs, pure_insts)
      } catch {
        _ => ()
      }
    }
  }
  prove_with(from, until, base_insts)
}

///|
fn scalar_piece(
  name : String,
  body : @kernel.Term,
  from : @kernel.Term,
  ops : Array[@kernel.Term],
  until : @kernel.Term,
  vcs~ : Array[@tactics.Tactic] = [],
  rws~ : Array[@kernel.Thm] = [],
  afters~ : Array[String] = [],
  extra_rules~ : Array[String] = [],
) -> Piece raise {
  let safe = scalar_safe(
    name,
    body,
    from,
    ops,
    until,
    vcs~,
    rws~,
    afters~,
    extra_rules~,
  )
  { safe, term: @logic.term_of_bound(module_ok(), safe), }
}

///|
priv struct Calls {
  specs : Map[String, @kernel.Thm]
  bounds : Map[String, @kernel.Thm]
}

///|
fn Calls::call(
  self : Calls,
  body : @kernel.Term,
  name : String,
  args : Array[String],
  locals : Array[String],
  prefix~ : Array[String] = [],
) -> Piece raise {
  let a = parts(@basics.strip_forall(body).1)
  let spec = @bool.ispecl(@list.List(([inst] + args).map(tm)), self.specs[name])
  let pq = parts(@kernel.concl(spec))
  let index = @kernel.rand(pq[1])
  let vs = tm("(\{values(prefix)} : List[Value])")
  let lc = tm(values(locals))
  let apply = @bool.ispecl(
    @list.List(a[:5].to_owned() + [index, pq[2], pq[3], vs, lc, a[8]]),
    thm("sl_call_g"),
  )
  let bind = args.map(tm) + [vs, lc]
  let term = @bool.ispecl(@list.List(bind), self.bounds[name])
  { safe: normal(@bool.mp(apply, spec)), term: normal(term), }
}

///|
/// Turn a body cost into a cost for an actual Call with an arbitrary
/// operand stack prefix and arbitrary caller locals.
fn Calls::add(
  self : Calls,
  f : Contract,
  safety : @kernel.Thm,
  term : @kernel.Thm,
) -> Unit raise {
  let (vars, _) = @basics.strip_forall(@kernel.concl(safety))
  let safe = @bool.specl(vars, safety)
  let total = @bool.gen(tm("(args : List[Value])"), @logic.total_g(safe, term))
  let table = @kernel.assume_rule(tm(native_fact))
  let rows = @bool.conjuncts_rule(
    @simp.pure_rewrite_rule(ths([thm("sd_natives")]))(table),
  ).to_array()
  let vs = tm("(vs0 : List[Value])")
  let lc = tm("(lc0 : List[Value])")
  let spec = @bool.ispecl(
    @list.List(([inst] + f.terms()).map(tm)),
    self.specs[f.name],
  )
  let call = @logic.call_term(
    module_ok(),
    spec,
    rows[f.index],
    total,
    vs,
    lc,
    tm("(\{f.zeros()} : List[Value])"),
    zeros_tac(),
    arity_tac(),
  )
  self.bounds[f.name] = @bool.genl(
    @list.List(vars.to_array()[3:vars.length() - 1].to_owned() + [vs, lc]),
    call,
  )
}

///|
fn Calls::finish(self : Calls, f : Contract, body : Piece) -> @kernel.Thm raise {
  let (vars, goal) = @basics.strip_forall(tm(f.goal()))
  let safe = lemma(
    "sd_" + f.name + "_native",
    f.goal(),
    seq([
      gen,
      @simp.pure_rewrite_tac(ths([thm(code(roles[f.index]))])),
      @logic.beta_goal(),
      @tactics.accept_tac(normal(body.safe)),
    ]),
    kind="theorem",
  )
  let t = parts(@kernel.concl(body.term))
  t[3] = parts(goal)[5]
  t[4] = parts(goal)[6]
  let folded = @equal.conv_rule(
    @equal.rator_conv(
      @equal.rand_conv(_ => @equal.sym(thm(code(roles[f.index])))),
    ),
    body.term,
  )
  let word = @basics.list_mk_icomb("sl_term", @list.List(t))
  let exact = @kernel.eq_mp(@equal.sym(sd_beta()(word)), normal(folded))
  assert_eq(vars.length(), 4 + f.vars.length())
  if f.index == 16 {
    let ok = module_ok()
    let table = tm(native_fact)
    let total = @logic.total_g(@bool.specl(vars, safe), exact)
    let claim = @bool.genl(
      vars,
      @bool.disch(@kernel.concl(ok), @bool.disch(table, total)),
    )
    assert_true(@kernel.hyp(claim).is_empty())
    @logic.record("sd_" + f.name + "_body_total", claim, kind="theorem")
    return safe
  }
  self.add(f, safe, exact)
  safe
}

///|
fn Calls::close(self : Calls, module_th : @kernel.Thm) -> Unit raise {
  let table = @kernel.assume_rule(tm(native_fact))
  let ok = @bool.mp(@bool.spec_all(module_th), table)
  for name, call in self.bounds {
    let (vars, _) = @basics.strip_forall(@kernel.concl(call))
    let bound = @bool.prove_hyp(ok, @bool.specl(vars, call))
    let closed = @bool.genl(
      @list.List(mod_args.map(tm) + vars.to_array()),
      @bool.disch(@kernel.concl(table), bound),
    )
    assert_true(@kernel.hyp(closed).is_empty(), msg=name)
    @logic.record("sd_" + name + "_call_term", closed, kind="theorem")
  }
}

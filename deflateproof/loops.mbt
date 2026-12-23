///|
let state_lambda : String = "(vs : List[Value]) => (lc : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => "

///|
let state_all : String = "∀ vs : List[Value], ∀ lc : List[Value], ∀ gs : List[Value], ∀ ms : Num, ∀ h : \{heap}, "

///|
priv struct Fragment {
  safe : @kernel.Thm
  term : @kernel.Thm
}

///|
fn beta() -> @equal.Conv {
  @equal.try_conv(@equal.redepth_conv(@equal.beta_conv))
}

///|
fn ok_specs() -> @kernel.Thm raise {
  @kernel.assume_rule(
    tm(
      "∀ n : Num, specs_ok(n,(G : \{@logic.specs_ty}),(fs : List[Cl]),(tabs : List[(Tab_t,List[V_ref])]),(inst : Inst))",
    ),
  )
}

///|
fn Fragment::then_(a : Fragment, b : Fragment) -> Fragment raise {
  let rule = @drule.match_mp(thm("sl_seq_g"))(@bool.conj(a.safe, b.safe))
  let app = @simp.pure_rewrite_conv(ths([@lists.thm("APPEND")]))
  let safe = @equal.conv_rule(
    @equal.rator_conv(@equal.rator_conv(@equal.rand_conv(app))),
    rule,
  )
  { safe, term: @logic.term_seq(ok_specs(), a.safe, a.term, b.term), }
}

///|
fn split_loop(
  code : @kernel.Term,
) -> (Array[@kernel.Term], @kernel.Term, Array[@kernel.Term]) raise {
  let ops = @basics.dest_list(code).to_array()
  for i, op in ops {
    if @logic.head_name(op) == "Loop" {
      return (ops[:i].to_owned(), @kernel.rand(op), ops[i + 1:].to_owned())
    }
  }
  raise Failure("expected a loop")
}

///|
fn fragment(
  name : String,
  vars : String,
  rp : String,
  p : String,
  ops : Array[@kernel.Term],
  q : String,
  ls : String,
  vcs : Array[@tactics.Tactic],
  rules~ : Array[String] = @logic.step_rules,
  rws~ : Array[@kernel.Thm] = [],
  afters~ : Array[String] = [],
) -> Fragment raise {
  let start = @logic.fragment_start()
  defer @logic.fragment_end(name, start)
  let code = @lists.mk_list(@list.List(ops), @kernel.type_of(ops[0]))
  // Insert the extracted instructions directly, without printing and reparsing.
  let slot = tm("(fragment_ops : List[B_e])")
  let template = tm(
    "∀ G : \{@logic.specs_ty}, \{module_vars}\{vars}sl_triple_g(G,fs,tabs,inst,\{rp},\{p},(fragment_ops : List[B_e]),\{q},\{ls})",
  )
  let safe = @bool.spec_all(
    @logic.sym_prove_term(
      "enc_"+name,
      @kernel.vsubst(@list.List([(code, slot)]), template),
      [],
      vcs,
      rules~,
      afters~,
      rws~,
      kind="lemma",
    ),
  )
  { safe, term: @logic.term_of_bound(ok_specs(), safe), }
}

///|
fn Fragment::ranked(
  body : Fragment,
  name : String,
  variable : String,
  limit : String,
  pre : String,
  dec : @tactics.Tactic,
  init : @tactics.Tactic,
  result? : Bool = false,
) -> Fragment raise {
  let ok = ok_specs()
  let proof : BoundBody = {safe:body.safe,bound:(_,_)=>body.term}
  let run = proof.ranked(name,variable,limit,pre,dec,init,result~)
  {safe:run.safe,term:(run.bound)(ok,ok)}
}

///|
/// Resolve the body cost once the module's native table has been proved.
/// The rank and entry obligations are shared by both derivations.
fn BoundBody::ranked(
  body : BoundBody,
  name : String,
  variable : String,
  limit : String,
  pre : String,
  dec : @tactics.Tactic,
  init : @tactics.Tactic,
  result? : Bool = false,
) -> BoundBody raise {
  let start = @logic.fragment_start()
  defer @logic.fragment_end(name, start)
  let a = @basics.strip_comb(@kernel.concl(body.safe)).1.to_array()
  let labels = @basics.strip_comb(a[8]).1.to_array()
  let rank = tm("(\{variable} : Num)")
  let bound = tm(limit)
  let p = tm(pre)
  let args = a[:5].to_owned() +
    [
      @kernel.mk_abs(rank, a[5]),
      @kernel.mk_abs(rank, labels[0]),
      a[6],
      a[7],
      labels[1],
      bound,
      p,
    ]
  let rule = @equal.conv_rule(
    beta(),
    @bool.ispecl(@list.List(args), thm(if result {"enc_result_loop_safe"} else {"crc_loop_safe"})),
  )
  let (all, points) = @basics.dest_conj(@basics.dest_imp(@kernel.concl(rule)).0)
  let (decrease, entry) = @basics.dest_conj(points)
  let prove = (goal : @kernel.Term, tac : @tactics.Tactic) => {
    @tactics.prove(goal, seq([tac, @logic.show_goal(name)])) catch {
      e =>
        raise Failure(
          name + " rank: " + e.to_string() + " " + @logic.show(goal),
        )
    }
  }
  let dec_th = prove(decrease, dec)
  let enter_th = prove(entry, init)
  let frozen = @equal.conv_rule(beta(), @bool.gen(rank, body.safe))
  guard @basics.aconv(all, @kernel.concl(frozen)) else {
    raise Failure(name + " rank mismatch")
  }
  let safe = @bool.mp(rule, @bool.conj(frozen, @bool.conj(dec_th, enter_th)))
  let project = (t : @kernel.Thm) => {
    let (xs, _) = @basics.strip_forall(@kernel.concl(t))
    @tactics.accept_tac(
      @bool.genl(
        xs,
        @bool.disch_all(@bool.conjunct2(@bool.undisch(@bool.spec_all(t)))),
      ),
    )
  }
  let bound_loop = if result {result_loop_term} else {@logic.loop_term}
  let term = (table : @kernel.Thm,ok : @kernel.Thm) => bound_loop(
    ok,
    @logic.total_g(body.safe, (body.bound)(table,ok)),
    rank,
    bound,
    p,
    project(dec_th),
    project(enter_th),
  )
  @logic.record("enc_"+name, @bool.gen_all(safe))
  { safe, bound:term, }
}

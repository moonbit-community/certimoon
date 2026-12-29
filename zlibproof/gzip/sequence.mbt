///|
/// The body proof keeps the current offsets, previous metadata and walk
/// fuel explicit. Hide them only at the loop boundary.
priv struct Iteration {
  step : @kernel.Thm
  ranked : @kernel.Thm
  safe : @kernel.Thm
  decrease : @kernel.Thm
  enter : @kernel.Thm
}

///|
fn rank_body(step : @kernel.Thm) -> Iteration raise {
  let b = @inflateproof.beta()
  let a = @basics.strip_comb(@kernel.concl(@bool.spec_all(step))).1.to_array()
  let labels = @basics.strip_comb(a[8]).1.to_array()
  let r = tm(rank)
  let args = a[:5].to_owned()+[
    @kernel.mk_abs(r,tm(loop_state("== \{rank}"))),@kernel.mk_abs(r,labels[0]),
    a[6],a[7],labels[1],tm(source_len),tm(init_state)]
  let rule = @equal.conv_rule(b,@bool.ispecl(@list.List(args),thm("zloop_safe")))
  let (all,points) = @basics.dest_conj(@basics.dest_imp(@kernel.concl(rule)).0)
  let (dec,init) = @basics.dest_conj(points)
  let exact = @equal.conv_rule(b,step)
  let frozen = @tactics.prove(all,seq([@tactics.gen_tac]+Array::make(7,@logic.intro_tac())+
    [@tactics.match_accept_tac(exact),@logic.show_goal("iteration")]))
  let project = seq([strip(),arw([]),exs(["\{source_len}-\{start}"]),
    @tactics.thenl(@tactics.conj_tac,@list.List([
      @int.asm_arith_tac,seq([exs(normal_fields+[prev]),arw([])]),
    ])),@logic.show_goal("remaining input")])
  let decrease = @tactics.prove(dec,project)
  let enter = @tactics.prove(init,project)
  let safe = @bool.mp(rule,@bool.conj(frozen,@bool.conj(decrease,enter)))
  @logic.record("gzip_concat_loop",@bool.gen_all(safe))
  {step,ranked:@bool.spec(r,frozen),safe,decrease,enter}
}

///|
priv struct Sequence {
  body : @kernel.Thm
  begin : @kernel.Thm
  iter : Iteration
  end : @kernel.Thm
}

///|
fn init_tac() -> @tactics.Tactic raise {
  seq([exs(["0",nil_bytes,original,as_word("x"),as_word("y"),source_len]),
    arw([thm("gpath"),thm("gprepend_nil"),thm("spec_gzip_into"),thm("zrest"),
      @arith.thm("SUB_0"),@arith.thm("ADD_CLAUSES"),@lists.thm("APPEND"),@lists.thm("LENGTH")]),
    @int.asm_arith_tac])
}

///|
fn prove_sequence(f : FunctionSpec,specs : Array[@kernel.Thm]) -> Sequence raise {
  let iter = rank_body(loop_proof(f,specs))
  let (before,_,tail) = split_loop(@wasm.code_of_wat(role(f.name).wat))
  let q = body_post("(\{f.post})")
  let env = module_vars+loop_vars+"∀ args : List[Value], "
  let piece = (name : String, p : String, code : Array[@kernel.Term], post : String,
               calls : Array[(Int,Array[String])], vcs : Array[@tactics.Tactic]) => {
    let t = tm(env+"sl_triple_g(gzip_spec(inst),fs,tabs,inst,\{q},\{p},(ops : List[B_e]),\{post},[\{q}])")
    let ops = @lists.mk_list(@list.List(code),@kernel.type_of(code[0]))
    @logic.sym_prove_term("gzip_concat_"+name,@kernel.vsubst(@list.List([(ops,tm("(ops : List[B_e])"))]),t),
      [],vcs,specs~,calls~,rws=@inflateproof.call_rules(),kind="lemma")
  }
  let pre = body_pre("(\{f.pre})","args",f.zeros())
  let initial = load_length(0,original,concat_req)
  let initial = (initial.0,initial.1.map(x=>x.replace_all(old="m0",new="x").replace_all(old="m1",new="y")))
  let begin = piece("enter",pre,before,init_state,[initial],[init_tac()])
  let end = piece("exit",end_state,tail,q,[],[
    seq([exs(normal_fields),arw([])]),
    seq([exs(normal_fields),@tactics.undisch_then(tm(path),t=>@tactics.mp_tac(t)),
      @tactics.undisch_then(tm(active_fits),t=>@tactics.mp_tac(t)),take_star(),arw(star_rules()),strip(),arw([])]),
  ])
  let combine = (a : @kernel.Thm,b : @kernel.Thm) => {
    let th = @drule.match_mp(thm("sl_seq_g"))(@bool.conj(a,b))
    @equal.conv_rule(@equal.rator_conv(@equal.rator_conv(@equal.rand_conv(
      @simp.pure_rewrite_conv(ths([@lists.thm("APPEND")]))))),th)
  }
  let open_ = (t : @kernel.Thm)=>@equal.conv_rule(@inflateproof.beta(),@bool.spec_all(t))
  let chain = combine(open_(begin),combine(iter.safe,open_(end)))
  let body = lemma("gzip_concat_body",f.body(),
    seq([gen(),@simp.pure_rewrite_tac(ths([thm(f.code())])),@logic.beta_goal(),
      @tactics.accept_tac(chain)]))
  { body,begin,iter,end }
}

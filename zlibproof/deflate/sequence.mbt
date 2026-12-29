///|
priv struct BoundBody {
  safe : @kernel.Thm
  bound : (@kernel.Thm,@kernel.Thm) -> @kernel.Thm raise
}

///|
fn link_body(f : FunctionSpec,chain : @kernel.Thm) -> @kernel.Thm raise {
  lemma("enc_"+f.name+"_body",f.body(),
    seq([gen(),@simp.pure_rewrite_tac(ths([thm(f.code())])),@logic.beta_goal(),
      @tactics.accept_tac(@equal.conv_rule(beta(),@bool.spec_all(chain)))]))
}

///|
fn prove_walk(funcs : Array[FunctionSpec], specs : Array[@kernel.Thm]) -> BoundBody raise {
  let f = pick(funcs,"blocks")
  let (step,steps) = loop_step(funcs,specs)
  let iter = rank_body(step)
  let (before,_,tail) = split_loop(@wasm.code_of_wat(role(f.name).wat))
  let body = tm(f.body())
  let a = @basics.strip_comb(@basics.strip_forall(body).1).1.to_array()
  let init = seq([exs([nil,source,head]),
    asimp([thm("enc_initial"),@lists.thm("LENGTH")]),@int.asm_arith_tac])
  let begin = segment("enc_blocks_enter",body,a[5],before,tm(init_state),vcs=[init])
  let end = segment("enc_blocks_exit",body,tm(end_state),tail,a[7],vcs=[arw([])])
  let proof = compose(@equal.conv_rule(beta(),begin),compose(iter.safe,@equal.conv_rule(beta(),end)))
  let safe = link_body(f,proof)
  let bound = (table : @kernel.Thm,ok : @kernel.Thm) => {
    let one = price(funcs,specs,@kernel.concl(step),steps,table,ok)
    let walk = loop_cost(iter,one,ok)
    prepend_bounds(ok,[(begin,@logic.term_of_bound(ok,begin)),(iter.safe,walk)],@logic.term_of_bound(ok,end))
  }
  {safe,bound}
}

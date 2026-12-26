// A parser may have consumed part of the current command. The new
// bit position must be covered by every successful continuation.

///|
fn sd_read_ahead() -> Unit raise {
  let seed = "(seed : \{bs})"
  let win = "(win : Num)"
  let c = "(c : \{bs})"
  let a = "(a : \{bs})"
  let out = "(out : \{bs})"
  let p = "(p : Num)"
  let ph = "(phase : Phase)"
  let t = "(t : StreamDecState)"
  let q = "(q : Num)"
  let w = "(width : Num)"
  let z = "(z : \{bs})"
  let nil = "(NIL : \{bs})"
  let input = "APPEND(APPEND(\{c},\{a}),\{z})"
  let state = "ZState(\{p},REVERSE(\{out}),\{ph})"
  let cmd = "SND(seed_command(\{seed},\{win},APPEND(\{c},\{z}),\{state}))"
  def(
    "sd_read_ahead",
    "sd_read_ahead(\{seed},\{win},\{c},\{out},\{p},\{ph},\{q}) == (∀ z : \{bs}, cursor(\{cmd}) == 0 || q <= cursor(\{cmd}))",
  )
  let pre = tm(
    "sd_boundary(\{t},\{seed},\{win},\{c},\{out},out,\{p},\{ph}) && \{p} <= \{q} && \{q}+\{w} == 8*LENGTH(APPEND(c,\{a})) && width < 8 && sd_read_ahead(seed,win,APPEND(c,a),out,p,phase,q)",
  )
  let facts = sd_fields(@kernel.assume_rule(pre))
  let enough = @bool.spec(tm(z), sd_unfold("sd_read_ahead", facts[4])[0])
  let partial = at("sd_partial_checkpoint", [
    seed, win, c, out, out, p, ph, t, a, nil, q, w,
  ])
  let proof = sd_apply(partial, facts, solve=g => {
    sd_under(
      g,
      [],
      seq([
        gen,
        @tactics.disch_then(h => {
          let keep = @bool.mp(
            at("sd_keeps_command", [seed, win, input, state]),
            h,
          )
          let progress = sd_unfold("advances", h)
          seq([
            rw([
              @lists.thm("APPEND_NIL"),
              @simp.pure_rewrite_rule(ths([thm("history")]))(keep),
            ]),
            seq(
              [facts[2], facts[3], enough, progress[0]].map(v => {
                @tactics.assume_tac(v)
              }),
            ),
            @int.asm_arith_tac,
          ])
        }),
      ]),
    )
  })
  let answer = @simp.pure_rewrite_rule(ths([@lists.thm("APPEND_NIL")]))(proof)
  let result = @bool.gen_all(@bool.disch(pre, answer))
  assert_true(@kernel.hyp(result).is_empty())
  @logic.record("sd_read_checkpoint", result, kind="theorem")
}

///|
fn sd_read_account() -> Unit raise {
  let args = sd_point_args()
  let view = args[2]
  let next = "(next : \{bs})"
  let seed = "(seed : \{bs})"
  let c = "(c : \{bs})"
  let a = "(a : \{bs})"
  let out = "(out : \{bs})"
  let p = "(p : Num)"
  let ph = "(phase : Phase)"
  let q = "(q : Num)"
  let w = "(width : Num)"
  let nil = "(NIL : \{bs})"
  let pre = tm(
    "sd_account(\{view},\{args[1]},\{args[7]},\{args[8]},\{args[9]},\{seed},\{c},\{out}) && " +
    "sd_boundary(t,seed,sd_at(next,44),c,out,out,\{p},\{ph}) && p <= \{q} && q+\{w} == 8*LENGTH(APPEND(c,\{a})) && width < 8 && " +
    "sd_read_ahead(seed,sd_at(next,44),APPEND(c,a),out,p,phase,q) && sd_command(\{next},seed,APPEND(c,a),out,NIL,p,q,phase) && " +
    "sd_history(next,seed,out) && sd_at(next,40) == sd_at(view,40) && sd_at(next,48) == le_bits(APPEND(c,a),q,width) && " +
    "sd_at(next,52) == width && sd_at(next,0) == sd_at(view,0)+LENGTH(a) && sd_at(next,4) == sd_at(view,4)",
  )
  let facts = sd_fields(@kernel.assume_rule(pre))
  let old = [view, args[1], seed, c, out, args[7], args[8], args[9]]
  let reader = sd_fields(sd_apply(at("sd_account_reader", old), facts))
  let resumed = sd_fields(
    sd_apply(
      sd_instance("sd_read_checkpoint", [("(win : Num)", "sd_at(\{next},44)")]),
      facts,
    ),
  )
  let laws = [
    @lists.thm("APPEND_NIL"),
    @lists.thm("LENGTH"),
    @arith.thm("ADD_CLAUSES"),
  ]
  let extension = @simp.rewrite_rule(ths(laws))(
    at("sd_account_extend", old + [a, nil, q, w, next, out, nil, p, ph]),
  )
  let proof = sd_apply(extension, facts + resumed, solve=g => {
    sd_under(g, [], rw([facts[8], reader[3]]))
  })
  let result = @bool.gen_all(@bool.disch(pre, proof))
  assert_true(@kernel.hyp(result).is_empty())
  @logic.record("sd_read_account", result, kind="theorem")
}

///|
/// If every successful completion still requires one more bit, the
/// finite walk with an empty suffix fails for every output limit.
fn sd_read_eof() -> Unit raise {
  let seed = "(seed : \{bs})"
  let win = "(win : Num)"
  let c = "(c : \{bs})"
  let out = "(out : \{bs})"
  let p = "(p : Num)"
  let ph = "(phase : Phase)"
  let t = "(t : StreamDecState)"
  let nil = "(NIL : \{bs})"
  let input = "APPEND(\{c},\{nil})"
  let state = "ZState(\{p},REVERSE(\{out}),\{ph})"
  let cmd = "SND(seed_command(\{seed},\{win},\{input},\{state}))"
  let pre = tm(
    "sd_boundary(\{t},\{seed},\{win},\{c},\{out},out,\{p},\{ph}) && sd_read_ahead(seed,win,c,out,p,phase,8*LENGTH(c)+1)",
  )
  let f = sd_fields(@kernel.assume_rule(pre))
  let enough = @bool.spec(tm(nil), sd_unfold("sd_read_ahead", f[1])[0])
  let fail = sd_under(
    tm("!advances(\{input},\{state},\{cmd})"),
    [enough],
    seq([
      rw([
        thm("advances"),
        thm("cursor"),
        @lists.thm("LENGTH_APPEND"),
        @lists.thm("LENGTH"),
      ]),
      @int.asm_arith_tac,
    ]),
  )
  let proof = sd_apply(
    at("sd_boundary_eof", [seed, win, c, out, out, p, ph, t]),
    f,
    solve=g => {
      sd_under(
        g,
        [],
        rw([
          thm("sd_walk"),
          arith("∀ i : Num, 1+i == SUC(i)"),
          thm("seed_walk"),
          thm("seed_step"),
          thm("commit_command"),
          fail,
          thm("resume_walk"),
          thm("finish_flate"),
        ]),
      )
    },
  )
  sd_closed(
    "sd_read_eof",
    @bool.list_mk_forall(
      @kernel.frees(pre),
      @bool.mk_imp(pre, @kernel.concl(proof)),
    ),
    @bool.genl(@kernel.frees(pre), @bool.disch(pre, proof)),
  )
}

// Cut the exported execution at one traversal of the extracted loop.
// No assumption about the number of traversals is needed.

///|
fn se_tick_obligation() -> @kernel.Term raise {
  let family = se_cursor()
  let after = abi_step_post(
    abi_advance().replace_all(
      old="inv(updated,",
      new="se_live(fmt,mode,preset,updated,",
    ),
  )
  let result = "(rc : Word[32]) => (after : " + regions + ") => (" + after + ")"
  let rp = @logic.body_post("se_step_answer(" + se_rc_env + result + ")")
  let iterate = "(∀ r : Num, sl_total_g(se_spec(inst),fs,s_tabs(s),inst," +
    rp +
    "," +
    family +
    "(r),(iteration : List[B_e])," +
    @logic.sa_false +
    ",[se_step_back(" +
    family +
    ",r)," +
    rp +
    "],b))"
  let goal = tm("∃ b : Num, " + gate_vars + "(" + se_accepted + iterate + ")")
  @kernel.vsubst(
    @list.List([
      (
        @kernel.rand(ops(validation_contract())[53]),
        tm("(iteration : List[B_e])"),
      ),
    ]),
    goal,
  )
}

///|
fn se_split_total(th : @kernel.Thm) -> Piece raise {
  let (safe, term) = @bool.conj_pair(
    @simp.pure_rewrite_rule(ths([thm("sl_total_g")]))(th),
  )
  { safe, term, }
}

///|
fn se_compose_tick(
  cfg : @kernel.Thm,
  live : @kernel.Thm,
  req : @kernel.Thm,
  clock : @kernel.Thm,
) -> @tactics.Tactic raise {
  let all = se_cfg + stream_params.map(v => "(" + v + ")")
  let apply = (t : @kernel.Thm) => {
    @bool.mp(
      se_spec_at(
        @bool.mp(@bool.mp(se_spec_at(t, all), cfg), live),
        se_env + se_step_args,
      ),
      req,
    )
  }
  let enter = apply(thm("se_step_prologue"))
  let body = apply(clock)
  let head = se_cursor()
  let point = @bool.mp(
    se_spec_at(
      @bool.mp(at("se_begin_cursor", all), live),
      se_env + se_step_args,
    ),
    req,
  )
  let env = [se_env[0], "s_tabs(" + se_env[2] + ")", inst]
  let ok = @bool.mp(at("se_module_specs", env), se_fields(req)[2])
  let b = tm("(b : Num)")
  let n = tm("(n : Num)")
  let code = ops(validation_contract())
  let imposed = parts(@basics.dest_forall(@kernel.concl(body)).1)
  let rp = imposed[4]
  let labels = @kernel.rand(imposed[8])
  let loop_rule = @bool.ispecl(
    @list.List(imposed[:5].to_owned() + [tm(head), imposed[7], labels, n, b]),
    thm("se_step_loop_total"),
  )
  let full = se_split_total(@bool.mp(@bool.mp(loop_rule, ok), body))
  let prefix = se_split_total(
    @bool.ispecl(@list.List([tm("(args : List[Value])"), rp, labels]), enter),
  )
  let p = prefix.exit_()
  let a = parts(@kernel.concl(full.safe))
  let safe = @bool.ispecl(
    @list.List(a[:6].to_owned() + [p] + a[6:].to_owned()),
    thm("sl_pre_g"),
  )
  let term = @bool.ispecl(
    @list.List(
      a[1:4].to_owned() +
      [a[5], p, a[6], @kernel.rand(@kernel.concl(full.term))],
    ),
    thm("sl_term_pre"),
  )
  let loop_body = Piece::{
    safe: se_accept(safe, [point, full.safe]),
    term: se_accept(term, [point, full.term]),
  }
  a[7] = rp
  let suffix = impossible(a, code[54:].to_owned())
  let run = prefix.join_with(loop_body, ok).join_with(suffix, ok)
  let pack = @simp.pure_rewrite_rule(
    ths([@equal.sym(thm("se_step_entry_code"))]),
  )
  let cost = pack(run.term)
  let args = parts(@kernel.concl(cost))
  let limit = tm("((n : Num)+32770)*((b : Num)+254)")
  let mono = @bool.ispecl(@list.List(args + [limit]), thm("enc_term_mono"))
  let le = @tactics.prove(
    @basics.dest_imp(@kernel.concl(mono)).0,
    seq([
      rw([
        arith("∀ n : Num, n+32769+1 == n+32770"),
        @arith.thm("LEFT_ADD_DISTRIB"),
      ]),
      @int.arith_tac,
    ]),
  )
  let done = @logic.total_g(pack(run.safe), @bool.mp(@bool.mp(mono, le), cost))
  seq([@tactics.gen_tac, @tactics.accept_tac(done)])
}

///|
fn se_enter_loop() -> Unit raise {
  let goal = @bool.mk_imp(se_tick_obligation(), se_entry_obligation())
  let _ = @logic.lemma_term(
    "se_entry_from_iteration",
    goal,
    @tactics.disch_then(
      @tactics.x_choose_then(tm("(b : Num)"))(clock => {
        seq([
          se_witness(["(b : Num)+254"]),
          gen,
          @tactics.disch_then(cfg => {
            @tactics.disch_then(live => {
              seq([
                gen,
                @tactics.disch_then(req => {
                  se_compose_tick(cfg, live, req, clock)
                }),
              ])
            })
          }),
        ])
      }),
    ),
    kind="theorem",
    doc="Composition of the verified prologue, the ranked body rule and the unreachable suffix. The premise requires a uniform bound and preservation of se_cursor for one traversal of the extracted instructions.",
  )
}

// Compose the five pieces of the literal step loop and supply its
// bound to the entry and export proofs.

///|
fn ta_extents() -> Unit raise {
  let state = "(state : " + bs + ")"
  let m = "(m : " + se_mem_ty + ")"
  let bind = [word("p"), state] + se_step_args[:6].to_owned() + [se_env[5], m]
  let image = "region_image(" + abi_regions("state", "buf") + ",outside,m)"
  let goal = tick_bind(bind) +
    "4 <= val(p) && 4 <= val(src) && 4 <= val(dst) && " +
    image +
    " → val(p)+LENGTH(state) <= mem_length(m) && val(src)+LENGTH(input) <= mem_length(m) && val(dst)+LENGTH(buf) <= mem_length(m)"
  let _ = lemma(
    "se_step_extents",
    goal,
    seq([
      rw(se_expand_image()),
      gen,
      @tactics.disch_then(data => {
        let h = se_fields(data)
        let owned = h[3]
        let proofs = [
          (word("p"), state),
          (word("src"), input_arg),
          (word("dst"), emit_buf),
        ].mapi((i, block) => {
          let end = @bool.mp(at("se_header_end", [block.0]), h[i])
          let ptr = @simp.rewrite_rule(
            ths([thm("serialise_i32_length"), arith("0 < 4"), end]),
          )(se_owned_range(owned, 2 * i, tm(m)))
          let payload = se_owned_range(owned, 2 * i + 1, tm(m))
          seq([@tactics.mp_tac(ptr), @tactics.mp_tac(payload), @int.arith_tac])
        })
        @tactics.thenl(
          @tactics.repeat_tac(@tactics.conj_tac),
          @list.List(proofs),
        )
      }),
    ]),
  )
}

///|
fn ta_require(
  cfg : @kernel.Thm,
  live : @kernel.Thm,
  ready : @kernel.Thm,
) -> @kernel.Thm raise {
  let c = se_fields(cfg)
  let v = se_fields(@simp.pure_rewrite_rule(ths([thm("se_live")]))(live))
  let a = se_fields(ready)
  let m = "EL((memidx : Num),s_mems((s : Wstore)))"
  let bind = [word("p"), "(state : " + bs + ")"] +
    se_step_args[:6].to_owned() +
    [se_env[5], m]
  let lens = se_fields(
    se_accept(at("se_step_extents", bind), [a[8], a[11], a[14], a[23]]),
  )
  let least = @bool.conjunct1(
    se_accept(at("se_abi_sizes", [ti_init, se_cfg[1]]), [c[1], v[0], v[1]]),
  )
  let base = ts_num("val(" + word("p") + ")+98656 <= " + te_mem, [
    least,
    lens[0],
  ])
  let addr = ts_num(ti_bound, [least, a[10]])
  se_pack(
    [a[2], c[1], c[0], a[10], base, addr, a[0], a[1]] +
    a[11:23].to_owned() +
    lens[1:].to_owned(),
  )
}

///|
fn ta_iteration(req : @kernel.Thm) -> @kernel.Thm raise {
  let bind = mod_args + se_cursor_args() + [ti_rank]
  let stage = (k : Int32) => {
    se_split_total(
      @bool.mp(tx_inst("se_traverse_" + k.to_string(), bind.map(tm)), req),
    )
  }
  let turn = stage(0)
    .then_(stage(1))
    .then_(stage(2))
    .then_(stage(3))
    .then_(stage(4))
    .then_(stage(5))
    .then_(stage(6))
  let a = parts(@kernel.concl(turn.safe))
  let origin = tm(se_cursor() + "(" + ti_rank + ")")
  let safe = tx_vars(
    a[:6].to_owned() + [origin] + a[6:].to_owned(),
    thm("sl_pre_g"),
  )
  let term = tx_vars(
    a[1:4].to_owned() +
    [a[5], origin, a[6], @kernel.rand(@kernel.concl(turn.term))],
    thm("sl_term_pre"),
  )
  let start = @basics.dest_conj(@basics.dest_imp(@kernel.concl(safe)).0).0
  let entered = tf_tac(
    start,
    seq([
      gen,
      @tactics.disch_tac,
      @tactics.match_mp_tac(thm("se_stage_enter")),
      arw([se_fields(req)[5]]),
    ]),
  )
  let p = Piece::{
    safe: se_accept(safe, [entered, turn.safe]),
    term: se_accept(term, [entered, turn.term]),
  }
  let all = tx_limit(p, "35000000000000", @bool.conjunct1(req))
  let eta = ths([@class.thm("ETA_AX")])
  let exp = ti_state.rev_fold(init=thm("se_reply"), (t, v) => {
    @kernel.abs_rule(tm(v), t)
  })
  let eq = @simp.pure_rewrite_rule(eta)(normal(exp))
  let raw = @simp.pure_rewrite_rule(ths([eq]))(all)
  let sub = [(tm("s_tabs(" + se_env[2] + ")"), tm(mod_args[1]))]
  @bool.gen(
    tm(ti_rank),
    @simp.pure_rewrite_rule(eta)(
      normal(@kernel.inst_rule(@list.List(sub), raw)),
    ),
  )
}

///|
fn ta_close() -> Unit raise {
  let _ = @logic.lemma_term(
    "se_iteration",
    se_tick_obligation(),
    seq([
      se_witness(["35000000000000"]),
      gen,
      @tactics.disch_then(cfg => {
        @tactics.disch_then(live => {
          seq([
            gen,
            @tactics.disch_then(ready => {
              let turn = ta_iteration(ta_require(cfg, live, ready))
              seq([
                @logic.beta_goal(),
                @simp.pure_rewrite_tac(ths([@class.thm("ETA_AX")])),
                @tactics.accept_tac(turn),
              ])
            }),
          ])
        })
      }),
    ]),
    kind="theorem",
    doc="One traversal of the exact loop body, including both backward branches and all returns, has a uniform finite reduction bound. The rank decreases on each backward branch.",
  )
  let _ = @logic.lemma_term(
    "se_step_entry_total",
    se_entry_obligation(),
    @tactics.accept_tac(
      @bool.mp(thm("se_entry_from_iteration"), thm("se_iteration")),
    ),
    kind="theorem",
  )
}

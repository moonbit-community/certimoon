// Supply an arbitrary, state-dependent return relation to the wrapper.
// The caller frame, read-only data and unused bytes are part of this
// relation. We keep the costs of the body and of the calls separate.

///|
let se_return_ty : String = "(Word[32]," + regions + ") -> Bool"

///|
let se_rc_env : String = "s,frame,memidx,outside,"

///|
fn se_entry_template(
  ps : Array[String],
  input : String,
  post : String,
  b : String,
  g : String,
) -> String {
  let p = "(" +
    se_fpre +
    "args == " +
    values(ps) +
    " && se_step_memory(" +
    se_rc_env +
    input +
    ",gs,ms,h))"
  let q = "se_step_answer(" + se_rc_env + post + ")"
  se_native_total(p, q, b, g~).replace_all(
    old=",fs,tabs,inst,",
    new=",fs,s_tabs(s),inst,",
  )
}

///|
fn se_lift_step() -> Unit raise {
  let ctx = "(s : Wstore),(frame : Wframe),(memidx : Num),(outside : " +
    heap +
    "),"
  let view = "(gs : List[Value]),(ms : Num),(h : " + heap + "))"
  let frame = "gs == gvals(s,frame) && ms == mem_length(EL(memidx,s_mems(s)))"
  def(
    "se_step_memory",
    "se_step_memory(" +
    ctx +
    "(initial : " +
    regions +
    ")," +
    view +
    " == (" +
    frame +
    " && se_image(initial,outside,h))",
  )
  def(
    "se_step_answer",
    "se_step_answer(" +
    ctx +
    "(returns : " +
    se_return_ty +
    "),(res : List[Value])," +
    view +
    " == (" +
    frame +
    " && (∃ rc : Word[32], ∃ after : " +
    regions +
    ", res == [V_num(ConstInt32(rc))] && returns(rc,after) && se_image(after,outside,h)))",
  )
  let vars = "∀ G : " +
    @logic.specs_ty +
    ", " +
    abi_context +
    step_regs[1:].to_owned().map(v => "∀ " + v + " : Word[32], ").join("") +
    "∀ initial : " +
    regions +
    ", ∀ returns : " +
    se_return_ty +
    ", ∀ b : Num, "
  let req = se_table_ok.replace_all(old="tabs", new="s_tabs(s)") +
    " && " +
    abi_native +
    " && " +
    abi_image("initial") +
    " && " +
    se_entry_template(step_regs, "initial", "returns", "b", "G")
  let run = "se_execution(24,fs,inst,s,frame,memidx,outside,stack," +
    values(step_regs) +
    ",returns,4+(9+(4+b)))"
  let goal = vars + req + " → " + run
  let env = [
    "(G : " + @logic.specs_ty + ")",
    se_env[0],
    "s_tabs(" + se_env[2] + ")",
    inst,
  ]
  let initial = "(initial : " + regions + ")"
  let relation = "(returns : " + se_return_ty + ")"
  let s = se_env[2:6].to_owned().join(",") + ","
  let fp = "se_step_memory(" + s + initial + ")"
  let ans = "se_step_answer(" + s + relation + ")"
  let v = env + step_regs.map(word) + [fp, ans, "(b : Num)"]
  let call = at("se_forward_total", v)
  let q = se_fields(
    @kernel.assume_rule(@basics.dest_imp(@kernel.concl(call)).0),
  )
  let arity = @tactics.prove(
    @kernel.concl(q[2]),
    seq([rw([thm("se_step_answer")]), arity_tac()]),
  )
  let _ = lemma(
    "se_step_into_run",
    goal,
    seq([
      gen,
      @tactics.disch_then(h => {
        let a = se_fields(h)
        let proof = se_accept(normal(call), [a[0], a[1], arity, normal(a[8])])
        let whole = se_spec_at(proof, [
          @logic.sa_false,
          "(NIL : List[" + @logic.sassn + "])",
          se_env[6],
          "f_locs(" + se_env[3] + ")",
        ])
        let (safe, term) = @bool.conj_pair(
          @simp.pure_rewrite_rule(ths([thm("sl_total_g")]))(whole),
        )
        let terms = parts(@kernel.concl(safe))
        let pre = seq([
          rw([thm("se_before"), thm("se_step_memory")]),
          strip,
          se_witness([values(step_regs)]),
          arw([]),
        ])
        let post = seq([
          rw([thm("se_after"), thm("se_step_answer")]),
          strip,
          arw([]),
          se_witness([word("rc"), "(after : " + regions + ")"]),
          arw([]),
        ])
        let close = seq([
          @tactics.match_mp_tac(thm("sl_triple_m_of_g")),
          se_witness([env[0]]),
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([
              @tactics.accept_tac(a[0]),
              seq([
                @tactics.match_mp_tac(thm("sl_conseq_g")),
                @tactics.exists_tac(terms[5]),
                @tactics.exists_tac(terms[7]),
                @tactics.exists_tac(terms[8]),
                @tactics.thenl(
                  @tactics.repeat_tac(@tactics.conj_tac),
                  @list.List([
                    pre,
                    @tactics.accept_tac(safe),
                    post,
                    @tactics.refl_tac,
                    seq([rw([@lists.thm("LENGTH")]), strip, @int.asm_arith_tac]),
                  ]),
                ),
              ]),
            ]),
          ),
        ])
        let cost = seq([
          @tactics.match_mp_tac(thm("sl_term_pre")),
          @tactics.exists_tac(terms[5]),
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([pre, @tactics.accept_tac(term)]),
          ),
        ])
        let accept = at(
          "se_call_adequacy",
          ["24"] +
          se_env[:7].to_owned() +
          [values(step_regs), initial, relation, "4+(9+(4+(b : Num)))"],
        )
        seq([
          @tactics.conv_tac(@simp.rewr_conv(thm("se_execution"))),
          @tactics.match_mp_tac(accept),
          @tactics.thenl(
            @tactics.repeat_tac(@tactics.conj_tac),
            @list.List(
              [close, cost] + a[2:8].to_owned().map(@tactics.accept_tac),
            ),
          ),
        ])
      }),
    ]),
    kind="theorem",
    doc="The native body obligation for index 26 suffices for whole-memory total execution of export 24, including all irreducible results.",
  )
}

///|
let se_step_args : Array[String] = [
  "(src : Word[32])",
  "(dst : Word[32])",
  "(table : Word[32])",
  "(input : " + bs + ")",
  "(buf : " + bs + ")",
  "(tab : " + bs + ")",
  "(off : Num)",
  "(pos : Num)",
  "(n : Num)",
  "(cap : Num)",
  "(action : Num)",
]

///|
let se_accepted : String = abi_context +
  abi_step_vars +
  "∀ n : Num, ∀ cap : Num, ∀ action : Num, " +
  "action <= 2 && (phase == 1 || (n == 0 && (if phase == 4 { action == 2 } else { action == 1 }))) && " +
  abi_step_ready() +
  " → "

///|
fn se_entry_obligation() -> @kernel.Term raise {
  let after = abi_step_post(
    abi_advance().replace_all(
      old="inv(updated,",
      new="se_live(fmt,mode,preset,updated,",
    ),
  )
  let result = "(rc : Word[32]) => (after : " + regions + ") => (" + after + ")"
  let view = se_entry_template(
    abi_step_actuals,
    abi_regions("state", "buf"),
    result,
    "(n+32770)*rate",
    "se_spec(inst)",
  )
  tm(
    "∃ rate : Num, " +
    stream_detail +
    abi_config +
    " → " +
    stream_live +
    " → (" +
    se_accepted +
    view +
    ")",
  )
}

///|
fn step_from_entry() -> Unit raise {
  let obligation = se_entry_obligation()
  let goal = @bool.mk_imp(obligation, expected_step_total())
  let grow = seq([rw([@arith.thm("LEFT_ADD_DISTRIB")]), @int.arith_tac])
  let rate = "(rate : Num)"
  let all = se_cfg + stream_params.map(v => "(" + v + ")")
  let base = "se_live(" + se_cfg.join(",") + ")"
  let _ = @logic.lemma_term(
    "se_step_from_entry",
    goal,
    @tactics.disch_then(
      @tactics.x_choose_then(tm(rate))(proof => {
        let step = seq([
          se_witness([rate + "+17"]),
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([
              @int.arith_tac,
              seq([
                gen,
                @tactics.disch_then(cfg => {
                  let init = @bool.mp(at("se_live_initial", se_cfg), cfg)
                  let steady = seq([
                    gen,
                    @tactics.disch_then(live => {
                      let obs = se_fields(
                        @bool.mp(at("se_live_observe", all), live),
                      )
                      let body = @bool.mp(
                        @bool.mp(se_spec_at(proof, all), cfg),
                        live,
                      )
                      let call = seq([
                        gen,
                        @tactics.disch_then(req => {
                          let hs = se_fields(req)
                          let total = @bool.mp(
                            se_spec_at(body, se_env + se_step_args),
                            req,
                          )
                          let ok = @bool.mp(
                            at("se_module_specs", [
                              se_env[0],
                              "s_tabs(" + se_env[2] + ")",
                              inst,
                            ]),
                            hs[2],
                          )
                          let pre = parts(@kernel.concl(hs[hs.length() - 1]))[0]
                          let actuals = [
                            se_env[7],
                            se_step_args[0],
                            "word(" + se_step_args[6] + ")",
                            "word(" + se_sample[0] + ")",
                            se_step_args[1],
                            "word(" + se_step_args[7] + ")",
                            "word(" + se_sample[2] + ")",
                            se_step_args[2],
                            "word(" + se_sample[1] + ")",
                          ]
                          let term = parts(
                            @basics.dest_forall(@kernel.concl(total)).1,
                          )
                          let result = parts(@basics.strip_abs(term[7]).1)[4]
                          let params = ["se_spec(" + inst + ")"].map(tm) +
                            se_env.map(tm) +
                            actuals[1:].to_owned().map(v => tm(word(v))) +
                            [pre, result, term[9]]
                          let rule = @bool.ispecl(
                            @list.List(params),
                            thm("se_step_into_run"),
                          )
                          let exec = se_accept(
                            rule,
                            [ok] +
                            hs[2:8].to_owned() +
                            [hs[hs.length() - 1], total],
                          )
                          se_mono_call(exec, grow, t => @tactics.accept_tac(t))
                        }),
                      ])
                      @tactics.thenl(
                        @tactics.repeat_tac(@tactics.conj_tac),
                        @list.List(obs.map(@tactics.accept_tac) + [call]),
                      )
                    }),
                  ])
                  seq([
                    se_witness([base]),
                    @tactics.thenl(
                      @tactics.conj_tac,
                      @list.List([@tactics.accept_tac(init), steady]),
                    ),
                  ])
                }),
              ]),
            ]),
          ),
        ])
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            @tactics.accept_tac(thm("se_step_short_total")),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                @tactics.accept_tac(thm("se_step_reject_total")),
                step,
              ]),
            ),
          ]),
        )
      }),
    ),
    kind="theorem",
    doc="Reduction of the step release goal to the total body contract at index 26. Both rejection theorems, the module, the export wrapper and the concrete invariant observations are discharged.",
  )
}

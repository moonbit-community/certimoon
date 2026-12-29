// Flush-schedule driver composition: arbitrary finite sequence of
// (chunk, do_sync_flush) entries with positive output capacities.

///|
let se_sync_queue_ty = "List[(\{bs},Bool)]"

///|
fn sync_queue_rules() -> Unit raise {
  let l = @lists.thm
  let q = "(q : \{se_sync_queue_ty})"
  let b = "(b : Bool)"
  let k = "(used : Num)"
  let p = @pair.thm
  def("se_sfront", "se_sfront(\{q}) == (if q == NIL { NIL } else { FST(HD(q)) })")
  def(
    "se_saction",
    "se_saction(\{q},\{b}) == (if q == NIL { 1 } else if SND(HD(q)) { 2 } else if b && TL(q) == NIL { 1 } else { 0 })",
  )
  def(
    "se_sretry",
    "se_sretry(\{q},k) == (if q == NIL { NIL } else { CONS((drop(k,FST(HD(q))),SND(HD(q))),TL(q)) })",
  )
  def(
    "se_seligible",
    "se_seligible(\{q},\{b},ph) == (ph == 1 || (ph == 2 && se_saction(q,b) == 1 && LENGTH(se_sfront(q)) == 0) || (ph == 4 && se_saction(q,b) == 2 && LENGTH(se_sfront(q)) == 0))",
  )
  let defs = [
      "se_sfront", "se_saction", "se_sretry", "sync_flat", "sync_flushes",
    ].map(thm) +
    [
      l("HD"),
      l("TL"),
      l("NOT_CONS_NIL"),
      l("APPEND"),
      l("APPEND_NIL"),
      l("LENGTH"),
      p("FST"),
      p("SND"),
      thm("crc_empty_slice"),
      thm("se_take_all"),
    ]
  let cases = @tactics.struct_cases_tac(
    @bool.ispec(tm(q), @ind_types.cases("list")),
  )
  let vars = "∀ q : \{se_sync_queue_ty}, ∀ b : Bool, "
  let _ = lemma(
    "se_saction_valid",
    vars + "se_saction(q,b) <= 2",
    seq([
      gen,
      cases,
      rw(defs),
      @tactics.repeat_tac(@class.cond_cases_tac),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "se_squeue_retry",
    "∀ q : \{se_sync_queue_ty}, ∀ k : Num, " +
    "APPEND(take(k,se_sfront(q)),sync_flat(se_sretry(q,k))) == sync_flat(q) && " +
    "LENGTH(se_sretry(q,k)) == LENGTH(q) && sync_flushes(se_sretry(q,k)) == sync_flushes(q)",
    seq([gen, cases, rw(defs + [l("APPEND_ASSOC"), thm("bulk_join")])]),
  )
  let _ = lemma(
    "se_sretry_length",
    "∀ q : \{se_sync_queue_ty}, ∀ k : Num, LENGTH(se_sfront(se_sretry(q,k))) == LENGTH(se_sfront(q))-k",
    seq([gen, cases, rw(defs + [thm("length_drop")]), @int.arith_tac]),
  )
  let _ = lemma(
    "se_sretry_finish",
    vars +
    "se_saction(q,b) == 1 → " +
    "se_seligible(se_sretry(q,LENGTH(se_sfront(q))),b,2) && se_sfront(q) == sync_flat(q) && sync_flushes(q) == 0",
    seq([
      gen,
      cases,
      rw([thm("se_seligible")] + defs),
      @tactics.repeat_tac(@class.cond_cases_tac),
      arw(defs + [arith("!(0 == 1) && !(2 == 1)")]),
      strip,
      arw(defs),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "se_sretry_sync",
    vars +
    "se_saction(q,b) == 2 → " +
    "se_seligible(se_sretry(q,LENGTH(se_sfront(q))),b,4) && " +
    "APPEND(se_sfront(q),sync_flat(TL(q))) == sync_flat(q) && " +
    "LENGTH(TL(q))+1 == LENGTH(q) && " +
    "sync_flushes(q) == SUC(sync_flushes(TL(q)))",
    seq([
      gen,
      cases,
      rw([thm("se_seligible")] + defs),
      @tactics.repeat_tac(@class.cond_cases_tac),
      arw(defs + [arith("!(0 == 2) && !(1 == 2)")]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "se_squeue_pop",
    vars +
    "se_saction(q,b) == 0 → " +
    "APPEND(se_sfront(q),sync_flat(TL(q))) == sync_flat(q) && " +
    "LENGTH(TL(q))+1 == LENGTH(q) && " +
    "sync_flushes(q) == sync_flushes(TL(q))",
    seq([
      gen,
      cases,
      rw(defs),
      @tactics.repeat_tac(@class.cond_cases_tac),
      arw(defs + [arith("!(1 == 0) && !(2 == 0)")]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "se_sync_driver_ready",
    "∀ q : \{se_sync_queue_ty}, ∀ b : Bool, ∀ n : Num, ∀ a : Num, ∀ ph : Num, " +
    "n == LENGTH(se_sfront(q)) && a == se_saction(q,b) && se_seligible(q,b,ph) → " +
    "a <= 2 && (ph == 1 || (n == 0 && (if ph == 4 { a == 2 } else { a == 1 })))",
    seq([
      rw([thm("se_seligible")]),
      strip,
      @tactics.mp_tac(at("se_saction_valid", [q, b])),
      arw([arith("!(2 == 4)")]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "se_sync_driver_budget",
    "∀ qs : \{se_sync_queue_ty}, ∀ q : \{se_sync_queue_ty}, ∀ seen : \{bs}, ∀ sent : \{bs}, ∀ t : Num, ∀ fl : Num, ∀ ph : Num, ∀ h : Num, " +
    "APPEND(seen,sync_flat(q)) == sync_flat(qs) && t+LENGTH(q) <= LENGTH(qs)+LENGTH(sent) && " +
    "fl+sync_flushes(q) == sync_flushes(qs)+(if ph == 4 { 1 } else { 0 }) && " +
    "(ph == 4 → 1 <= sync_flushes(q)) && " +
    "LENGTH(sent) <= sync_deflate_bound(LENGTH(seen),fl,h) → " +
    "t < LENGTH(qs)+sync_deflate_bound(LENGTH(sync_flat(qs)),sync_flushes(qs),h)+1",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.mp_tac(
        at("se_bound_mono", [
          "LENGTH((seen : \{bs}))",
          "LENGTH(sync_flat((qs : \{se_sync_queue_ty})))",
          "(h : Num)",
        ]),
      ),
      @tactics.first_assum(t => {
        @tactics.mp_tac(@equal.ap_term(tm("(LENGTH : (\{bs}) -> Num)"), t))
      }),
      rw([thm("sync_deflate_bound"), l("LENGTH_APPEND")]),
      @tactics.rule_assum_tac(
        @simp.rewrite_rule(ths([thm("sync_deflate_bound"), l("LENGTH_APPEND")])),
      ),
      @class.asm_cases_tac(tm("(ph : Num) == 4")),
      @tactics.pop_assum(h => {
        seq([
          @tactics.rule_assum_tac(@simp.rewrite_rule(ths([h]))),
          @tactics.assume_tac(h),
        ])
      }),
      arw([]),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
  let keep = "APPEND(seen,sync_flat(q)) == sync_flat(qs) && t+LENGTH(q) <= LENGTH(qs)+LENGTH(sent) && " +
    "fl+sync_flushes(q) == sync_flushes(qs)+(if ph0 == 4 { 1 } else { 0 }) && se_seligible(q,b,ph0)"
  let seen_next = "APPEND(seen,take(used,se_sfront(q)))"
  let queue_next = "(if status == 2 { se_sretry(q,used) } else { TL(q) })"
  let sent_next = "APPEND(sent,part)"
  let fl_next = "(if ph0 == 1 && se_saction(q,b) == 2 && (status == 4 || ph == 4) { fl+1 } else { fl })"
  let keep_next = "APPEND(\{seen_next},sync_flat(\{queue_next})) == sync_flat(qs) && " +
    "t+1+LENGTH(\{queue_next}) <= LENGTH(qs)+LENGTH(\{sent_next}) && " +
    "\{fl_next}+sync_flushes(\{queue_next}) == sync_flushes(qs)+(if ph == 4 { 1 } else { 0 }) && " +
    "se_seligible(\{queue_next},b,ph) && (LENGTH(se_sfront(q))-used == 0 || 0 < LENGTH(se_sfront(\{queue_next})))"
  let stat = "(ph0 == 4 → status == 4 || (status == 2 && ph == 4)) && " +
    "((status == 0 && ph == 3 && se_saction(q,b) == 1 && used == LENGTH(se_sfront(q))) || " +
    "(status == 1 && ph == 1 && se_saction(q,b) == 0 && used == LENGTH(se_sfront(q))) || " +
    "(status == 4 && ph == 1 && se_saction(q,b) == 2 && used == LENGTH(se_sfront(q))) || " +
    "(status == 2 && 0 < LENGTH(part) && (ph == 1 || (ph == 2 && se_saction(q,b) == 1 && used == LENGTH(se_sfront(q))) || (ph == 4 && se_saction(q,b) == 2 && used == LENGTH(se_sfront(q))))))"
  let info = (t : @kernel.Thm) => {
    seq([
      @tactics.mp_tac(t),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          @tactics.first_assum(h => @tactics.accept_tac(h)),
          @tactics.disch_then(h => @tactics.strip_assume_tac(h)),
        ]),
      ),
    ])
  }
  let fin = info(
    @simp.pure_rewrite_rule(ths([thm("se_seligible")]))(at("se_sretry_finish", [q, b])),
  )
  let syn = info(
    @simp.pure_rewrite_rule(ths([thm("se_seligible")]))(at("se_sretry_sync", [q, b])),
  )
  let pop = info(at("se_squeue_pop", [q, b]))
  let wait = @tactics.strip_assume_tac(at("se_squeue_retry", [q, k]))
  let small = arith(
    "!(0 == 1) && !(0 == 2) && !(0 == 4) && !(1 == 0) && !(1 == 2) && !(1 == 4) && !(2 == 0) && !(2 == 1) && !(2 == 4) && !(4 == 0) && !(4 == 1) && !(4 == 2) && !(3 == 4)",
  )
  let base = [
    small,
    thm("se_take_all"),
    l("LENGTH_APPEND"),
    @equal.gsym(l("APPEND_ASSOC")),
  ]
  let retry_base = [
    small,
    l("LENGTH_APPEND"),
    @equal.gsym(l("APPEND_ASSOC")),
  ]
  let norm_ph0 = seq([
    @tactics.try_tac(
      @tactics.undisch_then(tm("LENGTH(se_sfront(\{q})) == 0"), _ => @tactics.all_tac),
    ),
    @logic.subst_only("ph0"),
    @tactics.rule_assum_tac(@simp.rewrite_rule(ths([small]))),
  ])
  let eat_all = seq([
    @logic.subst_only("used"),
    @simp.pure_rewrite_tac(ths([thm("se_take_all")])),
  ])
  let six = [
    seq([norm_ph0, eat_all, fin, arw(base), @int.asm_arith_tac]),
    seq([norm_ph0, eat_all, pop, arw(base + [thm("se_seligible")]), @int.asm_arith_tac]),
    seq([norm_ph0, eat_all, syn, arw(base + [thm("se_seligible")]), @int.asm_arith_tac]),
    seq([norm_ph0, wait, arw(base + [thm("se_sretry_length"), thm("se_seligible")]), @int.asm_arith_tac]),
    seq([
      norm_ph0,
      wait,
      @logic.subst_only("used"),
      fin,
      @tactics.undisch_then(tm("se_sfront(\{q}) == sync_flat(\{q})"), _ => @tactics.all_tac),
      arw(retry_base),
      @int.asm_arith_tac,
    ]),
    seq([norm_ph0, wait, @logic.subst_only("used"), syn, arw(retry_base), @int.asm_arith_tac]),
  ]
  let _ = lemma(
    "se_sync_driver_tick",
    "∀ qs : \{se_sync_queue_ty}, ∀ q : \{se_sync_queue_ty}, ∀ b : Bool, ∀ t : Num, ∀ fl : Num, ∀ ph0 : Num, " +
    "∀ seen : \{bs}, ∀ sent : \{bs}, ∀ part : \{bs}, ∀ used : Num, ∀ status : Num, ∀ ph : Num, " +
    "\{keep} && \{stat} → " +
    "(if status == 0 { \{seen_next} == sync_flat(qs) && ph == 3 && \{fl_next} == sync_flushes(qs) } else { \{keep_next} })",
    @tactics.thenl(
      seq([rw([thm("se_seligible")]), strip]),
      @list.List(six + six + six),
    ),
    kind="theorem",
  )
  let _ = lemma(
    "se_sync_driver_status",
    "∀ q : \{se_sync_queue_ty}, ∀ b : Bool, ∀ n : Num, ∀ a : Num, ∀ cap : Num, ∀ ph0 : Num, ∀ used : Num, ∀ status : Num, ∀ ph : Num, ∀ filled : Num, ∀ part : \{bs}, " +
    "n == LENGTH(se_sfront(q)) && a == se_saction(q,b) && 0 < cap && " +
    "((status == 0 && a == 1 && used == n) || (status == 1 && a == 0 && used == n) || (status == 4 && a == 2 && used == n) || (status == 2 && LENGTH(part) == cap)) && " +
    "((status == 0 && ph == 3) || (status == 1 && ph == 1) || (status == 4 && ph == 1 && a == 2 && used == n && filled == 0) || (status == 2 && (ph == 1 || (ph == 2 && a == 1 && used == n) || (ph == 4 && a == 2 && used == n)))) && " +
    "(ph0 == 4 → status == 4 || (status == 2 && ph == 4)) → " +
    "\{stat}",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          @tactics.first_assum(h => @tactics.accept_tac(h)),
          seq([
            @tactics.first_x_assum(h => {
              if @basics.is_imp(@kernel.concl(h)) {
                @tactics.all_tac
              } else {
                @tactics.no_tac
              }
            }),
            @tactics.repeat_tac(
              @tactics.first_x_assum(h => {
                if @basics.is_disj(@kernel.concl(h)) {
                  @tactics.strip_assume_tac(h)
                } else {
                  @tactics.no_tac
                }
              }),
            ),
            arw([small]),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "se_seligible_flush_pos",
    "∀ q : \{se_sync_queue_ty}, ∀ b : Bool, se_seligible(q,b,4) → 1 <= sync_flushes(q)",
    seq([
      rw([thm("se_seligible")]),
      strip,
      @tactics.mp_tac(at("se_sretry_sync", [q, b])),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
}

///|
let sync_drive_witness : String = "(t : Num) => (state : \{bs}) => (queue : \{se_sync_queue_ty}) => (seen : \{bs}) => (sent : \{bs}) => " +
  "APPEND(seen,sync_flat(queue)) == sync_flat((qs : \{se_sync_queue_ty})) && " +
  "t+LENGTH(queue) <= LENGTH(qs)+LENGTH(sent) && " +
  "(∃ phase : Num, ∃ debt : Num, ∃ fl : Num, " +
  "fl+sync_flushes(queue) == sync_flushes(qs)+(if phase == 4 { 1 } else { 0 }) && " +
  "se_seligible(queue,(finish_last : Bool),phase) && (debt == 0 || 0 < LENGTH(se_sfront(queue))) && " +
  "(driver_inv : \{se_inv_type})(state,seen,sent,phase,true,debt,fl))"

///|
fn sync_drive_base(boot : @kernel.Thm, base : @kernel.Thm) -> @tactics.Tactic raise {
  let dirty = "(dirty : \{bs})"
  let law = se_spec_at(
    boot,
    se_env + [dirty, "(dict : Word[32])", "(has : Word[32])"],
  )
  let first = "se_initial(\{dirty}," + se_cfg.join(",") + ")"
  seq([
    gen,
    @tactics.disch_then(h => {
      let hs = se_fields(h)
      let ready = se_accept(@bool.ispec(tm(dirty), base), [hs[6], hs[8]])
      se_mono_call(@bool.mp(law, h), @int.arith_tac, answer => {
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            @tactics.accept_tac(@bool.conjunct1(answer)),
            seq([
              @tactics.exists_tac(tm(first)),
              rw([
                @bool.conjunct2(answer),
                @lists.thm("APPEND"),
                @lists.thm("LENGTH"),
                @arith.thm("ADD_CLAUSES"),
                @arith.thm("LE_REFL"),
              ]),
              se_witness(["1", "0", "0"]),
              rw([thm("se_seligible"), arith("!(1 == 4)"), @arith.thm("ADD_CLAUSES"), ready]),
            ]),
          ]),
        )
      })
    }),
  ])
}

///|
fn sync_drive_step(
  rule_ : @kernel.Thm,
  facts : Array[@kernel.Thm],
) -> @tactics.Tactic {
  let ph = "(phase : Num)"
  let fl = "(fl : Num)"
  let qs = "(qs : \{se_sync_queue_ty})"
  let queue = "(queue : \{se_sync_queue_ty})"
  let fin = "(finish_last : Bool)"
  let t_var = "(t : Num)"
  let seen = "(seen : \{bs})"
  let sent = "(sent : \{bs})"
  let overhead = "stream_overhead(" + se_cfg[0] + "," + se_cfg[2] + ")"
  seq([
    gen,
    @tactics.disch_then(h => {
      let (joined, more) = @bool.conj_pair(h)
      let (paid, some) = @bool.conj_pair(more)
      se_open([ph, "(debt : Num)", fl], entry => {
        let es = se_fields(entry)
        let (fl_eq, eligible, retry, inv) = (es[0], es[1], es[2], es[3])
        let state = se_fields(@drule.match_mp(rule_)(inv))
        let fl_pos = tf_tac(
          tm(ph + " == 4 → 1 <= sync_flushes(" + queue + ")"),
          seq([
            @tactics.disch_then(eq4 => {
              let e4 = @simp.pure_rewrite_rule(ths([eq4]))(eligible)
              @tactics.accept_tac(
                @bool.mp(at("se_seligible_flush_pos", [queue, fin]), e4),
              )
            }),
          ]),
        )
        let budget = se_accept(
          at("se_sync_driver_budget", [qs, queue, seen, sent, t_var, fl, ph, overhead]),
          [joined, paid, fl_eq, fl_pos, @simp.rewrite_rule(ths([]))(state[7])],
        )
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            @tactics.accept_tac(budget),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                @tactics.accept_tac(joined),
                seq([
                  gen,
                  @tactics.disch_then(req => {
                    let inputs = se_fields(req)
                    let ready = se_accept(
                      at("se_sync_driver_ready", [
                        queue, fin, se_sample[0], se_sample[1], ph,
                      ]),
                      [inputs[0], inputs[2], eligible],
                    )
                    let export_call = se_spec_at(
                      state[9],
                      se_env +
                      [
                        "(src : Word[32])",
                        "(dst : Word[32])",
                        "(table : Word[32])",
                        "(input : \{bs})",
                        "(buf : \{bs})",
                        "(tab : \{bs})",
                        "(off : Num)",
                        "(pos : Num)",
                        se_sample[0],
                        se_sample[2],
                        se_sample[1],
                      ],
                    )
                    let run = se_accept(
                      export_call,
                      se_fields(ready) + inputs[4:].to_owned(),
                    )
                    let more_time = seq([
                      @tactics.match_mp_tac(@arith.thm("LE_MULT2")),
                      @int.arith_tac,
                    ])
                    let pos = @bool.conjunct1(@bool.ispec(tm(t_var), facts[4]))
                    se_mono_call(run, more_time, answer => {
                      sync_drive_returns(
                        rule_,
                        facts[0],
                        budget,
                        joined,
                        paid,
                        fl_eq,
                        eligible,
                        inputs,
                        pos,
                        retry,
                        answer,
                      )
                    })
                  }),
                ]),
              ]),
            ),
          ]),
        )
      })(some)
    }),
  ])
}

///|
fn sync_drive_returns(
  rule_ : @kernel.Thm,
  fmt : @kernel.Thm,
  budget : @kernel.Thm,
  joined : @kernel.Thm,
  paid : @kernel.Thm,
  fl_eq : @kernel.Thm,
  eligible : @kernel.Thm,
  inputs : Array[@kernel.Thm],
  positive : @kernel.Thm,
  retry_input : @kernel.Thm,
  answer : @kernel.Thm,
) -> @tactics.Tactic raise {
  let names = [
    "(updated : \{bs})",
    "(used : Num)",
    "(part : \{bs})",
    "(status : Num)",
  ]
  let extra = [
    "(next_phase : Num)", "(filled : Num)", "(drained : Num)", "(pending_end : Num)",
  ]
  let qs = "(qs : \{se_sync_queue_ty})"
  let queue = "(queue : \{se_sync_queue_ty})"
  let fin = "(finish_last : Bool)"
  let t_var = "(t : Num)"
  let fl = "(fl : Num)"
  let ph = "(phase : Num)"
  let seen = "(seen : \{bs})"
  let sent = "(sent : \{bs})"
  let chunk = "se_sfront(" + queue + ")"
  se_open(names, observed => {
    let o = se_fields(observed)
    let same = o[:9].to_owned().map(h => @tactics.accept_tac(h))
    let next = se_open(extra, change => {
      let c = se_fields(change)
      let cap = @simp.pure_rewrite_rule(ths([@equal.sym(inputs[1])]))(positive)
      let status = se_accept(
        at(
          "se_sync_driver_status",
          [queue, fin] + se_sample + [ph, names[1], names[3], extra[0], extra[1], names[2]],
        ),
        [inputs[0], inputs[2], cap, o[8], c[7], c[9]],
      )
      let slice = se_accept(
        at("se_driver_slice", [
          names[1],
          se_sample[0],
          "(off : Num)",
          "(input : \{bs})",
          chunk,
        ]),
        [o[1], inputs[3]],
      )
      let keep = @simp.rewrite_rule(
        ths([slice, inputs[0], inputs[2], retry_input]),
      )(c[6])
      let tick = se_accept(
        at(
          "se_sync_driver_tick",
          [qs, queue, fin, t_var, fl, ph, seen, sent, names[2], names[1], names[3], extra[0]],
        ),
        [joined, paid, fl_eq, eligible, status],
      )
      let result = @simp.rewrite_rule(ths([]))(
        se_fields(@drule.match_mp(rule_)(keep))[8],
      )
      let done = @tactics.disch_then(h => {
        let hs = se_fields(h)
        let full = @simp.pure_rewrite_rule(ths([hs[0], hs[2]]))(@bool.mp(result, hs[1]))
        let proof = @drule.match_mp(thm("se_done_inverse"))(@bool.conj(fmt, full))
        seq([rw([hs[0], proof]), @tactics.mp_tac(budget), @int.arith_tac])
      })
      let retry = @tactics.disch_then(h => {
        let now = se_fields(h)
        let fl_next = "(if phase == 1 && se_saction(queue,finish_last) == 2 && (status == 4 || next_phase == 4) { fl+1 } else { fl })"
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            @tactics.accept_tac(now[0]),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                @tactics.accept_tac(now[1]),
                seq([
                  se_witness([extra[0], "LENGTH(" + chunk + ")-(used : Num)", fl_next]),
                  @tactics.accept_tac(se_pack([now[2], now[3], now[4], keep])),
                ]),
              ]),
            ),
          ]),
        )
      })
      @tactics.thenl(
        seq([@tactics.mp_tac(tick), @class.cond_cases_tac]),
        @list.List([done, seq([rw([]), retry])]),
      )
    })(o[9])
    seq([
      se_witness(names),
      @tactics.thenl(
        @tactics.repeat_tac(@tactics.conj_tac),
        @list.List(same + [next]),
      ),
    ])
  })(answer)
}

///|
fn sync_driver_composition() -> Unit raise {
  let start = init_image_claim()
  let steps = expected_step_total()
  let finish = expected_sync_roundtrip()
  let goal = @bool.mk_imp(start, @bool.mk_imp(steps, finish))
  let _ = @logic.lemma_term(
    "se_sync_driver_from_exports",
    goal,
    @tactics.disch_then(boot => {
      @tactics.disch_then(step => {
        let bound = @bool.conjunct2(@bool.conjunct2(step))
        @tactics.x_choose_then(tm("(rate : Num)"))(r => {
          seq([
            gen,
            @tactics.disch_then(valid => {
              let facts = se_fields(valid)
              let cfg = facts[:4].to_owned()
              let begin = se_accept(se_spec_at(boot, se_cfg), cfg)
              let witness = se_accept(
                se_spec_at(@bool.conjunct2(r), se_cfg),
                cfg,
              )
              @tactics.x_choose_then(tm("(driver_inv : \{se_inv_type})"))(law => {
                let (base, iter) = @bool.conj_pair(law)
                let collapse = ["se_sfront", "se_sretry", "se_saction"].map(n => {
                  @equal.gsym(thm(n))
                })
                let enter = seq([
                  se_witness(["(rate : Num)+" + se_init_cost, sync_drive_witness]),
                  @logic.beta_goal(),
                  @simp.pure_rewrite_tac(ths(collapse)),
                ])
                seq([
                  enter,
                  @tactics.thenl(
                    @tactics.conj_tac,
                    @list.List([
                      @int.arith_tac,
                      @tactics.thenl(
                        @tactics.conj_tac,
                        @list.List([
                          sync_drive_base(begin, base),
                          sync_drive_step(iter, facts),
                        ]),
                      ),
                    ]),
                  ),
                ])
              })(witness)
            }),
          ])
        })(bound)
      })
    }),
    kind="theorem",
    doc="Flush-schedule driver composition rule: arbitrary finite sequences of Continue and SyncFlush chunks followed by Finish complete within the flush-adjusted call and byte bounds and invert against the format decoder.",
  )
}

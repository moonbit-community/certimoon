///|
let sd_state_vars : String = "∀ rep : \{sd_rep}, ∀ seed : \{bs}, ∀ c : \{bs}, ∀ out : \{bs}, " +
  "∀ cs : \{sd_queue}, ∀ state : \{bs}, ∀ v : StreamDecState, "

///|
let sd_event_vars = "∀ last : Bool, ∀ size : Num, ∀ rc : Num, ∀ next : \{bs}, ∀ x : \{bs}, ∀ y : \{bs}, "

///|
let sd_event = "sd_answer(rep,state,seed,v,dec_offer(cs),size,last,rc,next,x,y)"

///|
let sd_carry = "APPEND(c,x),APPEND(out,y)"

///|
let sd_more = "stream_queue(cs,rc == 2,LENGTH(x))"

///|
let sd_remain = "stream_queue(cs,true,LENGTH(x))"

///|
let sd_finished = "sd_final(seed,\{sd_carry},rc,\{sd_remain})"

///|
fn sd_fact(
  name : String,
  args : Array[String],
  tac : @tactics.Tactic,
) -> @tactics.Tactic raise {
  seq([
    @tactics.mp_tac(at(name, args)),
    @tactics.thenl(
      @tactics.ants_tac,
      @list.List([tac, @tactics.disch_then(t => @tactics.strip_assume_tac(t))]),
    ),
  ])
}

///|
fn sd_driver_rules() -> Unit raise {
  let l = @lists.thm
  let seed = "(seed : \{bs})"
  let v = "(v : StreamDecState)"
  let t = "(t : StreamDecState)"
  let cs = "(cs : \{sd_queue})"
  let c = "(c : \{bs})"
  let o = "(out : \{bs})"
  let x = "(x : \{bs})"
  let y = "(y : \{bs})"
  let rc = "(rc : Num)"
  let size = "(size : Num)"
  let empty = lemma(
    "sd_take_nil",
    "∀ k : Num, take(k,(NIL : \{bs})) == NIL",
    seq([@nums.induct_tac, rw([@wasm.thm("take")])]),
  )
  let defs = [
    thm("dec_offer"),
    thm("stream_queue"),
    thm("stream_flat"),
    l("HD"),
    l("TL"),
    l("NOT_CONS_NIL"),
    l("APPEND"),
    l("APPEND_ASSOC"),
    thm("bulk_join"),
    empty,
  ]
  let _ = lemma(
    "sd_queue_suffix",
    "∀ cs : \{sd_queue}, ∀ k : Num, " +
    "APPEND(take(k,dec_offer(cs)),stream_flat(stream_queue(cs,true,k))) == stream_flat(cs)",
    seq([
      gen,
      @tactics.struct_cases_tac(@bool.ispec(tm(cs), @ind_types.cases("list"))),
      rw(defs),
    ]),
  )
  let _ = lemma(
    "sd_queue_input",
    "∀ cs : \{sd_queue}, " +
    "APPEND(dec_offer(cs),stream_flat(stream_queue(cs,false,LENGTH(dec_offer(cs))))) == stream_flat(cs)",
    seq([
      gen,
      @tactics.struct_cases_tac(@bool.ispec(tm(cs), @ind_types.cases("list"))),
      rw(defs),
    ]),
  )
  let last = "(last : Bool)"
  def(
    "sd_legal",
    "sd_legal(\{cs},\{last}) == ((!(cs == NIL) || last) && " +
    "(last → stream_flat(stream_queue(cs,true,LENGTH(dec_offer(cs)))) == NIL))",
    doc="EOF may accompany the last nonempty slice. An exhausted input queue supplies EOF on an empty slice.",
  )
  let _ = lemma(
    "sd_retry_step",
    "∀ v : StreamDecState, ∀ cs : \{sd_queue}, ∀ last : Bool, ∀ size : Num, " +
    "∀ rc : Num, ∀ x : \{bs}, ∀ y : \{bs}, ∀ t : StreamDecState, " +
    "sd_legal(cs,last) && dec_step(v,dec_offer(cs),size,last,rc,x,y,t) && (rc == 1 || rc == 2) → " +
    "dec_step(v,dec_offer(cs),size,cs == NIL,rc,x,y,t)",
    seq([
      rw([thm("sd_legal"), thm("dec_step")]),
      strip,
      @tactics.try_tac(
        @logic.solve(seq([@tactics.undisch_tac(tm("!(last : Bool)")), arw([])])),
      ),
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
  def(
    "sd_final",
    "sd_final(\{seed},\{c},\{o},\{rc},\{cs}) == " +
    "((rc == 0 && (∀ z : \{bs}, ∀ limit : Num, spec_flate_dict_into(seed,APPEND(c,z),LENGTH(out)+limit) == Ok(out,LENGTH(c)))) || " +
    "(rc == 4294967295 && (∀ limit : Num, spec_flate_dict_into(seed,APPEND(c,stream_flat(cs)),LENGTH(out)+limit) == Invalid)))",
  )
  let next = "dec_trace(seed,\{sd_carry},t)"
  let wait = "((rc == 1 || rc == 2) && APPEND(x,stream_flat(\{sd_more})) == stream_flat(cs) && " +
    "(∃ t : StreamDecState, \{next} && sd_live(rep,next,seed,t) && dec_rank(t,\{sd_more}) < dec_rank(v,cs)))"
  let finish = "(APPEND(x,stream_flat(\{sd_remain})) == stream_flat(cs) && \{sd_finished})"
  let advance = [seed, c, o, v, x, y, t, "dec_offer(\{cs})", size, last, rc]
  let terminal = [seed, "APPEND(\{c},\{x})", "APPEND(\{o},\{y})", t]
  let suffix = "stream_flat(stream_queue(\{cs},true,LENGTH(\{x})))"
  let point = "dec_step(\{v},dec_offer(\{cs}),\{size},\{last},\{rc},\{x},\{y},\{t})"
  let done = seq([
    @tactics.disj1_tac,
    @tactics.conj_tac,
    @tactics.try_tac(
      @logic.solve(@tactics.first_assum(u => @tactics.accept_tac(u))),
    ),
    rw([thm("sd_final")]),
    arw([arith("!(0 == 4294967295)")]),
    @tactics.first(
      @list.List([
        seq([
          @tactics.match_mp_tac(thm("dec_trace_complete")),
          @tactics.exists_tac(tm(t)),
          arw([]),
        ]),
        seq([
          @tactics.mp_tac(at("dec_trace_reject", terminal + [suffix])),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              seq([
                @tactics.conj_tac,
                @tactics.first(
                  @list.List([
                    @tactics.first_assum(u => @tactics.match_accept_tac(u)),
                    seq([arw([]), @simp.asm_simp_tac(ths([thm("sd_legal")]))]),
                  ]),
                ),
              ]),
              arw([]),
            ]),
          ),
        ]),
      ]),
    ),
  ])
  let pending = seq([
    @tactics.disj2_tac,
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        arw([]),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            seq([
              arw([arith("!(1 == 2)"), thm("sd_queue_input")]),
              @tactics.first_assum(u => @tactics.accept_tac(u)),
            ]),
            seq([
              @tactics.exists_tac(tm(t)),
              @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.first(
                @list.List([
                  @tactics.first_assum(u => @tactics.accept_tac(u)),
                  @logic.solve(
                    seq([@tactics.first_assum(@tactics.match_mp_tac), arw([])]),
                  ),
                  seq([
                    @tactics.match_mp_tac(thm("dec_rank_decreases")),
                    sd_witness([size, y]),
                    rw([thm("dec_scheduled")]),
                    @tactics.repeat_tac(@tactics.conj_tac),
                    @tactics.first(
                      @list.List([
                        @tactics.first_assum(u => @tactics.accept_tac(u)),
                        @logic.solve(
                          seq([
                            @tactics.match_mp_tac(thm("sd_retry_step")),
                            @tactics.exists_tac(tm(last)),
                            @tactics.repeat_tac(@tactics.conj_tac),
                            @tactics.first(
                              @list.List([
                                @tactics.first_assum(u => @tactics.accept_tac(u)),
                                arw([]),
                              ]),
                            ),
                          ]),
                        ),
                        arw([]),
                      ]),
                    ),
                  ]),
                ]),
              ),
            ]),
          ]),
        ),
      ]),
    ),
  ])
  let _ = lemma(
    "sd_schedule_event",
    sd_state_vars +
    sd_event_vars +
    "dec_trace(seed,c,out,v) && sd_legal(cs,last) && 0 < size && \{sd_event} → \{finish} || \{wait}",
    seq([
      rw([thm("sd_answer")]),
      gen,
      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
      sd_fact("dec_trace_next", advance, arw([])),
      @tactics.first_assum(u => {
        if @logic.head_name(@kernel.concl(u)) == "sd_legal" {
          @tactics.assume_tac(
            @bool.conjunct2(@simp.rewrite_rule(ths([thm("sd_legal")]))(u)),
          )
        } else {
          @tactics.no_tac
        }
      }),
      @tactics.first_assum(u => {
        if @basics.aconv(@kernel.concl(u), tm(point)) {
          @tactics.mp_tac(u)
        } else {
          @tactics.no_tac
        }
      }),
      rw([thm("dec_step")]),
      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
      @tactics.mp_tac(at("sd_queue_suffix", [cs, "LENGTH(\{x})"])),
      @tactics.first_assum(u => {
        if @basics.is_eq(@kernel.concl(u)) &&
          @logic.head_name(@equal.lhs(@kernel.concl(u))) == "take" {
          rw([u])
        } else {
          @tactics.no_tac
        }
      }),
      @tactics.disch_tac,
      @tactics.try_tac(@logic.solve(pending)),
      @tactics.try_tac(@logic.solve(done)),
      @logic.show_goal("event"),
    ]),
    kind="theorem",
    doc="A nonterminal observation strictly decreases the driver rank. A terminal observation gives exactly the one-shot result, retaining the unconsumed suffix.",
  )
}

///|
let sd_driver_statement : String = "∀ seed : \{bs}, ∀ cs : \{sd_queue}, ∀ tail : \{bs}, 40704 <= LENGTH(tail) → " +
  "sd_drive(SUC(LENGTH(cs)+2064*LENGTH(stream_flat(cs))),seed,NIL,NIL,cs,APPEND(sd_initial,tail))"

///|
fn sd_induction() -> Unit raise {
  let rep = "(rep : \{sd_rep})"
  let state = "(state : \{bs})"
  let v = "(v : StreamDecState)"
  let cs = "(cs : \{sd_queue})"
  let seed = "(seed : \{bs})"
  let c = "(c : \{bs})"
  let o = "(out : \{bs})"
  let t = "(t : StreamDecState)"
  let x = "(x : \{bs})"
  let y = "(y : \{bs})"
  let size = "(size : Num)"
  let rc = "(rc : Num)"
  let next = "(next : \{bs})"
  let inputs = [rep, seed, c, o, cs, state, v]
  let event = inputs + ["(last : Bool)", size, rc, next, x, y]
  let queue = "stream_queue(\{cs},\{rc} == 2,LENGTH(\{x}))"
  let later = [
    rep,
    seed,
    "APPEND(\{c},\{x})",
    "APPEND(\{o},\{y})",
    queue,
    next,
    t,
  ]
  let answer = "(rc : Num) => (next : \{bs}) => (x : \{bs}) => (y : \{bs}) => " +
    "(APPEND(x,stream_flat(\{sd_remain})) == stream_flat(cs) && \{sd_finished}) || " +
    "((rc == 1 || rc == 2) && APPEND(x,stream_flat(\{sd_more})) == stream_flat(cs) && " +
    "sd_drive(n,seed,\{sd_carry},\{sd_more},next))"
  let recursion_eq = "(sd_drive : (Num,\{bs},\{bs},\{bs},\{sd_queue},\{bs}) -> Bool)(0,seed,c,out,cs,state) == false && " +
    "sd_drive(SUC(n),seed,c,out,cs,state) == (∀ last : Bool, ∀ size : Num, sd_legal(cs,last) && 0 < size → " +
    "sd_call(state,seed,dec_offer(cs),size,last,\{answer}))"
  let eq = @recursion.new_recursive_definition(@nums.thm("num_RECURSION"))(
    tm(recursion_eq),
  )
  @logic.record(
    "sd_drive",
    eq,
    kind="definition",
    doc="Every positive output offer and every placement of the next slice must admit a bounded call. Its result either finishes with the exact one-shot answer or continues on precisely the unconsumed queue. Zero fuel cannot succeed.",
  )
  let solve = @logic.solve
  let close = @tactics.first_assum(u => @tactics.accept_tac(u))
  let induction = seq([
    @tactics.disj2_tac,
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        arw([]),
        @tactics.thenl(
          @tactics.conj_tac,
          @list.List([
            close,
            seq([
              @tactics.first_assum(u => {
                @tactics.mp_tac(@bool.ispecl(@list.List(later.map(tm)), u))
              }),
              @tactics.thenl(
                @tactics.ants_tac,
                @list.List([
                  seq([
                    @tactics.repeat_tac(@tactics.conj_tac),
                    @tactics.first(@list.List([close, @int.asm_arith_tac])),
                  ]),
                  rw([]),
                ]),
              ),
            ]),
          ]),
        ),
      ]),
    ),
  ])
  let more = seq([
    rw([eq]),
    gen,
    @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
    gen,
    @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
    @tactics.first_assum(u => {
      if @logic.head_name(@kernel.concl(u)) == "sd_active" {
        @tactics.match_mp_tac(@simp.rewrite_rule(ths([thm("sd_active")]))(u))
      } else {
        @tactics.no_tac
      }
    }),
    @tactics.exists_tac(tm(v)),
    @tactics.thenl(
      @tactics.conj_tac,
      @list.List([
        close,
        seq([
          @logic.beta_goal(),
          gen,
          @tactics.disch_tac,
          sd_fact("sd_schedule_event", event, arw([])),
          @tactics.first(
            @list.List([
              solve(seq([@tactics.disj1_tac, @tactics.conj_tac, close])),
              induction,
            ]),
          ),
        ]),
      ]),
    ),
  ])
  let _ = lemma(
    "sd_driver_induction",
    "∀ n : Num, " +
    sd_state_vars +
    "sd_active(rep) && sd_live(rep,state,seed,v) && dec_trace(seed,c,out,v) && dec_rank(v,cs) < n → " +
    "sd_drive(n,seed,c,out,cs,state)",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([rw([arith("∀ n : Num, !(n < 0)")]), more]),
    ),
    kind="theorem",
  )
  let _ = lemma(
    "sd_driver_from_step",
    "(∃ rep : \{sd_rep}, sd_active(rep)) → (\{sd_driver_statement})",
    seq([
      strip,
      @tactics.match_mp_tac(thm("sd_driver_induction")),
      sd_witness([rep, "dec_start(\{seed})"]),
      @tactics.thenl(
        @tactics.repeat_tac(@tactics.conj_tac),
        @list.List([
          close,
          seq([
            rw([thm("sd_live")]),
            @tactics.disj1_tac,
            @tactics.exists_tac(tm("(tail : \{bs})")),
            arw([]),
          ]),
          rw([thm("dec_trace_start")]),
          seq([
            rw(["dec_rank", "dec_start", "dec_credit"].map(thm)),
            @int.arith_tac,
          ]),
        ]),
      ),
    ]),
    kind="theorem",
    doc="Conditional composition for arbitrary chunk queues, including empty chunks and retries. The active native-call contract is still a premise.",
  )
}

///|
fn sd_composition() -> Unit raise {
  let _ = lemma(
    "sd_init_live",
    "∀ rep : \{sd_rep}, ∀ seed : \{bs}, ∀ tail : \{bs}, ∀ len : Word[32], ∀ header : \{bs}, " +
    "40960 <= val(len) && 40704 <= LENGTH(tail) → " +
    "sd_live(rep,APPEND(SND(sd_init(len,word(0),header)),tail),seed,dec_start(seed))",
    seq([
      strip,
      rw([thm("sd_live")]),
      @tactics.disj1_tac,
      @tactics.exists_tac(tm("(tail : \{bs})")),
      arw([
        thm("sd_init"),
        thm("sd_initial_for"),
        @words.thm("VAL_WORD_0"),
        arith("!(2 < 0)"),
        arith("∀ n : Num, (n < 40960) == !(40960 <= n)"),
        @pair.thm("SND"),
      ]),
    ]),
    kind="theorem",
  )
  let step = tm("sd_controls && (∃ rep : \{sd_rep}, sd_active(rep))")
  let active = @bool.conjunct2(@kernel.assume_rule(step))
  let driver = @bool.mp(thm("sd_driver_from_step"), active)
  let composition = @bool.conj(thm("inflate_init_total"), driver)
  @logic.record(
    "sd_chunk_from_step",
    @bool.disch(step, composition),
    kind="theorem",
    doc="The implication from the whole step contract to initialization and all finite schedules. The implication alone does not discharge the step contract.",
  )
}

// A caller never knows the final input length at Continue. Relate a
// completed prefix to every possible nonempty continuation instead.
// Once a full block slides, the loop must accept at least one more byte
// before it is allowed to finish.

///|
let event_vars : String = "∀ m : Num, ∀ hist : \{bs}, ∀ xs : \{bs}, ∀ c : Num, ∀ r : Num, ∀ piece : \{bs}, ∀ y : Num, ∀ s : Num, "

///|
let event_args : Array[String] = [
  "(m : Num)",
  "(hist : " + bs + ")",
  "(xs : " + bs + ")",
  "(c : Num)",
  "(r : Num)",
  "(piece : " + bs + ")",
  "(y : Num)",
  "(s : Num)",
]

///|
fn local_path_rules() -> Unit raise {
  let l = @lists.thm
  let tail = "(tail : \{bs})"
  let rest = "(out : \{bs})"
  let xs = event_args[2]
  let full = "APPEND(\{xs},\{tail})"
  let head = "∀ xs : \{bs}, ∀ tail : \{bs}, LENGTH(xs) == 32768 && 0 < LENGTH(tail) → "
  def(
    "se_path",
    "se_path((m : Num),(hist : \{bs}),(xs : \{bs}),(c : Num),(r : Num),(wire : \{bs})) == " +
    "((m == 0 && wire == spec_store_blocks(xs)) || " +
    "(m == 1 && (∃ k : Num, se_fast_blocks(k,hist,xs,c,r,wire))) || " +
    "(m == 2 && (∃ k : Num, se_std_blocks(k,hist,xs,c,r,wire))))",
  )
  def(
    "se_event",
    "se_event((m : Num),(hist : \{bs}),(xs : \{bs}),(c : Num),(r : Num),(piece : \{bs}),(y : Num),(s : Num),(last : Bool)) == " +
    "((m == 0 && piece == store_block((if last { 1 } else { 0 }),xs) && y == 0 && s == 0) || " +
    "(m == 1 && (∃ ts : List[FixedToken], enc_plan(hist,xs,NIL,c,r,last,ts,piece,y,s))) || " +
    "(m == 2 && (∃ rate : Num, enc_std_plan(hist,xs,NIL,c,r,last,rate,piece,y,s))))",
  )
  let _ = lemma(
    "se_long_partition",
    head +
    "enc_part(\{full}) == xs && enc_rest(\{full}) == tail && !(LENGTH(xs) == LENGTH(\{full})) && " +
    "spec_store_blocks(\{full}) == APPEND(store_block(0,xs),spec_store_blocks(tail))",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      have(
        "LENGTH(\{full}) > 32768",
        seq([rw([l("LENGTH_APPEND")]), @int.asm_arith_tac]),
      ),
      have(
        "!(32768 == LENGTH(\{full}))",
        seq([rw([l("LENGTH_APPEND")]), @int.asm_arith_tac]),
      ),
      @tactics.mp_tac(@bool.conjunct1(at("enc_peel", [full, "0"]))),
      @tactics.mp_tac(at("store_slice", [xs, tail])),
      arw([thm("enc_part"), thm("enc_rest"), thm("enc_last")]),
      @tactics.disch_then(h => rw([h])),
      arw([]),
    ]),
  )
  let _ = lemma(
    "se_short_partition",
    "∀ xs : \{bs}, LENGTH(xs) <= 32768 → " +
    "enc_part(xs) == xs && spec_store_blocks(xs) == store_block(1,xs)",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      have("!(LENGTH(\{xs}) > 32768)", @int.asm_arith_tac),
      @tactics.mp_tac(@bool.conjunct1(at("enc_peel", [xs, "0"]))),
      arw([thm("enc_part"), thm("enc_last")]),
    ]),
  )
  let path = "se_path(m,hist,xs,c,r,piece)"
  let slide = "se_path(m,hist,APPEND(xs,tail),c,r,APPEND(piece,out))"
  let more = "se_path(m,xs,tail,y,s,out)"
  let end = "se_event(m,hist,xs,c,r,piece,y,s,true)"
  let block = "se_event(m,hist,xs,c,r,piece,y,s,false)"
  let plans = [("se_fast_blocks", active_ts), ("se_std_blocks", "(rate : Num)")]
  let small = arith(
    "!(0 == 1) && !(0 == 2) && !(1 == 0) && !(1 == 2) && !(2 == 0) && !(2 == 1)",
  )
  let finish = plans.map(p => {
    seq([
      arw([small]),
      @tactics.exists_tac(tm("SUC(0)")),
      @simp.once_rewrite_tac(ths([thm(p.0)])),
      arw([]),
      se_witness([p.1] + event_args[5:].to_owned()),
      arw([]),
    ])
  })
  let _ = lemma(
    "se_event_last",
    event_vars + "LENGTH(xs) <= 32768 && \{end} → \{path}",
    @tactics.thenl(
      seq([
        gen,
        rw([thm("se_event"), thm("se_path")]),
        @tactics.disch_then(h => {
          seq([
            @tactics.strip_assume_tac(
              @bool.mp(at("se_short_partition", [xs]), @bool.conjunct1(h)),
            ),
            @tactics.strip_assume_tac(@bool.conjunct2(h)),
          ])
        }),
      ]),
      @list.List([arw([])] + finish),
    ),
    kind="theorem",
  )
  let add = plans.map(p => {
    seq([
      arw([small]),
      @tactics.disch_then(h => @tactics.strip_assume_tac(h)),
      @tactics.exists_tac(tm("SUC((k : Num))")),
      @simp.once_rewrite_tac(ths([thm(p.0)])),
      arw([]),
      se_witness([p.1] + event_args[5:].to_owned()),
      arw([]),
      @tactics.exists_tac(tm(rest)),
      arw([]),
    ])
  })
  let _ = lemma(
    "se_event_prepend",
    event_vars +
    "∀ tail : \{bs}, ∀ out : \{bs}, " +
    "(LENGTH(xs) == 32768 && 0 < LENGTH(tail)) && \{block} → \{more} → \{slide}",
    @tactics.thenl(
      seq([
        gen,
        rw([thm("se_event"), thm("se_path")]),
        @tactics.disch_then(h => {
          seq([
            @tactics.strip_assume_tac(
              @bool.mp(at("se_long_partition", [xs, tail]), @bool.conjunct1(h)),
            ),
            @tactics.strip_assume_tac(@bool.conjunct2(h)),
          ])
        }),
      ]),
      @list.List([seq([arw([small]), @tactics.disch_tac, arw([])])] + add),
    ),
    kind="theorem",
  )
}

///|
let prefix_vars : String = "∀ seed : \{bs}, ∀ lead : \{bs}, ∀ wire : \{bs}, "

///|
let prefix_holds = "se_prefix(m,seed,lead,wire,hist,c,r)"

///|
fn prefix_rules() -> Unit raise {
  let l = @lists.thm
  let xs = event_args[2]
  let piece = event_args[5]
  let tail = "(tail : \{bs})"
  let out = "(out : \{bs})"
  let a = event_args
  let seed = "(seed : \{bs})"
  let lead = "(lead : \{bs})"
  let wire = "(wire : \{bs})"
  let nil = "(NIL : \{bs})"
  let owner = [a[0], seed, lead, wire, a[1], a[3], a[4]]
  let budget = "8*LENGTH(wire)+r <= 8*(LENGTH(lead)+5*j)"
  let bound = "r < 8 && c < EXP(2,r) && (∃ j : Num, LENGTH(lead) == 32768*j && \{budget})"
  let update = "se_event(m,hist,xs,c,r,piece,y,s,false)"
  let after = "se_prefix(m,seed,APPEND(lead,xs),APPEND(wire,piece),xs,y,s)"
  let condition = "(lead == NIL || 0 < LENGTH(tail))"
  def(
    "se_prefix",
    "se_prefix(" +
    owner.join(",") +
    ") == (\{bound} && (∀ tail : \{bs}, ∀ out : \{bs}, " +
    "\{condition} && se_path(m,hist,tail,c,r,out) → se_trace(m,seed,APPEND(lead,tail),APPEND(wire,out))))",
  )
  let _ = lemma(
    "se_prefix_init",
    "∀ m : Num, ∀ seed : \{bs}, se_prefix(m,seed,NIL,NIL,enc_window(seed,NIL),0,0)",
    seq([
      rw([
        thm("se_prefix"),
        l("LENGTH"),
        l("APPEND"),
        thm("se_path"),
        thm("se_trace"),
      ]),
      gen,
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
      @tactics.exists_tac(tm("0")),
      @int.arith_tac,
    ]),
  )
  let _ = lemma(
    "se_prefix_finish",
    event_vars +
    prefix_vars +
    "\{prefix_holds} && (lead == NIL || 0 < LENGTH(xs)) && LENGTH(xs) <= 32768 && se_event(m,hist,xs,c,r,piece,y,s,true) → " +
    "se_trace(m,seed,APPEND(lead,xs),APPEND(wire,piece))",
    seq([
      gen,
      @tactics.disch_then(h => {
        let data = se_fields(h)
        let context = @simp.pure_rewrite_rule(ths([thm("se_prefix")]))(data[0])
        let rest = se_accept(at("se_event_last", a), [data[2], data[3]])
        @tactics.accept_tac(
          se_accept(se_spec_at(se_fields(context)[3], [xs, piece]), [
            data[1],
            rest,
          ]),
        )
      }),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "se_event_budget",
    event_vars +
    "∀ q : Num, ∀ limit : Num, " +
    "r < 8 && 8*q+r <= 8*limit && \{update} → " +
    "s < 8 && y < EXP(2,s) && 8*(q+LENGTH(piece))+s <= 8*(limit+LENGTH(xs)+5)",
    @tactics.thenl(
      seq([
        gen,
        rw([thm("se_event")]),
        @tactics.disch_then(h => @tactics.strip_assume_tac(h)),
      ]),
      @list.List(
        [
          seq([
            arw([thm("store_block_length")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @int.asm_arith_tac,
          ]),
          ..[
            ("enc_plan_bound", active_ts, "enc_price(\{active_ts})"),
            ("enc_std_plan_bound", "(rate : Num)", "(rate : Num)"),
          ].map(p => {
            seq([
              @tactics.mp_tac(
                at(p.0, [
                  a[1],
                  xs,
                  nil,
                  a[3],
                  a[4],
                  "false",
                  p.1,
                  piece,
                  a[6],
                  a[7],
                ]),
              ),
              arw([l("LENGTH"), @arith.thm("ADD_CLAUSES")]),
              @tactics.disch_then(h => @tactics.strip_assume_tac(h)),
              @tactics.mp_tac(
                at("fast_cost_bound", [
                  "false",
                  a[4],
                  "(q : Num)",
                  "(limit : Num)",
                  "LENGTH(\{xs})",
                  p.2,
                ]),
              ),
              arw([]),
              @int.asm_arith_tac,
            ])
          }),
        ],
      ),
    ),
  )
  let slide = @tactics.disch_then(h => {
    let data = se_fields(h)
    let context = se_fields(
      @simp.pure_rewrite_rule(ths([thm("se_prefix")]))(data[0]),
    )
    let expand = se_open(["(j : Num)"], ledger => {
      let length = @bool.conjunct1(ledger)
      let sum = "LENGTH(\{lead})+5*(j : Num)"
      let carry = se_accept(
        at("se_event_budget", a + ["LENGTH(\{wire})", sum]),
        [context[0], @bool.conjunct2(ledger), data[2]],
      )
      let c = se_fields(carry)
      let progress = seq([
        @tactics.exists_tac(tm("SUC((j : Num))")),
        @tactics.mp_tac(length),
        @tactics.mp_tac(data[1]),
        @tactics.mp_tac(c[2]),
        rw([l("LENGTH_APPEND")]),
        @int.arith_tac,
      ])
      let continue_ = seq([
        gen,
        @tactics.disch_then(more => {
          let (pos, remaining) = @bool.conj_pair(more)
          let tailpos = @tactics.prove(
            @bool.mk_imp(
              @kernel.concl(data[1]),
              @bool.mk_imp(@kernel.concl(pos), tm("0 < LENGTH(\{tail})")),
            ),
            seq([
              rw([@equal.gsym(l("LENGTH_EQ_NIL")), l("LENGTH_APPEND")]),
              @int.arith_tac,
            ]),
          )
          let pos = @bool.mp(@bool.mp(tailpos, data[1]), pos)
          let prepend = se_accept(at("se_event_prepend", a + [tail, out]), [
            @bool.conj(data[1], pos),
            data[2],
          ])
          let earlier = se_spec_at(context[3], [
            "APPEND(\{xs},\{tail})",
            "APPEND(\{piece},\{out})",
          ])
          let nonempty = @bool.mp(
            @tactics.prove(
              @bool.mk_imp(
                @kernel.concl(data[1]),
                @basics.dest_conj(@basics.dest_imp(@kernel.concl(earlier)).0).0,
              ),
              seq([rw([l("LENGTH_APPEND")]), @int.arith_tac]),
            ),
            data[1],
          )
          let total = se_accept(earlier, [
            nonempty,
            @bool.mp(prepend, remaining),
          ])
          @tactics.accept_tac(
            @simp.pure_rewrite_rule(ths([l("APPEND_ASSOC")]))(total),
          )
        }),
      ])
      @tactics.thenl(
        seq([rw([thm("se_prefix")]), @tactics.repeat_tac(@tactics.conj_tac)]),
        @list.List([
          @tactics.accept_tac(c[0]),
          @tactics.accept_tac(c[1]),
          progress,
          continue_,
        ]),
      )
    })
    expand(context[2])
  })
  let _ = lemma(
    "se_prefix_slide",
    event_vars +
    prefix_vars +
    "\{prefix_holds} && LENGTH(xs) == 32768 && \{update} → \{after}",
    seq([gen, slide]),
    kind="theorem",
  )
}

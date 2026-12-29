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

///|
fn sync_prefix_rules() -> Unit raise {
  let l = @lists.thm
  let a = @arith.thm
  let seed = "(seed : \{bs})"
  let lead = "(lead : \{bs})"
  let wire = "(wire : \{bs})"
  let hist = "(hist : \{bs})"
  let raw = "(raw : \{bs})"
  let xs = event_args[2]
  let piece = event_args[5]
  let input = "(input : \{bs})"
  let nil = "(NIL : \{bs})"
  let flushes = "(flushes : Num)"
  let debt = "(debt : Num)"
  let m = event_args[0]
  let c = event_args[3]
  let r = event_args[4]
  let y = event_args[6]
  let s = event_args[7]
  def(
    "se_slide_window",
    "se_slide_window(\{hist},\{raw}) == drop(LENGTH(hist)+LENGTH(raw)-32768,APPEND(hist,raw))",
  )
  let sw = "se_slide_window(\{hist},\{raw})"
  let _ = lemma(
    "se_slide_window_nil",
    "∀ hist : \{bs}, LENGTH(hist) <= 32768 → se_slide_window(hist,NIL) == hist",
    seq([
      strip,
      have("LENGTH(\{hist})+0-32768 == 0", @int.asm_arith_tac),
      arw([thm("se_slide_window"), l("LENGTH"), l("APPEND_NIL"), @wasm.thm("drop")]),
    ]),
  )
  let _ = lemma(
    "se_slide_window_full",
    "∀ hist : \{bs}, ∀ raw : \{bs}, LENGTH(raw) == 32768 → \{sw} == raw",
    seq([
      strip,
      have("LENGTH(\{hist})+32768-32768 == LENGTH(\{hist})", @int.arith_tac),
      arw([thm("se_slide_window"), thm("store_slice")]),
    ]),
  )
  let _ = lemma(
    "se_slide_window_length",
    "∀ hist : \{bs}, ∀ raw : \{bs}, LENGTH(hist) <= 32768 && LENGTH(raw) <= 32768 → " +
    "LENGTH(\{sw}) == se_min(LENGTH(hist)+LENGTH(raw),32768) && LENGTH(\{sw}) <= 32768",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      rw([thm("se_slide_window"), thm("length_drop"), l("LENGTH_APPEND"), thm("se_min")]),
      @class.cond_cases_tac,
      @int.asm_arith_tac,
    ]),
  )
  let drop_append = lemma(
    "se_drop_append_le",
    "∀ xs : \{bs}, ∀ ys : \{bs}, ∀ k : Num, k <= LENGTH(xs) → drop(k,APPEND(xs,ys)) == APPEND(drop(k,xs),ys)",
    @tactics.thenl(
      @lists.list_induct_tac,
      @list.List([
        seq([
          rw([l("LENGTH"), l("APPEND")]),
          strip,
          have("(k : Num) == 0", @int.asm_arith_tac),
          arw([@wasm.thm("drop"), l("APPEND")]),
        ]),
        seq([
          gen,
          @tactics.thenl(
            @tactics.struct_cases_tac(
              @bool.spec(tm("(k : Num)"), @nums.thm("num_CASES")),
            ),
            @list.List([
              rw([@wasm.thm("drop")]),
              seq([
                rw([l("LENGTH"), l("APPEND"), @wasm.thm("drop"), l("TL"), a("LE_SUC")]),
                @tactics.disch_tac,
                @tactics.first_assum(t => @tactics.match_mp_tac(t)),
                arw([]),
              ]),
            ]),
          ),
        ]),
      ]),
    ),
  )
  let _ = lemma(
    "se_slide_window_slice",
    "∀ hist : \{bs}, ∀ raw : \{bs}, LENGTH(hist) <= 32768 && LENGTH(raw) <= 32768 → " +
    "\{sw} == APPEND(drop(LENGTH(hist)-(se_min(LENGTH(hist)+LENGTH(raw),32768)-LENGTH(raw)),hist),raw)",
    seq([
      strip,
      rw([thm("se_slide_window"), thm("se_min")]),
      @tactics.thenl(
        @class.cond_cases_tac,
        @list.List([
          seq([
            have("LENGTH(\{hist})+LENGTH(\{raw})-32768 == 0", @int.asm_arith_tac),
            have("LENGTH(\{hist})-(LENGTH(\{hist})+LENGTH(\{raw})-LENGTH(\{raw})) == 0", @int.asm_arith_tac),
            arw([@wasm.thm("drop")]),
          ]),
          seq([
            have("LENGTH(\{hist})-(32768-LENGTH(\{raw})) == LENGTH(\{hist})+LENGTH(\{raw})-32768", @int.asm_arith_tac),
            have(
              "drop(LENGTH(\{hist})+LENGTH(\{raw})-32768,APPEND(\{hist},\{raw})) == APPEND(drop(LENGTH(\{hist})+LENGTH(\{raw})-32768,\{hist}),\{raw})",
              seq([@tactics.match_mp_tac(drop_append), @int.asm_arith_tac]),
            ),
            arw([]),
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "se_slide_window_suffix",
    "∀ seed : \{bs}, ∀ lead : \{bs}, ∀ past : \{bs}, ∀ hist : \{bs}, ∀ raw : \{bs}, " +
    "APPEND(seed,lead) == APPEND(past,hist) → " +
    "(∃ past1 : \{bs}, APPEND(seed,APPEND(lead,raw)) == APPEND(past1,se_slide_window(hist,raw)))",
    seq([
      strip,
      rw([thm("se_slide_window")]),
      se_witness([
        "APPEND((past : \{bs}),take(LENGTH(\{hist})+LENGTH(\{raw})-32768,APPEND(\{hist},\{raw})))",
      ]),
      rw([@equal.gsym(l("APPEND_ASSOC")), thm("bulk_join")]),
      arw([l("APPEND_ASSOC")]),
    ]),
  )
  let _ = lemma(
    "se_store_as_emitted",
    "∀ wire : \{bs}, ∀ xs : \{bs}, ∀ stop : Bool, " +
    "APPEND(wire,store_block((if stop { 1 } else { 0 }),xs)) == " +
    "APPEND(enc_padded(wire,0,0+EXP(2,0)*(if stop { 1 } else { 0 })),APPEND(APPEND(store_le16(LENGTH(xs)),store_le16(65535-LENGTH(xs))),xs))",
    seq([
      gen,
      @class.asm_cases_tac(tm("(stop : Bool)")),
      arw([
        thm("store_block"),
        thm("store_header"),
        thm("enc_padded"),
        arith("!(5 < 0) && 0+EXP(2,0)*1 == 1 && 0+EXP(2,0)*0 == 0"),
        @equal.gsym(l("APPEND_ASSOC")),
        l("APPEND"),
      ]),
    ]),
  )
  let _ = lemma(
    "se_sync_as_emitted",
    "∀ wire : \{bs}, ∀ c : Num, ∀ r : Num, " +
    "APPEND(wire,sync_marker(c,r)) == " +
    "APPEND(enc_padded(wire,r,c+EXP(2,r)*(if false { 1 } else { 0 })),APPEND(APPEND(store_le16(LENGTH((NIL : \{bs}))),store_le16(65535-LENGTH((NIL : \{bs})))),NIL))",
    seq([
      gen,
      rw([
        thm("sync_marker"),
        thm("enc_padded"),
        thm("store_le16"),
        l("LENGTH"),
        l("APPEND_NIL"),
        a("MULT_CLAUSES"),
        a("ADD_CLAUSES"),
        a("SUB_0"),
      ]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      have("(word(65535) : Word[8]) == word(255)", seq([
        @tactics.conv_tac(@words.word_reduce_conv),
        rw([]),
      ])),
      @class.asm_cases_tac(tm("5 < \{r}")),
      arw([@equal.gsym(l("APPEND_ASSOC")), l("APPEND")]),
    ]),
  )
  let event_emitted = lemma(
    "se_event_std_emitted",
    event_vars +
    "∀ seed : \{bs}, ∀ input : \{bs}, ∀ lead : \{bs}, ∀ wire : \{bs}, ∀ stop : Bool, ∀ past : \{bs}, " +
    "APPEND(seed,lead) == APPEND(past,hist) && r < 8 && c < EXP(2,r) && (m == 0 → r == 0 && c == 0) && " +
    "LENGTH(xs) <= 32768 && LENGTH(APPEND(lead,xs)) <= LENGTH(input) && " +
    "se_event(m,hist,xs,c,r,piece,y,s,stop) → " +
    "enc_std_emitted(seed,input,lead,wire,c,r,xs,APPEND(wire,piece),y,s,stop)",
    seq([
      gen,
      rw([thm("se_event")]),
      @tactics.disch_then(h => {
        let hs = se_fields(h)
        @tactics.thenl(
          @tactics.strip_assume_tac(hs[6]),
          @list.List([
            seq([
              have("(r : Num) == 0 && (c : Num) == 0", seq([
                @tactics.mp_tac(hs[3]),
                arw([]),
              ])),
              arw([thm("se_store_as_emitted")]),
              @tactics.match_mp_tac(thm("enc_std_emitted_stored")),
              arw([hs[4], hs[5], arith("0 < 8 && 0 < EXP(2,0)")]),
            ]),
            seq([
              have(
                "enc_plan(\{hist},\{xs},\{wire},\{c},\{r},(stop : Bool),\{active_ts},APPEND(\{wire},\{piece}),\{y},\{s})",
                seq([
                  @tactics.mp_tac(
                    at("se_plan_append", [
                      wire, hist, xs, nil, piece, "(stop : Bool)", y, s, c, r, active_ts,
                    ]),
                  ),
                  arw([l("APPEND_NIL")]),
                ]),
              ),
              have(
                "enc_std_plan(\{hist},\{xs},\{wire},\{c},\{r},(stop : Bool),enc_price(\{active_ts}),APPEND(\{wire},\{piece}),\{y},\{s})",
                seq([rw([thm("enc_std_plan")]), @tactics.disj1_tac, se_witness([active_ts]), arw([])]),
              ),
              @tactics.match_mp_tac(thm("enc_std_plan_emitted")),
              se_witness([hist, "enc_price(\{active_ts})", "(past : \{bs})"]),
              arw([hs[0], hs[5]]),
            ]),
            seq([
              have(
                "enc_std_plan(\{hist},\{xs},\{wire},\{c},\{r},(stop : Bool),(rate : Num),APPEND(\{wire},\{piece}),\{y},\{s})",
                seq([
                  @tactics.mp_tac(
                    at("se_std_plan_append", [
                      wire, hist, xs, nil, piece, "(stop : Bool)", y, s, c, r, "(rate : Num)",
                    ]),
                  ),
                  arw([l("APPEND_NIL")]),
                ]),
              ),
              @tactics.match_mp_tac(thm("enc_std_plan_emitted")),
              se_witness([hist, "(rate : Num)", "(past : \{bs})"]),
              arw([hs[0], hs[5]]),
            ]),
          ]),
        )
      }),
    ]),
  )
  let marker_next = lemma(
    "se_marker_std_prefix",
    "∀ seed : \{bs}, ∀ input : \{bs}, ∀ lead : \{bs}, ∀ wire : \{bs}, ∀ c : Num, ∀ r : Num, " +
    "r < 8 && c < EXP(2,r) && LENGTH(lead) <= LENGTH(input) && " +
    "enc_std_prefix(seed,input,lead,wire,c,r) → " +
    "enc_std_prefix(seed,input,lead,APPEND(wire,sync_marker(c,r)),0,0)",
    seq([
      strip,
      have(
        "enc_std_emitted(\{seed},\{input},\{lead},\{wire},\{c},\{r},NIL,APPEND(\{wire},sync_marker(\{c},\{r})),0,0,false)",
        seq([
          @simp.pure_rewrite_tac(ths([thm("se_sync_as_emitted")])),
          @tactics.match_mp_tac(thm("enc_std_emitted_stored")),
          arw([l("APPEND_NIL"), l("LENGTH"), arith("0 <= 32768")]),
        ]),
      ),
      @tactics.mp_tac(
        at("enc_std_prefix_next", [
          seed, input, lead, wire, c, r, nil, "APPEND(\{wire},sync_marker(\{c},\{r}))", "0", "0", "false",
        ]),
      ),
      arw([l("APPEND_NIL")]),
    ]),
  )
  let sp_args = [m, seed, lead, wire, hist, c, r, flushes, raw, debt]
  let sp = "se_sync_prefix(" + sp_args.join(",") + ")"
  def(
    "se_sync_prefix",
    sp +
    " == (r < 8 && c < EXP(2,r) && (m == 0 → r == 0 && c == 0) && (∃ past : \{bs}, APPEND(seed,lead) == APPEND(past,hist)) && " +
    "(∃ j : Num, 32768*j <= LENGTH(lead) && 8*LENGTH(wire)+r <= 8*(LENGTH(lead)+5*j+12*flushes) && " +
    "(j == 0 || 32768*j < LENGTH(lead) || 0 < LENGTH(raw) || 0 < debt)) && " +
    "(∀ input : \{bs}, LENGTH(lead) <= LENGTH(input) → enc_std_prefix(seed,input,lead,wire,c,r)))",
  )
  let _ = lemma(
    "se_sync_prefix_init",
    "∀ m : Num, ∀ seed : \{bs}, se_sync_prefix(m,seed,NIL,NIL,enc_window(seed,NIL),0,0,0,NIL,0)",
    seq([
      gen,
      @simp.pure_rewrite_tac(ths([thm("se_sync_prefix")])),
      @tactics.thenl(
        @tactics.repeat_tac(@tactics.conj_tac),
        @list.List([
          @int.arith_tac,
          seq([@tactics.conv_tac(@calc_num.num_reduce_conv), rw([])]),
          rw([]),
          seq([
            rw([thm("enc_window"), l("LENGTH"), l("APPEND_NIL")]),
            se_witness(["take(LENGTH(\{seed})-32768,\{seed})"]),
            rw([thm("bulk_join")]),
          ]),
          seq([rw([l("LENGTH")]), @tactics.exists_tac(tm("0")), @int.arith_tac]),
          rw([thm("enc_std_prefix_empty")]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "se_sync_prefix_fill",
    "∀ m : Num, ∀ seed : \{bs}, ∀ lead : \{bs}, ∀ wire : \{bs}, ∀ hist : \{bs}, ∀ c : Num, ∀ r : Num, " +
    "∀ flushes : Num, ∀ raw : \{bs}, ∀ debt : Num, ∀ added : \{bs}, ∀ n : Num, " +
    "\{sp} && (debt == 0 || 0 < n) → " +
    "se_sync_prefix(m,seed,lead,wire,hist,c,r,flushes,APPEND(raw,added),n-LENGTH(added))",
    seq([
      gen,
      @simp.pure_rewrite_tac(ths([thm("se_sync_prefix")])),
      @tactics.disch_then(h => @tactics.strip_assume_tac(h)),
      @tactics.thenl(
        @tactics.repeat_tac(@tactics.conj_tac),
        @list.List([
          arw([]),
          arw([]),
          arw([]),
          seq([se_witness(["(past : \{bs})"]), arw([])]),
          seq([se_witness(["(j : Num)"]), arw([l("LENGTH_APPEND")]), @int.asm_arith_tac]),
          arw([]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "se_sync_prefix_slide",
    event_vars +
    prefix_vars +
    "∀ flushes : Num, ∀ debt : Num, " +
    "se_sync_prefix(m,seed,lead,wire,hist,c,r,flushes,xs,debt) && 0 < debt && LENGTH(xs) == 32768 && " +
    "se_event(m,hist,xs,c,r,piece,y,s,false) → " +
    "se_sync_prefix(m,seed,APPEND(lead,xs),APPEND(wire,piece),xs,y,s,flushes,NIL,debt)",
    seq([
      gen,
      @simp.pure_rewrite_tac(ths([thm("se_sync_prefix")])),
      @tactics.disch_then(h => @tactics.strip_assume_tac(h)),
      have(
        "s < 8 && y < EXP(2,s) && 8*(LENGTH(\{wire})+LENGTH(\{piece}))+s <= 8*((LENGTH(\{lead})+5*(j : Num)+12*\{flushes})+LENGTH(\{xs})+5)",
        seq([
          @tactics.match_mp_tac(thm("se_event_budget")),
          se_witness([m, hist, c, r]),
          arw([]),
        ]),
      ),
      have("(m : Num) == 0 → (s : Num) == 0 && (y : Num) == 0", seq([
        @tactics.undisch_tac(tm("se_event(\{m},\{hist},\{xs},\{c},\{r},\{piece},\{y},\{s},false)")),
        rw([thm("se_event")]),
        strip,
        @int.asm_arith_tac,
      ])),
      @tactics.thenl(
        @tactics.repeat_tac(@tactics.conj_tac),
        @list.List([
          arw([]),
          arw([]),
          arw([]),
          seq([se_witness(["APPEND(\{seed},\{lead})"]), rw([l("APPEND_ASSOC")])]),
          seq([
            se_witness(["SUC((j : Num))"]),
            rw([l("LENGTH_APPEND")]),
            @int.asm_arith_tac,
          ]),
          seq([
            strip,
            have("LENGTH(\{lead}) <= LENGTH(\{input})", seq([
              @tactics.undisch_tac(tm("LENGTH(APPEND(\{lead},\{xs})) <= LENGTH(\{input})")),
              rw([l("LENGTH_APPEND")]),
              @int.arith_tac,
            ])),
            have("enc_std_prefix(\{seed},\{input},\{lead},\{wire},\{c},\{r})", seq([
              @tactics.first_x_assum(t => @tactics.match_mp_tac(t)),
              arw([]),
            ])),
            have("enc_std_emitted(\{seed},\{input},\{lead},\{wire},\{c},\{r},\{xs},APPEND(\{wire},\{piece}),\{y},\{s},false)", seq([
              @tactics.match_mp_tac(event_emitted),
              se_witness([m, hist, "(past : \{bs})"]),
              arw([]),
              @int.asm_arith_tac,
            ])),
            @tactics.match_mp_tac(thm("enc_std_prefix_next")),
            se_witness([wire, c, r, "false"]),
            arw([]),
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "se_sync_prefix_sync_empty",
    "∀ m : Num, ∀ seed : \{bs}, ∀ lead : \{bs}, ∀ wire : \{bs}, ∀ hist : \{bs}, ∀ c : Num, ∀ r : Num, ∀ flushes : Num, " +
    "se_sync_prefix(m,seed,lead,wire,hist,c,r,flushes,NIL,0) → " +
    "se_sync_prefix(m,seed,lead,APPEND(wire,sync_marker(c,r)),hist,0,0,SUC(flushes),NIL,0)",
    seq([
      gen,
      @simp.pure_rewrite_tac(ths([thm("se_sync_prefix")])),
      @tactics.disch_then(h => @tactics.strip_assume_tac(h)),
      @tactics.thenl(
        @tactics.repeat_tac(@tactics.conj_tac),
        @list.List([
          @int.arith_tac,
          seq([@tactics.conv_tac(@calc_num.num_reduce_conv), rw([])]),
          rw([]),
          seq([se_witness(["(past : \{bs})"]), arw([])]),
          seq([
            se_witness(["(j : Num)"]),
            @tactics.mp_tac(at("sync_marker_length", [c, r])),
            @tactics.disch_then(h => @tactics.strip_assume_tac(h)),
            rw([l("LENGTH_APPEND")]),
            @int.asm_arith_tac,
          ]),
          seq([
            strip,
            @tactics.match_mp_tac(marker_next),
            arw([]),
            @tactics.first_x_assum(t => @tactics.match_mp_tac(t)),
            arw([]),
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "se_sync_prefix_sync_block",
    event_vars +
    prefix_vars +
    "∀ flushes : Num, " +
    "se_sync_prefix(m,seed,lead,wire,hist,c,r,flushes,xs,0) && 0 < LENGTH(xs) && LENGTH(xs) <= 32768 && " +
    "se_event(m,hist,xs,c,r,piece,y,s,false) → " +
    "se_sync_prefix(m,seed,APPEND(lead,xs),APPEND(wire,APPEND(piece,sync_marker(y,s))),se_slide_window(hist,xs),0,0,SUC(flushes),NIL,0)",
    seq([
      gen,
      @simp.pure_rewrite_tac(ths([thm("se_sync_prefix")])),
      @tactics.disch_then(h => @tactics.strip_assume_tac(h)),
      have(
        "s < 8 && y < EXP(2,s) && 8*(LENGTH(\{wire})+LENGTH(\{piece}))+s <= 8*((LENGTH(\{lead})+5*(j : Num)+12*\{flushes})+LENGTH(\{xs})+5)",
        seq([
          @tactics.match_mp_tac(thm("se_event_budget")),
          se_witness([m, hist, c, r]),
          arw([]),
        ]),
      ),
      @tactics.thenl(
        @tactics.repeat_tac(@tactics.conj_tac),
        @list.List([
          @int.arith_tac,
          seq([@tactics.conv_tac(@calc_num.num_reduce_conv), rw([])]),
          rw([]),
          seq([
            @tactics.match_mp_tac(thm("se_slide_window_suffix")),
            se_witness(["(past : \{bs})"]),
            arw([]),
          ]),
          seq([
            se_witness(["(j : Num)"]),
            @tactics.mp_tac(at("sync_marker_length", [y, s])),
            @tactics.disch_then(h => @tactics.strip_assume_tac(h)),
            rw([l("LENGTH_APPEND")]),
            @int.asm_arith_tac,
          ]),
          seq([
            strip,
            have("LENGTH(\{lead}) <= LENGTH(\{input})", seq([
              @tactics.undisch_tac(tm("LENGTH(APPEND(\{lead},\{xs})) <= LENGTH(\{input})")),
              rw([l("LENGTH_APPEND")]),
              @int.arith_tac,
            ])),
            have("enc_std_prefix(\{seed},\{input},\{lead},\{wire},\{c},\{r})", seq([
              @tactics.first_x_assum(t => @tactics.match_mp_tac(t)),
              arw([]),
            ])),
            have("enc_std_emitted(\{seed},\{input},\{lead},\{wire},\{c},\{r},\{xs},APPEND(\{wire},\{piece}),\{y},\{s},false)", seq([
              @tactics.match_mp_tac(event_emitted),
              se_witness([m, hist, "(past : \{bs})"]),
              arw([]),
            ])),
            have("enc_std_prefix(\{seed},\{input},APPEND(\{lead},\{xs}),APPEND(\{wire},\{piece}),\{y},\{s})", seq([
              @tactics.match_mp_tac(thm("enc_std_prefix_next")),
              se_witness([wire, c, r, "false"]),
              arw([]),
            ])),
            rw([l("APPEND_ASSOC")]),
            @tactics.match_mp_tac(marker_next),
            arw([]),
          ]),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "se_event_final_budget",
    event_vars +
    "∀ q : Num, ∀ limit : Num, " +
    "r < 8 && 8*q+r <= 8*limit && se_event(m,hist,xs,c,r,piece,y,s,true) → " +
    "s == 0 && y == 0 && q+LENGTH(piece) <= limit+LENGTH(xs)+5",
    @tactics.thenl(
      seq([
        gen,
        rw([thm("se_event")]),
        @tactics.disch_then(h => @tactics.strip_assume_tac(h)),
      ]),
      @list.List([
        seq([arw([thm("store_block_length")]), @int.asm_arith_tac]),
        ..[
          ("enc_plan_bound", active_ts, "enc_price(\{active_ts})"),
          ("enc_std_plan_bound", "(rate : Num)", "(rate : Num)"),
        ].map(p => {
          seq([
            @tactics.mp_tac(
              at(p.0, [
                hist, xs, nil, c, r, "true", p.1, piece, y, s,
              ]),
            ),
            arw([l("LENGTH"), a("ADD_CLAUSES")]),
            @tactics.disch_then(h => @tactics.strip_assume_tac(h)),
            @tactics.mp_tac(
              at("fast_cost_bound", [
                "true", r, "(q : Num)", "(limit : Num)", "LENGTH(\{xs})", p.2,
              ]),
            ),
            arw([]),
            @int.asm_arith_tac,
          ])
        }),
      ]),
    ),
  )
  let _ = lemma(
    "se_sync_prefix_finish",
    event_vars +
    prefix_vars +
    "∀ flushes : Num, " +
    "se_sync_prefix(m,seed,lead,wire,hist,c,r,flushes,xs,0) && LENGTH(xs) <= 32768 && " +
    "se_event(m,hist,xs,c,r,piece,y,s,true) → " +
    "stream_sync_payload(m,seed,APPEND(lead,xs),flushes,APPEND(wire,piece))",
    seq([
      gen,
      rw([thm("se_sync_prefix"), thm("stream_sync_payload")]),
      @tactics.disch_then(h => @tactics.strip_assume_tac(h)),
      have(
        "s == 0 && y == 0 && LENGTH(\{wire})+LENGTH(\{piece}) <= (LENGTH(\{lead})+5*(j : Num)+12*\{flushes})+LENGTH(\{xs})+5",
        seq([
          @tactics.match_mp_tac(thm("se_event_final_budget")),
          se_witness([m, hist, c, r]),
          arw([]),
        ]),
      ),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          seq([
            have("LENGTH(\{lead}) <= LENGTH(APPEND(\{lead},\{xs}))", seq([
              rw([l("LENGTH_APPEND")]),
              @int.arith_tac,
            ])),
            have("enc_std_prefix(\{seed},APPEND(\{lead},\{xs}),\{lead},\{wire},\{c},\{r})", seq([
              @tactics.first_x_assum(t => @tactics.match_mp_tac(t)),
              arw([]),
            ])),
            have("enc_std_emitted(\{seed},APPEND(\{lead},\{xs}),\{lead},\{wire},\{c},\{r},\{xs},APPEND(\{wire},\{piece}),\{y},\{s},true)", seq([
              @tactics.match_mp_tac(event_emitted),
              se_witness([m, hist, "(past : \{bs})"]),
              arw([a("LE_REFL")]),
            ])),
            @tactics.match_mp_tac(thm("enc_std_prefix_close")),
            se_witness([lead, wire, c, r, xs, y, s, "true"]),
            arw([]),
          ]),
          seq([
            @tactics.mp_tac(at("store_extra_range", ["LENGTH(APPEND(\{lead},\{xs}))"])),
            rw([thm("sync_deflate_bound"), thm("store_bound_extra"), l("LENGTH_APPEND")]),
            @tactics.disch_tac,
            @logic.split_conjs(),
            have("(j : Num) <= store_extra(LENGTH(\{lead})+LENGTH(\{xs}))", @int.asm_arith_tac),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "se_sync_prefix_length",
    prefix_vars +
    "∀ m : Num, ∀ hist : \{bs}, ∀ c : Num, ∀ r : Num, ∀ flushes : Num, ∀ raw : \{bs}, ∀ debt : Num, ∀ n : Num, " +
    "se_sync_prefix(m,seed,lead,wire,hist,c,r,flushes,raw,debt) && LENGTH(lead) <= n → " +
    "LENGTH(wire) <= sync_deflate_bound(n,flushes,0)",
    seq([
      gen,
      rw([thm("se_sync_prefix")]),
      @tactics.disch_then(h => @tactics.strip_assume_tac(h)),
      @tactics.mp_tac(at("store_extra_range", ["(n : Num)"])),
      rw([thm("sync_deflate_bound"), thm("store_bound_extra")]),
      @tactics.disch_tac,
      @logic.split_conjs(),
      have("(j : Num) <= store_extra((n : Num))+1", @int.asm_arith_tac),
      @int.asm_arith_tac,
    ]),
  )
}

// A continuation denotes a decoder on the bytes still to come. Its budget
// is the *remaining* capacity. It returns just the as-yet undelivered
// output and counts only newly needed input. A step factors this function
// at one observable I/O boundary, without referring to its past inputs.

///|
let dec_fn = "(\{bs},Num) -> DecodeResult"

///|
let dec_pred = "(\{bs},\{bs},StreamDecState) -> Bool"

///|
fn decode_observations() -> Unit raise {
  let l = @lists.thm
  let x = "(x : \{bs})"
  let y = "(y : \{bs})"
  let c = "(c : \{bs})"
  let o = "(out : \{bs})"
  let vars = "∀ x : \{bs}, ∀ y : \{bs}, "
  let r = "(r : DecodeResult)"
  let cases = @tactics.struct_cases_tac(
    @bool.spec(tm(r), @ind_types.cases("decodeResult")),
  )
  @logic.datatype(
    "streamDecState",
    [("DecCont", [dec_fn, "Num", "Num", "Num", "Num"])],
    doc="Residual semantics, total bit cursor, low-order reservoir and remaining bit count, and output credit from already consumed input.",
  )
  for
    (name, rhs) in [
      ("dec_resume", "f"),
      ("dec_bits", "p"),
      ("dec_hold", "v"),
      ("dec_width", "n"),
      ("dec_credit", "a"),
    ] {
    prim(name, "\{name}(DecCont(f,p,v,n,a)) == \{rhs}", on="streamDecState")
  }
  let s = "(s : StreamDecState)"
  def(
    "dec_start",
    "dec_start((seed : \{bs})) == DecCont((z : \{bs}) => (lim : Num) => spec_flate_dict_into(seed,z,lim),0,0,0,0)",
  )
  def(
    "dec_exact",
    "dec_exact(\{s},(used : Num)) == (dec_width(s) < 8 && dec_hold(s) < EXP(2,dec_width(s)) && " +
    "dec_bits(s)+dec_width(s) == 8*used)",
  )
  let _ = lemma(
    "dec_exact_bytes",
    "∀ s : StreamDecState, ∀ used : Num, dec_exact(s,used) → " +
    "DIV(dec_bits(s)+7,8) == used",
    seq([
      rw([thm("dec_exact")]),
      gz_strip,
      @tactics.mp_tac(at("align_byte_bounds", ["dec_bits(\{s})"])),
      rw([thm("align_byte")]),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "dec_reservoir",
    gz_vars +
    "∀ n : Num, p+n == 8*LENGTH(input) && n < 8 → " +
    "le_bits(input,p,n) < EXP(2,n) && DIV(p+7,8) == LENGTH(input)",
    seq([
      gz_gen,
      rw([thm("le_bits_bound")]),
      @tactics.mp_tac(at("align_byte_bounds", ["(p : Num)"])),
      rw([thm("align_byte")]),
      @int.arith_tac,
    ]),
  )
  // lift and cut are inverses at an admissible demand. Error observations
  // remain errors, even when output was delivered before the error.
  for
    (name, success) in [
      ("dec_lift", "Ok(APPEND(y,ys),LENGTH(x)+k)"),
      ("dec_cut", "Ok(drop(LENGTH(y),ys),k-LENGTH(x))"),
      (
        "dec_can_split", "(LENGTH(x) <= k && take(LENGTH(y),ys) == y && LENGTH(y) <= LENGTH(ys))",
      ),
    ] {
    let eqs = [
      "Invalid", "OutputFull", "Exhausted", "UnsupportedDictionary", "ChecksumMismatch",
      "NeedDictionary(id)", "WrongDictionary(id)",
    ].map(tag => {
      "\{name}(\{tag},x,y) == " +
      (if name == "dec_can_split" { "true" } else { tag })
    })
    prim(
      name,
      "\{name}(Ok(ys,k),\{x},\{y}) == \{success} && " + eqs.join(" && "),
      on="decodeResult",
    )
  }
  let _ = lemma(
    "dec_lift_empty",
    "∀ r : DecodeResult, dec_lift(r,NIL,NIL) == r",
    seq([
      gz_gen,
      cases,
      rw([thm("dec_lift"), l("LENGTH"), l("APPEND"), @arith.thm("ADD_CLAUSES")]),
    ]),
  )
  let _ = lemma(
    "dec_lift_compose",
    "∀ r : DecodeResult, " +
    vars +
    "∀ c : \{bs}, ∀ out : \{bs}, " +
    "dec_lift(dec_lift(r,x,y),c,out) == dec_lift(r,APPEND(c,x),APPEND(out,y))",
    seq([
      gz_gen,
      cases,
      rw([
        thm("dec_lift"),
        l("APPEND_ASSOC"),
        l("LENGTH_APPEND"),
        @arith.thm("ADD_ASSOC"),
      ]),
    ]),
  )
  let _ = lemma(
    "dec_lift_cut",
    "∀ r : DecodeResult, " +
    vars +
    "dec_can_split(r,x,y) → dec_lift(dec_cut(r,x,y),x,y) == r",
    seq([
      gz_gen,
      cases,
      rw(
        [thm("dec_can_split"), thm("dec_cut"), thm("dec_lift")] + result_rules(),
      ),
      gz_strip,
      @tactics.first(
        @list.List([
          @logic.solve(@int.asm_arith_tac),
          seq([
            @tactics.mp_tac(at("bulk_join", ["(a0 : \{bs})", "LENGTH(\{y})"])),
            arw([]),
          ]),
        ]),
      ),
    ]),
  )
  def(
    "dec_next",
    "dec_next(\{s},\{x},\{y},p,v,n,a) == DecCont((z : \{bs}) => (lim : Num) => " +
    "dec_cut(dec_resume(s,APPEND(x,z),LENGTH(y)+lim),x,y),p,v,n,a)",
  )
  def(
    "dec_demand",
    "dec_demand(\{s},\{x},\{y}) == (∀ z : \{bs}, ∀ cap : Num, " +
    "dec_can_split(dec_resume(s,APPEND(x,z),LENGTH(y)+cap),x,y))",
    doc="Every successful extension consumes at least x and begins with y. No promise is made about the output of unsuccessful extensions.",
  )
  def(
    "dec_agrees",
    "dec_agrees((seed : \{bs}),\{c},\{o},\{s}) == (dec_exact(s,LENGTH(c)) && " +
    "(∀ z : \{bs}, ∀ cap : Num, spec_flate_dict_into(seed,APPEND(c,z),LENGTH(out)+cap) == dec_lift(dec_resume(s,z,cap),c,out)))",
  )
  let _ = lemma(
    "dec_initial_agrees",
    "∀ seed : \{bs}, dec_agrees(seed,NIL,NIL,dec_start(seed))",
    seq([
      rw(
        [
          "dec_agrees", "dec_start", "dec_resume", "dec_exact", "dec_bits", "dec_width",
          "dec_hold", "dec_lift_empty",
        ].map(thm) +
        [l("LENGTH"), l("APPEND"), @arith.thm("ADD_CLAUSES")],
      ),
      store_calc,
      rw([]),
    ]),
  )
  let env = "∀ seed : \{bs}, ∀ c : \{bs}, ∀ out : \{bs}, ∀ s : StreamDecState, "
  let next = "dec_next(s,x,y,p,v,n,a)"
  let more = "dec_exact(\{next},LENGTH(c)+LENGTH(x))"
  let _ = lemma(
    "dec_preserve",
    env +
    vars +
    "∀ p : Num, ∀ v : Num, ∀ n : Num, ∀ a : Num, " +
    "dec_agrees(seed,c,out,s) && dec_demand(s,x,y) && \{more} → dec_agrees(seed,APPEND(c,x),APPEND(out,y),\{next})",
    seq([
      rw([thm("dec_agrees"), thm("dec_demand"), l("LENGTH_APPEND")]),
      gz_strip,
      @tactics.try_tac(@logic.solve(arw([]))),
      rw([
        thm("dec_next"),
        thm("dec_resume"),
        @equal.gsym(l("APPEND_ASSOC")),
        @equal.gsym(@arith.thm("ADD_ASSOC")),
      ]),
      store_simp([@equal.gsym(thm("dec_lift_compose")), thm("dec_lift_cut")]),
    ]),
    kind="theorem",
  )
}

///|
fn decode_traces() -> Unit raise {
  let l = @lists.thm
  let s = "(s : StreamDecState)"
  let t = "(t : StreamDecState)"
  let x = "(x : \{bs})"
  let y = "(y : \{bs})"
  let c = "(c : \{bs})"
  let o = "(out : \{bs})"
  let seed = "(seed : \{bs})"
  let z = "(z : \{bs})"
  let env = "∀ seed : \{bs}, ∀ c : \{bs}, ∀ out : \{bs}, ∀ s : StreamDecState, "
  let more = "∀ x : \{bs}, ∀ y : \{bs}, ∀ t : StreamDecState, "
  let offer = "∀ chunk : \{bs}, ∀ cap : Num, ∀ eof : Bool, ∀ rc : Num, "
  let step = "dec_step(s,chunk,cap,eof,rc,x,y,t)"
  let tr = "dec_trace(seed,c,out,s)"
  let append = "APPEND(c,x),APPEND(out,y),t"
  let next = "dec_next(s,x,y,dec_bits(t),dec_hold(t),dec_width(t),dec_credit(t))"
  def(
    "dec_update",
    "dec_update(\{s},\{x},\{y},\{t}) == (dec_demand(s,x,y) && " +
    "dec_width(t) < 8 && dec_hold(t) < EXP(2,dec_width(t)) && " +
    "dec_bits(t)+dec_width(t) == dec_bits(s)+dec_width(s)+8*LENGTH(x) && " +
    "LENGTH(y)+dec_credit(t) <= dec_credit(s)+2064*LENGTH(x) && t == \{next})",
    doc="A consumed byte funds at most eight 258-byte copies. Unused credit permits draining a suspended copy with no fresh input.",
  )
  def(
    "dec_complete",
    "dec_complete(\{t}) == (∀ z : \{bs}, ∀ lim : Num, dec_resume(t,z,lim) == Ok(NIL,0))",
  )
  def(
    "dec_reject",
    "dec_reject(\{t},\{z}) == (∀ lim : Num, dec_resume(t,z,lim) == Invalid)",
  )
  def(
    "dec_step",
    "dec_step(\{s},(chunk : \{bs}),(cap : Num),(eof : Bool),(rc : Num),\{x},\{y},\{t}) == " +
    "(dec_update(s,x,y,t) && LENGTH(x) <= LENGTH(chunk) && take(LENGTH(x),chunk) == x && LENGTH(y) <= cap && " +
    "((rc == 1 && !eof && x == chunk) || (rc == 2 && LENGTH(y) == cap) || " +
    "(rc == 0 && dec_complete(t)) || (rc == 4294967295 && " +
    "((eof && x == chunk && dec_reject(t,NIL)) || (∀ z : \{bs}, dec_reject(t,z))))))",
    doc="An observation of one active call. A syntax error rejects every extension, whereas EOF need only reject the actual truncated prefix.",
  )
  let inv = "dec_agrees(seed,c,out,s)"
  let _ = lemma(
    "dec_update_agrees",
    env + more + inv + " && dec_update(s,x,y,t) → dec_agrees(seed,\{append})",
    seq([
      rw([thm("dec_update")]),
      gz_gen,
      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
      @tactics.mp_tac(
        at("dec_preserve", [
          seed,
          c,
          o,
          s,
          x,
          y,
          "dec_bits(\{t})",
          "dec_hold(\{t})",
          "dec_width(\{t})",
          "dec_credit(\{t})",
        ]),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          seq([
            @tactics.repeat_tac(@tactics.conj_tac),
            @tactics.try_tac(
              @logic.solve(@tactics.first_assum(t => @tactics.accept_tac(t))),
            ),
            @tactics.undisch_tac(tm("dec_agrees(\{seed},\{c},\{o},\{s})")),
            rw(
              [
                "dec_agrees", "dec_exact", "dec_next", "dec_bits", "dec_hold", "dec_width",
              ].map(thm),
            ),
            gz_strip,
            @tactics.first(
              @list.List([
                @tactics.first_assum(t => @tactics.accept_tac(t)),
                @int.asm_arith_tac,
              ]),
            ),
          ]),
          seq([
            @tactics.first_assum(u => @tactics.subst1_tac(@equal.gsym(u))),
            rw([]),
          ]),
        ]),
      ),
    ]),
  )
  def(
    "dec_trace",
    "dec_trace(\{seed},\{c},\{o},\{s}) == (∀ pred : \{dec_pred}, pred(NIL,NIL,dec_start(seed)) && " +
    "(∀ c : \{bs}, ∀ out : \{bs}, ∀ s : StreamDecState, " +
    more +
    offer +
    "pred(c,out,s) && \{step} → pred(\{append})) → pred(c,out,s))",
    doc="Least relation closed under finite schedules of observations. The two byte strings record only the consumed input and the emitted output.",
  )
  let _ = lemma(
    "dec_trace_start",
    "∀ seed : \{bs}, dec_trace(seed,NIL,NIL,dec_start(seed))",
    seq([rw([thm("dec_trace")]), gz_strip, arw([])]),
  )
  let _ = lemma(
    "dec_trace_next",
    env + more + offer + tr + " && \{step} → dec_trace(seed,\{append})",
    seq([
      rw([thm("dec_trace")]),
      gz_strip,
      @tactics.first_assum(@tactics.match_mp_tac),
      @tactics.map_every(
        @tactics.exists_tac,
        @list.List(
          [s, "(chunk : \{bs})", "(cap : Num)", "(eof : Bool)", "(rc : Num)"].map(
            tm,
          ),
        ),
      ),
      arw([]),
      @tactics.first_assum(u => {
        @tactics.match_mp_tac(@bool.spec(tm("(pred : \{dec_pred})"), u))
      }),
      arw([]),
    ]),
  )
  let _ = lemma(
    "dec_trace_agrees",
    env + tr + " → " + inv,
    seq([
      rw([thm("dec_trace")]),
      gz_gen,
      @tactics.disch_then(u => {
        @tactics.match_mp_tac(@bool.spec(tm("dec_agrees(\{seed})"), u))
      }),
      rw([thm("dec_initial_agrees")]),
      gz_gen,
      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
      @tactics.match_mp_tac(thm("dec_update_agrees")),
      @tactics.exists_tac(tm(s)),
      arw([]),
      @tactics.first_assum(u => {
        @tactics.accept_tac(
          @bool.conjunct1(@simp.rewrite_rule(ths([thm("dec_step")]))(u)),
        )
      }),
    ]),
  )
  let _ = lemma(
    "dec_chunk_invariance",
    env +
    tr +
    " → dec_width(s) < 8 && dec_hold(s) < EXP(2,dec_width(s)) && " +
    "DIV(dec_bits(s)+7,8) == LENGTH(c) && (∀ z : \{bs}, ∀ cap : Num, " +
    "spec_flate_dict_into(seed,APPEND(c,z),LENGTH(out)+cap) == dec_lift(dec_resume(s,z,cap),c,out))",
    seq([
      gz_strip,
      fixed_fact("dec_trace_agrees", [seed, c, o, s], arw([])),
      @tactics.mp_tac(at("dec_exact_bytes", [s, "LENGTH(\{c})"])),
      @tactics.undisch_tac(tm("dec_agrees(\{seed},\{c},\{o},\{s})")),
      rw([thm("dec_agrees"), thm("dec_exact")]),
      gz_strip,
      arw([]),
      @tactics.first_assum(@tactics.match_mp_tac),
      arw([]),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "dec_trace_complete",
    env +
    tr +
    " && dec_complete(s) → (∀ z : \{bs}, ∀ cap : Num, " +
    "spec_flate_dict_into(seed,APPEND(c,z),LENGTH(out)+cap) == Ok(out,LENGTH(c)))",
    seq([
      rw([thm("dec_complete")]),
      gz_strip,
      fixed_fact("dec_chunk_invariance", [seed, c, o, s], arw([])),
      arw([thm("dec_lift"), l("APPEND_NIL"), @arith.thm("ADD_CLAUSES")]),
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "dec_trace_reject",
    env +
    "∀ z : \{bs}, " +
    tr +
    " && dec_reject(s,z) → (∀ cap : Num, " +
    "spec_flate_dict_into(seed,APPEND(c,z),LENGTH(out)+cap) == Invalid)",
    seq([
      rw([thm("dec_reject")]),
      gz_strip,
      fixed_fact("dec_chunk_invariance", [seed, c, o, s], arw([])),
      arw([thm("dec_lift")]),
    ]),
    kind="theorem",
  )
}

///|
fn decode_schedules() -> Unit raise {
  let l = @lists.thm
  let s = "(s : StreamDecState)"
  let t = "(t : StreamDecState)"
  let cs = "(cs : \{chunks_ty})"
  let x = "(x : \{bs})"
  let y = "(y : \{bs})"
  let cap = "(cap : Num)"
  let rc = "(rc : Num)"
  let vars = "∀ s : StreamDecState, ∀ cs : \{chunks_ty}, "
  let offer = "∀ cap : Num, ∀ rc : Num, ∀ x : \{bs}, ∀ y : \{bs}, ∀ t : StreamDecState, "
  let call = "dec_scheduled(s,cs,cap,rc,x,y,t)"
  let next = "stream_queue(cs,rc == 2,LENGTH(x))"
  def(
    "dec_rank",
    "dec_rank(\{s},\{cs}) == LENGTH(cs)+2064*LENGTH(stream_flat(cs))+dec_credit(s)",
  )
  def("dec_offer", "dec_offer(\{cs}) == (if cs == NIL { NIL } else { HD(cs) })")
  def(
    "dec_scheduled",
    "dec_scheduled(\{s},\{cs},\{cap},\{rc},\{x},\{y},\{t}) == " +
    "(0 < cap && dec_step(s,dec_offer(cs),cap,cs == NIL,rc,x,y,t))",
    doc="The empty queue supplies one final empty slice with EOF. NeedOutput retries only the unconsumed suffix.",
  )
  let _ = lemma(
    "dec_retry",
    vars +
    offer +
    call +
    " && (rc == 1 || rc == 2) → " +
    "LENGTH(y)+dec_credit(t) <= dec_credit(s)+2064*LENGTH(x) && LENGTH(x) <= LENGTH(dec_offer(cs)) && " +
    "take(LENGTH(x),dec_offer(cs)) == x && " +
    "((rc == 1 && !(cs == NIL) && x == dec_offer(cs)) || (rc == 2 && 0 < LENGTH(y)))",
    seq([
      rw([thm("dec_scheduled"), thm("dec_step")]),
      gz_strip,
      @tactics.try_tac(@logic.solve(@int.asm_arith_tac)),
      @tactics.first_assum(u => {
        if @logic.head_name(@kernel.concl(u)) == "dec_update" {
          @tactics.mp_tac(@simp.rewrite_rule(ths([thm("dec_update")]))(u))
        } else {
          @tactics.no_tac
        }
      }),
      gz_strip,
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
  let simp = [
      "dec_offer", "dec_rank", "stream_queue", "stream_flat", "length_drop",
    ].map(thm) +
    [
      l("LENGTH"),
      l("HD"),
      l("TL"),
      l("NOT_CONS_NIL"),
      l("LENGTH_APPEND"),
      arith("!(1 == 2)"),
    ]
  let _ = lemma(
    "dec_rank_decreases",
    vars +
    offer +
    call +
    " && (rc == 1 || rc == 2) → " +
    "dec_rank(t,\{next}) < dec_rank(s,cs)",
    seq([
      gz_gen,
      @tactics.disch_tac,
      @tactics.mp_tac(at("dec_retry", [s, cs, cap, rc, x, y, t])),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          arw([]),
          seq([
            @tactics.struct_cases_tac(
              @bool.ispec(tm(cs), @ind_types.cases("list")),
            ),
            rw(simp),
            gz_strip,
            arw(simp),
            @int.asm_arith_tac,
          ]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  prim(
    "dec_waits",
    "(dec_waits : (Num,StreamDecState,\{chunks_ty}) -> Bool)(0,s,cs) == true && " +
    "dec_waits(SUC(n),s,cs) == (∃ cap : Num, ∃ rc : Num, ∃ x : \{bs}, ∃ y : \{bs}, ∃ t : StreamDecState, " +
    "(\{call} && (rc == 1 || rc == 2)) && dec_waits(n,t,\{next}))",
    doc="Some schedule can make n consecutive nonterminal calls. The capacity and the accepted prefix may change on every call.",
  )
  let _ = lemma(
    "dec_wait_bound",
    "∀ n : Num, " + vars + "dec_waits(n,s,cs) → n <= dec_rank(s,cs)",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        rw([@arith.thm("LE_0")]),
        seq([
          rw([thm("dec_waits")]),
          gz_strip,
          fixed_fact("dec_rank_decreases", [s, cs, cap, rc, x, y, t], arw([])),
          @tactics.first_assum(u => {
            @tactics.mp_tac(
              @bool.ispecl(
                @list.List([
                  tm(t),
                  tm("stream_queue(\{cs},\{rc} == 2,LENGTH(\{x}))"),
                ]),
                u,
              ),
            )
          }),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([arw([]), @int.asm_arith_tac]),
          ),
        ]),
      ]),
    ),
    kind="theorem",
  )
  let _ = lemma(
    "dec_driver_termination",
    "∀ seed : \{bs}, ∀ cs : \{chunks_ty}, ∀ n : Num, " +
    "dec_waits(n,dec_start(seed),cs) → n <= LENGTH(cs)+2064*LENGTH(stream_flat(cs))",
    seq([
      gz_gen,
      @tactics.mp_tac(
        at("dec_wait_bound", ["(n : Num)", "dec_start((seed : \{bs}))", cs]),
      ),
      rw([
        thm("dec_rank"),
        thm("dec_start"),
        thm("dec_credit"),
        @arith.thm("ADD_CLAUSES"),
      ]),
    ]),
    kind="theorem",
  )
}

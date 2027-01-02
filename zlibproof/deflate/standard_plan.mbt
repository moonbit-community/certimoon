// Every chosen block has a bit price. Fixed and stored fallbacks keep
// their original plan. A dynamic offer must also establish its decoding
// transition at every bit offset, independently of the surrounding bytes.

///|
let std_rate = "(rate : Num)"

///|
let std_plan_args : String = plan_args.replace_all(
  old="ts : \{token_list}",
  new="rate : Num",
)

///|
let std_plan_values : Array[String] = plan_values.map(x =>
  if x == fast_ts {
    std_rate
  } else {
    x
  }
)

///|
let std_plan = "enc_std_plan(\{std_plan_values.join(",")})"

///|
let std_bill : String = fast_bill.replace_all(old=fast_rate, new=std_rate)

///|
let std_fields_value = "(packed : Num)"

///|
let std_bits = "(\{wire_carry}+EXP(2,\{wire_bits})*\{std_fields_value})"

///|
let std_packet_args : Array[String] = [
  wire_bytes,
  "(\{wire_bits}+\{std_rate})",
  std_bits,
  fast_stop,
  packet_next,
  packet_y,
  packet_s,
]

///|
let std_dynamic = "enc_std_dynamic(\{fast_hist},\{xs},\{fast_stop},\{std_rate},\{std_fields_value})"

///|
let std_open : String = wire_open.replace_all(
  old="enc_prefix",
  new="enc_std_prefix",
)

///|
let std_emitted : String = wire_emit.replace_all(
  old="enc_emitted",
  new="enc_std_emitted",
)

///|
fn std_plan_rules() -> Unit raise {
  let origin_ok = "APPEND(seed,lead) == APPEND(past,hist) && LENGTH(\{route_next}) <= \{source_len}"
  let path = "enc_std_transition(ip,seed,input,lead,p,xs,stop,p+rate)"
  let fallback = "(∃ ts : \{token_list}, rate == enc_price(ts) && \{fast_plan})"
  let accepted = "fast_use_fixed(\{wire_bits},\{chunk},\{std_rate})"
  let packet = "enc_packet(\{std_packet_args.join(",")})"
  let price = "LENGTH(next) == LENGTH(wire)+FST(\{std_bill}) && s == SND(\{std_bill}) && s < 8 && y < EXP(2,s) && (stop → y == 0 && s == 0)"
  def(
    "enc_std_dynamic",
    "\{std_dynamic} == (∀ ip : \{bs}, ∀ p : Num, ∀ seed : \{bs}, ∀ input : \{bs}, ∀ lead : \{bs}, ∀ past : \{bs}, " +
    "\{origin_ok} && fixed_field(ip,p,rate,packed) → \{path})",
  )
  def(
    "enc_std_plan",
    "\{std_plan} == (\{fallback} || (∃ packed : Num, \{accepted} && carry < EXP(2,rembits) && \{std_dynamic} && \{packet}))",
  )
  let _ = lemma(
    "enc_std_fallback",
    plan_args + "\{fast_plan} → \{std_plan.replace_all(old=std_rate,new=fast_rate)}",
    seq([
      gen(),
      @tactics.disch_tac,
      rw([thm("enc_std_plan")]),
      @tactics.disj1_tac,
      exs([fast_ts]),
      arw([]),
    ]),
  )
  let cases = seq([
    gen(),
    rw([thm("enc_std_plan")]),
    @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
  ])
  let _ = lemma(
    "enc_std_plan_bound",
    std_plan_args + "\{std_plan} → \{price}",
    @tactics.thenl(
      cases,
      @list.List([
        seq([get_fact("enc_plan_bound", plan_values, tac=use_hypotheses()), arw([])]),
        seq([
          get_fact("enc_packet_carry", std_packet_args, tac=use_hypotheses()),
          @tactics.mp_tac(at("enc_packet_size", std_packet_args)),
          arw([thm("fast_cost")]),
          @class.asm_cases_tac(tm(fast_stop)),
          arw([@pair.thm("FST"), @pair.thm("SND")]),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
    kind="theorem",
  )
  let more = "∀ seed : \{bs}, ∀ input : \{bs}, ∀ lead : \{bs}, ∀ past : \{bs}, "
  let env = [
    fast_seed_bytes, source, lead, wire_bytes, wire_carry, wire_bits, xs,
    packet_next, packet_y, packet_s, fast_stop,
  ]
  let a = @arith.thm
  let _ = lemma(
    "enc_std_plan_emitted",
    std_plan_args + more + "\{std_plan} && \{origin_ok} → \{std_emitted}",
    @tactics.thenl(
      cases,
      @list.List([
        seq([
          @tactics.undisch_tac(tm(fast_plan)),
          rw([thm("enc_plan")]),
          @class.asm_cases_tac(tm(fast_choice)),
          arw([]),
          strip(),
          @tactics.first(
            @list.List([
              solve(
                seq([
                  @tactics.mp_tac(
                    at(
                      "enc_std_emitted_fixed",
                      env + [fast_ts, fast_hist, scan_past],
                    ),
                  ),
                  arw([]),
                ]),
              ),
              seq([
                @tactics.mp_tac(
                  at("enc_std_emitted_stored", env[:7].to_owned() + [fast_stop]),
                ),
                arw([]),
              ]),
            ]),
          ),
        ]),
        seq([
          rw([thm("enc_std_emitted")]),
          gen(),
          @tactics.disch_tac,
          get_fact(
            "enc_packet_read",
            std_packet_args + [wire_front, fast_ip],
            tac=use_hypotheses(),
          ),
          get_fact(
            "enc_seen_field",
            [fast_ip, wire_pref, wire_carry, wire_bits, std_fields_value, std_rate],
            tac=arw([thm("append_bits"), @pair.thm("FST")]),
          ),
          arw([]),
          exs(["\{wire_cursor}+\{std_rate}"]),
          @tactics.thenl(
            @tactics.conj_tac,
            @list.List([
              seq([
                @tactics.undisch_tac(tm(std_dynamic)),
                rw([thm("enc_std_dynamic")]),
                @tactics.disch_then(t =>
                  @tactics.mp_tac(
                    specialize(t, [
                      fast_ip, wire_cursor, fast_seed_bytes, source, lead,
                      scan_past,
                    ]),
                  )
                ),
                arw([]),
              ]),
              seq([
                @tactics.mp_tac(
                  at("enc_packet_cursor", std_packet_args + [wire_front]),
                ),
                arw([a("ADD_ASSOC")]),
              ]),
            ]),
          ),
        ]),
      ]),
    ),
    kind="theorem",
  )
  let ctx = std_plan_values + env[:3].to_owned() + [scan_past]
  let common = seq([
    strip(),
    get_fact("enc_std_plan_emitted", ctx, tac=use_hypotheses()),
  ])
  let _ = lemma(
    "enc_std_plan_continue",
    std_plan_args +
    more +
    "\{std_plan} && \{origin_ok} && \{std_open} && !stop → " +
    "enc_std_prefix(seed,input,\{route_next},next,y,s)",
    seq([
      common,
      @tactics.mp_tac(at("enc_std_prefix_next", env)),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([use_hypotheses(), rw([])]),
      ),
    ]),
  )
  let _ = lemma(
    "enc_std_plan_complete",
    std_plan_args +
    more +
    "\{std_plan} && \{origin_ok} && \{std_open} && stop && input == \{route_next} → " +
    "standard_wire(seed,input,next)",
    seq([
      common,
      get_fact("enc_std_plan_bound", std_plan_values, tac=use_hypotheses()),
      @tactics.undisch_then(
        tm("(stop : Bool) → (y : Num) == 0 && (s : Num) == 0"),
        t => @tactics.mp_tac(t),
      ),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([
          arw([]),
          @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
        ]),
      ),
      @tactics.mp_tac(at("enc_std_prefix_close", env)),
      @tactics.thenl(
        @tactics.ants_tac,
        @list.List([use_hypotheses(), rw([])]),
      ),
    ]),
  )
}

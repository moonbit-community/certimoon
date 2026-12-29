// Count non-terminal calls against chunks popped or wire bytes emitted.
// The final nonempty chunk may be supplied with Finish. If the call
// consumes it but fills the output, keep an empty chunk for the retry.

///|
let se_queue_ty = "List[\{bs}]"

///|
fn queue_rules() -> Unit raise {
  let l = @lists.thm
  let q = "(q : \{se_queue_ty})"
  let b = "(b : Bool)"
  let xs = "(xs : \{bs})"
  let _ = lemma(
    "se_take_prefix",
    "∀ xs : \{bs}, ∀ k : Num, ∀ n : Num, k <= n → take(k,take(n,xs)) == take(k,xs)",
    seq([
      @lists.list_induct_tac,
      @nums.induct_tac,
      @tactics.try_tac(
        @logic.solve(rw([thm("crc_empty_slice"), @wasm.thm("take")])),
      ),
      @nums.induct_tac,
      arw([
        @wasm.thm("take"),
        @arith.thm("LE_SUC"),
        @arith.thm("LE"),
        l("CONS_11"),
      ]),
      @tactics.try_tac(@logic.solve(@int.arith_tac)),
      @tactics.disch_tac,
      @tactics.first_assum(t => @tactics.match_mp_tac(t)),
      @int.asm_arith_tac,
    ]),
  )
  let full = lemma(
    "se_take_all",
    "∀ xs : \{bs}, take(LENGTH(xs),xs) == xs && drop(LENGTH(xs),xs) == NIL",
    seq([
      gen,
      @tactics.mp_tac(at("store_slice", [xs, "(NIL : \{bs})"])),
      rw([l("APPEND_NIL")]),
    ]),
  )
  let mono = lemma(
    "se_bound_mono",
    "∀ i : Num, ∀ j : Num, ∀ h : Num, i <= j → deflate_bound(i,h) <= deflate_bound(j,h)",
    seq([
      strip,
      have(
        "store_extra((i : Num)) <= store_extra((j : Num))",
        seq([
          @tactics.mp_tac(at("store_extra_range", ["(i : Num)"])),
          @tactics.mp_tac(at("store_extra_range", ["(j : Num)"])),
          @int.asm_arith_tac,
        ]),
      ),
      rw([thm("store_bound_extra")]),
      @int.asm_arith_tac,
    ]),
  )
  def("se_front", "se_front(\{q}) == (if q == NIL { NIL } else { HD(q) })")
  def(
    "se_action",
    "se_action(\{q},\{b}) == (if q == NIL || (b && TL(q) == NIL) { 1 } else { 0 })",
  )
  def(
    "se_retry",
    "se_retry(\{q},k) == (if q == NIL { NIL } else { CONS(drop(k,HD(q)),TL(q)) })",
  )
  def(
    "se_eligible",
    "se_eligible(\{q},\{b},ph) == (ph == 1 || (ph == 2 && se_action(q,b) == 1 && LENGTH(se_front(q)) == 0))",
  )
  let defs = ["se_front", "se_action", "se_retry", "stream_flat"].map(thm) +
    [
      l("HD"),
      l("TL"),
      l("NOT_CONS_NIL"),
      l("APPEND"),
      l("APPEND_NIL"),
      l("LENGTH"),
      thm("crc_empty_slice"),
      full,
    ]
  let cases = @tactics.struct_cases_tac(
    @bool.ispec(tm(q), @ind_types.cases("list")),
  )
  let vars = "∀ q : \{se_queue_ty}, ∀ b : Bool, "
  let simp = seq([
    gen,
    cases,
    rw(defs),
    @tactics.repeat_tac(@class.cond_cases_tac),
    arw(defs),
    @int.asm_arith_tac,
  ])
  let _ = lemma("se_action_valid", vars + "se_action(q,b) <= 1", simp)
  let _ = lemma(
    "se_queue_retry",
    "∀ q : \{se_queue_ty}, ∀ k : Num, " +
    "APPEND(take(k,se_front(q)),stream_flat(se_retry(q,k))) == stream_flat(q) && LENGTH(se_retry(q,k)) == LENGTH(q)",
    seq([gen, cases, rw(defs + [l("APPEND_ASSOC"), thm("bulk_join")])]),
  )
  let _ = lemma(
    "se_retry_length",
    "∀ q : \{se_queue_ty}, ∀ k : Num, LENGTH(se_front(se_retry(q,k))) == LENGTH(se_front(q))-k",
    seq([gen, cases, rw(defs + [thm("length_drop")]), @int.arith_tac]),
  )
  let _ = lemma(
    "se_retry_finish",
    vars +
    "se_action(q,b) == 1 → " +
    "se_eligible(se_retry(q,LENGTH(se_front(q))),b,2) && se_front(q) == stream_flat(q)",
    seq([
      gen,
      cases,
      rw([thm("se_eligible")] + defs),
      @tactics.repeat_tac(@class.cond_cases_tac),
      arw(defs + [arith("!(0 == 1)")]),
      strip,
      arw(defs),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "se_queue_pop",
    vars +
    "se_action(q,b) == 0 → " +
    "APPEND(se_front(q),stream_flat(TL(q))) == stream_flat(q) && LENGTH(TL(q))+1 == LENGTH(q)",
    simp,
  )
  let _ = lemma(
    "se_driver_budget",
    "∀ chunks : \{se_queue_ty}, ∀ q : \{se_queue_ty}, ∀ seen : \{bs}, ∀ sent : \{bs}, ∀ t : Num, ∀ h : Num, " +
    "APPEND(seen,stream_flat(q)) == stream_flat(chunks) && t+LENGTH(q) <= LENGTH(chunks)+LENGTH(sent) && " +
    "LENGTH(sent) <= deflate_bound(LENGTH(seen),h) → t < stream_call_bound(chunks,h)",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @tactics.mp_tac(
        @bool.ispecl(
          @list.List([
            tm("LENGTH((seen : \{bs}))"),
            tm("LENGTH(stream_flat((chunks : \{se_queue_ty})))"),
            tm("(h : Num)"),
          ]),
          mono,
        ),
      ),
      @tactics.first_assum(t => {
        @tactics.mp_tac(@equal.ap_term(tm("(LENGTH : (\{bs}) -> Num)"), t))
      }),
      rw([thm("stream_call_bound"), l("LENGTH_APPEND")]),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
}

///|
fn driver_clock() -> Unit raise {
  let q = "(q : \{se_queue_ty})"
  let b = "(b : Bool)"
  let k = "(used : Num)"
  let keep = "APPEND(seen,stream_flat(q)) == stream_flat(chunks) && t+LENGTH(q) <= LENGTH(chunks)+LENGTH(sent)"
  let vars = "∀ chunks : \{se_queue_ty}, ∀ q : \{se_queue_ty}, ∀ b : Bool, ∀ t : Num, ∀ seen : \{bs}, ∀ sent : \{bs}, " +
    "∀ part : \{bs}, ∀ used : Num, ∀ status : Num, ∀ ph : Num, "
  let seen = "APPEND(seen,take(used,se_front(q)))"
  let queue = "(if status == 2 { se_retry(q,used) } else { TL(q) })"
  let sent = "APPEND(sent,part)"
  let keep_next = "APPEND(\{seen},stream_flat(\{queue})) == stream_flat(chunks) && " +
    "t+1+LENGTH(\{queue}) <= LENGTH(chunks)+LENGTH(\{sent}) && se_eligible(\{queue},b,ph) && (LENGTH(se_front(q))-used == 0 || 0 < LENGTH(se_front(\{queue})))"
  let last = "(se_action(q,b) == 1 && used == LENGTH(se_front(q)))"
  let status = "((status == 0 && ph == 3 && \{last}) || " +
    "(status == 1 && ph == 1 && se_action(q,b) == 0 && used == LENGTH(se_front(q))) || " +
    "(status == 2 && 0 < LENGTH(part) && (ph == 1 || (ph == 2 && \{last}))))"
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
  let finish = info(at("se_retry_finish", [q, b]))
  let zero = arith(
    "!(0 == 1) && !(1 == 0) && !(1 == 2) && !(2 == 0) && !(2 == 1)",
  )
  let base = [
    zero,
    thm("se_take_all"),
    @lists.thm("LENGTH_APPEND"),
    @equal.gsym(@lists.thm("APPEND_ASSOC")),
  ]
  let wait = @tactics.strip_assume_tac(at("se_queue_retry", [q, k]))
  let _ = lemma(
    "se_driver_tick",
    vars +
    "\{keep} && \{status} → " +
    "(if status == 0 { \{seen} == stream_flat(chunks) && ph == 3 } else { \{keep_next} })",
    @tactics.thenl(
      strip,
      @list.List([
        seq([finish, arw(base)]),
        seq([
          info(at("se_queue_pop", [q, b])),
          arw(base + [thm("se_eligible")]),
          @int.asm_arith_tac,
        ]),
        seq([
          wait,
          arw(base + [thm("se_eligible"), thm("se_retry_length")]),
          @int.asm_arith_tac,
        ]),
        seq([
          wait,
          @logic.subst_only("used"),
          finish,
          @tactics.undisch_then(tm("se_front(\{q}) == stream_flat(\{q})"), _ => {
            @tactics.all_tac
          }),
          arw([zero, base[2], base[3]]),
          @int.asm_arith_tac,
        ]),
      ]),
    ),
    kind="theorem",
    doc="NeedInput pays for a queue element. NeedOutput pays for a delivered byte and retains exactly the unconsumed suffix. Done accounts for the entire input.",
  )
}

///|
fn se_witness(names : Array[String]) -> @tactics.Tactic raise {
  seq(names.map(v => @tactics.exists_tac(tm(v))))
}

///|
/// Transport the postcondition through both the progress witness and
/// every terminal reduction. The same machine configurations are kept.
fn execution_consequence() -> Unit raise {
  let relation = "(Word[32],\{regions}) -> Bool"
  let vars = "∀ idx : Num, ∀ fs : List[Cl], ∀ inst : Inst, ∀ s : Wstore, ∀ f : Wframe, ∀ j : Num, " +
    "∀ outside : \{heap}, ∀ stack : \{vals}, ∀ args : \{vals}, ∀ pre : \{relation}, ∀ post : \{relation}, " +
    "∀ lo : Num, ∀ hi : Num, "
  let run = "se_execution(idx,fs,inst,s,f,j,outside,stack,args,"
  let first = @tactics.first_assum(h => @tactics.accept_tac(h))
  let split = @tactics.repeat_tac(@tactics.conj_tac)
  let outcome = seq([
    se_witness(["(vs2 : \{vals})"]),
    split,
    @tactics.try_tac(first),
    se_witness(["(status : Word[32])", "(output_rs : \{regions})"]),
    split,
    @tactics.try_tac(first),
    @tactics.first_assum(h => @tactics.match_mp_tac(h)),
    first,
  ])
  let _ = lemma(
    "se_execution_mono",
    vars +
    "\{run}pre,lo) → lo <= hi → " +
    "(∀ rc : Word[32], ∀ after : \{regions}, pre(rc,after) → post(rc,after)) → \{run}post,hi)",
    @tactics.thenl(
      seq([
        rw([thm("se_execution")]),
        gen,
        @tactics.disch_then(h => @tactics.strip_assume_tac(h)),
        @tactics.disch_tac,
        @tactics.disch_tac,
        split,
      ]),
      @list.List([
        seq([
          gen,
          @tactics.disch_then(h => {
            @tactics.first_assum(t => @tactics.mp_tac(@drule.match_mp(t)(h)))
          }),
          @int.asm_arith_tac,
        ]),
        seq([
          se_witness(["(s2 : Wstore)", "(f2 : Wframe)", "(es2 : List[Einstr])"]),
          @tactics.conj_tac,
          @tactics.try_tac(first),
          outcome,
        ]),
        seq([
          @tactics.x_gen_tac(tm("(ss : Wstore)")),
          @tactics.x_gen_tac(tm("(ff : Wframe)")),
          @tactics.x_gen_tac(tm("(ee : List[Einstr])")),
          @tactics.disch_then(h => {
            @tactics.first_assum(t => @tactics.mp_tac(@drule.match_mp(t)(h)))
          }),
          @tactics.disch_then(h => @tactics.strip_assume_tac(h)),
          se_witness(["(vs2' : \{vals})"]),
          split,
          @tactics.try_tac(first),
          se_witness(["(status' : Word[32])", "(output_rs' : \{regions})"]),
          split,
          @tactics.try_tac(first),
          @tactics.first_assum(h => @tactics.match_mp_tac(h)),
          first,
        ]),
      ]),
    ),
  )
}

///|
fn driver_facts() -> Unit raise {
  let qs = "∀ q : \{se_queue_ty}, ∀ b : Bool, ∀ n : Num, ∀ a : Num, "
  let selected = "n == LENGTH(se_front(q)) && a == se_action(q,b)"
  let _ = lemma(
    "se_driver_ready",
    qs +
    "∀ ph : Num, \{selected} && se_eligible(q,b,ph) → " +
    "a <= 2 && (ph == 1 || (n == 0 && (if ph == 4 { a == 2 } else { a == 1 })))",
    seq([
      rw([thm("se_eligible")]),
      strip,
      @tactics.mp_tac(at("se_action_valid", ["(q : \{se_queue_ty})", "(b : Bool)"])),
      arw([arith("!(2 == 4)")]),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "se_driver_slice",
    "∀ used : Num, ∀ n : Num, ∀ off : Num, ∀ input : \{bs}, ∀ chunk : \{bs}, " +
    "used <= n && take(n,drop(off,input)) == chunk → take(used,drop(off,input)) == take(used,chunk)",
    seq([
      strip,
      @logic.subst_only("chunk"),
      @simp.asm_simp_tac(ths([thm("se_take_prefix")])),
    ]),
  )
  let _ = lemma(
    "se_driver_status",
    qs +
    "∀ cap : Num, ∀ used : Num, ∀ status : Num, ∀ ph : Num, ∀ filled : Num, ∀ part : \{bs}, " +
    "\{selected} && 0 < cap && " +
    "((status == 0 && a == 1 && used == n) || (status == 1 && a == 0 && used == n) || (status == 4 && a == 2 && used == n) || (status == 2 && LENGTH(part) == cap)) && " +
    "((status == 0 && ph == 3) || (status == 1 && ph == 1) || (status == 4 && ph == 1 && a == 2 && used == n && filled == 0) || (status == 2 && (ph == 1 || (ph == 2 && a == 1 && used == n) || (ph == 4 && a == 2 && used == n)))) → " +
    "((status == 0 && ph == 3 && se_action(q,b) == 1 && used == LENGTH(se_front(q))) || " +
    "(status == 1 && ph == 1 && se_action(q,b) == 0 && used == LENGTH(se_front(q))) || " +
    "(status == 2 && 0 < LENGTH(part) && (ph == 1 || (ph == 2 && se_action(q,b) == 1 && used == LENGTH(se_front(q))))))",
    seq([
      strip,
      @tactics.mp_tac(at("se_action_valid", ["(q : \{se_queue_ty})", "(b : Bool)"])),
      @int.asm_arith_tac,
    ]),
  )
  let cfg = ["(fmt : Num)", "(mode : Num)", "(preset : Option[\{bs}])"]
  let src = "APPEND(sent,z),limit"
  let all = cfg + ["(seen : \{bs})", "(flushes : Num)", "(body : \{bs})"]
  let _ = lemma(
    "se_done_inverse",
    abi_types +
    "∀ seen : \{bs}, ∀ sent : \{bs}, ∀ flushes : Num, fmt <= 2 && " +
    "(∃ body : \{bs}, stream_sync_payload(mode,stream_seed(fmt,preset),seen,flushes,body) && sent == stream_frame(fmt,preset,seen,body)) → " +
    "LENGTH(sent) <= sync_deflate_bound(LENGTH(seen),flushes,stream_overhead(fmt,preset)) && " +
    "(∀ z : \{bs}, ∀ limit : Num, LENGTH(seen) <= limit → " +
    "(if fmt == 0 { spec_flate_dict_into(fast_seed(preset),\{src}) } else if fmt == 1 { spec_zlib_dict_into(preset,\{src}) } " +
    "else { spec_gzip_member_into(\{src}) }) == Ok(seen,LENGTH(sent)))",
    seq([
      gen,
      @tactics.disch_then(h => @tactics.strip_assume_tac(h)),
      @tactics.mp_tac(at("stream_sync_frame_inverse", all)),
      @tactics.mp_tac(at("stream_sync_frame_bound", all)),
      arw([]),
      @tactics.disch_tac,
      @tactics.disch_tac,
      arw([]),
    ]),
    kind="theorem",
  )
}

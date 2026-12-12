// CompCert's common/Events.v (v3.18), determinism of external
// observations. A volatile load can choose different valid event
// values. Its returned value is fixed when its two traces agree.

///|
/// Invert existential constructor fields, preserving side conditions
/// such as memcpy's disjunction of acceptable alignments as one fact.
fn event_fields(h : @kernel.Thm) -> @tactics.Tactic raise {
  let c = @kernel.concl(h)
  if @basics.is_exists(c) {
    @tactics.choose_then(event_fields)(h)
  } else if @basics.is_conj(c) {
    seq([event_fields(@bool.conjunct1(h)), event_fields(@bool.conjunct2(h))])
  } else {
    @tactics.assume_tac(h)
  }
}

///|
fn event_cases(h : @kernel.Thm) -> @tactics.Tactic raise {
  if @basics.is_disj(@kernel.concl(h)) {
    @tactics.disj_cases_then(event_fields)(h)
  } else {
    event_fields(h)
  }
}

///|
/// Coq's congruence step on the two evaluations of Mem.alloc, load
/// or store. Unify one component of their results at a time.
fn event_result_equalities(facts : Array[@kernel.Thm]) -> @tactics.Tactic {
  @tactics.repeat_tac(@tactics.first_assum(h1 => @tactics.first_assum(h2 => {
    if @kernel.concl(h1) == @kernel.concl(h2) {
      raise Failure("the same result")
    }
    let eq = @kernel.trans(@equal.sym(h1), h2)
    let components = @bool.conjuncts_rule(@simp.rewrite_rule(ths(facts))(eq))
    @tactics.first(components.map(h => g => {
      let (l, r) = @kernel.dest_eq(@kernel.concl(h))
      if @kernel.is_var(l) && !@basics.free_in(l, r) {
        @tactics.subst_all_tac(h)(g)
      } else if @kernel.is_var(r) && !@basics.free_in(r, l) {
        @tactics.subst_all_tac(@equal.sym(h))(g)
      } else {
        raise Failure("no result variable")
      }
    }))
  })))
}

///|
fn prove_events_determinism() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ge = "∀ ge : Senv, "
  let observations = "((v : Val) => (match eventval_of_val(ge, v) { SOME(ev) => ev; NONE => EVint(integers_zero) }))"
  let obs = lemma(
    "eventval_list_match_observations",
    ge + "∀ evl : List[Eventval], ∀ tyl : List[Typ], ∀ vl : List[Val], eventval_list_match(ge, evl, tyl, vl) → MAP(\{observations}, vl) == evl",
    seq([
      @tactics.match_mp_tac(thm("eventval_list_match_induct")), rw([@lists.thm("MAP")]), strip(),
      @tactics.first_assum(h => asm_rw([@drule.match_mp(thm("eventval_match_of_val"))(h)])),
    ]),
  )
  let listdet = lemma(
    "eventval_list_match_determ_2",
    ge + "∀ evl1 : List[Eventval], ∀ tyl : List[Typ], ∀ vl : List[Val], eventval_list_match(ge, evl1, tyl, vl) → (∀ evl2 : List[Eventval], eventval_list_match(ge, evl2, tyl, vl) → evl1 == evl2)",
    meson([obs]),
  )
  let ofm = @ind_types.injectivity("option")
  let linj = @ind_types.injectivity("list")
  let einj = @ind_types.injectivity("event")
  let vinj = @ind_types.injectivity("val")
  let tr = thm("match_traces_rules")
  let lit = ge + "∀ chunk : Memory_chunk, ∀ b : Positive, ∀ ofs : Word[64], ∀ id1 : Positive, ∀ id2 : Positive, ∀ ev1 : Eventval, ∀ ev2 : Eventval, "
  let symbols = "senv_find_symbol(ge, id1) == SOME(b) → senv_find_symbol(ge, id2) == SOME(b) → "
  let ev1 = "eventval_match(ge, ev1, type_of_chunk(chunk), v1)"
  let ev2 = "eventval_match(ge, ev2, type_of_chunk(chunk), v2)"
  let single = (op : String, i : String) => "CONS(Event_\{op}(chunk, id\{i}, ofs, ev\{i}), NIL)"
  let t1 = single("vload", "1")
  let t2 = single("vload", "2")
  let read = lemma(
    "volatile_load_observations",
    lit + "∀ v1 : Val, ∀ v2 : Val, \{symbols}\{ev1} → \{ev2} → match_traces(ge, \{t1}, \{t2}) && (\{t1} == \{t2} → val_load_result(chunk, v1) == val_load_result(chunk, v2))",
    seq([
      gens, @tactics.repeat_tac(@tactics.disch_tac),
      have("(id1 : Positive) == id2", meson([thm("senv_find_symbol_injective")])), subst_vars(),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([@tactics.match_mp_tac(@bool.conjuncts_rule(tr).to_array()[2]), meson([thm("eventval_match_valid"), thm("eventval_match_same_type")])]),
        seq([rw([linj, einj]), meson([thm("eventval_match_determ_1")])]),
      ])),
    ]),
  )
  let vols = ge + "∀ chunk : Memory_chunk, ∀ m : Mem, ∀ b : Positive, ∀ ofs : Word[64], "
  let load = lemma(
    "volatile_load_determ",
    vols + "∀ t1 : List[Event], ∀ v1 : Val, ∀ t2 : List[Event], ∀ v2 : Val, volatile_load(ge, chunk, m, b, ofs, t1, v1) → volatile_load(ge, chunk, m, b, ofs, t2, v2) → match_traces(ge, t1, t2) && (t1 == t2 → v1 == v2)",
    seq([rw([thm("volatile_load_cases")]), strip(), subst_vars(), asm_rw([thm("match_traces_e0")]), meson([read, ofm])]),
  )
  let store = lemma(
    "volatile_store_determ",
    vols + "∀ v : Val, ∀ t1 : List[Event], ∀ m1 : Mem, ∀ t2 : List[Event], ∀ m2 : Mem, volatile_store(ge, chunk, m, b, ofs, v, t1, m1) → volatile_store(ge, chunk, m, b, ofs, v, t2, m2) → match_traces(ge, t1, t2) && t1 == t2 && m1 == m2",
    seq([rw([thm("volatile_store_cases")]), strip(), subst_vars(), asm_rw([thm("match_traces_e0")]),
      meson([tr, ofm, thm("eventval_match_determ_2"), thm("senv_find_symbol_injective")])]),
  )
  let both = "∀ vargs : List[Val], ∀ m : Mem, ∀ t1 : List[Event], ∀ v1 : Val, ∀ m1 : Mem, ∀ t2 : List[Event], ∀ v2 : Val, ∀ m2 : Mem, "
  let ret = "match_traces(ge, t1, t2) && (t1 == t2 → v1 == v2 && m1 == m2)"
  let abstract_rules = ["external_functions", "inline_assembly"].map(name =>
    @bool.gen_all(@drule.match_mp(thm("ec_determ"))(@bool.spec_all(thm(name + "_properties")))))
  let concrete = external_sem_cases()
  let ptr = [thm("vptrofs"), thm("vnullptr"), thm("archi_ptr64"), thm("ptrofs_to_int64"), thm("integers_repr_unsigned")]
  let ds = @ind_types.distinctness("val")
  let inputs = [linj, vinj, ds, @equal.gsym(ds)] + ptr
  let det = lemma(
    "external_call_determ",
    "∀ ef : External_function, " + ge + both + "external_call(ef, ge, vargs, m, t1, v1, m1) → external_call(ef, ge, vargs, m, t2, v2, m2) → \{ret}",
    seq([
      @tactics.gen_tac, split_external_call(), @tactics.try_tac(@tactics.first(@list.List(abstract_rules.map(r => @tactics.match_accept_tac(r))))),
      gens, rw(concrete), @tactics.disch_then(event_cases), subst_vars(),
      rw(inputs), @tactics.disch_then(event_cases), subst_vars(),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths(inputs))),
      event_result_equalities([ofm, @pair.thm("PAIR_EQ"), vinj] + ptr),
      rw([thm("match_traces_e0"), thm("e0")]), @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.try_tac(seq([rw([linj, einj]), strip(), subst_vars(), rw([])])),
      @tactics.pop_assum_list(hs => @tactics.map_every(h => @tactics.assume_tac(h), hs.filter(h => {
        let c = @kernel.concl(h)
        let (head, _) = @basics.strip_comb(c)
        @basics.is_eq(c) || (@kernel.is_const(head) && ["volatile_load", "volatile_store", "eventval_list_match", "eventval_match"].contains(@kernel.dest_const(head).0))
      }))),
      meson([tr, load, store, listdet, thm("eventval_match_determ_2"), @pair.thm("PAIR_EQ"), ofm, vinj]),
    ]),
  )
  let _ = lemma(
    "external_call_match_traces",
    "∀ ef : External_function, " + ge + both + "external_call(ef, ge, vargs, m, t1, v1, m1) → external_call(ef, ge, vargs, m, t2, v2, m2) → match_traces(ge, t1, t2)",
    meson([det]),
  )
  let _ = lemma(
    "external_call_deterministic",
    "∀ ef : External_function, " + ge + "∀ vargs : List[Val], ∀ m : Mem, ∀ t : List[Event], ∀ v1 : Val, ∀ m1 : Mem, ∀ v2 : Val, ∀ m2 : Mem, external_call(ef, ge, vargs, m, t, v1, m1) → external_call(ef, ge, vargs, m, t, v2, m2) → v1 == v2 && m1 == m2",
    meson([det]),
  )
}

// CompCert's common/Events.v (v3.18), receptiveness of finite external
// calls. For an output event a matching trace is identical. A volatile
// read can instead choose another event value of the same type.

///|
fn prove_events_receptive() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ge = "∀ ge : Senv, "
  let cases = thm("match_traces_cases")
  let listd = @ind_types.distinctness("list")
  let evd = @ind_types.distinctness("event")
  let view = [cases, thm("e0"), listd, @equal.gsym(listd), @ind_types.injectivity("list"), evd, @equal.gsym(evd), @ind_types.injectivity("event")]
  let silent = lemma("match_traces_e0", ge + "∀ t : List[Event], match_traces(ge, e0, t) == (t == e0)", rw(view))
  let read = "CONS(Event_vload(chunk, id, ofs, ev), NIL)"
  let read2 = "CONS(Event_vload(chunk, id, ofs, ev2), NIL)"
  let read_match = lemma(
    "match_traces_vload_inv",
    ge + "∀ chunk : Memory_chunk, ∀ id : Positive, ∀ ofs : Word[64], ∀ ev : Eventval, ∀ t : List[Event], match_traces(ge, \{read}, t) == (∃ ev2 : Eventval, t == \{read2} && eventval_valid(ge, ev) && eventval_valid(ge, ev2) && eventval_type(ev) == eventval_type(ev2))",
    seq([rw(view), meson([])]),
  )
  let output = lemma(
    "match_traces_output",
    ge + "∀ t1 : List[Event], ∀ t2 : List[Event], match_traces(ge, t1, t2) → output_trace(t1) → t1 == t2",
    seq([gens, @tactics.disch_then(h => @tactics.strip_assume_tac(@simp.rewrite_rule(ths([cases]))(h))), subst_vars(), rw([thm("output_trace"), thm("output_event")])]),
  )
  let new_result = lemma(
    "volatile_load_receptive",
    ge + "∀ chunk : Memory_chunk, ∀ m : Mem, ∀ b : Positive, ∀ ofs : Word[64], ∀ t1 : List[Event], ∀ v1 : Val, ∀ t2 : List[Event], volatile_load(ge, chunk, m, b, ofs, t1, v1) → match_traces(ge, t1, t2) → (∃ v2 : Val, volatile_load(ge, chunk, m, b, ofs, t2, v2))",
    seq([
      gens, @tactics.disch_then(h => @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("volatile_load_cases")]))(h))),
      subst_vars(), rw([silent, read_match]), strip(), subst_vars(),
      meson([thm("volatile_load_rules"), thm("eventval_match_receptive")]),
    ]),
  )
  let load_sem = lemma(
    "volatile_load_sem_receptive",
    "∀ chunk : Memory_chunk, " + extcall_arguments + "∀ t2 : List[Event], volatile_load_sem(chunk, ge, vargs, m1, t, vres, m2) → match_traces(ge, t, t2) → (∃ vres2 : Val, ∃ m3 : Mem, volatile_load_sem(chunk, ge, vargs, m1, t2, vres2, m3))",
    seq([
      gens, @tactics.disch_then(h => @tactics.strip_assume_tac(@simp.rewrite_rule(ths([thm("volatile_load_sem_cases")]))(h))),
      subst_vars(), meson([new_result, thm("volatile_load_sem_rules")]),
    ]),
  )
  let sem = "∀ sem : \{extcall_sem_type}, "
  let generic = lemma(
    "extcall_output_receptive",
    sem + "(\{extcall_arguments}sem(ge, vargs, m1, t, vres, m2) → output_trace(t)) → (\{extcall_arguments}∀ t2 : List[Event], sem(ge, vargs, m1, t, vres, m2) → match_traces(ge, t, t2) → (∃ vres2 : Val, ∃ m3 : Mem, sem(ge, vargs, m1, t2, vres2, m3)))",
    meson([output]),
  )
  let abs = ["external_functions", "inline_assembly"].map(name =>
    @bool.gen_all(@drule.match_mp(thm("ec_receptive"))(@bool.spec_all(thm(name + "_properties")))))
  let _ = lemma(
    "external_call_receptive",
    "∀ ef : External_function, " + extcall_arguments + "∀ t2 : List[Event], external_call(ef, ge, vargs, m1, t, vres, m2) → match_traces(ge, t, t2) → (∃ vres2 : Val, ∃ m3 : Mem, external_call(ef, ge, vargs, m1, t2, vres2, m3))",
    seq([
      @tactics.gen_tac, split_external_call(),
      @tactics.first(@list.List(abs.map(th => @tactics.match_accept_tac(th)) + [@tactics.match_accept_tac(load_sem), @tactics.match_mp_tac(generic)])),
      rw(external_sem_cases() + [thm("volatile_store_cases")]), strip(), subst_vars(),
      rw([thm("output_trace"), thm("output_event"), thm("e0")]),
    ]),
  )
}

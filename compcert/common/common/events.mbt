// CompCert's common/Events.v (v3.18), finite traces and event values.
// A trace is List[Event]. Inductive event observations reference public
// names through Senv. Infinite traces belong to the later coinductive
// phase of the port.
//
// Not ported (this list covers all of Events.v, whose port spans the
// events*.mbt files):
// - Infinite traces, deferred to the coinductive phase (compcert/PLAN.md):
//   E0_left_inf, Eappinf_assoc, traceinf_sim_refl, traceinf_sim_sym,
//   traceinf_sim_trans, traceinf_sim'_sim, unroll_traceinf',
//   unroll_traceinf, traceinf_traceinf'_app, traceinf_prefix_app.
// - Unused by the slice's proofs: volatile_store_receptive,
//   eval_builtin_arg_determ, eval_builtin_args_determ,
//   builtin_arg_depends_on_memory_correct,
//   builtin_args_depends_on_memory_correct, eval_builtin_arg_lessdef,
//   eval_builtin_args_lessdef.

///|
fn define_events() -> Unit raise {
  let _ = datatype("eventval", "enum Eventval { EVint(Word[32]); EVlong(Word[64]); EVfloat(Word[64]); EVsingle(Word[32]); EVptr_global(Positive, Word[64]) }")
  let _ = datatype("event", "enum Event { Event_syscall(List[Char], List[Eventval], Eventval); Event_vload(Memory_chunk, Positive, Word[64], Eventval); Event_vstore(Memory_chunk, Positive, Word[64], Eventval); Event_annot(List[Char], List[Eventval]) }")
  let _ = def("e0", "e0 == (NIL : List[Event])")
  let _ = def("eapp", "∀ t1 : List[Event], ∀ t2 : List[Event], eapp(t1, t2) == APPEND(t1, t2)")
  let _ = def("trace_prefix", "∀ t1 : List[Event], ∀ t2 : List[Event], trace_prefix(t1, t2) == (∃ t3 : List[Event], t2 == eapp(t1, t3))")
  let _ = inductive("eventval_match", [("eventval_match", "(Senv, Eventval, Typ, Val) -> Bool")], [
    "eventval_match(ge, EVint(i), Tint, Vint(i))",
    "eventval_match(ge, EVlong(i), Tlong, Vlong(i))",
    "eventval_match(ge, EVfloat(f), Tfloat, Vfloat(f))",
    "eventval_match(ge, EVsingle(f), Tsingle, Vsingle(f))",
    "senv_public_symbol(ge, id) && senv_find_symbol(ge, id) == SOME(b) → eventval_match(ge, EVptr_global(id, ofs), tptr, Vptr(b, ofs))",
  ])
  let _ = inductive("eventval_list_match", [("eventval_list_match", "(Senv, List[Eventval], List[Typ], List[Val]) -> Bool")], [
    "eventval_list_match(ge, NIL, NIL, NIL)",
    "eventval_match(ge, ev1, ty1, v1) && eventval_list_match(ge, evl, tyl, vl) → eventval_list_match(ge, CONS(ev1, evl), CONS(ty1, tyl), CONS(v1, vl))",
  ])
  let _ = def("eventval_valid", "∀ ge : Senv, ∀ ev : Eventval, eventval_valid(ge, ev) == (match ev { EVptr_global(id, ofs) => senv_public_symbol(ge, id); x => T })")
  let _ = def("eventval_type", "(eventval_type : (Eventval) -> Typ)(EVint(i)) == Tint && eventval_type(EVlong(l)) == Tlong && eventval_type(EVfloat(f)) == Tfloat && eventval_type(EVsingle(s)) == Tsingle && eventval_type(EVptr_global(id, ofs)) == tptr")
  let m = "eventval_valid(ge, res1) && eventval_valid(ge, res2) && eventval_type(res1) == eventval_type(res2) → "
  let _ = inductive("match_traces", [("match_traces", "(Senv, List[Event], List[Event]) -> Bool")], [
    "match_traces(ge, NIL, NIL)",
    m + "match_traces(ge, CONS(Event_syscall(id, args, res1), NIL), CONS(Event_syscall(id, args, res2), NIL))",
    m + "match_traces(ge, CONS(Event_vload(chunk, id, ofs, res1), NIL), CONS(Event_vload(chunk, id, ofs, res2), NIL))",
    "match_traces(ge, CONS(Event_vstore(chunk, id, ofs, arg), NIL), CONS(Event_vstore(chunk, id, ofs, arg), NIL))",
    "match_traces(ge, CONS(Event_annot(id, args), NIL), CONS(Event_annot(id, args), NIL))",
  ])
  let _ = def("output_event", "∀ ev : Event, output_event(ev) == (match ev { Event_vstore(chunk, id, ofs, arg) => T; Event_annot(id, args) => T; x => F })")
  let _ = def("output_trace", "(output_trace : (List[Event]) -> Bool)(NIL) == T && output_trace(CONS(ev, t)) == (output_event(ev) && output_trace(t))")
}

///|
fn prove_events() -> Unit raise {
  let append = thm("eapp")
  let empty = thm("e0")
  let _ = lemma("E0_left", "∀ t : List[Event], eapp(e0, t) == t", rw([empty, append, @lists.thm("APPEND")]))
  let _ = lemma("E0_right", "∀ t : List[Event], eapp(t, e0) == t", rw([empty, append, @lists.thm("APPEND_NIL")]))
  let assoc = lemma("Eapp_assoc", "∀ t1 : List[Event], ∀ t2 : List[Event], ∀ t3 : List[Event], eapp(eapp(t1, t2), t3) == eapp(t1, eapp(t2, t3))", rw([append, @lists.thm("APPEND_ASSOC")]))
  let _ = lemma("Eapp_E0_inv", "∀ t1 : List[Event], ∀ t2 : List[Event], eapp(t1, t2) == e0 → t1 == e0 && t2 == e0", rw([empty, append, @lists.thm("APPEND_EQ_NIL")]))
  let _ = lemma("trace_prefix_app", "∀ t1 : List[Event], ∀ t2 : List[Event], ∀ t : List[Event], trace_prefix(t1, t2) → trace_prefix(eapp(t, t1), eapp(t, t2))", seq([rw([thm("trace_prefix")]), meson([assoc])]))
  let ge = "∀ ge : Senv, "
  let mys = "∀ ev : Eventval, ∀ ty : Typ, ∀ v : Val, "
  let m = "eventval_match(ge, ev, ty, v) → "
  let cases = thm("eventval_match_cases")
  let case_proof = (facts : Array[@kernel.Thm]) => seq([rw([cases]), strip(), subst_vars(), asm_rw(facts)])
  let ety = lemma("eventval_match_type_eq", ge + mys + m + "eventval_type(ev) == ty", case_proof([thm("eventval_type")]))
  let _ = lemma("eventval_match_type", ge + mys + m + "val_has_type(v, ty)", case_proof([thm("val_has_type"), thm("tptr"), thm("archi_ptr64")]))
  let _ = lemma("eventval_match_valid", ge + mys + m + "eventval_valid(ge, ev)", case_proof([thm("eventval_valid")]))
  let _ = lemma("eventval_match_same_type", ge + "∀ ev1 : Eventval, ∀ ty : Typ, ∀ v1 : Val, ∀ ev2 : Eventval, ∀ v2 : Val, eventval_match(ge, ev1, ty, v1) → eventval_match(ge, ev2, ty, v2) → eventval_type(ev1) == eventval_type(ev2)", meson([ety]))
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let sym = "(∀ id : Positive, senv_find_symbol(ge2, id) == senv_find_symbol(ge1, id))"
  let pubsym = "(∀ id : Positive, senv_public_symbol(ge2, id) == senv_public_symbol(ge1, id))"
  let ges = "∀ ge1 : Senv, ∀ ge2 : Senv, "
  let _ = lemma("eventval_valid_preserved", ges + pubsym + " → (∀ ev : Eventval, eventval_valid(ge1, ev) → eventval_valid(ge2, ev))",
    seq([gens, @tactics.disch_then(h => rw([thm("eventval_valid"), h]))]))
  let one = lemma(
    "eventval_match_preserved", ges + pubsym + " → \{sym} → (\{mys}eventval_match(ge1, ev, ty, v) → eventval_match(ge2, ev, ty, v))",
    seq([gens, @tactics.disch_then(hp => @tactics.disch_then(hs => rw([cases, hp, hs])))]),
  )
  let ls = thm("eventval_list_match_rules")
  let _ = lemma(
    "eventval_list_match_length",
    ge + "∀ evl : List[Eventval], ∀ tyl : List[Typ], ∀ vl : List[Val], eventval_list_match(ge, evl, tyl, vl) → LENGTH(vl) == LENGTH(tyl)",
    seq([@decl.match_mp_tac(thm("eventval_list_match_induct")), strip(), asm_rw([@lists.thm("LENGTH")])]),
  )
  let preserved = lemma(
    "eventval_list_match_symbols",
    ge + "∀ evl : List[Eventval], ∀ tyl : List[Typ], ∀ vl : List[Val], eventval_list_match(ge, evl, tyl, vl) → (∀ ge2 : Senv, (∀ id : Positive, senv_public_symbol(ge2, id) == senv_public_symbol(ge, id)) → (∀ id : Positive, senv_find_symbol(ge2, id) == senv_find_symbol(ge, id)) → eventval_list_match(ge2, evl, tyl, vl))",
    seq([@decl.match_mp_tac(thm("eventval_list_match_induct")), meson([one, ls])]),
  )
  let _ = lemma(
    "eventval_list_match_preserved", ges + pubsym + " → \{sym} → (∀ evl : List[Eventval], ∀ tyl : List[Typ], ∀ vl : List[Val], eventval_list_match(ge1, evl, tyl, vl) → eventval_list_match(ge2, evl, tyl, vl))",
    meson([preserved]),
  )
  let _ = lemma(
    "match_traces_preserved", ges + pubsym + " → (∀ t1 : List[Event], ∀ t2 : List[Event], match_traces(ge1, t1, t2) → match_traces(ge2, t1, t2))",
    seq([gens, @tactics.disch_then(h => rw([thm("match_traces_cases"), thm("eventval_valid"), h]))]),
  )
}

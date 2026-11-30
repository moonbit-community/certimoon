// CompCert's common/Events.v (v3.18), the extcall_properties record
// and the two abstract external-call families. Each HOL constant ranges
// over families that satisfy every record field at every signature.
// The empty relation inhabits this subtype. The two source axioms
// therefore follow from the type bijection for every interpretation.

///|
let extcall_sem_type : String = "(Senv, List[Val], Mem, List[Event], Val, Mem) -> Bool"

///|
let extcall_arguments : String = "∀ ge : Senv, ∀ vargs : List[Val], ∀ m1 : Mem, ∀ t : List[Event], ∀ vres : Val, ∀ m2 : Mem, "

///|
fn extcall_fields() -> Array[(String, String)] {
  let call = "sem(ge, vargs, m1, t, vres, m2)"
  let mi = "(Positive) -> Option[(Positive, Int)]"
  [
    ("ec_well_typed", extcall_arguments + "\{call} → val_has_rettype(vres, sig_res(sg))"),
    ("ec_symbols_preserved", "∀ ge1 : Senv, ∀ ge2 : Senv, ∀ vargs : List[Val], ∀ m1 : Mem, ∀ t : List[Event], ∀ vres : Val, ∀ m2 : Mem, senv_equiv(ge1, ge2) → sem(ge1, vargs, m1, t, vres, m2) → sem(ge2, vargs, m1, t, vres, m2)"),
    ("ec_valid_block", extcall_arguments + "∀ b : Positive, \{call} → mem_valid_block(m1, b) → mem_valid_block(m2, b)"),
    ("ec_max_perm", extcall_arguments + "∀ b : Positive, ∀ ofs : Int, ∀ p : Permission, \{call} → mem_valid_block(m1, b) → mem_perm(m2, b, ofs, Max, p) → mem_perm(m1, b, ofs, Max, p)"),
    ("ec_readonly", extcall_arguments + "∀ b : Positive, ∀ ofs : Int, ∀ n : Int, ∀ bytes : List[Memval], \{call} → mem_valid_block(m1, b) → mem_loadbytes(m2, b, ofs, n) == SOME(bytes) → (∀ i : Int, ofs <= i && i < ofs + n → !mem_perm(m1, b, i, Max, Writable)) → mem_loadbytes(m1, b, ofs, n) == SOME(bytes)"),
    ("ec_mem_extends", extcall_arguments + "∀ m1' : Mem, ∀ vargs' : List[Val], \{call} → mem_extends(m1, m1') → val_lessdef_list(vargs, vargs') → (∃ vres' : Val, ∃ m2' : Mem, sem(ge, vargs', m1', t, vres', m2') && val_lessdef(vres, vres') && mem_extends(m2, m2') && mem_unchanged_on(loc_out_of_bounds(m1), m1', m2'))"),
    ("ec_mem_inject", "∀ ge1 : Senv, ∀ ge2 : Senv, ∀ vargs : List[Val], ∀ m1 : Mem, ∀ t : List[Event], ∀ vres : Val, ∀ m2 : Mem, ∀ f : \{mi}, ∀ m1' : Mem, ∀ vargs' : List[Val], symbols_inject(f, ge1, ge2) → sem(ge1, vargs, m1, t, vres, m2) → mem_inject(f, m1, m1') → val_inject_list(f, vargs, vargs') → (∃ f' : \{mi}, ∃ vres' : Val, ∃ m2' : Mem, sem(ge2, vargs', m1', t, vres', m2') && val_inject(f', vres, vres') && mem_inject(f', m2, m2') && mem_unchanged_on(loc_unmapped(f), m1, m2) && mem_unchanged_on(loc_out_of_reach(f, m1), m1', m2') && inject_incr(f, f') && inject_separated(f, f', m1, m1'))"),
    ("ec_trace_length", extcall_arguments + "\{call} → LENGTH(t) <= 1"),
    ("ec_receptive", extcall_arguments + "∀ t2 : List[Event], \{call} → match_traces(ge, t, t2) → (∃ vres2 : Val, ∃ m3 : Mem, sem(ge, vargs, m1, t2, vres2, m3))"),
    ("ec_determ", extcall_arguments + "∀ t2 : List[Event], ∀ vres2 : Val, ∀ m3 : Mem, \{call} → sem(ge, vargs, m1, t2, vres2, m3) → match_traces(ge, t, t2) && (t == t2 → vres == vres2 && m2 == m3)"),
  ]
}

///|
fn define_extcall_contract() -> Unit raise {
  let mi = "(Positive) -> Option[(Positive, Int)]"
  let _ = def(
    "meminj_preserves_globals",
    "∀ ge : Genv[F, V], ∀ f : \{mi}, meminj_preserves_globals(ge, f) == ((∀ id : Positive, ∀ b : Positive, genv_find_symbol(ge, id) == SOME(b) → f(b) == SOME((b, int_of_num(0)))) && (∀ b : Positive, ∀ gv : Globvar[V], genv_find_var_info(ge, b) == SOME(gv) → f(b) == SOME((b, int_of_num(0)))) && (∀ b1 : Positive, ∀ b2 : Positive, ∀ delta : Int, ∀ gv : Globvar[V], genv_find_var_info(ge, b2) == SOME(gv) → f(b1) == SOME((b2, delta)) → b2 == b1))",
  )
  let _ = def("symbols_inject",
    "∀ f : \{mi}, ∀ ge1 : Senv, ∀ ge2 : Senv, symbols_inject(f, ge1, ge2) == ((∀ id : Positive, senv_public_symbol(ge2, id) == senv_public_symbol(ge1, id)) && (∀ id : Positive, ∀ b1 : Positive, ∀ b2 : Positive, ∀ delta : Int, f(b1) == SOME((b2, delta)) → senv_find_symbol(ge1, id) == SOME(b1) → delta == int_of_num(0) && senv_find_symbol(ge2, id) == SOME(b2)) && (∀ id : Positive, ∀ b1 : Positive, senv_public_symbol(ge1, id) → senv_find_symbol(ge1, id) == SOME(b1) → (∃ b2 : Positive, f(b1) == SOME((b2, int_of_num(0))) && senv_find_symbol(ge2, id) == SOME(b2))) && (∀ b1 : Positive, ∀ b2 : Positive, ∀ delta : Int, f(b1) == SOME((b2, delta)) → senv_block_is_volatile(ge2, b2) == senv_block_is_volatile(ge1, b1)))",
  )
  let _ = def("loc_out_of_bounds", "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, loc_out_of_bounds(m, b, ofs) == !mem_perm(m, b, ofs, Max, Nonempty)")
  let _ = def("loc_not_writable", "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, loc_not_writable(m, b, ofs) == !mem_perm(m, b, ofs, Max, Writable)")
  let _ = def("loc_unmapped", "∀ f : \{mi}, ∀ b : Positive, ∀ ofs : Int, loc_unmapped(f, b, ofs) == (f(b) == NONE)")
  let _ = def("loc_out_of_reach", "∀ f : \{mi}, ∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, loc_out_of_reach(f, m, b, ofs) == (∀ b0 : Positive, ∀ delta : Int, f(b0) == SOME((b, delta)) → !mem_perm(m, b0, ofs - delta, Max, Nonempty))")
  let _ = def("inject_separated", "∀ f : \{mi}, ∀ f' : \{mi}, ∀ m1 : Mem, ∀ m2 : Mem, inject_separated(f, f', m1, m2) == (∀ b1 : Positive, ∀ b2 : Positive, ∀ delta : Int, f(b1) == NONE → f'(b1) == SOME((b2, delta)) → !mem_valid_block(m1, b1) && !mem_valid_block(m2, b2))")
  let fields = extcall_fields().map(p => "(" + p.1 + ")").join(" && ")
  let props = def("extcall_properties", "∀ sem : \{extcall_sem_type}, ∀ sg : Signature, extcall_properties(sem, sg) == (\{fields})")
  let family = "(List[Char], Signature) -> (\{extcall_sem_type})"
  let wf = def("extcall_family_wf", "∀ calls : \{family}, extcall_family_wf(calls) == (∀ name : List[Char], ∀ sg : Signature, extcall_properties(calls(name, sg), sg))")
  let exists = @decl.prove(tm("∃ calls : \{family}, extcall_family_wf(calls)"), seq([
    @tactics.exists_tac(tm("(name : List[Char]) => (sg : Signature) => (ge : Senv) => (args : List[Val]) => (m1 : Mem) => (t : List[Event]) => (v : Val) => (m2 : Mem) => F")),
    rw([wf, props]),
  ]))
  record("extcall_family_tybij", @class.new_type_definition("extcall_family", ("mk_extcall_family", "dest_extcall_family"), exists), kind="datatype")
  for name in ["external_functions", "inline_assembly"] {
    let c = name + "_family"
    @kernel.new_constant(c, @term_syntax.parse_type("Extcall_family"))
    if in_load.val {
      entries.push({ kind: "constant", name: c, text: c + " : Extcall_family" })
    }
    let _ = def(name + "_sem", "∀ name : List[Char], ∀ sg : Signature, \{name}_sem(name, sg) == dest_extcall_family(\{c}, name, sg)")
  }
}

///|
fn prove_extcall_contract() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let family = lemma(
    "extcall_family_properties", "∀ fam : Extcall_family, ∀ name : List[Char], ∀ sg : Signature, extcall_properties(dest_extcall_family(fam, name, sg), sg)",
    seq([@tactics.gen_tac, @tactics.mp_tac(@bool.ispec(tm("(fam : Extcall_family)"), @bool.conjunct1(thm("extcall_family_tybij")))),
      meson([thm("extcall_family_tybij"), thm("extcall_family_wf")])]),
  )
  for name in ["external_functions", "inline_assembly"] {
    let _ = lemma(name + "_properties", "∀ name : List[Char], ∀ sg : Signature, extcall_properties(\{name}_sem(name, sg), sg)", rw([thm(name + "_sem"), family]))
  }
  for i, f in extcall_fields() {
    let _ = lemma(f.0, "∀ sem : \{extcall_sem_type}, ∀ sg : Signature, extcall_properties(sem, sg) → (\{f.1})",
      seq([gens, rw([thm("extcall_properties")]), @tactics.disch_then(h => @tactics.accept_tac(@bool.conjuncts_rule(h).to_array()[i]))]))
  }
}

// CompCert's common/Globalenvs.v (v3.18), Senv and Genv.to_senv.
// Senv is a subtype bundling the four functions and the next available
// block with all six proof fields. Coq's boolean = true is the predicate
// itself. Its 32-bit-only shift lemma is unused on the 64-bit target.

///|
let senv_fields : Array[String] = [
  "senv_find_symbol", "senv_public_symbol", "senv_invert_symbol", "senv_block_is_volatile", "senv_nextblock",
]

///|
let senv_args : String = "∀ fsym : (Positive) -> Option[Positive], ∀ public : (Positive) -> Bool, ∀ isym : (Positive) -> Option[Positive], ∀ vol : (Positive) -> Bool, ∀ n : Positive, "

///|
fn define_senv() -> Unit raise {
  let opt = "((Positive) -> Option[Positive])"
  let flag = "((Positive) -> Bool)"
  let rep = "(\{opt}, \{flag}, \{opt}, \{flag}, Positive)"
  let wf = def(
    "senv_wf",
    senv_args + "senv_wf(fsym, public, isym, vol, n) == ((∀ id1 : Positive, ∀ id2 : Positive, ∀ b : Positive, fsym(id1) == SOME(b) → fsym(id2) == SOME(b) → id1 == id2) && (∀ id : Positive, ∀ b : Positive, isym(b) == SOME(id) → fsym(id) == SOME(b)) && (∀ id : Positive, ∀ b : Positive, fsym(id) == SOME(b) → isym(b) == SOME(id)) && (∀ id : Positive, public(id) → (∃ b : Positive, fsym(id) == SOME(b))) && (∀ id : Positive, ∀ b : Positive, fsym(id) == SOME(b) → plt(b, n)) && (∀ b : Positive, vol(b) → plt(b, n)))",
  )
  let proj = ["FST(d)", "FST(SND(d))", "FST(SND(SND(d)))", "FST(SND(SND(SND(d))))", "SND(SND(SND(SND(d))))"]
  let none = "((i : Positive) => (NONE : Option[Positive]))"
  let ff = "((i : Positive) => F)"
  let exists = @tactics.prove(
    tm("∃ d : \{rep}, senv_wf(\{proj.join(", ")})"),
    seq([@tactics.exists_tac(tm("(\{none}, \{ff}, \{none}, \{ff}, XH)")), rw([wf, @pair.thm("FST"), @pair.thm("SND"), @ind_types.distinctness("option")])]),
  )
  record("senv_tybij", @class.new_type_definition("senv", ("mk_senv", "dest_senv"), exists), kind="datatype")
  let _ = def("mksenv", senv_args + "mksenv(fsym, public, isym, vol, n) == mk_senv((fsym, public, isym, vol, n))")
  for idx, name in senv_fields {
    let _ = def(name, "∀ ge : Senv, \{name}(ge) == ((d : \{rep}) => \{proj[idx]})(dest_senv(ge))")
  }
  let _ = def("senv_symbol_address", "∀ ge : Senv, ∀ id : Positive, ∀ ofs : Word[64], senv_symbol_address(ge, id, ofs) == (match senv_find_symbol(ge, id) { SOME(b) => Vptr(b, ofs); NONE => Vundef })")
  let _ = def("senv_equiv", "∀ se1 : Senv, ∀ se2 : Senv, senv_equiv(se1, se2) == ((∀ id : Positive, senv_find_symbol(se2, id) == senv_find_symbol(se1, id)) && (∀ id : Positive, senv_public_symbol(se2, id) == senv_public_symbol(se1, id)) && (∀ b : Positive, senv_block_is_volatile(se2, b) == senv_block_is_volatile(se1, b)))")
  let _ = def("genv_to_senv", "∀ ge : Genv[F, V], genv_to_senv(ge) == mksenv(genv_find_symbol(ge), genv_public_symbol(ge), genv_invert_symbol(ge), genv_block_is_volatile(ge), genv_next(ge))")
}

///|
fn prove_senv() -> Unit raise {
  let tybij = thm("senv_tybij")
  let fields = senv_fields.map(name => thm(name))
  let args = "(fsym, public, isym, vol, n)"
  let wf = lemma(
    "senv_wf_fields",
    "∀ ge : Senv, senv_wf(senv_find_symbol(ge), senv_public_symbol(ge), senv_invert_symbol(ge), senv_block_is_volatile(ge), senv_nextblock(ge))",
    seq([rw(fields), meson([tybij])]),
  )
  let facts = @simp.rewrite_rule(ths([thm("senv_wf")]))(wf)
  let field_goals = [
    ("senv_find_symbol_injective", "∀ id1 : Positive, ∀ id2 : Positive, ∀ b : Positive, senv_find_symbol(ge, id1) == SOME(b) → senv_find_symbol(ge, id2) == SOME(b) → id1 == id2"),
    ("senv_invert_find_symbol", "∀ id : Positive, ∀ b : Positive, senv_invert_symbol(ge, b) == SOME(id) → senv_find_symbol(ge, id) == SOME(b)"),
    ("senv_find_invert_symbol", "∀ id : Positive, ∀ b : Positive, senv_find_symbol(ge, id) == SOME(b) → senv_invert_symbol(ge, b) == SOME(id)"),
    ("senv_public_symbol_exists", "∀ id : Positive, senv_public_symbol(ge, id) → (∃ b : Positive, senv_find_symbol(ge, id) == SOME(b))"),
    ("senv_find_symbol_below", "∀ id : Positive, ∀ b : Positive, senv_find_symbol(ge, id) == SOME(b) → plt(b, senv_nextblock(ge))"),
    ("senv_block_is_volatile_below", "∀ b : Positive, senv_block_is_volatile(ge, b) → plt(b, senv_nextblock(ge))"),
  ]
  for item in field_goals {
    let _ = lemma(item.0, "∀ ge : Senv, " + item.1, meson([facts]))
  }
  let project = (name : String, arg : String) => "\{name}(mksenv\{args}) == \{arg}"
  let variables = ["fsym", "public", "isym", "vol", "n"]
  let eqs = []
  for i, name in senv_fields {
    eqs.push(project(name, variables[i]))
  }
  let mk_fields = lemma(
    "senv_mksenv_fields",
    senv_args + "senv_wf\{args} → " + eqs.join(" && "),
    seq([strip(), have("dest_senv(mk_senv(((fsym : (Positive) -> Option[Positive]), (public : (Positive) -> Bool), (isym : (Positive) -> Option[Positive]), (vol : (Positive) -> Bool), (n : Positive)))) == \{args}",
      asm_rw([@equal.gsym(@bool.conjunct2(tybij)), @pair.thm("SND"), @pair.thm("FST")])),
      asm_rw(fields + [thm("mksenv"), @pair.thm("SND"), @pair.thm("FST")])]),
  )
  let shift = (defs : Array[@kernel.Thm]) => seq([
    @tactics.repeat_tac(@tactics.gen_tac), rw([thm("senv_symbol_address")]),
    @tactics.struct_cases_tac(@bool.ispec(tm("senv_find_symbol((ge : Senv), id)"), @ind_types.cases("option"))),
    rw(defs),
  ])
  let _ = lemma(
    "senv_shift_symbol_address",
    "∀ ge : Senv, ∀ id : Positive, ∀ ofs : Word[64], ∀ delta : Word[64], senv_symbol_address(ge, id, integers_add(ofs, delta)) == val_offset_ptr(senv_symbol_address(ge, id, ofs), delta)",
    shift([thm("val_offset_ptr")]),
  )
  let _ = lemma(
    "senv_shift_symbol_address_64",
    "∀ ge : Senv, ∀ id : Positive, ∀ ofs : Word[64], ∀ n : Word[64], archi_ptr64 → senv_symbol_address(ge, id, integers_add(ofs, ptrofs_of_int64(n))) == val_addl(senv_symbol_address(ge, id, ofs), Vlong(n))",
    shift([thm("val_addl"), thm("archi_ptr64")]),
  )
  let s = @equal.gsym(thm("genv_find_symbol"))
  let to_wf = lemma(
    "genv_to_senv_wf",
    "∀ ge : Genv[F, V], senv_wf(genv_find_symbol(ge), genv_public_symbol(ge), genv_invert_symbol(ge), genv_block_is_volatile(ge), genv_next(ge))",
    rw([thm("senv_wf"), @simp.rewrite_rule(ths([s]))(thm("genv_vars_inj")), thm("genv_invert_find_symbol"), thm("genv_find_invert_symbol"), thm("genv_public_symbol_exists"), @simp.rewrite_rule(ths([s]))(thm("genv_symb_range")), thm("genv_block_is_volatile_below")]),
  )
  let _ = lemma(
    "genv_to_senv_fields",
    "∀ ge : Genv[F, V], senv_find_symbol(genv_to_senv(ge)) == genv_find_symbol(ge) && senv_public_symbol(genv_to_senv(ge)) == genv_public_symbol(ge) && senv_invert_symbol(genv_to_senv(ge)) == genv_invert_symbol(ge) && senv_block_is_volatile(genv_to_senv(ge)) == genv_block_is_volatile(ge) && senv_nextblock(genv_to_senv(ge)) == genv_next(ge)",
    seq([rw([thm("genv_to_senv")]), asm_simp([mk_fields, to_wf])]),
  )
}

// CompCert's riscV/Op.v (v3.18), by Xavier Leroy (INRIA) and Prashanth
// Mundkur (SRI International). Copyright INRIA. The SRI contributions
// are adapted under its contributor agreement with INRIA. See LICENSE.
//
// The three syntax types retain all upstream constructors and payloads.
// Machine integers, floating-point bit patterns and Ptrofs use the word
// types from common. eq_condition, eq_operation and eq_addressing are
// HOL equality. eval_condition uses the 64-bit RISC-V memory model.
// eval_operation_with_symbols and eval_addressing_with_symbols factor out
// the one Genv operation shared by the two preservation proofs. The
// public evaluators apply them to Genv.symbol_address. op_typing proves
// type soundness for all operations other than the polymorphic move.
// op_inject covers all three evaluators under memory extensions and injections.
// op_builtin.mbt checks builtin argument constraints for Selection.
// Allocation uses offset_addressing in its block expansion relation.
//
// Not ported (this list covers all of Op.v, whose port spans the op*.mbt
// files):
// - eval_offset_addressing: unused by the slice.
// - valid_pointer_extends, weak_valid_pointer_extends,
//   weak_valid_pointer_no_overflow_extends and
//   valid_different_pointers_extends, Op.v's restatements of Memory's
//   lemmas for extensions: op_inject.mbt uses mem_valid_pointer_extends
//   and mem_weak_valid_pointer_extends directly.

///|
fn datatype(name : String, spec : String) -> Unit raise {
  let (induction, recursion) = try {
    if name == "operation" || name == "asm_instruction" {
      large_backend_type(name, spec)
    } else {
      @ind_types.define_type(spec)
    }
  } catch {
    e =>
      raise Failure("compcert/backend: datatype " + name + ": " + e.to_string())
  }
  record(name + "_induct", induction, "datatype")
  record(name + "_recursion", recursion, "datatype")
}

///|
fn define_op_syntax() -> Unit raise {
  datatype(
    "condition",
    (
      #|enum Condition {
      #|  Ccomp(Comparison);
      #|  Ccompu(Comparison);
      #|  Ccompimm(Comparison, Word[32]);
      #|  Ccompuimm(Comparison, Word[32]);
      #|  Ccompl(Comparison);
      #|  Ccomplu(Comparison);
      #|  Ccomplimm(Comparison, Word[64]);
      #|  Ccompluimm(Comparison, Word[64]);
      #|  Ccompf(Comparison);
      #|  Cnotcompf(Comparison);
      #|  Ccompfs(Comparison);
      #|  Cnotcompfs(Comparison)
      #|}
    ),
  )
  datatype(
    "operation",
    (
      #|enum Operation {
      #|  Omove;
      #|  Ointconst(Word[32]);
      #|  Olongconst(Word[64]);
      #|  Ofloatconst(Word[64]);
      #|  Osingleconst(Word[32]);
      #|  Oaddrsymbol(Positive, Word[64]);
      #|  Oaddrstack(Word[64]);
      #|  Ocast8signed;
      #|  Ocast16signed;
      #|  Oadd;
      #|  Oaddimm(Word[32]);
      #|  Oneg;
      #|  Osub;
      #|  Omul;
      #|  Omulhs;
      #|  Omulhu;
      #|  Odiv;
      #|  Odivu;
      #|  Omod;
      #|  Omodu;
      #|  Oand;
      #|  Oandimm(Word[32]);
      #|  Oor;
      #|  Oorimm(Word[32]);
      #|  Oxor;
      #|  Oxorimm(Word[32]);
      #|  Oshl;
      #|  Oshlimm(Word[32]);
      #|  Oshr;
      #|  Oshrimm(Word[32]);
      #|  Oshru;
      #|  Oshruimm(Word[32]);
      #|  Oshrximm(Word[32]);
      #|  Omakelong;
      #|  Olowlong;
      #|  Ohighlong;
      #|  Ocast32signed;
      #|  Ocast32unsigned;
      #|  Oaddl;
      #|  Oaddlimm(Word[64]);
      #|  Onegl;
      #|  Osubl;
      #|  Omull;
      #|  Omullhs;
      #|  Omullhu;
      #|  Odivl;
      #|  Odivlu;
      #|  Omodl;
      #|  Omodlu;
      #|  Oandl;
      #|  Oandlimm(Word[64]);
      #|  Oorl;
      #|  Oorlimm(Word[64]);
      #|  Oxorl;
      #|  Oxorlimm(Word[64]);
      #|  Oshll;
      #|  Oshllimm(Word[32]);
      #|  Oshrl;
      #|  Oshrlimm(Word[32]);
      #|  Oshrlu;
      #|  Oshrluimm(Word[32]);
      #|  Oshrxlimm(Word[32]);
      #|  Onegf;
      #|  Oabsf;
      #|  Oaddf;
      #|  Osubf;
      #|  Omulf;
      #|  Odivf;
      #|  Onegfs;
      #|  Oabsfs;
      #|  Oaddfs;
      #|  Osubfs;
      #|  Omulfs;
      #|  Odivfs;
      #|  Osingleoffloat;
      #|  Ofloatofsingle;
      #|  Ointoffloat;
      #|  Ointuoffloat;
      #|  Ofloatofint;
      #|  Ofloatofintu;
      #|  Ointofsingle;
      #|  Ointuofsingle;
      #|  Osingleofint;
      #|  Osingleofintu;
      #|  Olongoffloat;
      #|  Olonguoffloat;
      #|  Ofloatoflong;
      #|  Ofloatoflongu;
      #|  Olongofsingle;
      #|  Olonguofsingle;
      #|  Osingleoflong;
      #|  Osingleoflongu;
      #|  Ocmp(Condition);
      #|  Osel(Condition, Typ)
      #|}
    ),
  )
  datatype(
    "addressing", "enum Addressing { Aindexed(Word[64]); Aglobal(Positive, Word[64]); Ainstack(Word[64]) }",
  )
}

///|
/// These nonrecursive tables have one case per opcode. The primitive HOL
/// definition avoids the pattern and termination analysis in define.
fn op_table(name : String, equation : String) -> Unit raise {
  record(name, @drule.new_definition(@common.tm(equation)), "definition")
}

///|
fn define_op_evaluation() -> Unit raise {
  def(
    "eval_condition",
    (
      #|∀ cond : Condition, ∀ vl : List[Val], ∀ m : Mem, eval_condition(cond, vl, m) == (match cond {
      #|  Ccomp(c) => match vl { CONS(v1, CONS(v2, NIL)) => val_cmp_bool(c, v1, v2); rest => NONE };
      #|  Ccompu(c) => match vl { CONS(v1, CONS(v2, NIL)) => val_cmpu_bool(mem_valid_pointer(m), c, v1, v2); rest => NONE };
      #|  Ccompimm(c, n) => match vl { CONS(v1, NIL) => val_cmp_bool(c, v1, Vint(n)); rest => NONE };
      #|  Ccompuimm(c, n) => match vl { CONS(v1, NIL) => val_cmpu_bool(mem_valid_pointer(m), c, v1, Vint(n)); rest => NONE };
      #|  Ccompl(c) => match vl { CONS(v1, CONS(v2, NIL)) => val_cmpl_bool(c, v1, v2); rest => NONE };
      #|  Ccomplu(c) => match vl { CONS(v1, CONS(v2, NIL)) => val_cmplu_bool(mem_valid_pointer(m), c, v1, v2); rest => NONE };
      #|  Ccomplimm(c, n) => match vl { CONS(v1, NIL) => val_cmpl_bool(c, v1, Vlong(n)); rest => NONE };
      #|  Ccompluimm(c, n) => match vl { CONS(v1, NIL) => val_cmplu_bool(mem_valid_pointer(m), c, v1, Vlong(n)); rest => NONE };
      #|  Ccompf(c) => match vl { CONS(v1, CONS(v2, NIL)) => val_cmpf_bool(c, v1, v2); rest => NONE };
      #|  Cnotcompf(c) => match vl { CONS(v1, CONS(v2, NIL)) => option_map(((b : Bool) => !b), val_cmpf_bool(c, v1, v2)); rest => NONE };
      #|  Ccompfs(c) => match vl { CONS(v1, CONS(v2, NIL)) => val_cmpfs_bool(c, v1, v2); rest => NONE };
      #|  Cnotcompfs(c) => match vl { CONS(v1, CONS(v2, NIL)) => option_map(((b : Bool) => !b), val_cmpfs_bool(c, v1, v2)); rest => NONE }
      #|})
    ),
  )
  op_table(
    "eval_operation_with_symbols",
    (
      #|∀ symbol_address : (Positive, Word[64]) -> Val, ∀ sp : Val, ∀ op : Operation, ∀ vl : List[Val], ∀ m : Mem, eval_operation_with_symbols(symbol_address, sp, op, vl, m) == (match op {
      #|  Omove => match vl { CONS(v1, NIL) => SOME(v1); rest => NONE };
      #|  Ointconst(n) => match vl { NIL => SOME(Vint(n)); rest => NONE };
      #|  Olongconst(n) => match vl { NIL => SOME(Vlong(n)); rest => NONE };
      #|  Ofloatconst(n) => match vl { NIL => SOME(Vfloat(n)); rest => NONE };
      #|  Osingleconst(n) => match vl { NIL => SOME(Vsingle(n)); rest => NONE };
      #|  Oaddrsymbol(s, ofs) => match vl { NIL => SOME(symbol_address(s, ofs)); rest => NONE };
      #|  Oaddrstack(ofs) => match vl { NIL => SOME(val_offset_ptr(sp, ofs)); rest => NONE };
      #|  Ocast8signed => match vl { CONS(v1, NIL) => SOME(val_sign_ext(int_of_num(8), v1)); rest => NONE };
      #|  Ocast16signed => match vl { CONS(v1, NIL) => SOME(val_sign_ext(int_of_num(16), v1)); rest => NONE };
      #|  Oadd => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_add(v1, v2)); rest => NONE };
      #|  Oaddimm(n) => match vl { CONS(v1, NIL) => SOME(val_add(v1, Vint(n))); rest => NONE };
      #|  Oneg => match vl { CONS(v1, NIL) => SOME(val_neg(v1)); rest => NONE };
      #|  Osub => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_sub(v1, v2)); rest => NONE };
      #|  Omul => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_mul(v1, v2)); rest => NONE };
      #|  Omulhs => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_mulhs(v1, v2)); rest => NONE };
      #|  Omulhu => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_mulhu(v1, v2)); rest => NONE };
      #|  Odiv => match vl { CONS(v1, CONS(v2, NIL)) => val_divs(v1, v2); rest => NONE };
      #|  Odivu => match vl { CONS(v1, CONS(v2, NIL)) => val_divu(v1, v2); rest => NONE };
      #|  Omod => match vl { CONS(v1, CONS(v2, NIL)) => val_mods(v1, v2); rest => NONE };
      #|  Omodu => match vl { CONS(v1, CONS(v2, NIL)) => val_modu(v1, v2); rest => NONE };
      #|  Oand => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_and(v1, v2)); rest => NONE };
      #|  Oandimm(n) => match vl { CONS(v1, NIL) => SOME(val_and(v1, Vint(n))); rest => NONE };
      #|  Oor => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_or(v1, v2)); rest => NONE };
      #|  Oorimm(n) => match vl { CONS(v1, NIL) => SOME(val_or(v1, Vint(n))); rest => NONE };
      #|  Oxor => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_xor(v1, v2)); rest => NONE };
      #|  Oxorimm(n) => match vl { CONS(v1, NIL) => SOME(val_xor(v1, Vint(n))); rest => NONE };
      #|  Oshl => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_shl(v1, v2)); rest => NONE };
      #|  Oshlimm(n) => match vl { CONS(v1, NIL) => SOME(val_shl(v1, Vint(n))); rest => NONE };
      #|  Oshr => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_shr(v1, v2)); rest => NONE };
      #|  Oshrimm(n) => match vl { CONS(v1, NIL) => SOME(val_shr(v1, Vint(n))); rest => NONE };
      #|  Oshru => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_shru(v1, v2)); rest => NONE };
      #|  Oshruimm(n) => match vl { CONS(v1, NIL) => SOME(val_shru(v1, Vint(n))); rest => NONE };
      #|  Oshrximm(n) => match vl { CONS(v1, NIL) => val_shrx(v1, Vint(n)); rest => NONE };
      #|  Omakelong => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_longofwords(v1, v2)); rest => NONE };
      #|  Olowlong => match vl { CONS(v1, NIL) => SOME(val_loword(v1)); rest => NONE };
      #|  Ohighlong => match vl { CONS(v1, NIL) => SOME(val_hiword(v1)); rest => NONE };
      #|  Ocast32signed => match vl { CONS(v1, NIL) => SOME(val_longofint(v1)); rest => NONE };
      #|  Ocast32unsigned => match vl { CONS(v1, NIL) => SOME(val_longofintu(v1)); rest => NONE };
      #|  Oaddl => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_addl(v1, v2)); rest => NONE };
      #|  Oaddlimm(n) => match vl { CONS(v1, NIL) => SOME(val_addl(v1, Vlong(n))); rest => NONE };
      #|  Onegl => match vl { CONS(v1, NIL) => SOME(val_negl(v1)); rest => NONE };
      #|  Osubl => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_subl(v1, v2)); rest => NONE };
      #|  Omull => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_mull(v1, v2)); rest => NONE };
      #|  Omullhs => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_mullhs(v1, v2)); rest => NONE };
      #|  Omullhu => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_mullhu(v1, v2)); rest => NONE };
      #|  Odivl => match vl { CONS(v1, CONS(v2, NIL)) => val_divls(v1, v2); rest => NONE };
      #|  Odivlu => match vl { CONS(v1, CONS(v2, NIL)) => val_divlu(v1, v2); rest => NONE };
      #|  Omodl => match vl { CONS(v1, CONS(v2, NIL)) => val_modls(v1, v2); rest => NONE };
      #|  Omodlu => match vl { CONS(v1, CONS(v2, NIL)) => val_modlu(v1, v2); rest => NONE };
      #|  Oandl => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_andl(v1, v2)); rest => NONE };
      #|  Oandlimm(n) => match vl { CONS(v1, NIL) => SOME(val_andl(v1, Vlong(n))); rest => NONE };
      #|  Oorl => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_orl(v1, v2)); rest => NONE };
      #|  Oorlimm(n) => match vl { CONS(v1, NIL) => SOME(val_orl(v1, Vlong(n))); rest => NONE };
      #|  Oxorl => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_xorl(v1, v2)); rest => NONE };
      #|  Oxorlimm(n) => match vl { CONS(v1, NIL) => SOME(val_xorl(v1, Vlong(n))); rest => NONE };
      #|  Oshll => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_shll(v1, v2)); rest => NONE };
      #|  Oshllimm(n) => match vl { CONS(v1, NIL) => SOME(val_shll(v1, Vint(n))); rest => NONE };
      #|  Oshrl => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_shrl(v1, v2)); rest => NONE };
      #|  Oshrlimm(n) => match vl { CONS(v1, NIL) => SOME(val_shrl(v1, Vint(n))); rest => NONE };
      #|  Oshrlu => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_shrlu(v1, v2)); rest => NONE };
      #|  Oshrluimm(n) => match vl { CONS(v1, NIL) => SOME(val_shrlu(v1, Vint(n))); rest => NONE };
      #|  Oshrxlimm(n) => match vl { CONS(v1, NIL) => val_shrxl(v1, Vint(n)); rest => NONE };
      #|  Onegf => match vl { CONS(v1, NIL) => SOME(val_negf(v1)); rest => NONE };
      #|  Oabsf => match vl { CONS(v1, NIL) => SOME(val_absf(v1)); rest => NONE };
      #|  Oaddf => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_addf(v1, v2)); rest => NONE };
      #|  Osubf => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_subf(v1, v2)); rest => NONE };
      #|  Omulf => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_mulf(v1, v2)); rest => NONE };
      #|  Odivf => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_divf(v1, v2)); rest => NONE };
      #|  Onegfs => match vl { CONS(v1, NIL) => SOME(val_negfs(v1)); rest => NONE };
      #|  Oabsfs => match vl { CONS(v1, NIL) => SOME(val_absfs(v1)); rest => NONE };
      #|  Oaddfs => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_addfs(v1, v2)); rest => NONE };
      #|  Osubfs => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_subfs(v1, v2)); rest => NONE };
      #|  Omulfs => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_mulfs(v1, v2)); rest => NONE };
      #|  Odivfs => match vl { CONS(v1, CONS(v2, NIL)) => SOME(val_divfs(v1, v2)); rest => NONE };
      #|  Osingleoffloat => match vl { CONS(v1, NIL) => SOME(val_singleoffloat(v1)); rest => NONE };
      #|  Ofloatofsingle => match vl { CONS(v1, NIL) => SOME(val_floatofsingle(v1)); rest => NONE };
      #|  Ointoffloat => match vl { CONS(v1, NIL) => val_intoffloat(v1); rest => NONE };
      #|  Ointuoffloat => match vl { CONS(v1, NIL) => val_intuoffloat(v1); rest => NONE };
      #|  Ofloatofint => match vl { CONS(v1, NIL) => val_floatofint(v1); rest => NONE };
      #|  Ofloatofintu => match vl { CONS(v1, NIL) => val_floatofintu(v1); rest => NONE };
      #|  Ointofsingle => match vl { CONS(v1, NIL) => val_intofsingle(v1); rest => NONE };
      #|  Ointuofsingle => match vl { CONS(v1, NIL) => val_intuofsingle(v1); rest => NONE };
      #|  Osingleofint => match vl { CONS(v1, NIL) => val_singleofint(v1); rest => NONE };
      #|  Osingleofintu => match vl { CONS(v1, NIL) => val_singleofintu(v1); rest => NONE };
      #|  Olongoffloat => match vl { CONS(v1, NIL) => val_longoffloat(v1); rest => NONE };
      #|  Olonguoffloat => match vl { CONS(v1, NIL) => val_longuoffloat(v1); rest => NONE };
      #|  Ofloatoflong => match vl { CONS(v1, NIL) => val_floatoflong(v1); rest => NONE };
      #|  Ofloatoflongu => match vl { CONS(v1, NIL) => val_floatoflongu(v1); rest => NONE };
      #|  Olongofsingle => match vl { CONS(v1, NIL) => val_longofsingle(v1); rest => NONE };
      #|  Olonguofsingle => match vl { CONS(v1, NIL) => val_longuofsingle(v1); rest => NONE };
      #|  Osingleoflong => match vl { CONS(v1, NIL) => val_singleoflong(v1); rest => NONE };
      #|  Osingleoflongu => match vl { CONS(v1, NIL) => val_singleoflongu(v1); rest => NONE };
      #|  Ocmp(c) => SOME(val_of_optbool(eval_condition(c, vl, m)));
      #|  Osel(c, ty) => match vl { CONS(v1, CONS(v2, tail)) => SOME(val_select(eval_condition(c, tail, m), v1, v2, ty)); rest => NONE }
      #|})
    ),
  )
  def(
    "eval_addressing_with_symbols",
    (
      #|∀ symbol_address : (Positive, Word[64]) -> Val, ∀ sp : Val, ∀ addr : Addressing, ∀ vl : List[Val],
      #|eval_addressing_with_symbols(symbol_address, sp, addr, vl) == (match (addr, vl) {
      #|  (Aindexed(n), CONS(v1, NIL)) => SOME(val_offset_ptr(v1, n));
      #|  (Aglobal(s, ofs), NIL) => SOME(symbol_address(s, ofs));
      #|  (Ainstack(n), NIL) => SOME(val_offset_ptr(sp, n));
      #|  (a, rest) => NONE
      #|})
    ),
  )
}

///|
fn define_op_globalenvs() -> Unit raise {
  def(
    "eval_operation", "∀ ge : Genv[F, V], ∀ sp : Val, ∀ op : Operation, ∀ vl : List[Val], ∀ m : Mem, eval_operation(ge, sp, op, vl, m) == eval_operation_with_symbols(genv_symbol_address(ge), sp, op, vl, m)",
  )
  def(
    "eval_addressing", "∀ ge : Genv[F, V], ∀ sp : Val, ∀ addr : Addressing, ∀ vl : List[Val], eval_addressing(ge, sp, addr, vl) == eval_addressing_with_symbols(genv_symbol_address(ge), sp, addr, vl)",
  )
}

///|
fn prove_op_globalenvs() -> Unit raise {
  let context = "∀ ge1 : Genv[F1, V1], ∀ ge2 : Genv[F2, V2], (∀ s : Positive, genv_find_symbol(ge2, s) == genv_find_symbol(ge1, s)) → "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  lemma(
    "op_symbol_address_preserved",
    context + "genv_symbol_address(ge2) == genv_symbol_address(ge1)",
    seq([
      gens,
      @tactics.disch_tac,
      rw([@class.thm("FUN_EQ_THM")]),
      @simp.asm_rewrite_tac(@list.List([thm("genv_symbol_address")])),
    ]),
  )
  let preserve = (name : String) => {
    seq([
      gens,
      @tactics.disch_then(h => {
        rw([thm(name), @drule.match_mp(thm("op_symbol_address_preserved"))(h)])
      }),
    ])
  }
  lemma(
    "eval_addressing_preserved",
    context +
    "(∀ sp : Val, ∀ addr : Addressing, ∀ vl : List[Val], eval_addressing(ge2, sp, addr, vl) == eval_addressing(ge1, sp, addr, vl))",
    preserve("eval_addressing"),
  )
  lemma(
    "eval_operation_preserved",
    context +
    "(∀ sp : Val, ∀ op : Operation, ∀ vl : List[Val], ∀ m : Mem, eval_operation(ge2, sp, op, vl, m) == eval_operation(ge1, sp, op, vl, m))",
    preserve("eval_operation"),
  )
  lemma(
    "eval_addressing_Ainstack",
    "∀ ge : Genv[F, V], ∀ sp : Val, ∀ ofs : Word[64], eval_addressing(ge, sp, Ainstack(ofs), NIL) == SOME(val_offset_ptr(sp, ofs))",
    rw([thm("eval_addressing"), thm("eval_addressing_with_symbols")]),
  )
  lemma(
    "eval_addressing_Ainstack_inv",
    "∀ ge : Genv[F, V], ∀ sp : Val, ∀ ofs : Word[64], ∀ vl : List[Val], ∀ v : Val, eval_addressing(ge, sp, Ainstack(ofs), vl) == SOME(v) → vl == NIL && v == val_offset_ptr(sp, ofs)",
    seq([
      gens,
      cases_on("vl", "List[Val]", "list"),
      rw([
        thm("eval_addressing"),
        thm("eval_addressing_with_symbols"),
        @ind_types.injectivity("option"),
        @ind_types.distinctness("option"),
      ]),
      @meson.asm_meson_tac(@list.List([])),
    ]),
  )
}

///|
fn define_op_types() -> Unit raise {
  def(
    "type_of_condition",
    (
      #|∀ c : Condition, type_of_condition(c) == (match c {
      #|  Ccomp(unused0) => CONS(Tint, CONS(Tint, NIL));
      #|  Ccompu(unused0) => CONS(Tint, CONS(Tint, NIL));
      #|  Ccompimm(unused0, unused1) => CONS(Tint, NIL);
      #|  Ccompuimm(unused0, unused1) => CONS(Tint, NIL);
      #|  Ccompl(unused0) => CONS(Tlong, CONS(Tlong, NIL));
      #|  Ccomplu(unused0) => CONS(Tlong, CONS(Tlong, NIL));
      #|  Ccomplimm(unused0, unused1) => CONS(Tlong, NIL);
      #|  Ccompluimm(unused0, unused1) => CONS(Tlong, NIL);
      #|  Ccompf(unused0) => CONS(Tfloat, CONS(Tfloat, NIL));
      #|  Cnotcompf(unused0) => CONS(Tfloat, CONS(Tfloat, NIL));
      #|  Ccompfs(unused0) => CONS(Tsingle, CONS(Tsingle, NIL));
      #|  Cnotcompfs(unused0) => CONS(Tsingle, CONS(Tsingle, NIL))
      #|})
    ),
  )
  op_table(
    "type_of_operation",
    (
      #|∀ op : Operation, type_of_operation(op) == (match op {
      #|  Omove => (NIL, Tint);
      #|  Ointconst(unused0) => (NIL, Tint);
      #|  Olongconst(unused0) => (NIL, Tlong);
      #|  Ofloatconst(f) => (NIL, Tfloat);
      #|  Osingleconst(f) => (NIL, Tsingle);
      #|  Oaddrsymbol(unused0, unused1) => (NIL, tptr);
      #|  Oaddrstack(unused0) => (NIL, tptr);
      #|  Ocast8signed => (CONS(Tint, NIL), Tint);
      #|  Ocast16signed => (CONS(Tint, NIL), Tint);
      #|  Oadd => (CONS(Tint, CONS(Tint, NIL)), Tint);
      #|  Oaddimm(unused0) => (CONS(Tint, NIL), Tint);
      #|  Oneg => (CONS(Tint, NIL), Tint);
      #|  Osub => (CONS(Tint, CONS(Tint, NIL)), Tint);
      #|  Omul => (CONS(Tint, CONS(Tint, NIL)), Tint);
      #|  Omulhs => (CONS(Tint, CONS(Tint, NIL)), Tint);
      #|  Omulhu => (CONS(Tint, CONS(Tint, NIL)), Tint);
      #|  Odiv => (CONS(Tint, CONS(Tint, NIL)), Tint);
      #|  Odivu => (CONS(Tint, CONS(Tint, NIL)), Tint);
      #|  Omod => (CONS(Tint, CONS(Tint, NIL)), Tint);
      #|  Omodu => (CONS(Tint, CONS(Tint, NIL)), Tint);
      #|  Oand => (CONS(Tint, CONS(Tint, NIL)), Tint);
      #|  Oandimm(unused0) => (CONS(Tint, NIL), Tint);
      #|  Oor => (CONS(Tint, CONS(Tint, NIL)), Tint);
      #|  Oorimm(unused0) => (CONS(Tint, NIL), Tint);
      #|  Oxor => (CONS(Tint, CONS(Tint, NIL)), Tint);
      #|  Oxorimm(unused0) => (CONS(Tint, NIL), Tint);
      #|  Oshl => (CONS(Tint, CONS(Tint, NIL)), Tint);
      #|  Oshlimm(unused0) => (CONS(Tint, NIL), Tint);
      #|  Oshr => (CONS(Tint, CONS(Tint, NIL)), Tint);
      #|  Oshrimm(unused0) => (CONS(Tint, NIL), Tint);
      #|  Oshru => (CONS(Tint, CONS(Tint, NIL)), Tint);
      #|  Oshruimm(unused0) => (CONS(Tint, NIL), Tint);
      #|  Oshrximm(unused0) => (CONS(Tint, NIL), Tint);
      #|  Omakelong => (CONS(Tint, CONS(Tint, NIL)), Tlong);
      #|  Olowlong => (CONS(Tlong, NIL), Tint);
      #|  Ohighlong => (CONS(Tlong, NIL), Tint);
      #|  Ocast32signed => (CONS(Tint, NIL), Tlong);
      #|  Ocast32unsigned => (CONS(Tint, NIL), Tlong);
      #|  Oaddl => (CONS(Tlong, CONS(Tlong, NIL)), Tlong);
      #|  Oaddlimm(unused0) => (CONS(Tlong, NIL), Tlong);
      #|  Onegl => (CONS(Tlong, NIL), Tlong);
      #|  Osubl => (CONS(Tlong, CONS(Tlong, NIL)), Tlong);
      #|  Omull => (CONS(Tlong, CONS(Tlong, NIL)), Tlong);
      #|  Omullhs => (CONS(Tlong, CONS(Tlong, NIL)), Tlong);
      #|  Omullhu => (CONS(Tlong, CONS(Tlong, NIL)), Tlong);
      #|  Odivl => (CONS(Tlong, CONS(Tlong, NIL)), Tlong);
      #|  Odivlu => (CONS(Tlong, CONS(Tlong, NIL)), Tlong);
      #|  Omodl => (CONS(Tlong, CONS(Tlong, NIL)), Tlong);
      #|  Omodlu => (CONS(Tlong, CONS(Tlong, NIL)), Tlong);
      #|  Oandl => (CONS(Tlong, CONS(Tlong, NIL)), Tlong);
      #|  Oandlimm(unused0) => (CONS(Tlong, NIL), Tlong);
      #|  Oorl => (CONS(Tlong, CONS(Tlong, NIL)), Tlong);
      #|  Oorlimm(unused0) => (CONS(Tlong, NIL), Tlong);
      #|  Oxorl => (CONS(Tlong, CONS(Tlong, NIL)), Tlong);
      #|  Oxorlimm(unused0) => (CONS(Tlong, NIL), Tlong);
      #|  Oshll => (CONS(Tlong, CONS(Tint, NIL)), Tlong);
      #|  Oshllimm(unused0) => (CONS(Tlong, NIL), Tlong);
      #|  Oshrl => (CONS(Tlong, CONS(Tint, NIL)), Tlong);
      #|  Oshrlimm(unused0) => (CONS(Tlong, NIL), Tlong);
      #|  Oshrlu => (CONS(Tlong, CONS(Tint, NIL)), Tlong);
      #|  Oshrluimm(unused0) => (CONS(Tlong, NIL), Tlong);
      #|  Oshrxlimm(unused0) => (CONS(Tlong, NIL), Tlong);
      #|  Onegf => (CONS(Tfloat, NIL), Tfloat);
      #|  Oabsf => (CONS(Tfloat, NIL), Tfloat);
      #|  Oaddf => (CONS(Tfloat, CONS(Tfloat, NIL)), Tfloat);
      #|  Osubf => (CONS(Tfloat, CONS(Tfloat, NIL)), Tfloat);
      #|  Omulf => (CONS(Tfloat, CONS(Tfloat, NIL)), Tfloat);
      #|  Odivf => (CONS(Tfloat, CONS(Tfloat, NIL)), Tfloat);
      #|  Onegfs => (CONS(Tsingle, NIL), Tsingle);
      #|  Oabsfs => (CONS(Tsingle, NIL), Tsingle);
      #|  Oaddfs => (CONS(Tsingle, CONS(Tsingle, NIL)), Tsingle);
      #|  Osubfs => (CONS(Tsingle, CONS(Tsingle, NIL)), Tsingle);
      #|  Omulfs => (CONS(Tsingle, CONS(Tsingle, NIL)), Tsingle);
      #|  Odivfs => (CONS(Tsingle, CONS(Tsingle, NIL)), Tsingle);
      #|  Osingleoffloat => (CONS(Tfloat, NIL), Tsingle);
      #|  Ofloatofsingle => (CONS(Tsingle, NIL), Tfloat);
      #|  Ointoffloat => (CONS(Tfloat, NIL), Tint);
      #|  Ointuoffloat => (CONS(Tfloat, NIL), Tint);
      #|  Ofloatofint => (CONS(Tint, NIL), Tfloat);
      #|  Ofloatofintu => (CONS(Tint, NIL), Tfloat);
      #|  Ointofsingle => (CONS(Tsingle, NIL), Tint);
      #|  Ointuofsingle => (CONS(Tsingle, NIL), Tint);
      #|  Osingleofint => (CONS(Tint, NIL), Tsingle);
      #|  Osingleofintu => (CONS(Tint, NIL), Tsingle);
      #|  Olongoffloat => (CONS(Tfloat, NIL), Tlong);
      #|  Olonguoffloat => (CONS(Tfloat, NIL), Tlong);
      #|  Ofloatoflong => (CONS(Tlong, NIL), Tfloat);
      #|  Ofloatoflongu => (CONS(Tlong, NIL), Tfloat);
      #|  Olongofsingle => (CONS(Tsingle, NIL), Tlong);
      #|  Olonguofsingle => (CONS(Tsingle, NIL), Tlong);
      #|  Osingleoflong => (CONS(Tlong, NIL), Tsingle);
      #|  Osingleoflongu => (CONS(Tlong, NIL), Tsingle);
      #|  Ocmp(c) => (type_of_condition(c), Tint);
      #|  Osel(c, ty) => (CONS(ty, CONS(ty, type_of_condition(c))), ty)
      #|})
    ),
  )
  def(
    "type_of_addressing",
    (
      #|∀ addr : Addressing, type_of_addressing(addr) == (match addr {
      #|  Aindexed(unused0) => CONS(tptr, NIL);
      #|  Aglobal(unused0, unused1) => NIL;
      #|  Ainstack(unused0) => NIL
      #|})
    ),
  )
}

///|
/// Op.v's local type lemmas and the condition and stack operations.
fn define_op_properties() -> Unit raise {
  def(
    "is_move_operation",
    "∀ op : Operation, ∀ args : List[A], is_move_operation(op, args) == (if op == Omove { match args { CONS(a, NIL) => SOME(a); rest => NONE } } else { NONE })",
  )
  def(
    "negate_condition",
    (
      #|∀ cond : Condition, negate_condition(cond) == (match cond {
      #|  Ccomp(c) => Ccomp(negate_comparison(c)); Ccompu(c) => Ccompu(negate_comparison(c));
      #|  Ccompimm(c, n) => Ccompimm(negate_comparison(c), n); Ccompuimm(c, n) => Ccompuimm(negate_comparison(c), n);
      #|  Ccompl(c) => Ccompl(negate_comparison(c)); Ccomplu(c) => Ccomplu(negate_comparison(c));
      #|  Ccomplimm(c, n) => Ccomplimm(negate_comparison(c), n); Ccompluimm(c, n) => Ccompluimm(negate_comparison(c), n);
      #|  Ccompf(c) => Cnotcompf(c); Cnotcompf(c) => Ccompf(c);
      #|  Ccompfs(c) => Cnotcompfs(c); Cnotcompfs(c) => Ccompfs(c)
      #|})
    ),
  )
  def(
    "shift_stack_addressing", "∀ delta : Int, ∀ addr : Addressing, shift_stack_addressing(delta, addr) == (match addr { Ainstack(ofs) => Ainstack(integers_add(ofs, integers_repr(delta))); a => a })",
  )
  def(
    "shift_stack_operation", "∀ delta : Int, ∀ op : Operation, shift_stack_operation(delta, op) == (match op { Oaddrstack(ofs) => Oaddrstack(integers_add(ofs, integers_repr(delta))); a => a })",
  )
  def("offset_addressing", (
    #|∀ addr : Addressing, ∀ delta : Int, offset_addressing(addr, delta) ==
    #|  (match addr {
    #|    Aindexed(n) => SOME(Aindexed(integers_add(n, integers_repr(delta))));
    #|    Aglobal(id, n) => SOME(Aglobal(id, integers_add(n, integers_repr(delta))));
    #|    Ainstack(n) => SOME(Ainstack(integers_add(n, integers_repr(delta))))
    #|  })
  ))
  def(
    "cond_depends_on_memory", "∀ c : Condition, cond_depends_on_memory(c) == (match c { Ccompu(x) => !archi_ptr64; Ccompuimm(x, n) => !archi_ptr64; Ccomplu(x) => archi_ptr64; Ccompluimm(x, n) => archi_ptr64; x => F })",
  )
  def(
    "op_depends_on_memory", "∀ op : Operation, op_depends_on_memory(op) == (match op { Ocmp(c) => cond_depends_on_memory(c); Osel(c, ty) => cond_depends_on_memory(c); x => F })",
  )
  def(
    "globals_addressing", "∀ addr : Addressing, globals_addressing(addr) == (match addr { Aglobal(s, ofs) => CONS(s, NIL); x => NIL })",
  )
  def(
    "globals_operation", "∀ op : Operation, globals_operation(op) == (match op { Oaddrsymbol(s, ofs) => CONS(s, NIL); x => NIL })",
  )
}

///|
fn cases_on(v : String, ty : String, name : String) -> @tactics.Tactic raise {
  @tactics.struct_cases_tac(
    @bool.ispec(@common.tm("(" + v + " : " + ty + ")"), @ind_types.cases(name)),
  )
}

///|
fn prove_op_is_move_operation() -> Unit raise {
  let term = @common.tm
  let args = @bool.ispec(term("(args : List[A])"), @ind_types.cases("list"))
  let option_rules = [@ind_types.injectivity("option"), @ind_types.distinctness("option")]
  lemma(
    "is_move_operation_correct",
    "∀ op : Operation, ∀ args : List[A], ∀ a : A, is_move_operation(op, args) == SOME(a) → op == Omove && args == CONS(a, NIL)",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      rw([thm("is_move_operation")]),
      @class.cond_cases_tac,
      rw(option_rules),
      @tactics.thenl(@tactics.disj_cases_tac(args), @list.List([
        seq([subst_vars(), rw(option_rules)]),
        seq([
          @tactics.first_x_assum(h => @tactics.x_choose_then(term("(arg : A)"))(
            @tactics.x_choose_then(term("(rest : List[A])"))(eq => @tactics.subst1_tac(eq)),
          )(h)),
          cases_on("rest", "List[A]", "list"),
          @simp.asm_rewrite_tac(@list.List(option_rules)),
          @tactics.disch_tac, subst_vars(), rw([]),
        ]),
      ])),
    ]),
  )
}

///|
fn val_list_shapes() -> @kernel.Thm raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  // Every evaluator distinguishes zero, one, two, or more operands.
  @tactics.prove(
    @common.tm(
      "∀ vl : List[Val], vl == NIL || (∃ x : Val, vl == CONS(x, NIL)) || (∃ x : Val, ∃ y : Val, vl == CONS(x, CONS(y, NIL))) || (∃ x : Val, ∃ y : Val, ∃ z : Val, ∃ tl : List[Val], vl == CONS(x, CONS(y, CONS(z, tl))))",
    ),
    seq([
      gens,
      cases_on("vl", "List[Val]", "list"),
      rw([]),
      cases_on("a1", "List[Val]", "list"),
      rw([]),
      cases_on("a1'", "List[Val]", "list"),
      rw([]),
      @meson.asm_meson_tac(@list.List([])),
    ]),
  )
}

///|
fn prove_op() -> Unit raise {
  let list_shapes = val_list_shapes()
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  for
    entry in [
      ("type_add", "val_add", "Tint"),
      ("type_addl", "val_addl", "Tlong"),
    ] {
    let (name, op, ty) = entry
    lemma(
      name,
      "∀ v1 : Val, ∀ v2 : Val, val_has_type(\{op}(v1, v2), \{ty})",
      seq([
        gens,
        cases_on("v1", "Val", "val"),
        cases_on("v2", "Val", "val"),
        rw([thm(op), thm("val_has_type"), thm("archi_ptr64")]),
      ]),
    )
  }
  let neg_neg = @tactics.prove(
    @common.tm(
      "∀ ob : Option[Bool], option_map((b : Bool) => !b, option_map((b : Bool) => !b, ob)) == ob",
    ),
    seq([
      gens,
      cases_on("ob", "Option[Bool]", "option"),
      rw([thm("option_map")]),
    ]),
  )
  lemma(
    "eval_negate_condition",
    "∀ cond : Condition, ∀ vl : List[Val], ∀ m : Mem, eval_condition(negate_condition(cond), vl, m) == option_map((b : Bool) => !b, eval_condition(cond, vl, m))",
    seq([
      gens,
      @tactics.struct_cases_tac(
        @bool.ispec(@common.tm("(vl : List[Val])"), list_shapes),
      ),
      cases_on("cond", "Condition", "condition"),
      rw([
        thm("negate_condition"),
        thm("eval_condition"),
        thm("option_map"),
        thm("negate_cmp_bool"),
        thm("negate_cmpu_bool"),
        thm("negate_cmpl_bool"),
        thm("negate_cmplu_bool"),
        neg_neg,
      ]),
    ]),
  )
  lemma(
    "type_shift_stack_addressing",
    "∀ delta : Int, ∀ addr : Addressing, type_of_addressing(shift_stack_addressing(delta, addr)) == type_of_addressing(addr)",
    seq([
      gens,
      cases_on("addr", "Addressing", "addressing"),
      rw([thm("shift_stack_addressing"), thm("type_of_addressing")]),
    ]),
  )
  lemma(
    "type_shift_stack_operation",
    "∀ delta : Int, ∀ op : Operation, type_of_operation(shift_stack_operation(delta, op)) == type_of_operation(op)",
    seq([
      gens,
      cases_on("op", "Operation", "operation"),
      rw([thm("shift_stack_operation")]),
      rw([thm("type_of_operation")]),
    ]),
  )
  lemma(
    "cond_depends_on_memory_correct",
    "∀ c : Condition, ∀ args : List[Val], ∀ m1 : Mem, ∀ m2 : Mem, !cond_depends_on_memory(c) → eval_condition(c, args, m1) == eval_condition(c, args, m2)",
    seq([
      gens,
      cases_on("c", "Condition", "condition"),
      rw([
        thm("cond_depends_on_memory"),
        thm("archi_ptr64"),
        thm("eval_condition"),
        thm("val_cmpu_bool"),
      ]),
    ]),
  )
}

///|
fn prove_op_memory_and_stack() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  lemma(
    "op_depends_on_memory_correct",
    "∀ ge : Genv[F, V], ∀ sp : Val, ∀ op : Operation, ∀ args : List[Val], ∀ m1 : Mem, ∀ m2 : Mem, !op_depends_on_memory(op) → eval_operation(ge, sp, op, args, m1) == eval_operation(ge, sp, op, args, m2)",
    seq([
      gens,
      cases_on("op", "Operation", "operation"),
      rw([
        thm("op_depends_on_memory"),
        thm("eval_operation"),
        thm("eval_operation_with_symbols"),
      ]),
      @tactics.disch_tac,
      @tactics.struct_cases_tac(
        @bool.ispec(@common.tm("(args : List[Val])"), val_list_shapes()),
      ),
      rw([]),
      @meson.asm_meson_tac(@list.List([thm("cond_depends_on_memory_correct")])),
    ]),
  )
  let ptr = "Vptr(sp, integers_zero)"
  let shifted = "Vptr(sp, integers_repr(delta))"
  let rules = [
    thm("val_offset_ptr"),
    thm("integers_add_zero_l"),
    thm("integers_add_commut"),
  ]
  lemma(
    "eval_shift_stack_addressing",
    "∀ ge : Genv[F, V], ∀ sp : Positive, ∀ addr : Addressing, ∀ vl : List[Val], ∀ delta : Int, eval_addressing(ge, \{ptr}, shift_stack_addressing(delta, addr), vl) == eval_addressing(ge, \{shifted}, addr, vl)",
    seq([
      gens,
      cases_on("addr", "Addressing", "addressing"),
      rw(
        [
          thm("shift_stack_addressing"),
          thm("eval_addressing"),
          thm("eval_addressing_with_symbols"),
        ] +
        rules,
      ),
      @tactics.struct_cases_tac(
        @bool.ispec(@common.tm("(vl : List[Val])"), val_list_shapes()),
      ),
      rw(rules),
    ]),
  )
  lemma(
    "eval_shift_stack_operation",
    "∀ ge : Genv[F, V], ∀ sp : Positive, ∀ op : Operation, ∀ vl : List[Val], ∀ m : Mem, ∀ delta : Int, eval_operation(ge, \{ptr}, shift_stack_operation(delta, op), vl, m) == eval_operation(ge, \{shifted}, op, vl, m)",
    seq([
      gens,
      cases_on("op", "Operation", "operation"),
      rw(
        [
          thm("shift_stack_operation"),
          thm("eval_operation"),
          thm("eval_operation_with_symbols"),
        ] +
        rules,
      ),
    ]),
  )
}

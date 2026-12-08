// CompCert's riscV/Machregs.v (v3.18), by Xavier Leroy (INRIA) and
// Prashanth Mundkur (SRI International). Copyright INRIA. The SRI
// contributions are adapted under its contributor agreement with INRIA.
// Distributed under the INRIA Non-Commercial License Agreement. See LICENSE.
//
// Differences from Coq:
// - IndexedMreg.t is Mreg, and index and index_inj have the indexedmreg_
//   prefix. indexedmreg_unindex and indexedmreg_unindex_index are helpers
//   for proving injectivity by a single case split.
// - mreg_type and indexedmreg_index use the datatype recursion theorem
//   directly to avoid the general pattern definition's overlap check.
// - In is MEM. Strings are List[Char], as in AST. string_dec is HOL
//   equality. The local assoc in register_by_name is lifted to
//   machregs_assoc so it can be defined by list recursion.
// - The definitions retain Coq's Archi.ptr64 tests. In this port,
//   archi_ptr64 computes to true.
// - From backend/Mach.v, RegEq.t is Mreg and Regmap uses emap_* at Mreg.
//   Mach.regset is the type abbreviation Mach_regset for (Mreg) -> Val.
//
// Omitted Coq declarations:
// - mreg_eq, IndexedMreg.eq and Mach.RegEq.eq are decision procedures.
//   HOL uses equality directly. Decidable_eq_mreg and Finite_mreg are
//   typeclass instances. all_mregs_complete carries the content of
//   Finite_mreg.
// - Global Opaque and scope directives have no HOL counterpart.

///|
fn machregs_positive(n : Int) -> String {
  if n == 1 {
    "XH"
  } else {
    let ctor = if n % 2 == 0 { "XO" } else { "XI" }
    "\{ctor}(\{machregs_positive(n / 2)})"
  }
}

///|
#callsite(autofill(loc))
fn define_mreg_cases(name : String, equations : Array[String], loc~ : SourceLoc) -> Unit raise {
  let recursion = thm("mreg_recursion")
  let th = @recursion.new_recursive_definition(recursion)(
    @common.tm(equations.join(" && ")),
  )
  record(name, th, "definition", loc~)
}

///|
fn define_machregs() -> Unit raise {
  // The constructor order is also the order of all_mregs and register_names.
  let integer = []
  for n in 5..<31 {
    integer.push(("R\{n}", "X\{n}", n - 4))
  }
  let floating = []
  for n in 0..<32 {
    floating.push(("F\{n}", "F\{n}", n + 28))
  }
  let regs = integer + floating
  let constructors = regs.map(reg => reg.0)
  datatype("mreg", "enum Mreg { " + constructors.join("; ") + " }")
  def("all_mregs", "all_mregs == [" + constructors.join(", ") + "]")
  let int_type = "(if archi_ptr64 { Tany64 } else { Tany32 })"
  let types = integer.map(reg => "mreg_type(\{reg.0}) == \{int_type}") +
    floating.map(reg => "mreg_type(\{reg.0}) == Tany64")
  define_mreg_cases("mreg_type", types)
  define_mreg_cases(
    "indexedmreg_index",
    regs.map(reg => "indexedmreg_index(\{reg.0}) == \{machregs_positive(reg.2)}"),
  )
  // Index 27 is unused. EL is zero-based, so skip the gap before F0.
  def(
    "indexedmreg_unindex",
    "∀ p : Positive, indexedmreg_unindex(p) == EL((if pos_to_num(p) < 28 { pos_to_num(p) - 1 } else { pos_to_num(p) - 2 }), all_mregs)",
  )
  def("is_stack_reg", "∀ r : Mreg, is_stack_reg(r) == F")
  let names = regs.map(reg => "(\{@lib.coq_string(reg.1)}, \{reg.0})")
  def("register_names", "register_names == [" + names.join(", ") + "]")
  def(
    "machregs_assoc",
    (
      #|(machregs_assoc : (List[Char], List[(List[Char], Mreg)]) -> Option[Mreg])(s, NIL) == NONE &&
      #|machregs_assoc(s, CONS(entry, tail)) ==
      #|  (if s == FST(entry) { SOME(SND(entry)) } else { machregs_assoc(s, tail) })
    ),
  )
  def(
    "register_by_name",
    "∀ s : List[Char], register_by_name(s) == machregs_assoc(s, register_names)",
  )
  @preterm.new_type_abbrev("mach_regset", @term_syntax.parse_type("(Mreg) -> Val"))
}

///|
fn define_machregs_constraints() -> Unit raise {
  def(
    "destroyed_by_op",
    (
      #|∀ op : Operation, destroyed_by_op(op) == (match op {
      #|  Ointoffloat => [F6]; Ointuoffloat => [F6]; Ointofsingle => [F6]; Ointuofsingle => [F6];
      #|  Olongoffloat => [F6]; Olonguoffloat => [F6]; Olongofsingle => [F6]; Olonguofsingle => [F6];
      #|  other => NIL
      #|})
    ),
  )
  def(
    "destroyed_by_load",
    "∀ chunk : Memory_chunk, ∀ addr : Addressing, (destroyed_by_load(chunk, addr) : List[Mreg]) == NIL",
  )
  def(
    "destroyed_by_store",
    "∀ chunk : Memory_chunk, ∀ addr : Addressing, (destroyed_by_store(chunk, addr) : List[Mreg]) == NIL",
  )
  def("destroyed_by_cond", "∀ cond : Condition, (destroyed_by_cond(cond) : List[Mreg]) == NIL")
  def("destroyed_by_jumptable", "destroyed_by_jumptable == [R6]")
  def(
    "destroyed_by_clobber",
    (
      #|(destroyed_by_clobber : (List[List[Char]]) -> List[Mreg])(NIL) == NIL &&
      #|destroyed_by_clobber(CONS(c, clobbers)) == (match register_by_name(c) {
      #|  SOME(r) => CONS(r, destroyed_by_clobber(clobbers));
      #|  NONE => destroyed_by_clobber(clobbers)
      #|})
    ),
  )
  let name_is = (s : String) => "name == \{@lib.coq_string(s)}"
  let clz = name_is("__builtin_clz") + " || " + name_is("__builtin_clzl")
  let ctz = name_is("__builtin_ctz") + " || " + name_is("__builtin_ctzl")
  let clzll = name_is("__builtin_clzll")
  let ctzll = name_is("__builtin_ctzll")
  def(
    "destroyed_by_builtin",
    (
      $|∀ ef : External_function, destroyed_by_builtin(ef) == (match ef {
      $|  EF_inline_asm(txt, sg, clob) => destroyed_by_clobber(clob);
      $|  EF_memcpy(sz, al) => [R5, R6, R7, F0];
      $|  EF_builtin(name, sg) =>
      $|    if \{clz} || \{clzll} { [R5, R8, R9] }
      $|    else { if \{ctz} || \{ctzll} { [R6, R8, R9] } else { NIL } };
      $|  other => NIL
      $|})
    ),
  )
  def("destroyed_by_setstack", "∀ ty : Typ, (destroyed_by_setstack(ty) : List[Mreg]) == NIL")
  def("destroyed_at_function_entry", "destroyed_at_function_entry == [R30]")
  def("temp_for_parent_frame", "temp_for_parent_frame == R30")
  def(
    "destroyed_at_indirect_call",
    "destroyed_at_indirect_call == [R10, R11, R12, R13, R14, R15, R16, R17]",
  )
  def(
    "mregs_for_operation",
    "∀ op : Operation, (mregs_for_operation(op) : (List[Option[Mreg]], Option[Mreg])) == (NIL, NONE)",
  )
  def(
    "mregs_for_builtin",
    (
      $|∀ ef : External_function, mregs_for_builtin(ef) == (match ef {
      $|  EF_builtin(name, sg) =>
      $|    if !archi_ptr64 && \{name_is("__builtin_bswap64")} { ([SOME(R6), SOME(R5)], [SOME(R5), SOME(R6)]) }
      $|    else { if \{clz} { ([SOME(R5)], [SOME(R7)]) }
      $|    else { if \{clzll} {
      $|      if archi_ptr64 { ([SOME(R5)], [SOME(R7)]) } else { ([SOME(R6), SOME(R5)], [SOME(R7)]) }
      $|    } else { if \{ctz} { ([SOME(R6)], [SOME(R7)]) }
      $|    else { if \{ctzll} {
      $|      if archi_ptr64 { ([SOME(R6)], [SOME(R7)]) } else { ([SOME(R6), SOME(R5)], [SOME(R7)]) }
      $|    } else { (NIL, NIL) } } } } };
      $|  other => (NIL, NIL)
      $|})
    ),
  )
  // These casts constrain the result to the same location as the first argument.
  def(
    "two_address_op",
    "∀ op : Operation, two_address_op(op) == (match op { Ocast32signed => T; Ocast32unsigned => T; other => F })",
  )
  def(
    "builtin_constraints",
    (
      #|∀ ef : External_function, builtin_constraints(ef) == (match ef {
      #|  EF_builtin(id, sg) => NIL;
      #|  EF_vload(chunk) => [OK_addressing];
      #|  EF_vstore(chunk) => [OK_addressing, OK_default];
      #|  EF_memcpy(sz, al) => [OK_addrstack, OK_addrstack];
      #|  EF_annot(kind, txt, targs) => MAP((ty : Typ) => OK_all, targs);
      #|  EF_debug(kind, txt, targs) => MAP((ty : Typ) => OK_all, targs);
      #|  other => NIL
      #|})
    ),
  )
}

///|
fn prove_machregs() -> Unit raise {
  // All constructors are nullary, so induction gives one goal per register.
  let cases = seq([
    @decl.match_mp_tac(thm("mreg_induct")),
    @tactics.repeat_tac(@tactics.conj_tac),
  ])
  lemma(
    "all_mregs_complete",
    "∀ r : Mreg, MEM(r, all_mregs)",
    seq([cases, rw([thm("all_mregs"), @lists.thm("MEM")])]),
  )
  lemma(
    "indexedmreg_unindex_index",
    "∀ r : Mreg, indexedmreg_unindex(indexedmreg_index(r)) == r",
    seq([
      cases,
      rw([
        thm("indexedmreg_unindex"), thm("indexedmreg_index"),
        thm("pos_to_num"), thm("all_mregs"),
      ]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
      @tactics.conv_tac(@equal.land_conv(@lists.el_conv)),
      @tactics.refl_tac,
    ]),
  )
  lemma(
    "indexedmreg_index_inj",
    "∀ r1 : Mreg, ∀ r2 : Mreg, indexedmreg_index(r1) == indexedmreg_index(r2) → r1 == r2",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(h => @tactics.accept_tac(
        @decl.rewrite_rule(@list.List([thm("indexedmreg_unindex_index")]))(
          @equal.ap_term(@common.tm("indexedmreg_unindex"), h),
        ),
      )),
    ]),
  )
}

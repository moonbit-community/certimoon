// CompCert's cfrontend/Csem.v (v3.18), by Xavier Leroy, INRIA
// Paris-Rocquencourt. Copyright INRIA. Distributed under the LGPL
// version 2.1 or later and the INRIA Non-Commercial License Agreement.
//
// Constructors use Csem_ because HOL constructors are global. Other
// names use csem_. Each rule is identified by its Coq name above the
// clause. The genv record is a datatype. Uses of Coq coercions are
// explicit: csem_genv_genv, csem_genv_cenv, genv_to_senv and
// ctypes_program_of_program. The used section parameters ge and e
// precede the ordinary arguments. HOL equality replaces decisions,
// and NIL denotes the empty trace. Mutual recursors and inductive
// definitions supply the equations and joint induction principles.
//
// red_selection waits for CompCert's front-end passes: it needs the
// VAL_CASTED relation, cast_int_int_idem, cast_val_is_casted,
// val_casted_has_type and cast_bool_bool_val from the later parts of
// Cop.v. The underlying red_builtin rule and all three selection
// context lemmas are included. Val.normalize_idem is already available.
//
// The single-event proof factors inversions into local MoonBit tactics
// and the trace bounds csem_deref_loc_trace_length,
// csem_assign_loc_trace_length and csem_rred_trace_length.

///|
#callsite(autofill(loc))
fn csem_relation(name : String, ty : String, clauses : Array[String], loc~ : SourceLoc) -> Unit raise {
  let (rules, induct, cases) = @ind_defs.new_inductive_definition(
    csem_relation_spec([(name, ty)], clauses),
  ) catch {
    e => raise Failure("compcert/cfrontend: defining " + name + ": " + e.to_string())
  }
  record(name + "_rules", rules, "relation", loc~)
  record(name + "_induct", induct, "relation", listed=false, loc~)
  record(name + "_cases", cases, "relation", listed=false, loc~)
}

///|
fn csem_relation_spec(relations : Array[(String, String)], clauses : Array[String]) -> @kernel.Term raise {
  let binders = relations.map(rel => "(\{rel.0} : \{rel.1}) => ").join("")
  let mut spec = tm(binders + "(" + clauses.join(") && (") + ")")
  for _ in relations {
    spec = @kernel.dest_abs(spec).1
  }
  spec
}

///|
fn define_csem_environments() -> Unit raise {
  datatype(
    "csem_genv",
    "enum Csem_genv { Csem_Mkgenv(Genv[Csyntax_fundef, Ctypes_type], Ctypes_composite_env) }",
  )
  def("csem_genv_genv", "csem_genv_genv(Csem_Mkgenv(ge, ce)) == ge")
  def("csem_genv_cenv", "csem_genv_cenv(Csem_Mkgenv(ge, ce)) == ce")
  def(
    "csem_globalenv",
    (
      #|∀ p : Csyntax_program, csem_globalenv(p) ==
      #|  Csem_Mkgenv(genv_globalenv(ctypes_program_of_program(p)), ctypes_prog_comp_env(p))
    ),
  )
  type_alias("csem_env", "Ptree_tree[(Positive, Ctypes_type)]")
  def("csem_empty_env", "(csem_empty_env : Csem_env) == ptree_empty")
}

///|
fn define_csem_locations() -> Unit raise {
  let loc = "∀ ge : Csem_genv, ∀ ty : Ctypes_type, ∀ m : Mem, ∀ b : Positive, ∀ ofs : Word[64]"
  let reference = "Vptr(b, ofs)"
  let senv = "genv_to_senv(csem_genv_genv(ge))"
  let cenv = "csem_genv_cenv(ge)"
  let loc_type = "Csem_genv, Ctypes_type, Mem, Positive, Word[64], Ctypes_bitfield"
  csem_relation("csem_deref_loc", "(\{loc_type}, List[Event], Val) -> Bool", [
    // deref_loc_value
    (
      $|\{loc}, ∀ chunk : Memory_chunk, ∀ v : Val,
      $|ctypes_access_mode(ty) == Ctypes_By_value(chunk) && !ctypes_type_is_volatile(ty) &&
      $|mem_loadv(chunk, m, \{reference}) == SOME(v) →
      $|csem_deref_loc(ge, ty, m, b, ofs, Ctypes_Full, NIL, v)
    ),
    // deref_loc_volatile
    (
      $|\{loc}, ∀ chunk : Memory_chunk, ∀ t : List[Event], ∀ v : Val,
      $|ctypes_access_mode(ty) == Ctypes_By_value(chunk) && ctypes_type_is_volatile(ty) &&
      $|volatile_load(\{senv}, chunk, m, b, ofs, t, v) →
      $|csem_deref_loc(ge, ty, m, b, ofs, Ctypes_Full, t, v)
    ),
    // deref_loc_reference, deref_loc_copy
    "\{loc}, ctypes_access_mode(ty) == Ctypes_By_reference → csem_deref_loc(ge, ty, m, b, ofs, Ctypes_Full, NIL, \{reference})",
    "\{loc}, ctypes_access_mode(ty) == Ctypes_By_copy → csem_deref_loc(ge, ty, m, b, ofs, Ctypes_Full, NIL, \{reference})",
    // deref_loc_bitfield
    (
      $|\{loc}, ∀ sz : Ctypes_intsize, ∀ sg : Ctypes_signedness, ∀ pos : Int, ∀ width : Int, ∀ v : Val,
      $|cop_load_bitfield(ty, sz, sg, pos, width, m, \{reference}, v) →
      $|csem_deref_loc(ge, ty, m, b, ofs, Ctypes_Bits(sz, sg, pos, width), NIL, v)
    ),
  ])
  let src = "integers_unsigned(ofs')"
  let dst = "integers_unsigned(ofs)"
  let size = "ctypes_sizeof(\{cenv}, ty)"
  let alignment = "ctypes_alignof_blockcopy(\{cenv}, ty)"
  csem_relation("csem_assign_loc", "(\{loc_type}, Val, List[Event], Mem, Val) -> Bool", [
    // assign_loc_value
    (
      $|\{loc}, ∀ v : Val, ∀ chunk : Memory_chunk, ∀ m' : Mem,
      $|ctypes_access_mode(ty) == Ctypes_By_value(chunk) && !ctypes_type_is_volatile(ty) &&
      $|mem_storev(chunk, m, \{reference}, v) == SOME(m') →
      $|csem_assign_loc(ge, ty, m, b, ofs, Ctypes_Full, v, NIL, m', v)
    ),
    // assign_loc_volatile
    (
      $|\{loc}, ∀ v : Val, ∀ chunk : Memory_chunk, ∀ t : List[Event], ∀ m' : Mem,
      $|ctypes_access_mode(ty) == Ctypes_By_value(chunk) && ctypes_type_is_volatile(ty) &&
      $|volatile_store(\{senv}, chunk, m, b, ofs, v, t, m') →
      $|csem_assign_loc(ge, ty, m, b, ofs, Ctypes_Full, v, t, m', v)
    ),
    // assign_loc_copy
    (
      $|\{loc}, ∀ b' : Positive, ∀ ofs' : Word[64], ∀ bytes : List[Memval], ∀ m' : Mem,
      $|ctypes_access_mode(ty) == Ctypes_By_copy &&
      $|int_divides(\{alignment}, \{src}) && int_divides(\{alignment}, \{dst}) &&
      $|(!(b' == b) || \{src} == \{dst} || \{src} + \{size} <= \{dst} || \{dst} + \{size} <= \{src}) &&
      $|mem_loadbytes(m, b', \{src}, \{size}) == SOME(bytes) &&
      $|mem_storebytes(m, b, \{dst}, bytes) == SOME(m') →
      $|csem_assign_loc(ge, ty, m, b, ofs, Ctypes_Full, Vptr(b', ofs'), NIL, m', Vptr(b', ofs'))
    ),
    // assign_loc_bitfield
    (
      $|\{loc}, ∀ sz : Ctypes_intsize, ∀ sg : Ctypes_signedness, ∀ pos : Int, ∀ width : Int,
      $|∀ v : Val, ∀ m' : Mem, ∀ v' : Val,
      $|cop_store_bitfield(ty, sz, sg, pos, width, m, \{reference}, v, m', v') →
      $|csem_assign_loc(ge, ty, m, b, ofs, Ctypes_Bits(sz, sg, pos, width), v, NIL, m', v')
    ),
  ])
}

///|
fn define_csem_variables() -> Unit raise {
  let vars = "List[(Positive, Ctypes_type)]"
  let args = "∀ ge : Csem_genv, ∀ e : Csem_env, ∀ m : Mem"
  csem_relation("csem_alloc_variables", "(Csem_genv, Csem_env, Mem, \{vars}, Csem_env, Mem) -> Bool", [
    // alloc_variables_nil
    "\{args}, csem_alloc_variables(ge, e, m, NIL, e, m)",
    // alloc_variables_cons
    (
      $|\{args}, ∀ id : Positive, ∀ ty : Ctypes_type, ∀ vars : \{vars},
      $|∀ m1 : Mem, ∀ b1 : Positive, ∀ m2 : Mem, ∀ e2 : Csem_env,
      $|mem_alloc(m, int_of_num(0), ctypes_sizeof(csem_genv_cenv(ge), ty)) == (m1, b1) &&
      $|csem_alloc_variables(ge, ptree_set(id, (b1, ty), e), m1, vars, e2, m2) →
      $|csem_alloc_variables(ge, e, m, CONS((id, ty), vars), e2, m2)
    ),
  ])
  csem_relation("csem_bind_parameters", "(Csem_genv, Csem_env, Mem, \{vars}, List[Val], Mem) -> Bool", [
    // bind_parameters_nil
    "\{args}, csem_bind_parameters(ge, e, m, NIL, NIL, m)",
    // bind_parameters_cons
    (
      $|\{args}, ∀ id : Positive, ∀ ty : Ctypes_type, ∀ params : \{vars},
      $|∀ v1 : Val, ∀ vl : List[Val], ∀ v1' : Val, ∀ b : Positive, ∀ m1 : Mem, ∀ m2 : Mem,
      $|ptree_get(id, e) == SOME((b, ty)) &&
      $|csem_assign_loc(ge, ty, m, b, integers_zero, Ctypes_Full, v1, NIL, m1, v1') &&
      $|csem_bind_parameters(ge, e, m1, params, vl, m2) →
      $|csem_bind_parameters(ge, e, m, CONS((id, ty), params), CONS(v1, vl), m2)
    ),
  ])
  def(
    "csem_block_of_binding",
    (
      #|∀ ge : Csem_genv, ∀ binding : (Positive, (Positive, Ctypes_type)),
      #|csem_block_of_binding(ge, binding) ==
      #|  ((FST(SND(binding)), int_of_num(0)), ctypes_sizeof(csem_genv_cenv(ge), SND(SND(binding))))
    ),
  )
  def(
    "csem_blocks_of_env",
    (
      #|∀ ge : Csem_genv, ∀ e : Csem_env,
      #|csem_blocks_of_env(ge, e) == MAP(csem_block_of_binding(ge), ptree_elements(e))
    ),
  )
}

///|
fn define_csem_switch() -> Unit raise {
  let labels = "Csyntax_labeled_statements"
  let recursion = thm("csyntax_statement_recursion")
  rec_def(
    "csem_select_switch_default", recursion,
    (
      $|(csem_select_switch_default : (\{labels}) -> \{labels})(Csyntax_LSnil) == Csyntax_LSnil &&
      $|csem_select_switch_default(Csyntax_LScons(c, s, sl)) ==
      $|  (match c { NONE => Csyntax_LScons(c, s, sl); SOME(i) => csem_select_switch_default(sl) })
    ),
  )
  rec_def(
    "csem_select_switch_case", recursion,
    (
      $|(csem_select_switch_case : (Int, \{labels}) -> Option[\{labels}])(n, Csyntax_LSnil) == NONE &&
      $|csem_select_switch_case(n, Csyntax_LScons(c, s, sl)) ==
      $|  (match c {
      $|    NONE => csem_select_switch_case(n, sl);
      $|    SOME(i) => if i == n { SOME(Csyntax_LScons(c, s, sl)) } else { csem_select_switch_case(n, sl) }
      $|  })
    ),
  )
  def(
    "csem_select_switch",
    (
      $|∀ n : Int, ∀ sl : \{labels},
      $|csem_select_switch(n, sl) == (match csem_select_switch_case(n, sl) {
      $|  SOME(sl') => sl'; NONE => csem_select_switch_default(sl)
      $|})
    ),
  )
  rec_def(
    "csem_seq_of_labeled_statement", recursion,
    (
      #|csem_seq_of_labeled_statement(Csyntax_LSnil) == Csyntax_Sskip &&
      #|csem_seq_of_labeled_statement(Csyntax_LScons(c, s, sl)) ==
      #|  Csyntax_Ssequence(s, csem_seq_of_labeled_statement(sl))
    ),
  )
}

///|
fn define_csem_cast_arguments() -> Unit raise {
  csem_relation("csem_cast_arguments", "(Mem, Csyntax_exprlist, List[Ctypes_type], List[Val]) -> Bool", [
    // cast_args_nil
    "∀ m : Mem, csem_cast_arguments(m, Csyntax_Enil, NIL, NIL)",
    // cast_args_cons
    (
      #|∀ m : Mem, ∀ v : Val, ∀ ty : Ctypes_type, ∀ el : Csyntax_exprlist,
      #|∀ targ1 : Ctypes_type, ∀ targs : List[Ctypes_type], ∀ v1 : Val, ∀ vl : List[Val],
      #|cop_sem_cast(v, ty, targ1, m) == SOME(v1) && csem_cast_arguments(m, el, targs, vl) →
      #|csem_cast_arguments(m, Csyntax_Econs(Csyntax_Eval(v, ty), el), CONS(targ1, targs), CONS(v1, vl))
    ),
  ])
}

///|
fn csem_conjoin(clauses : ArrayView[@kernel.Thm]) -> @kernel.Thm raise {
  let mut result = clauses[clauses.length() - 1]
  for i = clauses.length() - 2; i >= 0; i = i - 1 {
    result = @bool.conj(clauses[i], result)
  }
  result
}

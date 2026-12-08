// CompCert's cfrontend/Clight.v (v3.18), locations, local environments
// and switch selection. See clight.mbt for the license and porting notes.

///|
fn define_clight_locations() -> Unit raise {
  let loc = "∀ ty : Ctypes_type, ∀ m : Mem, ∀ b : Positive, ∀ ofs : Word[64]"
  let loc_type = "Ctypes_type, Mem, Positive, Word[64], Ctypes_bitfield"
  let reference = "Vptr(b, ofs)"
  csem_relation("clight_deref_loc", "(\{loc_type}, Val) -> Bool", [
    // deref_loc_value
    (
      $|\{loc}, ∀ chunk : Memory_chunk, ∀ v : Val,
      $|ctypes_access_mode(ty) == Ctypes_By_value(chunk) &&
      $|mem_loadv(chunk, m, \{reference}) == SOME(v) →
      $|clight_deref_loc(ty, m, b, ofs, Ctypes_Full, v)
    ),
    // deref_loc_reference, deref_loc_copy
    "\{loc}, ctypes_access_mode(ty) == Ctypes_By_reference → clight_deref_loc(ty, m, b, ofs, Ctypes_Full, \{reference})",
    "\{loc}, ctypes_access_mode(ty) == Ctypes_By_copy → clight_deref_loc(ty, m, b, ofs, Ctypes_Full, \{reference})",
    // deref_loc_bitfield
    (
      $|\{loc}, ∀ sz : Ctypes_intsize, ∀ sg : Ctypes_signedness, ∀ pos : Int, ∀ width : Int, ∀ v : Val,
      $|cop_load_bitfield(ty, sz, sg, pos, width, m, \{reference}, v) →
      $|clight_deref_loc(ty, m, b, ofs, Ctypes_Bits(sz, sg, pos, width), v)
    ),
  ])
  let cenv = "∀ ce : Ctypes_composite_env"
  let src = "integers_unsigned(ofs')"
  let dst = "integers_unsigned(ofs)"
  let size = "ctypes_sizeof(ce, ty)"
  let alignment = "ctypes_alignof_blockcopy(ce, ty)"
  csem_relation("clight_assign_loc", "(Ctypes_composite_env, \{loc_type}, Val, Mem) -> Bool", [
    // assign_loc_value
    (
      $|\{cenv}, \{loc}, ∀ v : Val, ∀ chunk : Memory_chunk, ∀ m' : Mem,
      $|ctypes_access_mode(ty) == Ctypes_By_value(chunk) &&
      $|mem_storev(chunk, m, \{reference}, v) == SOME(m') →
      $|clight_assign_loc(ce, ty, m, b, ofs, Ctypes_Full, v, m')
    ),
    // assign_loc_copy
    (
      $|\{cenv}, \{loc}, ∀ b' : Positive, ∀ ofs' : Word[64], ∀ bytes : List[Memval], ∀ m' : Mem,
      $|ctypes_access_mode(ty) == Ctypes_By_copy &&
      $|(\{size} > int_of_num(0) → int_divides(\{alignment}, \{src})) &&
      $|(\{size} > int_of_num(0) → int_divides(\{alignment}, \{dst})) &&
      $|(!(b' == b) || \{src} == \{dst} || \{src} + \{size} <= \{dst} || \{dst} + \{size} <= \{src}) &&
      $|mem_loadbytes(m, b', \{src}, \{size}) == SOME(bytes) &&
      $|mem_storebytes(m, b, \{dst}, bytes) == SOME(m') →
      $|clight_assign_loc(ce, ty, m, b, ofs, Ctypes_Full, Vptr(b', ofs'), m')
    ),
    // assign_loc_bitfield
    (
      $|\{cenv}, \{loc}, ∀ sz : Ctypes_intsize, ∀ sg : Ctypes_signedness, ∀ pos : Int, ∀ width : Int,
      $|∀ v : Val, ∀ m' : Mem, ∀ v' : Val,
      $|cop_store_bitfield(ty, sz, sg, pos, width, m, \{reference}, v, m', v') →
      $|clight_assign_loc(ce, ty, m, b, ofs, Ctypes_Bits(sz, sg, pos, width), v, m')
    ),
  ])
}

///|
fn define_clight_variables() -> Unit raise {
  let vars = "List[(Positive, Ctypes_type)]"
  let args = "∀ ge : Clight_genv, ∀ e : Clight_env, ∀ m : Mem"
  csem_relation("clight_alloc_variables", "(Clight_genv, Clight_env, Mem, \{vars}, Clight_env, Mem) -> Bool", [
    // alloc_variables_nil
    "\{args}, clight_alloc_variables(ge, e, m, NIL, e, m)",
    // alloc_variables_cons
    (
      $|\{args}, ∀ id : Positive, ∀ ty : Ctypes_type, ∀ vars : \{vars},
      $|∀ m1 : Mem, ∀ b1 : Positive, ∀ m2 : Mem, ∀ e2 : Clight_env,
      $|mem_alloc(m, int_of_num(0), ctypes_sizeof(clight_genv_cenv(ge), ty)) == (m1, b1) &&
      $|clight_alloc_variables(ge, ptree_set(id, (b1, ty), e), m1, vars, e2, m2) →
      $|clight_alloc_variables(ge, e, m, CONS((id, ty), vars), e2, m2)
    ),
  ])
  csem_relation("clight_bind_parameters", "(Clight_genv, Clight_env, Mem, \{vars}, List[Val], Mem) -> Bool", [
    // bind_parameters_nil
    "\{args}, clight_bind_parameters(ge, e, m, NIL, NIL, m)",
    // bind_parameters_cons
    (
      $|\{args}, ∀ id : Positive, ∀ ty : Ctypes_type, ∀ params : \{vars},
      $|∀ v1 : Val, ∀ vl : List[Val], ∀ b : Positive, ∀ m1 : Mem, ∀ m2 : Mem,
      $|ptree_get(id, e) == SOME((b, ty)) &&
      $|clight_assign_loc(clight_genv_cenv(ge), ty, m, b, integers_zero, Ctypes_Full, v1, m1) &&
      $|clight_bind_parameters(ge, e, m1, params, vl, m2) →
      $|clight_bind_parameters(ge, e, m, CONS((id, ty), params), CONS(v1, vl), m2)
    ),
  ])
  rec_def(
    "clight_create_undef_temps", @ind_types.thm("list_RECURSION"),
    (
      $|(clight_create_undef_temps : (\{vars}) -> Clight_temp_env)(NIL) == ptree_empty &&
      $|clight_create_undef_temps(CONS(binding, temps)) ==
      $|  ptree_set(FST(binding), Vundef, clight_create_undef_temps(temps))
    ),
  )
  rec_def(
    "clight_bind_parameter_temps", @ind_types.thm("list_RECURSION"),
    (
      $|(clight_bind_parameter_temps : (\{vars}, List[Val], Clight_temp_env) -> Option[Clight_temp_env])
      $|  (NIL, args, le) == (match args { NIL => SOME(le); CONS(v, rest) => NONE }) &&
      $|clight_bind_parameter_temps(CONS(binding, formals), args, le) == (match args {
      $|  NIL => NONE;
      $|  CONS(v, rest) => clight_bind_parameter_temps(formals, rest, ptree_set(FST(binding), v, le))
      $|})
    ),
  )
  def(
    "clight_block_of_binding",
    (
      #|∀ ge : Clight_genv, ∀ binding : (Positive, (Positive, Ctypes_type)),
      #|clight_block_of_binding(ge, binding) ==
      #|  ((FST(SND(binding)), int_of_num(0)), ctypes_sizeof(clight_genv_cenv(ge), SND(SND(binding))))
    ),
  )
  def(
    "clight_blocks_of_env",
    (
      #|∀ ge : Clight_genv, ∀ e : Clight_env,
      #|clight_blocks_of_env(ge, e) == MAP(clight_block_of_binding(ge), ptree_elements(e))
    ),
  )
  def(
    "clight_set_opttemp",
    (
      #|∀ optid : Option[Positive], ∀ v : Val, ∀ le : Clight_temp_env,
      #|clight_set_opttemp(optid, v, le) ==
      #|  (match optid { NONE => le; SOME(id) => ptree_set(id, v, le) })
    ),
  )
}

///|
fn define_clight_switch() -> Unit raise {
  let labels = "Clight_labeled_statements"
  let recursion = thm("clight_statement_recursion")
  rec_def(
    "clight_select_switch_default", recursion,
    (
      $|(clight_select_switch_default : (\{labels}) -> \{labels})(Clight_LSnil) == Clight_LSnil &&
      $|clight_select_switch_default(Clight_LScons(c, s, sl)) ==
      $|  (match c { NONE => Clight_LScons(c, s, sl); SOME(i) => clight_select_switch_default(sl) })
    ),
  )
  rec_def(
    "clight_select_switch_case", recursion,
    (
      $|(clight_select_switch_case : (Int, \{labels}) -> Option[\{labels}])(n, Clight_LSnil) == NONE &&
      $|clight_select_switch_case(n, Clight_LScons(c, s, sl)) ==
      $|  (match c {
      $|    NONE => clight_select_switch_case(n, sl);
      $|    SOME(i) => if i == n { SOME(Clight_LScons(c, s, sl)) } else { clight_select_switch_case(n, sl) }
      $|  })
    ),
  )
  def(
    "clight_select_switch",
    (
      $|∀ n : Int, ∀ sl : \{labels},
      $|clight_select_switch(n, sl) == (match clight_select_switch_case(n, sl) {
      $|  SOME(sl') => sl'; NONE => clight_select_switch_default(sl)
      $|})
    ),
  )
  rec_def(
    "clight_seq_of_labeled_statement", recursion,
    (
      #|clight_seq_of_labeled_statement(Clight_LSnil) == Clight_Sskip &&
      #|clight_seq_of_labeled_statement(Clight_LScons(c, s, sl)) ==
      #|  Clight_Ssequence(s, clight_seq_of_labeled_statement(sl))
    ),
  )
}

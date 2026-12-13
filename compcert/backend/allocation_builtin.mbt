// CompCert v3.18, backend/Allocation.v, builtin equations.
// See allocation.mbt for the license. On RV64 Archi.splitlong is false,
// so a bare register cannot become a split argument. Two explicit
// BA_splitlong trees still match recursively. Split results use the
// separate register-distinctness and Tlong tests of the upstream code.

///|
fn define_allocation_builtin() -> Unit raise {
  let env = cmty_te
  def("allocation_remove_equations_builtin_res", (
    $|∀ env : \{env}, ∀ res : Builtin_res[Positive], ∀ res' : Builtin_res[Mreg], ∀ e : Allocation_eqs,
    #|allocation_remove_equations_builtin_res(env, res, res', e) ==
    #|  (match (res, res') {
    #|    (BR(r), BR(m)) => SOME(allocation_remove_equation(Alloc_Eq(Alloc_Full, r, R(m)), e));
    #|    (BR(r), BR_splitlong(BR(hi), BR(lo))) =>
    #|      if env(r) == Tlong && !(hi == lo) {
    #|        SOME(allocation_remove_equation(Alloc_Eq(Alloc_Low, r, R(lo)),
    #|          allocation_remove_equation(Alloc_Eq(Alloc_High, r, R(hi)), e)))
    #|      } else { NONE };
    #|    (BR_none, BR_none) => SOME(e);
    #|    other => NONE
    #|  })
  ))
  def("allocation_bind_equations", (
    #|∀ x : Option[Allocation_eqs], ∀ k : (Allocation_eqs) -> Option[Allocation_eqs],
    #|allocation_bind_equations(x, k) == (match x { NONE => NONE; SOME(e) => k(e) })
  ))
  let add = "allocation_add_equations_builtin_arg"
  let source = "Builtin_arg[Positive]"
  let target = "Builtin_arg[Loc]"
  let rules = [(
    $|(\{add} : (\{env}, \{source}, \{target}, Allocation_eqs) -> Option[Allocation_eqs])(env, BA(r), b, e) ==
    #|  (match b { BA(l) => SOME(allocation_add_equation(Alloc_Eq(Alloc_Full, r, l), e)); other => NONE })
  )]
  for a in [
    "BA_int(n)", "BA_long(n1)", "BA_float(n1)", "BA_single(n)",
    "BA_loadstack(chunk, ofs)", "BA_addrstack(ofs)", "BA_loadglobal(chunk, id, ofs)", "BA_addrglobal(id, ofs)",
  ] {
    rules.push("\{add}(env, \{a}, b, e) == (if b == \{a} { SOME(e) } else { NONE })")
  }
  for ctor in ["BA_splitlong", "BA_addptr"] {
    rules.push((
      $|\{add}(env, \{ctor}(x, y), b, e) ==
      #|  (match b {
      $|    \{ctor}(x', y') => allocation_bind_equations(\{add}(env, x, x', e),
      $|      (e1 : Allocation_eqs) => \{add}(env, y, y', e1));
      #|    other => NONE
      #|  })
    ))
  }
  rec_def(add, thm("builtin_arg_recursion"), rules.join(" && "))
  // Debug matching may drop an unmatched source operand. A successful
  // match always consumes both heads.
  let params = "∀ env : \{env}, ∀ al : List[\{source}], ∀ bl : List[\{target}], ∀ e : Allocation_eqs, "
  rec_def("allocation_scan_builtin_args", @ind_types.thm("list_RECURSION"), (
    $|(allocation_scan_builtin_args : (Bool, \{env}, List[\{source}], List[\{target}], Allocation_eqs) ->
    #|  Option[Allocation_eqs])(debug, env, NIL, bl, e) == (if bl == NIL { SOME(e) } else { NONE }) &&
    #|allocation_scan_builtin_args(debug, env, CONS(a, al), bl, e) ==
    #|  (match bl {
    #|    NIL => if debug { SOME(e) } else { NONE };
    #|    CONS(b, bs) => match allocation_add_equations_builtin_arg(env, a, b, e) {
    #|      NONE => if debug { allocation_scan_builtin_args(debug, env, al, bl, e) } else { NONE };
    #|      SOME(e1) => allocation_scan_builtin_args(debug, env, al, bs, e1)
    #|    }
    #|  })
  ))
  for (kind, debug) in [("builtin", "F"), ("debug", "T")] {
    let name = "allocation_add_equations_" + kind + "_args"
    def(name, params + "\{name}(env, al, bl, e) == allocation_scan_builtin_args(\{debug}, env, al, bl, e)")
  }
  def("allocation_add_equations_builtin", "∀ ef : External_function, " + params + (
    #|allocation_add_equations_builtin(ef, env, al, bl, e) ==
    #|  (match ef {
    #|    EF_debug(kind, id, tys) => allocation_add_equations_debug_args(env, al, bl, e);
    #|    other => allocation_add_equations_builtin_args(env, al, bl, e)
    #|  })
  ))
}

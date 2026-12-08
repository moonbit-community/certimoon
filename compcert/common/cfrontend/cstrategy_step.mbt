// CompCert Cstrategy expression transitions and semantics. See cstrategy.mbt
// for the license and scope.

///|
fn cstrategy_define_estep() -> Unit raise {
  let ge = "∀ ge : Csem_genv"
  let fn_arg = "∀ f : Csyntax_function"
  let ctx = "\{ge}, \{fn_arg}, ∀ C : (Csyntax_expr) -> Csyntax_expr"
  let state = "∀ k : Csem_cont, ∀ e : Csem_env, ∀ m : Mem"
  let ty = "∀ ty : Ctypes_type"
  let expr = (x : String) => "∀ \{x} : Csyntax_expr"
  let loc = "∀ b : Positive, ∀ ofs : Word[64], ∀ bf : Ctypes_bitfield"
  let trace = "∀ t : List[Event]"
  let ctx_ok = "cstrategy_leftcontext(Csem_RV, Csem_RV, C)"
  let typeof_l = "csyntax_typeof(l)"
  let cenv = "csem_genv_cenv(ge)"
  let rval = (r : String, v : String) => "cstrategy_eval_simple_rvalue(ge, e, m, \{r}, \{v})"
  let lval = "cstrategy_eval_simple_lvalue(ge, e, m, l, b, ofs, bf)"
  let args_eval = "cstrategy_eval_simple_list(ge, e, m, rargs, "
  let truth = "cop_bool_val(v, csyntax_typeof(r1), m)"
  let cast = (v : String, from : String, to : String, out : String) =>
    "cop_sem_cast(\{v}, \{from}, \{to}, m) == SOME(\{out})"
  let binop = "cop_sem_binary_operation(\{cenv}, op, v1, \{typeof_l}, v2, csyntax_typeof(r), m)"
  let incr = "cop_sem_incrdecr(\{cenv}, id, v1, ty, m)"
  let deref = (ty : String, t : String, v : String) => "csem_deref_loc(ge, \{ty}, m, b, ofs, bf, \{t}, \{v})"
  let assign = (ty : String, v : String, t : String) => "csem_assign_loc(ge, \{ty}, m, b, ofs, bf, \{v}, \{t}, m', v')"
  let failure = (op : String, result : String, from : String, to : String, out : String) => (
    $|(match \{op} {
    $|  NONE => T;
    $|  SOME(\{result}) => match cop_sem_cast(\{result}, \{from}, \{to}, m) {
    $|    NONE => T;
    $|    SOME(\{out}) => ∀ t2 : List[Event], ∀ m' : Mem, ∀ v' : Val, !\{assign(typeof_l, out, "t2")}
    $|  }
    $|})
  )
  let expr_state = (a : String, m : String) => "Csem_ExprState(f, \{a}, k, e, \{m})"
  let step = (from : String, t : String, to : String) => "cstrategy_estep(ge, \{expr_state(from, "m")}, \{t}, \{to})"
  let under = (a : String) => "C(\{a})"
  let ctx_step = (from : String, t : String, to : String, memory : String) =>
    step(under(from), t, expr_state(under(to), memory))
  let value = (v : String) => "Csyntax_Eval(\{v}, ty)"
  csem_relation("cstrategy_estep", "(Csem_genv, Csem_state, List[Event], Csem_state) -> Bool", [
    // step_expr
    (
      $|\{ge}, \{fn_arg}, \{expr("r")}, \{state}, ∀ v : Val, \{ty},
      $|\{rval("r", "v")} && (match r { Csyntax_Eval(v0, ty0) => F; other => T }) && ty == csyntax_typeof(r) →
      $|\{step("r", "NIL", expr_state(value("v"), "m"))}
    ),
    // step_rvalof_volatile
    (
      $|\{ctx}, \{expr("l")}, \{ty}, \{state}, \{loc}, \{trace}, ∀ v : Val,
      $|\{ctx_ok} && \{lval} && \{deref("ty", "t", "v")} && ty == \{typeof_l} && ctypes_type_is_volatile(ty) →
      $|\{ctx_step("Csyntax_Evalof(l, ty)", "t", value("v"), "m")}
    ),
    // step_seqand_true, step_seqand_false, step_seqor_true, step_seqor_false
  ] + [
    ("Eseqand", "T", "Csyntax_Eparen(r2, ctypes_type_bool, ty)"),
    ("Eseqand", "F", value("Vint(integers_zero)")),
    ("Eseqor", "T", value("Vint(integers_one)")),
    ("Eseqor", "F", "Csyntax_Eparen(r2, ctypes_type_bool, ty)"),
  ].map(rule => (
    $|\{ctx}, \{expr("r1")}, \{expr("r2")}, \{ty}, \{state}, ∀ v : Val,
    $|\{ctx_ok} && \{rval("r1", "v")} && \{truth} == SOME(\{rule.1}) →
    $|\{ctx_step("Csyntax_\{rule.0}(r1, r2, ty)", "NIL", rule.2, "m")}
  )) + [
    // step_condition
    (
      $|\{ctx}, \{expr("r1")}, \{expr("r2")}, \{expr("r3")}, \{ty}, \{state}, ∀ v : Val, ∀ b : Bool,
      $|\{ctx_ok} && \{rval("r1", "v")} && \{truth} == SOME(b) →
      $|\{ctx_step("Csyntax_Econdition(r1, r2, r3, ty)", "NIL", "Csyntax_Eparen(if b { r2 } else { r3 }, ty, ty)", "m")}
    ),
    // step_assign
    (
      $|\{ctx}, \{expr("l")}, \{expr("r")}, \{ty}, \{state}, \{loc},
      $|∀ v : Val, ∀ v1 : Val, \{trace}, ∀ m' : Mem, ∀ v' : Val,
      $|\{ctx_ok} && \{lval} && \{rval("r", "v")} && \{cast("v", "csyntax_typeof(r)", typeof_l, "v1")} &&
      $|\{assign(typeof_l, "v1", "t")} && ty == \{typeof_l} →
      $|\{ctx_step("Csyntax_Eassign(l, r, ty)", "t", value("v'"), "m'")}
    ),
    // step_assignop
    (
      $|\{ctx}, ∀ op : Cop_binary_operation, \{expr("l")}, \{expr("r")}, ∀ tyres : Ctypes_type, \{ty}, \{state}, \{loc},
      $|∀ v1 : Val, ∀ v2 : Val, ∀ v3 : Val, ∀ v4 : Val, ∀ t1 : List[Event], ∀ t2 : List[Event], ∀ m' : Mem, ∀ v' : Val, \{trace},
      $|\{ctx_ok} && \{lval} && \{deref(typeof_l, "t1", "v1")} && \{rval("r", "v2")} &&
      $|\{binop} == SOME(v3) && \{cast("v3", "tyres", typeof_l, "v4")} && \{assign(typeof_l, "v4", "t2")} &&
      $|ty == \{typeof_l} && t == eapp(t1, t2) →
      $|\{ctx_step("Csyntax_Eassignop(op, l, r, tyres, ty)", "t", value("v'"), "m'")}
    ),
    // step_assignop_stuck
    (
      $|\{ctx}, ∀ op : Cop_binary_operation, \{expr("l")}, \{expr("r")}, ∀ tyres : Ctypes_type, \{ty}, \{state}, \{loc},
      $|∀ v1 : Val, ∀ v2 : Val, \{trace},
      $|\{ctx_ok} && \{lval} && \{deref(typeof_l, "t", "v1")} && \{rval("r", "v2")} &&
      $|\{failure(binop, "v3", "tyres", typeof_l, "v4")} && ty == \{typeof_l} →
      $|\{step(under("Csyntax_Eassignop(op, l, r, tyres, ty)"), "t", "Csem_Stuckstate")}
    ),
    // step_postincr
    (
      $|\{ctx}, ∀ id : Cop_incr_or_decr, \{expr("l")}, \{ty}, \{state}, \{loc},
      $|∀ v1 : Val, ∀ v2 : Val, ∀ v3 : Val, ∀ t1 : List[Event], ∀ t2 : List[Event], ∀ m' : Mem, ∀ v' : Val, \{trace},
      $|\{ctx_ok} && \{lval} && \{deref("ty", "t1", "v1")} && \{incr} == SOME(v2) &&
      $|\{cast("v2", "cop_incrdecr_type(ty)", "ty", "v3")} && \{assign("ty", "v3", "t2")} &&
      $|ty == \{typeof_l} && t == eapp(t1, t2) →
      $|\{ctx_step("Csyntax_Epostincr(id, l, ty)", "t", value("v1"), "m'")}
    ),
    // step_postincr_stuck
    (
      $|\{ctx}, ∀ id : Cop_incr_or_decr, \{expr("l")}, \{ty}, \{state}, \{loc}, ∀ v1 : Val, \{trace},
      $|\{ctx_ok} && \{lval} && \{deref("ty", "t", "v1")} &&
      $|\{failure(incr, "v2", "cop_incrdecr_type(ty)", "ty", "v3")} && ty == \{typeof_l} →
      $|\{step(under("Csyntax_Epostincr(id, l, ty)"), "t", "Csem_Stuckstate")}
    ),
    // step_comma
    (
      $|\{ctx}, \{expr("r1")}, \{expr("r2")}, \{ty}, \{state}, ∀ v : Val,
      $|\{ctx_ok} && \{rval("r1", "v")} && ty == csyntax_typeof(r2) →
      $|\{ctx_step("Csyntax_Ecomma(r1, r2, ty)", "NIL", "r2", "m")}
    ),
    // step_paren
    (
      $|\{ctx}, \{expr("r")}, ∀ tycast : Ctypes_type, \{ty}, \{state}, ∀ v1 : Val, ∀ v : Val,
      $|\{ctx_ok} && \{rval("r", "v1")} && \{cast("v1", "csyntax_typeof(r)", "tycast", "v")} →
      $|\{ctx_step("Csyntax_Eparen(r, tycast, ty)", "NIL", value("v"), "m")}
    ),
    // step_call
    (
      $|\{ctx}, \{expr("rf")}, ∀ rargs : Csyntax_exprlist, \{ty}, \{state},
      $|∀ targs : List[Ctypes_type], ∀ tres : Ctypes_type, ∀ cconv : Calling_convention,
      $|∀ vf : Val, ∀ vargs : List[Val], ∀ fd : Csyntax_fundef,
      $|\{ctx_ok} && cop_classify_fun(csyntax_typeof(rf)) == Cop_fun_case_f(targs, tres, cconv) &&
      $|\{rval("rf", "vf")} && \{args_eval}targs, vargs) && genv_find_funct(csem_genv_genv(ge), vf) == SOME(fd) &&
      $|csyntax_type_of_fundef(fd) == Ctypes_Tfunction(targs, tres, cconv) →
      $|\{step(under("Csyntax_Ecall(rf, rargs, ty)"), "NIL", "Csem_Callstate(fd, vargs, Csem_Kcall(f, e, C, ty, k), m)")}
    ),
    // step_builtin
    (
      $|\{ctx}, ∀ ef : External_function, ∀ tyargs : List[Ctypes_type], ∀ rargs : Csyntax_exprlist, \{ty}, \{state},
      $|∀ vargs : List[Val], \{trace}, ∀ vres : Val, ∀ m' : Mem,
      $|\{ctx_ok} && \{args_eval}tyargs, vargs) &&
      $|external_call(ef, genv_to_senv(csem_genv_genv(ge)), vargs, m, t, vres, m') →
      $|\{ctx_step("Csyntax_Ebuiltin(ef, tyargs, rargs, ty)", "t", value("vres"), "m'")}
    ),
  ])
  def(
    "cstrategy_step",
    (
      #|∀ ge : Csem_genv, ∀ s : Csem_state, ∀ t : List[Event], ∀ s' : Csem_state,
      #|cstrategy_step(ge, s, t, s') == (cstrategy_estep(ge, s, t, s') || csem_sstep(ge, s, t, s'))
    ),
  )
}

///|
fn cstrategy_define_semantics() -> Unit raise {
  def(
    "cstrategy_semantics",
    (
      #|∀ p : Csyntax_program, cstrategy_semantics(p) ==
      #|  smallstep_semantics_gen(cstrategy_step, csem_initial_state(p), csem_final_state,
      #|    csem_globalenv(p), genv_to_senv(csem_genv_genv(csem_globalenv(p))))
    ),
  )
}

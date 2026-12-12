// CompCert's backend/Debugvar.v (v3.18), by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. debuginfo is a subtype of safe builtin arguments, with
// debugvar_dest_debuginfo for proj1_sig. eq_arg, eq_debuginfo and eq_state
// use HOL equality. Pos.compare is expressed by equality and plt.
// The local fixpoints of join and diff are debugvar_join2 and
// debugvar_diff2. transf_code_rec carries a flag for a label just after
// a goto, so recursion only traverses the immediate tail of the list.
// All of Debugvar.v is covered.

///|
fn define_debugvar_arguments() -> Unit raise {
  let arg = "Builtin_arg[Loc]"
  def("debugvar_safe_builtin_arg",
    (
      $|(debugvar_safe_builtin_arg : (Builtin_arg[A]) -> Bool)(BA(l)) == true &&
      $|debugvar_safe_builtin_arg(BA_int(n32)) == true &&
      $|debugvar_safe_builtin_arg(BA_long(n64)) == true &&
      $|debugvar_safe_builtin_arg(BA_float(n64)) == true &&
      $|debugvar_safe_builtin_arg(BA_single(n32)) == true &&
      $|debugvar_safe_builtin_arg(BA_loadstack(chunk, ofs)) == false &&
      $|debugvar_safe_builtin_arg(BA_addrstack(ofs)) == false &&
      $|debugvar_safe_builtin_arg(BA_loadglobal(chunk, id, ofs)) == false &&
      $|debugvar_safe_builtin_arg(BA_addrglobal(id, ofs)) == false &&
      $|debugvar_safe_builtin_arg(BA_splitlong(hi, lo)) ==
      $|  (debugvar_safe_builtin_arg(hi) && debugvar_safe_builtin_arg(lo)) &&
      $|debugvar_safe_builtin_arg(BA_addptr(a, b)) == false
    ))
  let inhabited = @tactics.prove(
    @common.tm("∃ a : \{arg}, debugvar_safe_builtin_arg(a)"),
    seq([
      @tactics.exists_tac(@common.tm("BA(R(R10))")),
      rw([thm("debugvar_safe_builtin_arg")]),
    ]),
  )
  let bij = @class.new_type_definition(
    "debugvar_debuginfo", ("debugvar_abs_debuginfo", "debugvar_dest_debuginfo"), inhabited,
  )
  record("debugvar_debuginfo_tybij", bij, "datatype")
  def("debugvar_normalize_debug_1",
    (
      $|∀ a : \{arg}, debugvar_normalize_debug_1(a) == (match a {
      $|  BA(l) => SOME(debugvar_abs_debuginfo(a));
      $|  BA_int(n) => SOME(debugvar_abs_debuginfo(a));
      $|  BA_long(n) => SOME(debugvar_abs_debuginfo(a));
      $|  BA_float(n) => SOME(debugvar_abs_debuginfo(a));
      $|  BA_single(n) => SOME(debugvar_abs_debuginfo(a));
      $|  BA_splitlong(BA(hi), BA(lo)) => SOME(debugvar_abs_debuginfo(a));
      $|  other => NONE
      $|})
    ))
  def("debugvar_normalize_debug",
    (
      $|(debugvar_normalize_debug : (List[\{arg}]) -> Option[Debugvar_debuginfo])(NIL) == NONE &&
      $|debugvar_normalize_debug(CONS(a, tail)) ==
      $|  (if (match a {
      $|    BA_int(n) => true; BA_long(n) => true;
      $|    BA_float(n) => true; BA_single(n) => true; other => false
      $|  }) {
      $|    match debugvar_normalize_debug(tail) {
      $|      SOME(i) => SOME(i); NONE => debugvar_normalize_debug_1(a)
      $|    }
      $|  } else { debugvar_normalize_debug_1(a) })
    ))
}

///|
fn define_debugvar_availability() -> Unit raise {
  @preterm.new_type_abbrev("debugvar_avail", @term_syntax.parse_type("List[(Positive, Debugvar_debuginfo)]"))
  let a = "Debugvar_avail"
  def("debugvar_set_state",
    (
      $|(debugvar_set_state : (Positive, Debugvar_debuginfo, \{a}) -> \{a})(v, i, NIL) == [(v, i)] &&
      $|debugvar_set_state(v, i, CONS(p, tail)) ==
      $|  (if v == FST(p) { CONS((v, i), tail) }
      $|   else { if plt(v, FST(p)) { CONS((v, i), CONS(p, tail)) }
      $|          else { CONS(p, debugvar_set_state(v, i, tail)) } })
    ))
  def("debugvar_remove_state",
    (
      $|(debugvar_remove_state : (Positive, \{a}) -> \{a})(v, NIL) == NIL &&
      $|debugvar_remove_state(v, CONS(p, tail)) ==
      $|  (if v == FST(p) { tail } else { if plt(v, FST(p)) { CONS(p, tail) }
      $|                                 else { CONS(p, debugvar_remove_state(v, tail)) } })
    ))
  def("debugvar_set_debug_info",
    (
      $|∀ v : Positive, ∀ info : List[Builtin_arg[Loc]], ∀ s : \{a},
      $|debugvar_set_debug_info(v, info, s) == (match debugvar_normalize_debug(info) {
      $|  SOME(i) => debugvar_set_state(v, i, s); NONE => debugvar_remove_state(v, s)
      $|})
    ))
  let arg_properties = [
    ("debugvar_arg_no_overlap", "(Builtin_arg[Loc], Loc) -> Bool", ", l",
      "loc_diff(x, l)"),
    ("debugvar_arg_preserved", "(Builtin_arg[Loc]) -> Bool", "",
      "(match x { R(r) => !MEM(r, destroyed_at_call); S(sl, ofs, ty) => true })"),
  ]
  for (name, ty, loc, at_location) in arg_properties {
    def(name,
      (
        $|(\{name} : \{ty})(BA(x)\{loc}) == \{at_location} &&
        $|\{name}(BA_int(n32)\{loc}) == true &&
        $|\{name}(BA_long(n64)\{loc}) == true &&
        $|\{name}(BA_float(n64)\{loc}) == true &&
        $|\{name}(BA_single(n32)\{loc}) == true &&
        $|\{name}(BA_loadstack(chunk, ofs)\{loc}) == true &&
        $|\{name}(BA_addrstack(ofs)\{loc}) == true &&
        $|\{name}(BA_loadglobal(chunk, id, ofs)\{loc}) == true &&
        $|\{name}(BA_addrglobal(id, ofs)\{loc}) == true &&
        $|\{name}(BA_splitlong(hi, lo)\{loc}) == (\{name}(hi\{loc}) && \{name}(lo\{loc})) &&
        $|\{name}(BA_addptr(hi, lo)\{loc}) == true
      ))
  }
  let item = "(Positive, Debugvar_debuginfo)"
  def("debugvar_kill",
    "∀ l : Loc, ∀ s : \{a}, debugvar_kill(l, s) == FILTER((p : \{item}) => debugvar_arg_no_overlap(debugvar_dest_debuginfo(SND(p)), l), s)")
  def("debugvar_kill_res",
    (
      $|(debugvar_kill_res : (Builtin_res[Mreg], \{a}) -> \{a})(BR(r), s) == debugvar_kill(R(r), s) &&
      $|debugvar_kill_res(BR_none, s) == s &&
      $|debugvar_kill_res(BR_splitlong(hi, lo), s) == debugvar_kill_res(hi, debugvar_kill_res(lo, s))
    ))
  def("debugvar_kill_at_call",
    "∀ s : \{a}, debugvar_kill_at_call(s) == FILTER((p : \{item}) => debugvar_arg_preserved(debugvar_dest_debuginfo(SND(p))), s)")
  for (name, end_of_right, equal, unequal, less) in [
    ("join", "NIL", "CONS(p, rec(tail))", "rec(tail)", "rec(CONS(q, tail))"),
    ("diff", "CONS(p, left)", "rec(tail)", "CONS(p, rec(tail))", "CONS(p, rec(CONS(q, tail)))"),
  ] {
    def("debugvar_\{name}2",
      (
        $|(debugvar_\{name}2 : (\{a}, \{item}, \{a}, (\{a}) -> \{a}) -> \{a})(NIL, p, left, rec) == \{end_of_right} &&
        $|debugvar_\{name}2(CONS(q, tail), p, left, rec) ==
        $|  (if FST(p) == FST(q) {
        $|     if SND(p) == SND(q) { \{equal} }
        $|     else { \{unequal} }
        $|   } else { if plt(FST(p), FST(q)) { \{less} }
        $|            else { debugvar_\{name}2(tail, p, left, rec) } })
      ))
    let equations = @recursion.new_recursive_definition(@ind_types.thm("list_RECURSION"))(
      @common.tm(
        (
          $|(debugvar_\{name} : (\{a}, \{a}) -> \{a})(NIL, right) == NIL &&
          $|debugvar_\{name}(CONS(p, left), right) ==
          $|  debugvar_\{name}2(right, p, left, debugvar_\{name}(left))
        ),
      ),
    )
    record("debugvar_" + name, equations, "definition")
  }
  def("debugvar_top", "(debugvar_top : \{a}) == NIL")
}

///|
fn define_debugvar_analysis() -> Unit raise {
  @preterm.new_type_abbrev("debugvar_labelmap", @term_syntax.parse_type("(Ptree_tree[Debugvar_avail], Bool)"))
  let lm = "Debugvar_labelmap"
  let a = "Debugvar_avail"
  def("debugvar_get_label",
    "∀ lbl : Positive, ∀ lm : \{lm}, debugvar_get_label(lbl, lm) == ptree_get(lbl, FST(lm))")
  def("debugvar_update_label",
    (
      $|∀ lbl : Positive, ∀ s1 : \{a}, ∀ lm : \{lm},
      $|debugvar_update_label(lbl, s1, lm) == (match debugvar_get_label(lbl, lm) {
      $|  NONE => ((ptree_set(lbl, s1, FST(lm)), true), s1);
      $|  SOME(s2) => LET((s : \{a}) =>
      $|    if s == s2 { (lm, s2) } else { ((ptree_set(lbl, s, FST(lm)), true), s) },
      $|    debugvar_join(s1, s2))
      $|})
    ))
  def("debugvar_update_labels",
    (
      $|(debugvar_update_labels : (List[Positive], \{a}, \{lm}) -> \{lm})(NIL, s, lm) == lm &&
      $|debugvar_update_labels(CONS(lbl, labels), s, lm) ==
      $|  debugvar_update_labels(labels, s, FST(debugvar_update_label(lbl, s, lm)))
    ))
  def("debugvar_is_debug_setvar",
    (
      #|∀ ef : External_function, debugvar_is_debug_setvar(ef) == (match ef {
      #|  EF_debug(XO(XH), txt, targs) => SOME(txt); other => NONE
      #|})
    ))
  def("debugvar_is_builtin_debug_setvar",
    (
      #|∀ i : Linear_instruction, debugvar_is_builtin_debug_setvar(i) == (match i {
      #|  Linear_Lbuiltin(ef, args, BR_none) => debugvar_is_debug_setvar(ef);
      #|  other => NONE
      #|})
    ))
  def("debugvar_transfer",
    (
      $|∀ lm : \{lm}, ∀ before : Option[\{a}], ∀ i : Linear_instruction,
      $|debugvar_transfer(lm, before, i) == (match before {
      $|  NONE => (match i {
      $|    Linear_Llabel(lbl) => (lm, debugvar_get_label(lbl, lm));
      $|    other => (lm, NONE)
      $|  });
      $|  SOME(s) => (match i {
      $|    Linear_Lgetstack(sl, ofs, ty, rd) => (lm, SOME(debugvar_kill(R(rd), s)));
      $|    Linear_Lsetstack(rs, sl, ofs, ty) => (lm, SOME(debugvar_kill(S(sl, ofs, ty), s)));
      $|    Linear_Lop(op, args, dst) => (lm, SOME(debugvar_kill(R(dst), s)));
      $|    Linear_Lload(chunk, addr, args, dst) => (lm, SOME(debugvar_kill(R(dst), s)));
      $|    Linear_Lstore(chunk, addr, args, src) => (lm, before);
      $|    Linear_Lcall(sg, ros) => (lm, SOME(debugvar_kill_at_call(s)));
      $|    Linear_Ltailcall(sg, ros) => (lm, NONE);
      $|    Linear_Lbuiltin(ef, args, res) => (lm, SOME(debugvar_kill_res(res,
      $|      match debugvar_is_debug_setvar(ef) { SOME(v) => debugvar_set_debug_info(v, args, s); NONE => s })));
      $|    Linear_Llabel(lbl) => LET((p : (\{lm}, \{a})) => (FST(p), SOME(SND(p))), debugvar_update_label(lbl, s, lm));
      $|    Linear_Lgoto(lbl) => (FST(debugvar_update_label(lbl, s, lm)), NONE);
      $|    Linear_Lcond(cond, args, lbl) => (FST(debugvar_update_label(lbl, s, lm)), before);
      $|    Linear_Ljumptable(r, labels) => (debugvar_update_labels(labels, s, lm), NONE);
      $|    Linear_Lreturn => (lm, NONE)
      $|  })
      $|})
    ))
  def("debugvar_ana_code",
    (
      $|(debugvar_ana_code : (\{lm}, Option[\{a}], Linear_code) -> \{lm})(lm, before, NIL) == lm &&
      $|debugvar_ana_code(lm, before, CONS(i, c)) ==
      $|  LET((p : (\{lm}, Option[\{a}])) => debugvar_ana_code(FST(p), SND(p), c),
      $|    debugvar_transfer(lm, before, i))
    ))
  def("debugvar_ana_iter",
    (
      $|∀ c : Linear_code, ∀ lm : \{lm}, debugvar_ana_iter(c, lm) ==
      $|  LET((out : \{lm}) => if SND(out) { INR(out) } else { INL(lm) },
      $|      debugvar_ana_code((FST(lm), false), SOME(debugvar_top), c))
    ))
  def("debugvar_ana_function",
    "∀ f : Linear_function, debugvar_ana_function(f) == primiter_iterate(debugvar_ana_iter(linear_fn_code(f)), (ptree_empty, false))")
}

///|
fn define_debugvar_transform() -> Unit raise {
  let a = "Debugvar_avail"
  let lm = "Debugvar_labelmap"
  let item = "(Positive, Debugvar_debuginfo)"
  def("debugvar_delta_state",
    (
      $|∀ before : Option[\{a}], ∀ after : Option[\{a}],
      $|debugvar_delta_state(before, after) == (match (before, after) {
      $|  (NONE, NONE) => (NIL, NIL); (SOME(b), NONE) => (b, NIL);
      $|  (NONE, SOME(a)) => (NIL, a); (SOME(b), SOME(a)) => (debugvar_diff(b, a), debugvar_diff(a, b))
      $|})
    ))
  def("debugvar_add_start_range",
    "∀ p : \{item}, ∀ c : Linear_code, debugvar_add_start_range(p, c) == CONS(Linear_Lbuiltin(EF_debug(XI(XH), FST(p), NIL), [debugvar_dest_debuginfo(SND(p))], BR_none), c)")
  def("debugvar_add_end_range",
    "∀ p : \{item}, ∀ c : Linear_code, debugvar_add_end_range(p, c) == CONS(Linear_Lbuiltin(EF_debug(XO(XO(XH)), FST(p), NIL), NIL, BR_none), c)")
  def("debugvar_add_delta_ranges",
    (
      $|∀ before : Option[\{a}], ∀ after : Option[\{a}], ∀ c : Linear_code,
      $|debugvar_add_delta_ranges(before, after, c) ==
      $|  LET((p : (\{a}, \{a})) => ITLIST(debugvar_add_end_range, FST(p), ITLIST(debugvar_add_start_range, SND(p), c)),
      $|    debugvar_delta_state(before, after))
    ))
  def("debugvar_skip_debug_setvar",
    (
      $|(debugvar_skip_debug_setvar : (\{lm}, Option[\{a}], Linear_code) -> Option[\{a}])(lm, before, NIL) == before &&
      $|debugvar_skip_debug_setvar(lm, before, CONS(i, c)) == (match debugvar_is_builtin_debug_setvar(i) {
      $|  SOME(v) => debugvar_skip_debug_setvar(lm, SND(debugvar_transfer(lm, before, i)), c); NONE => before
      $|})
    ))
  def("debugvar_transf_code_rec",
    (
      $|(debugvar_transf_code_rec : (Linear_code, \{lm}, Option[\{a}], Bool) -> Linear_code)(NIL, lm, before, after_goto) == NIL &&
      $|debugvar_transf_code_rec(CONS(i, c), lm, before, after_goto) ==
      $|  CONS(i, if (match (i, c) { (Linear_Lgoto(lbl), CONS(Linear_Llabel(next), tail)) => true; other => false }) {
      $|    debugvar_transf_code_rec(c, lm, before, true)
      $|  } else {
      $|    LET((after : Option[\{a}]) =>
      $|      debugvar_add_delta_ranges(before, after, debugvar_transf_code_rec(c, lm, after, false)),
      $|      if after_goto {
      $|        match i { Linear_Llabel(lbl) => debugvar_get_label(lbl, lm); other => NONE }
      $|      } else { debugvar_skip_debug_setvar(lm, SND(debugvar_transfer(lm, before, i)), c) })
      $|  })
    ))
  def("debugvar_transf_code",
    "∀ lm : \{lm}, ∀ before : Option[\{a}], ∀ c : Linear_code, debugvar_transf_code(lm, before, c) == debugvar_transf_code_rec(c, lm, before, false)")
  def("debugvar_transf_function",
    (
      $|∀ f : Linear_function, debugvar_transf_function(f) == (match debugvar_ana_function(f) {
      $|  NONE => Error(msg(\{@lib.coq_string("Debugvar: analysis diverges")}));
      $|  SOME(lm) => OK(Linear_Mkfunction(linear_fn_sig(f), linear_fn_stacksize(f),
      $|    debugvar_transf_code(lm, SOME(debugvar_top), linear_fn_code(f))))
      $|})
    ))
  def("debugvar_transf_fundef",
    "∀ fd : Linear_fundef, debugvar_transf_fundef(fd) == transf_partial_fundef(debugvar_transf_function, fd)")
  def("debugvar_transf_program",
    "∀ p : Linear_program, debugvar_transf_program(p) == transform_partial_program(debugvar_transf_fundef, p)")
}

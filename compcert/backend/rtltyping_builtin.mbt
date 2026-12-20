// CompCert v3.18, backend/RTLtyping.v. See rtltyping.mbt for the license.
// Only a bare BA or BR constrains a pseudo-register. Compound operands
// carry their own type. The two *_params helpers factor the Ibuiltin
// cases through ef_reloads, false exactly for EF_annot and EF_debug.

///|
fn define_rtltyping_builtin() -> Unit raise {
  let env = cmty_env
  let arg = "Builtin_arg[Positive]"
  let res = "Builtin_res[Positive]"
  let args = "List[\{arg}]"
  def("rtltyping_type_expect", (
    $|∀ e : \{env}, ∀ t1 : Typ, ∀ t2 : Typ, rtltyping_type_expect(e, t1, t2) ==
    $|  (if t1 == t2 { OK(e) } else { Error(msg(\{@lib.coq_string("unexpected type")})) })
  ))
  let operands = [
    ("BA_int(n)", "Tint"), ("BA_long(n1)", "Tlong"),
    ("BA_float(n1)", "Tfloat"), ("BA_single(n)", "Tsingle"),
    ("BA_loadstack(chunk, ofs)", "type_of_chunk(chunk)"), ("BA_addrstack(ofs)", "tptr"),
    ("BA_loadglobal(chunk, id, ofs)", "type_of_chunk(chunk)"), ("BA_addrglobal(id, ofs)", "tptr"),
    ("BA_splitlong(hi, lo)", "Tlong"), ("BA_addptr(a1, a2)", "tptr"),
  ]
  let results = [("BR_none", "Tint"), ("BR_splitlong(hi, lo)", "Tint")]
  for (kind, ty, leaf, fixed) in [("arg", arg, "BA(r)", operands), ("res", res, "BR(r)", results)] {
    let of = "rtltyping_type_of_builtin_" + kind
    let check = "rtltyping_type_builtin_" + kind
    let types = ["(\{of} : (\{cmty_te}, \{ty}) -> Typ)(te, \{leaf}) == te(r)"]
    let constraints = [
      "(\{check} : (\{env}, \{ty}, Typ) -> Res[\{env}])(e, \{leaf}, t) == unityping_set(e, r, t)",
    ]
    for (a, t) in fixed {
      types.push("\{of}(te, \{a}) == \{t}")
      constraints.push("\{check}(e, \{a}, t) == rtltyping_type_expect(e, t, \{t})")
    }
    def(of, types.join(" && "))
    def(check, constraints.join(" && "))
  }
  let bad = "Error(msg(\{@lib.coq_string("builtin arity mismatch")}))"
  rec_def("rtltyping_type_builtin_args", @ind_types.thm("list_RECURSION"), (
    $|(rtltyping_type_builtin_args : (\{env}, \{args}, List[Typ]) -> Res[\{env}])(e, NIL, ts) ==
    $|  (match ts { NIL => OK(e); other => \{bad} }) &&
    #|rtltyping_type_builtin_args(e, CONS(a, al), ts) ==
    $|  (match ts { NIL => \{bad}; CONS(t, tl) =>
    $|    bind(rtltyping_type_builtin_arg(e, a, t), (e1 : \{env}) => rtltyping_type_builtin_args(e1, al, tl)) })
  ))
  let params = "∀ ef : External_function, ∀ al : \{args}, "
  def("rtltyping_wt_builtin_params", "∀ te : \{cmty_te}, " + params + (
    #|rtltyping_wt_builtin_params(te, ef, al) ==
    #|  (if ef_reloads(ef) { MAP(rtltyping_type_of_builtin_arg(te), al) == proj_sig_args(ef_sig(ef)) } else { T })
  ))
  def("rtltyping_type_builtin_params", "∀ e : \{env}, " + params + (
    #|rtltyping_type_builtin_params(e, ef, al) ==
    #|  (if ef_reloads(ef) { rtltyping_type_builtin_args(e, al, proj_sig_args(ef_sig(ef))) } else { OK(e) })
  ))
}

// CompCert's cfrontend/Ctyping.v (v3.18), by Xavier Leroy, INRIA
// Paris-Rocquencourt. Copyright INRIA. Distributed under the GNU Lesser
// General Public License, version 2.1 or later (and, by CompCert, under
// the INRIA Non-Commercial License Agreement).
//
// The Cshmgenproof slice is wt_int, wt_val, pres_cast_int_int,
// wt_val_casted and has_rettype_wt_val. The remaining typing judgments,
// type checker and subject reduction are outside this slice. HOL's
// introduction theorem groups the Coq constructors of wt_val.

///|
fn define_ctyping() -> Unit raise {
  def(
    "ctyping_wt_int",
    (
      #|∀ n : Word[32], ∀ sz : Ctypes_intsize, ∀ sg : Ctypes_signedness,
      #|ctyping_wt_int(n, sz, sg) == match (sz, sg) {
      #|  (Ctypes_IBool, s) => n == integers_zero || n == integers_one;
      #|  (Ctypes_I8, Ctypes_Unsigned) => integers_zero_ext(int_of_num(8), n) == n;
      #|  (Ctypes_I8, Ctypes_Signed) => integers_sign_ext(int_of_num(8), n) == n;
      #|  (Ctypes_I16, Ctypes_Unsigned) => integers_zero_ext(int_of_num(16), n) == n;
      #|  (Ctypes_I16, Ctypes_Signed) => integers_sign_ext(int_of_num(16), n) == n;
      #|  (Ctypes_I32, s) => T
      #|}
    ),
  )
  csem_relation("ctyping_wt_val", "(Val, Ctypes_type) -> Bool", [
    "∀ n : Word[32], ∀ sz : Ctypes_intsize, ∀ sg : Ctypes_signedness, ∀ a : Ctypes_attr, ctyping_wt_int(n, sz, sg) → ctyping_wt_val(Vint(n), Ctypes_Tint(sz, sg, a))",
    "∀ b : Positive, ∀ ofs : Word[64], ∀ sg : Ctypes_signedness, ∀ a : Ctypes_attr, !archi_ptr64 → ctyping_wt_val(Vptr(b, ofs), Ctypes_Tint(Ctypes_I32, sg, a))",
    "∀ n : Word[64], ∀ sg : Ctypes_signedness, ∀ a : Ctypes_attr, ctyping_wt_val(Vlong(n), Ctypes_Tlong(sg, a))",
    "∀ b : Positive, ∀ ofs : Word[64], ∀ sg : Ctypes_signedness, ∀ a : Ctypes_attr, archi_ptr64 → ctyping_wt_val(Vptr(b, ofs), Ctypes_Tlong(sg, a))",
    "∀ f : Word[64], ∀ a : Ctypes_attr, ctyping_wt_val(Vfloat(f), Ctypes_Tfloat(Ctypes_F64, a))",
    "∀ f : Word[32], ∀ a : Ctypes_attr, ctyping_wt_val(Vsingle(f), Ctypes_Tfloat(Ctypes_F32, a))",
    "∀ b : Positive, ∀ ofs : Word[64], ∀ ty : Ctypes_type, ∀ a : Ctypes_attr, ctyping_wt_val(Vptr(b, ofs), Ctypes_Tpointer(ty, a))",
    "∀ n : Word[32], ∀ ty : Ctypes_type, ∀ a : Ctypes_attr, !archi_ptr64 → ctyping_wt_val(Vint(n), Ctypes_Tpointer(ty, a))",
    "∀ n : Word[64], ∀ ty : Ctypes_type, ∀ a : Ctypes_attr, archi_ptr64 → ctyping_wt_val(Vlong(n), Ctypes_Tpointer(ty, a))",
    "∀ b : Positive, ∀ ofs : Word[64], ∀ ty : Ctypes_type, ∀ sz : Int, ∀ a : Ctypes_attr, ctyping_wt_val(Vptr(b, ofs), Ctypes_Tarray(ty, sz, a))",
    "∀ b : Positive, ∀ ofs : Word[64], ∀ tyargs : List[Ctypes_type], ∀ tyres : Ctypes_type, ∀ cc : Calling_convention, ctyping_wt_val(Vptr(b, ofs), Ctypes_Tfunction(tyargs, tyres, cc))",
    "∀ b : Positive, ∀ ofs : Word[64], ∀ id : Positive, ∀ a : Ctypes_attr, ctyping_wt_val(Vptr(b, ofs), Ctypes_Tstruct(id, a))",
    "∀ b : Positive, ∀ ofs : Word[64], ∀ id : Positive, ∀ a : Ctypes_attr, ctyping_wt_val(Vptr(b, ofs), Ctypes_Tunion(id, a))",
    "∀ ty : Ctypes_type, ctyping_wt_val(Vundef, ty)",
    "∀ v : Val, ctyping_wt_val(v, Ctypes_Tvoid)",
  ])
}

///|
fn prove_ctyping() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let match_cases = @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv))
  let wt_int = thm("ctyping_wt_int")
  let cast = thm("cop_cast_int_int")
  let cast_int_cases = seq([
    gens,
    cases_on("(sz : Ctypes_intsize)", "ctypes_intsize"),
    cases_on("(sg : Ctypes_signedness)", "ctypes_signedness"),
    rw([wt_int, cast]),
    match_cases,
  ])
  lemma(
    "ctyping_pres_cast_int_int",
    "∀ sz : Ctypes_intsize, ∀ sg : Ctypes_signedness, ∀ n : Word[32], ctyping_wt_int(cop_cast_int_int(sz, sg, n), sz, sg)",
    seq([
      cast_int_cases,
      cop_finish_int_extensions(),
      @tactics.try_tac(@class.cond_cases_tac),
      rw([]),
    ]),
  )
  let wt_rules = @bool.conjuncts_rule(thm("ctyping_wt_val_rules")).to_array()
  let introduce = @tactics.first(@list.List(wt_rules.mapi((i, rule) =>
    if [0, 1, 3, 7, 8].contains(i) {
      @tactics.match_mp_tac(rule)
    } else {
      @tactics.match_accept_tac(rule)
    }
  )))
  lemma(
    "ctyping_wt_val_casted",
    "∀ v : Val, ∀ ty : Ctypes_type, cop_val_casted(v, ty) → ctyping_wt_val(v, ty)",
    seq([
      @tactics.match_mp_tac(thm("cop_val_casted_induct")),
      @tactics.repeat_tac(@tactics.conj_tac),
      gens,
      @tactics.try_tac(@tactics.disch_tac),
      introduce,
      @tactics.first(@list.List([
        @tactics.first_assum(h => @tactics.accept_tac(h)),
        seq([
          @tactics.first_x_assum(h => @tactics.subst1_tac(@equal.gsym(h))),
          @tactics.match_accept_tac(thm("ctyping_pres_cast_int_int")),
        ]),
      ])),
    ]),
  )
  lemma(
    "ctyping_has_rettype_wt_val",
    "∀ v : Val, ∀ ty : Ctypes_type, val_has_rettype(v, ctypes_rettype_of_type(ty)) → ctyping_wt_val(v, ty)",
    seq([
      gens,
      cop_cases_on_type("(ty : Ctypes_type)"),
      cop_split_scalar_fields(),
      cases_on("(v : Val)", "val"),
      rw([thm("ctypes_rettype_of_type"), thm("ctypes_argtype_of_type"), thm("val_has_rettype"), thm("archi_ptr64")]),
      match_cases,
      rw([]),
      @tactics.try_tac(@tactics.disch_tac),
      introduce,
      rw([wt_int, thm("archi_ptr64")]),
      match_cases,
      asm_rw([]),
      @tactics.first_assum(h => @tactics.accept_tac(@equal.gsym(h))),
    ]),
  )
}

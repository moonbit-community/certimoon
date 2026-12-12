// CompCert's common/Globalenvs.v (v3.18), store_zeros and Genv.INITMEM.
// store_zeros recurses over Z.to_nat n. Its equation below recovers the
// original well-founded Coq recursion, including negative byte counts.

///|
fn define_genv_init() -> Unit raise {
  let z0 = "int_of_num(0)"
  let z1 = "int_of_num(1)"
  let zeros = @recursion.new_recursive_definition(@nums.thm("num_RECURSION"))(
    tm("(store_zeros_nat : (Num, Mem, Positive, Int) -> Option[Mem])(0, m, b, p) == SOME(m) && store_zeros_nat(SUC(n), m, b, p) == (match mem_store(Mint8unsigned, m, b, p, vzero) { SOME(m1) => store_zeros_nat(n, m1, b, p + \{z1}); NONE => NONE })"),
  )
  record("store_zeros_nat", zeros, kind="definition")
  let _ = def("store_zeros", "∀ m : Mem, ∀ b : Positive, ∀ p : Int, ∀ n : Int, store_zeros(m, b, p, n) == store_zeros_nat(z_to_nat(n), m, b, p)")
  let genv = "∀ ge : Genv[F, V], "
  let loc = "∀ m : Mem, ∀ b : Positive, ∀ p : Int, "
  let _ = def(
    "genv_store_init_data",
    genv + loc + "∀ i : Init_data, genv_store_init_data(ge, m, b, p, i) == (match i { Init_int8(n) => mem_store(Mint8unsigned, m, b, p, Vint(n)); Init_int16(n) => mem_store(Mint16unsigned, m, b, p, Vint(n)); Init_int32(n) => mem_store(Mint32, m, b, p, Vint(n)); Init_int64(n) => mem_store(Mint64, m, b, p, Vlong(n)); Init_float32(n) => mem_store(Mfloat32, m, b, p, Vsingle(n)); Init_float64(n) => mem_store(Mfloat64, m, b, p, Vfloat(n)); Init_space(n) => SOME(m); Init_addrof(symb, ofs) => (match genv_find_symbol(ge, symb) { SOME(b1) => mem_store(mptr, m, b, p, Vptr(b1, ofs)); NONE => NONE }) })",
  )
  let il = @recursion.new_recursive_definition(@ind_types.thm("list_RECURSION"))(
    tm("(genv_store_init_data_list : (Genv[F, V], Mem, Positive, Int, List[Init_data]) -> Option[Mem])(ge, m, b, p, NIL) == SOME(m) && genv_store_init_data_list(ge, m, b, p, CONS(i, il)) == (match genv_store_init_data(ge, m, b, p, i) { SOME(m1) => genv_store_init_data_list(ge, m1, b, p + init_data_size(i), il); NONE => NONE })"),
  )
  record("genv_store_init_data_list", il, kind="definition")
  let _ = def(
    "genv_perm_globvar",
    "∀ gv : Globvar[V], genv_perm_globvar(gv) == (if gvar_volatile(gv) { Nonempty } else { if gvar_readonly(gv) { Readable } else { Writable } })",
  )
  let sz = "init_data_list_size(gvar_init(v))"
  let _ = def(
    "genv_alloc_global",
    genv + "∀ m : Mem, ∀ ig : (Positive, Globdef[F, V]), genv_alloc_global(ge, m, ig) == (match SND(ig) { Gfun(f) => (match mem_alloc(m, \{z0}, \{z1}) { (m1, b) => mem_drop_perm(m1, b, \{z0}, \{z1}, Nonempty) }); Gvar(v) => (match mem_alloc(m, \{z0}, \{sz}) { (m1, b) => (match store_zeros(m1, b, \{z0}, \{sz}) { NONE => NONE; SOME(m2) => (match genv_store_init_data_list(ge, m2, b, \{z0}, gvar_init(v)) { NONE => NONE; SOME(m3) => mem_drop_perm(m3, b, \{z0}, \{sz}, genv_perm_globvar(v)) }) }) }) })",
  )
  let gl = @recursion.new_recursive_definition(@ind_types.thm("list_RECURSION"))(
    tm("(genv_alloc_globals : (Genv[F, V], Mem, List[(Positive, Globdef[F, V])]) -> Option[Mem])(ge, m, NIL) == SOME(m) && genv_alloc_globals(ge, m, CONS(ig, gl)) == (match genv_alloc_global(ge, m, ig) { SOME(m1) => genv_alloc_globals(ge, m1, gl); NONE => NONE })"),
  )
  record("genv_alloc_globals", gl, kind="definition")
  let _ = def("genv_init_mem", "∀ p : Program[F, V], genv_init_mem(p) == genv_alloc_globals(genv_globalenv(p), mem_empty, prog_defs(p))")
}

///|
fn prove_genv_init() -> Unit raise {
  let z0 = "int_of_num(0)"
  let z1 = "int_of_num(1)"
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let cases_on = (x : String, ty : String) => @tactics.struct_cases_tac(@bool.ispec(tm(x), @ind_types.cases(ty)))
  let zeros = thm("store_zeros_nat")
  let all = thm("genv_alloc_globals")
  let _ = lemma(
    "store_zeros_equation",
    "∀ m : Mem, ∀ b : Positive, ∀ p : Int, ∀ n : Int, store_zeros(m, b, p, n) == (if n <= \{z0} { SOME(m) } else { match mem_store(Mint8unsigned, m, b, p, vzero) { SOME(m1) => store_zeros(m1, b, p + \{z1}, n - \{z1}); NONE => NONE } })",
    seq([
      gens, rw([thm("store_zeros")]), @class.cond_cases_tac,
      asm_simp([thm("Z_to_nat_neg"), zeros]),
      have("\{z0} <= (n : Int) && \{z0} <= n - \{z1}", asm_int_arith()),
      have("z_to_nat((n : Int)) == SUC(z_to_nat(n - \{z1}))", seq([
        @simp.once_rewrite_tac(ths([@equal.gsym(@int.thm("INT_OF_NUM_EQ"))])),
        rw([@equal.gsym(@int.thm("INT_OF_NUM_SUC"))]), asm_simp([thm("Z2Nat_id")]), asm_int_arith(),
      ])), asm_rw([zeros]),
    ]),
  )
  let _ = lemma(
    "genv_alloc_globals_app",
    "∀ gl1 : List[(Positive, Globdef[F, V])], ∀ gl2 : List[(Positive, Globdef[F, V])], ∀ ge : Genv[F, V], ∀ m : Mem, ∀ m1 : Mem, genv_alloc_globals(ge, m, gl1) == SOME(m1) → genv_alloc_globals(ge, m1, gl2) == genv_alloc_globals(ge, m, APPEND(gl1, gl2))",
    @tactics.thenl(@lists.list_induct_tac, @list.List([
      seq([rw([all, @lists.thm("APPEND"), @ind_types.injectivity("option")]), meson([])]),
      seq([
        gens, rw([all, @lists.thm("APPEND")]),
        cases_on("genv_alloc_global((ge : Genv[F, V]), m, h)", "option"),
        rw([@ind_types.distinctness("option")]), @tactics.first_assum(h => @tactics.match_accept_tac(h)),
      ]),
    ])),
  )
}

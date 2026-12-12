// Cshmgenproof.v, correctness of the memory access constructors.
// See cshmgenproof.mbt for the license.

///|
fn cshmgen_have(s : String, tac : @tactics.Tactic) -> @tactics.Tactic raise {
  @tactics.thenl(
    @tactics.subgoal_then(@common.tm(s), h => @tactics.assume_tac(h)),
    @list.List([tac, @tactics.all_tac]),
  )
}

///|
fn cshmgen_match_conv() -> @tactics.Tactic {
  @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv))
}

///|
fn stage(label : String, tac : @tactics.Tactic) -> @tactics.Tactic {
  g => tac(g) catch { e => raise Failure(label + ": " + @common.show(g.1) + ": " + e.to_string()) }
}

///|
fn cshmgen_invert(rel : String) -> @tactics.Tactic {
  @tactics.first_x_assum(h => {
    let (head, _) = @basics.strip_comb(@kernel.concl(h))
    guard head is Const(name, _) && name == rel else { raise Failure("expected " + rel) }
    let cases = @simp.once_rewrite_rule(@list.List([thm(rel + "_cases")]))(h)
    seq([
      @tactics.assume_tac(h), @tactics.mp_tac(cases),
      @simp.asm_rewrite_tac(@list.List([
        @ind_types.distinctness("ctypes_mode"), @ind_types.distinctness("ctypes_bitfield"),
        @ind_types.injectivity("ctypes_bitfield"), @ind_types.injectivity("val"),
      ])),
      @tactics.strip_tac,
    ])
  })
}

///|
fn prove_cshmgen_load() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (ts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(ts))
  let inject = @ind_types.injectivity("res")
  let ctx = "∀ ge : Csharpminor_genv, ∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ m : Mem, "
  let eval = "csharpminor_eval_expr(ge, e, le, m,"
  let bounds = "int_of_num(0) <= pos && int_of_num(0) < width && pos + width <= cop_bitsize_carrier(sz)"
  let first = "cop_first_bit(sz, pos, width)"
  let left = "int_of_num(32) - \{first} - width"
  let right = "int_of_num(32) - width"
  let valid = (n : String) => "int_of_num(0) <= \{n} && \{n} < int_of_num(32)"
  let arith = @int.asm_int_arith_tac
  let int_ltu = "cshmgen_int_ltu_true"
  lemma(int_ltu,
    (
      #|∀ x : Int, int_of_num(0) <= x && x < int_of_num(32) →
      #|integers_ltu((integers_repr(x) : Word[32]), integers_iwordsize)
    ),
    seq([
      gens, strip,
      cshmgen_have("integers_unsigned((integers_repr((x : Int)) : Word[32])) == x", seq([
        @tactics.match_mp_tac(thm("integers_unsigned_repr")),
        rw([@words.thm("DIMINDEX_32"), thm("two_power_nat")]),
        @tactics.conv_tac(@calc_num.num_reduce_conv), arith,
      ])),
      asm_rw([thm("integers_ltu"), thm("integers_unsigned_repr_wordsize"), @words.thm("DIMINDEX_32")]),
    ]))
  let range = "cshmgen_first_bit_range"
  lemma(range,
    "∀ sz : Ctypes_intsize, ∀ pos : Int, ∀ width : Int, \{bounds} → (\{valid(first)}) && (\{valid(left)})",
    seq([
      gens, cases_on("sz", "Ctypes_intsize", "ctypes_intsize"),
      rw([thm("cop_bitsize_carrier"), thm("cop_first_bit"), thm("archi_big_endian")]),
      arith,
    ]))
  let make_extract = "cshmgen_make_extract_bitfield_correct"
  let signed = "sz == Ctypes_IBool || sg == Ctypes_Unsigned"
  let rewrites = [
    "cminor_eval_binop", "val_shl", "val_shru", "val_shr", "cshmgen_make_intconst",
    "csharpminor_eval_constant", "cop_bitfield_extract",
  ].map(thm)
  let speculate = (name : String, args : Array[String]) =>
    @bool.specl(@list.List(args.map(tm)), thm(name))
  let bit_args = ["(sz : Ctypes_intsize)", "(pos : Int)", "(width : Int)"]
  let prove_shift = () => seq([
    @tactics.match_mp_tac(thm(int_ltu)), arith,
  ])

  // Record the extraction equality so the constructor tactic can rewrite the
  // result of the two target shifts to the source's bit-field value.
  let extraction = (kind : String) => {
    let shift = if kind == "signed" { "shr" } else { "shru" }
    let rule = @simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))(thm("integers_\{kind}_bitfield_extract_by_shifts"))
    cshmgen_have(
      "integers_\{kind}_bitfield_extract(\{first}, width, (carrier : Word[32])) == integers_\{shift}(integers_shl(carrier, integers_repr(\{left})), integers_repr(\{right}))",
      seq([
        @tactics.match_mp_tac(rule),
        arith,
      ]),
    )
  }
  lemma(make_extract,
    (
      $|\{ctx} ∀ sz : Ctypes_intsize, ∀ sg : Ctypes_signedness, ∀ pos : Int, ∀ width : Int,
      $|∀ addr : Csharpminor_expr, ∀ code : Csharpminor_expr, ∀ carrier : Word[32], ∀ ptr : Val,
      $|\{bounds} → cshmgen_make_extract_bitfield(sz, sg, pos, width, addr) == OK(code) →
      $|\{eval} addr, ptr) → mem_loadv(cop_chunk_for_carrier(sz), m, ptr) == SOME(Vint(carrier)) →
      $|\{eval} code, Vint(cop_bitfield_extract(sz, sg, pos, width, carrier)))
    ),
    seq([
      gens, @tactics.disch_tac,
      @tactics.first_assum(h => @tactics.strip_assume_tac(@bool.mp(speculate(range, bit_args), h))),
      rw([thm("cshmgen_make_extract_bitfield")]), asm_rw([inject]), strip, subst_vars(),
      cshmgen_have("integers_ltu((integers_repr(\{left}) : Word[32]), integers_iwordsize)", stage("left shift bound", prove_shift())),
      cshmgen_have("integers_ltu((integers_repr(\{right}) : Word[32]), integers_iwordsize)", stage("right shift bound", prove_shift())),
      @tactics.thenl(@tactics.disj_cases_tac(@bool.spec(tm(signed), @class.thm("EXCLUDED_MIDDLE"))),
        @list.List([
          seq([asm_rw([thm("cop_bitfield_extract")]),
            stage("unsigned extraction", extraction("unsigned")), cshmgen_eval_constructed(rewrites)]),
          seq([asm_rw([thm("cop_bitfield_extract")]),
            stage("signed extraction", extraction("signed")), cshmgen_eval_constructed(rewrites)]),
        ])),

    ]))
  let reduce_load = @tactics.first_x_assum(h => {
    let (l, _) = @kernel.dest_eq(@kernel.concl(h))
    let (head, _) = @basics.strip_comb(l)
    guard head is Const("cshmgen_make_load", _) else { raise Failure("expected the load translation") }
    @tactics.mp_tac(h)
  })
  let reduce_load = seq([
    reduce_load, rw([thm("cshmgen_make_load")]), cshmgen_match_conv(),
    asm_rw([]), cshmgen_match_conv(), rw([inject, @ind_types.injectivity("ctypes_mode"), @ind_types.distinctness("ctypes_mode"), @theorems.thm("EXISTS_REFL"), @theorems.thm("EXISTS_SIMP")]), strip, subst_vars(),
  ])
  let scalar = seq([reduce_load, cshmgen_eval_constructed([])])
  let bitfield = seq([
    cshmgen_invert("cop_load_bitfield"), subst_vars(), reduce_load,
    @tactics.match_mp_tac(@simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))(thm(make_extract))),
    @tactics.exists_tac(tm("(addr : Csharpminor_expr)")),
    @tactics.exists_tac(tm("Vptr((b : Positive), (ofs : Word[64]))")),
    asm_rw([]),
  ])
  lemma("cshmgen_make_load_correct",
    (
      $|\{ctx} ∀ addr : Csharpminor_expr, ∀ ty : Ctypes_type, ∀ bf : Ctypes_bitfield,
      $|∀ code : Csharpminor_expr, ∀ b : Positive, ∀ ofs : Word[64], ∀ v : Val,
      $|cshmgen_make_load(addr, ty, bf) == OK(code) → \{eval} addr, Vptr(b, ofs)) →
      $|clight_deref_loc(ty, m, b, ofs, bf, v) → \{eval} code, v)
    ),
    seq([
      gens, strip,
      @tactics.thenl(seq([cshmgen_invert("clight_deref_loc"), subst_vars()]),
        @list.List([stage("scalar load", scalar), scalar, scalar, stage("bitfield load", bitfield)])),
    ]))
}

///|
fn prove_cshmgen_store() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_rw = (ts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(ts))
  let cminor_rules = @bool.conjuncts_rule(thm("csharpminor_step_rules")).to_array()
  let env = "∀ ge : Csharpminor_genv, ∀ f : Csharpminor_function, ∀ k : Csharpminor_cont, "
  let env = env + "∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env, ∀ m : Mem, ∀ m' : Mem,"
  let ctx = "∀ cunit : Clight_program, ∀ prog : Clight_program, " + env
  let addresses = "∀ dst : Csharpminor_expr, ∀ src : Csharpminor_expr, ∀ ty : Ctypes_type,"
  let addresses = addresses + "∀ b : Positive, ∀ ofs : Word[64], ∀ v : Val, ∀ code : Csharpminor_stmt,"
  let dst = "Vptr(b, ofs)"
  let eval = (a : String, v : String) => "csharpminor_eval_expr(ge, e, le, m, \{a}, \{v})"
  let state = "csharpminor_step(ge, Csharpminor_State(f, code, k, e, le, m), NIL, Csharpminor_State(f, Csharpminor_Sskip, k, e, le, m'))"
  let cenv = "ctypes_prog_comp_env(cunit)"
  let penv = "ctypes_prog_comp_env(prog)"
  let pre = "ctypes_linkorder_program(cunit, prog) → \{eval("dst", dst)} → \{eval("src", "v")} →"
  let bind = @drule.match_mp(thm("bind_inversion"))
  let inject = @ind_types.injectivity("res")
  let step_memcpy = @simp.rewrite_rule(@list.List([thm("cminor_set_optvar")]))(
    @bool.spec(tm("(ge : Csharpminor_genv)"), cminor_rules[6]))
  let step_memcpy = @simp.rewrite_rule(@list.List([thm("cminor_set_optvar")]))(
    @bool.specl(@list.List([tm("(f : Csharpminor_function)"), tm("(NONE : Option[Positive])")]), step_memcpy))
  let list_rules = @bool.conjuncts_rule(thm("csharpminor_eval_exprlist_rules")).to_array()
  let assume_size = @tactics.first_assum(link => {
    let blockcopy = @drule.match_mp(thm("cshmgen_transl_alignof_blockcopy"))(link)
    @tactics.first_assum(h => @tactics.strip_assume_tac(@drule.match_mp(blockcopy)(h)))
  })
  let invert_result = (name : String) => @tactics.first_x_assum(h => {
    let (lhs, _) = @kernel.dest_eq(@kernel.concl(h))
    let (head, _) = @basics.strip_comb(lhs)
    guard head is Const(op, _) && op == name else { raise Failure("expected the translation result") }
    @tactics.mp_tac(h)
  })
  let use_bytes = @tactics.first_assum(h => {
    let (l, r) = @kernel.dest_eq(@kernel.concl(h))
    let (head, _) = @basics.strip_comb(l)
    guard head is Const("mem_loadbytes", _) && r is Comb(Const("SOME", _), bytes) else {
      raise Failure("expected the loaded bytes")
    }
    @tactics.exists_tac(bytes)
  })
  let choose_eval_value = (a : String) => @tactics.first_assum(h => {
    let (head, args) = @basics.strip_comb(@kernel.concl(h))
    let args = args.to_array()
    guard head is Const("csharpminor_eval_expr", _) && @basics.aconv(args[4], tm("(\{a} : Csharpminor_expr)")) else {
      raise Failure("expected the operand valuation")
    }
    @tactics.exists_tac(args[5])
  })
  let put_operands = @tactics.first_assum(h => {
    let (head, args) = @basics.strip_comb(@kernel.concl(h))
    let args = args.to_array()
    guard head is Const("csharpminor_eval_expr", _) && @basics.aconv(args[4], tm("(src : Csharpminor_expr)")) else {
      raise Failure("expected the source valuation")
    }
    let ptr = tm("Vptr((b : Positive), (ofs : Word[64]))")
    let xs = @kernel.mk_comb(@kernel.mk_comb(tm("(CONS : (Val, List[Val]) -> List[Val])"), args[5]), tm("(NIL : List[Val])"))
    let xs = @kernel.mk_comb(@kernel.mk_comb(tm("(CONS : (Val, List[Val]) -> List[Val])"), ptr), xs)
    @tactics.exists_tac(xs)
  })
  lemma("cshmgen_make_memcpy_correct",
    (
      $|\{ctx} \{addresses} \{pre}
      $|clight_assign_loc(\{penv}, ty, m, b, ofs, Ctypes_Full, v, m') →
      $|ctypes_access_mode(ty) == Ctypes_By_copy →
      $|cshmgen_make_memcpy(\{cenv}, dst, src, ty) == OK(code) → \{state}
    ),
    seq([
      gens, strip, cshmgen_invert("clight_assign_loc"), subst_vars(),
      asm_rw([@ind_types.distinctness("ctypes_mode"), @ind_types.distinctness("ctypes_bitfield")]),
      invert_result("cshmgen_make_memcpy"), rw([thm("cshmgen_make_memcpy")]),
      @tactics.disch_then(h => @tactics.mp_tac(bind(h))),
      rw([inject]), strip, assume_size, subst_vars(),
      asm_rw([]),
      @tactics.match_mp_tac(step_memcpy),
      put_operands, @tactics.exists_tac(tm("Vundef")), @tactics.conj_tac,
      @tactics.first(@list.List([
        seq([
          @tactics.repeat_tac(seq([@tactics.match_mp_tac(list_rules[1]), @tactics.conj_tac])),
          @tactics.first(@list.List([
            @tactics.first_assum(h => @tactics.accept_tac(h)), @tactics.match_accept_tac(list_rules[0]),
          ])),
        ]),
        seq([
          rw([thm("external_call")]), @tactics.match_mp_tac(@simp.rewrite_rule(@list.List([thm("e0")]))(thm("extcall_memcpy_sem_rules"))),
          use_bytes, asm_rw(["ctypes_alignof_blockcopy_1248", "ctypes_sizeof_pos", "ctypes_sizeof_alignof_blockcopy_compat"].map(thm)),
        ]),
      ])),
    ]))
  let shift_facts = ["cminor_eval_binop", "csharpminor_eval_constant", "cshmgen_make_intconst",
    "val_shl", "val_and", "val_or"].map(thm)
  let first = "cop_first_bit(sz', pos', width')"
  let mask = "integers_shl(integers_repr(two_p(width') - int_of_num(1)), integers_repr(\{first}))"
  let carrier = "cop_chunk_for_carrier(sz')"
  let mem_store = (rhs : String) => "mem_storev(\{carrier}, m, \{dst}, \{rhs}) == SOME(m')"
  let field_args = "∀ sz : Ctypes_intsize, ∀ sg : Ctypes_signedness, ∀ pos : Int, ∀ width : Int,"
  let insertion = "Vint(integers_or(integers_and(integers_shl(n, integers_repr(\{first})), \{mask}), integers_and(c, integers_not(\{mask}))))"
  lemma("cshmgen_make_store_bitfield_correct",
    (
      $|\{ctx} \{addresses} \{field_args} \{pre}
      $|clight_assign_loc(\{penv}, ty, m, b, ofs, Ctypes_Bits(sz, sg, pos, width), v, m') →
      $|cshmgen_make_store_bitfield(sz, sg, pos, width, dst, src) == OK(code) → \{state}
    ),
    seq([
      gens, strip, cshmgen_invert("clight_assign_loc"), subst_vars(),
      asm_rw([@ind_types.distinctness("ctypes_bitfield")]),
      cshmgen_invert("cop_store_bitfield"), subst_vars(),
      invert_result("cshmgen_make_store_bitfield"), rw([thm("cshmgen_make_store_bitfield")]),
      asm_rw([inject]), strip, subst_vars(),
      cshmgen_have("integers_ltu((integers_repr(\{first}) : Word[32]), integers_iwordsize)", seq([
        @tactics.match_mp_tac(thm("cshmgen_int_ltu_true")),
        @tactics.mp_tac(@bool.specl(@list.List(["(sz' : Ctypes_intsize)", "(pos' : Int)", "(width' : Int)"].map(tm)), thm("cshmgen_first_bit_range"))),
        asm_rw([]), @int.asm_int_arith_tac,
      ])),
      cshmgen_have(mem_store(insertion), seq([
        cshmgen_have("int_of_num(0) <= (width' : Int)", @int.asm_int_arith_tac),
        @tactics.first_assum(nonnegative => {
          let alt = @bool.mp(@bool.specl(@list.List([
            first, "(width' : Int)", "(c : Word[32])", "(n : Word[32])",
          ].map(tm)), thm("integers_bitfield_insert_alternative")), nonnegative)
          rw([@equal.sym(alt)])
        }),
        asm_rw([]),
      ])),
      @tactics.match_mp_tac(cminor_rules[4]),
      @tactics.exists_tac(tm(dst)), @tactics.exists_tac(tm(insertion)),
      @tactics.repeat_tac(@tactics.conj_tac),
      @tactics.first(@list.List([
        @tactics.first_assum(h => @tactics.accept_tac(h)), cshmgen_eval_constructed(shift_facts),
      ])),
    ]))
  let expected_args = [
    "(cunit : Clight_program)", "(prog : Clight_program)",
    "(dst : Csharpminor_expr)", "(src : Csharpminor_expr)", "(ty : Ctypes_type)",
    "(b : Positive)", "(ofs : Word[64])",
  ].map(tm)
  let dispatch = (kind : String, fields : Array[String]) => @tactics.first_assum(h => {
    let (lhs, _) = @kernel.dest_eq(@kernel.concl(h))
    let (head, _) = @basics.strip_comb(lhs)
    guard head is Const(name, _) && name == "cshmgen_make_" + kind else { raise Failure("wrong store constructor") }
    let rule = @simp.rewrite_rule(@list.List([@theorems.thm("IMP_IMP")]))(thm("cshmgen_make_\{kind}_correct"))
    seq([
      @tactics.match_mp_tac(rule),
      seq(expected_args.map(t => @tactics.exists_tac(t))),
      choose_eval_value("src"),
      seq(fields.map(t => @tactics.exists_tac(tm(t)))),
      asm_rw([]),
    ])
  })
  lemma("cshmgen_make_store_correct",
    (
      $|\{ctx} \{addresses} ∀ bf : Ctypes_bitfield, \{pre}
      $|clight_assign_loc(\{penv}, ty, m, b, ofs, bf, v, m') →
      $|cshmgen_make_store(\{cenv}, dst, ty, bf, src) == OK(code) → \{state}
    ),
    seq([
      gens, strip, cshmgen_invert("clight_assign_loc"), subst_vars(),
      invert_result("cshmgen_make_store"), rw([thm("cshmgen_make_store")]), cshmgen_match_conv(),
      asm_rw([]), cshmgen_match_conv(),
      rw([inject, @ind_types.injectivity("ctypes_mode"), @ind_types.distinctness("ctypes_mode"),
        @theorems.thm("EXISTS_REFL"), @theorems.thm("EXISTS_SIMP")]), strip, subst_vars(),
      @tactics.first(@list.List([
        seq([
          @tactics.match_mp_tac(cminor_rules[4]), choose_eval_value("dst"), choose_eval_value("src"), asm_rw([]),
        ]),
        dispatch("memcpy", []),
        dispatch("store_bitfield", [
          "(sz : Ctypes_intsize)", "(sg : Ctypes_signedness)", "(pos : Int)", "(width : Int)",
        ]),
      ])),
    ]))
}

///|
fn prove_cshmgen_normalization() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let asm_simp = (ts : Array[@kernel.Thm]) => @simp.asm_simp_tac(@list.List(ts))
  let split_types = (types : Array[(String, String)]) => (goal : @tactics.Goal) => {
    for (ty, name) in types {
      let ty = @term_syntax.parse_type(ty)
      for v in @kernel.frees(goal.1) {
        if @kernel.type_of(v) == ty {
          let cases = @ind_types.cases(name)
          let cases = if name == "ctypes_type" { @bool.conjunct1(cases) } else { cases }
          return @tactics.struct_cases_then(h => @tactics.subst_all_tac(h))(@bool.ispec(v, cases))(goal)
        }
      }
    }
    raise Failure("no scalar type to split")
  }
  let extend_bool = () => @tactics.prove(tm(
    "∀ n : Word[32], n == integers_zero || n == integers_one → integers_zero_ext(int_of_num(8), n) == n",
  ), seq([
    gens, @tactics.disch_then(h => @tactics.struct_cases_tac(h)),
    asm_simp([
      thm("integers_zero_ext"), thm("Zzero_ext_mod"), thm("two_p_num"),
      thm("integers_unsigned_zero"), thm("integers_unsigned_one"), @int.thm("INT_POS"),
    ]),
    @tactics.conv_tac(@calc_num.num_reduce_conv),
    asm_simp([
      @int.int_arith(tm("int_of_num(0) < int_of_num(256)")),
      thm("zmod_pos"), @int.thm("INT_OF_NUM_REM"), thm("integers_zero"), thm("integers_one"),
    ]),
    @tactics.conv_tac(@calc_num.num_reduce_conv), rw([]),
  ]))
  let facts = ["cminor_eval_unop", "val_zero_ext", "val_sign_ext"].map(thm)
  let normalize_wt_int = seq([
    @tactics.first_x_assum(h => {
      let (head, _) = @basics.strip_comb(@kernel.concl(h))
      guard head is Const("ctyping_wt_int", _) else { raise Failure("expected the integer range") }
      @tactics.mp_tac(h)
    }),
    rw([thm("ctyping_wt_int")]), cshmgen_match_conv(), rw([]), @tactics.try_tac(@tactics.disch_tac),
  ])
  lemma("cshmgen_make_normalization_correct",
    (
      #|∀ ge : Csharpminor_genv, ∀ e : Csharpminor_env, ∀ le : Csharpminor_temp_env,
      #|∀ m : Mem, ∀ a : Csharpminor_expr, ∀ v : Val, ∀ t : Ctypes_type,
      #|csharpminor_eval_expr(ge, e, le, m, a, v) → ctyping_wt_val(v, t) →
      #|csharpminor_eval_expr(ge, e, le, m, cshmgen_make_normalization(t, a), v)
    ),
    seq([
      gens, strip, cshmgen_invert("ctyping_wt_val"), subst_vars(),
      @tactics.try_tac(split_types([("Ctypes_type", "ctypes_type")])),
      @tactics.repeat_tac(split_types([("Ctypes_intsize", "ctypes_intsize"), ("Ctypes_signedness", "ctypes_signedness")])),
      rw([thm("cshmgen_make_normalization")]), cshmgen_match_conv(), rw([]),
      @tactics.try_tac(normalize_wt_int),
      @tactics.try_tac(@tactics.first_assum(h => {
        let _ = @basics.dest_disj(@kernel.concl(h))
        @tactics.assume_tac(@drule.match_mp(extend_bool())(h))
      })),
      stage("normalization constructor", goal => cshmgen_eval_constructed(facts)(goal)),
    ]))
}

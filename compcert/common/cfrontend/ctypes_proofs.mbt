// Ctypes.v, the size and alignment facts used by composite_of_def.
// See ctypes.mbt for the license and deferred proofs.

///|
fn prove_ctypes_type_operations() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let match_cases = @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv))
  let align_attr_two_p = "ctypes_align_attr_two_p"
  lemma(
    align_attr_two_p,
    (
      #|∀ al : Int, ∀ a : Ctypes_attr, (∃ n : Num, al == two_power_nat(n)) →
      #|  (∃ n : Num, ctypes_align_attr(a, al) == two_power_nat(n))
    ),
    seq([
      gens,
      rw([thm("ctypes_align_attr")]),
      cases_on("ctypes_attr_alignas((a : Ctypes_attr))", "option"),
      match_cases,
      rw([@equal.gsym(thm("two_power_nat_two_p"))]),
      meson([]),
    ]),
  )
  let scalar_powers = [("1", "0"), ("2", "1"), ("4", "2"), ("8", "3")].map(pair => {
    let (size, n) = pair
    @tactics.prove(
      tm("∃ n : Num, int_of_num(\{size}) == two_power_nat(n)"),
      seq([
        @tactics.exists_tac(tm(n)),
        rw([thm("two_power_nat")]),
        @tactics.conv_tac(@calc_num.num_reduce_conv),
        rw([]),
      ]),
    )
  })
  let env = "(env : Ctypes_composite_env)"
  // The nested type induction also proves a predicate on argument lists.
  // These proofs only recur into array elements, so specialize that predicate to T.
  let type_induction = specialize(thm("ctypes_type_induct"), [
    "(P : (Ctypes_type) -> Bool)", "(ts : List[Ctypes_type]) => T",
  ])
  let type_induction = @bool.gen_all(@simp.rewrite_rule(@list.List([]))(type_induction))
  let type_induct = @tactics.match_mp_tac(type_induction)
  let common_rules = [thm("archi_ptr64"), thm("archi_align_int64"), thm("archi_align_float64")]
  let composite = cases_on("ptree_get((a0 : Positive), \{env})", "option")
  let induction_cases = (rules : Array[@kernel.Thm]) => {
    let simplify = seq([strip(), rw(rules + common_rules)])
    @tactics.thenl(
      seq([type_induct, @tactics.repeat_tac(@tactics.conj_tac)]),
      @list.List([
        simplify,
        seq([simplify, cases_on("(a0 : Ctypes_intsize)", "ctypes_intsize")]),
        simplify,
        seq([simplify, cases_on("(a0 : Ctypes_floatsize)", "ctypes_floatsize")]),
        simplify,
        simplify,
        simplify,
        seq([simplify, composite]),
        seq([simplify, composite]),
      ]),
    )
  }
  lemma(
    "ctypes_alignof_two_p",
    "∀ env : Ctypes_composite_env, ∀ t : Ctypes_type, ∃ n : Num, ctypes_alignof(env, t) == two_power_nat(n)",
    seq([
      @tactics.gen_tac,
      induction_cases([thm("ctypes_alignof")]),
      match_cases,
      @tactics.match_mp_tac(thm(align_attr_two_p)),
      meson(scalar_powers + [thm("ctypes_co_alignof_two_p")]),
    ]),
  )
  lemma(
    "ctypes_alignof_pos",
    "∀ env : Ctypes_composite_env, ∀ t : Ctypes_type, ctypes_alignof(env, t) > int_of_num(0)",
    meson([thm("ctypes_alignof_two_p"), thm("two_power_nat_pos")]),
  )
  let ge = @int.int_arith(tm("∀ x : Int, (x >= int_of_num(0)) == (int_of_num(0) <= x)"))
  let co_size_nonneg = @simp.rewrite_rule(@list.List([ge]))(thm("ctypes_co_sizeof_pos"))
  lemma(
    "ctypes_sizeof_pos",
    "∀ env : Ctypes_composite_env, ∀ t : Ctypes_type, ctypes_sizeof(env, t) >= int_of_num(0)",
    seq([
      rw([ge]),
      @tactics.gen_tac,
      induction_cases([thm("ctypes_sizeof")]),
      match_cases,
      @tactics.first(@list.List([
        @int.int_arith_tac,
        @tactics.match_accept_tac(co_size_nonneg),
        seq([
          @tactics.match_mp_tac(@int.thm("INT_LE_MUL")),
          asm_rw([@int.thm("INT_LE_MAX")]),
          @int.int_arith_tac,
        ]),
      ])),
    ]),
  )
}

///|
fn prove_ctypes_layout() -> Unit raise {
  lemma(
    "ctypes_bitalignof_intsize_pos",
    "∀ sz : Ctypes_intsize, ctypes_bitalignof_intsize(sz) > int_of_num(0)",
    seq([
      @tactics.gen_tac,
      cases_on("(sz : Ctypes_intsize)", "ctypes_intsize"),
      rw([thm("ctypes_bitalignof_intsize")]),
      @int.int_arith_tac,
    ]),
  )
  let al = "ctypes_bitalignof(env, a1)"
  let s = "ctypes_bitalignof_intsize(a1)"
  let p = "(pos : Int)"
  let zero = "int_of_num(0)"
  lemma(
    "ctypes_next_field_incr",
    "∀ env : Ctypes_composite_env, ∀ pos : Int, ∀ m : Ctypes_member, pos <= ctypes_next_field(env, pos, m)",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.thenl(cases_on("(m : Ctypes_member)", "ctypes_member"), @list.List([
        seq([
          rw([thm("ctypes_next_field")]),
          have("\{al} > \{zero}", seq([
            rw([thm("ctypes_bitalignof")]),
            @tactics.mp_tac(specialize(thm("ctypes_alignof_pos"), ["(env : Ctypes_composite_env)", "(a1 : Ctypes_type)"])),
            @int.int_arith_tac,
          ])),
          have("\{p} <= align(pos, \{al})", seq([@tactics.match_mp_tac(thm("align_le")), asm_rw([])])),
          @tactics.mp_tac(specialize(thm("ctypes_sizeof_pos"), ["(env : Ctypes_composite_env)", "(a1 : Ctypes_type)"])),
          rw([thm("ctypes_bitsizeof")]),
          @tactics.repeat_tac(@tactics.first_x_assum(th => @tactics.mp_tac(th))),
          @int.int_arith_tac,
        ]),
        seq([
          rw([thm("ctypes_next_field")]),
          have("\{s} > \{zero}", @tactics.match_accept_tac(thm("ctypes_bitalignof_intsize_pos"))),
          @tactics.thenl(@class.cond_cases_tac, @list.List([
            seq([@tactics.match_mp_tac(thm("align_le")), asm_rw([])]),
            seq([
              @tactics.mp_tac(specialize(thm("floor_interval"), [p, s])),
              @class.cond_cases_tac,
              @tactics.repeat_tac(@tactics.first_x_assum(th => @tactics.mp_tac(th))),
              @int.int_arith_tac,
            ]),
          ])),
        ]),
      ])),
    ]),
  )
  lemma(
    "ctypes_alignof_composite_two_p",
    "∀ env : Ctypes_composite_env, ∀ m : Ctypes_members, ∃ n : Num, ctypes_alignof_composite(env, m) == two_power_nat(n)",
    seq([
      @tactics.gen_tac,
      @tactics.thenl(@lists.list_induct_tac, @list.List([
        seq([@tactics.exists_tac(tm("0")), rw([thm("ctypes_alignof_composite"), thm("two_power_nat_O")])]),
        seq([
          strip(),
          rw([thm("ctypes_alignof_composite"), thm("Zmax_spec")]),
          @class.cond_cases_tac,
          @tactics.try_tac(@class.cond_cases_tac),
          meson([thm("ctypes_alignof_two_p")]),
        ]),
      ])),
    ]),
  )
  lemma(
    "ctypes_alignof_composite_pos",
    "∀ env : Ctypes_composite_env, ∀ m : Ctypes_members, ∀ a : Ctypes_attr, ctypes_align_attr(a, ctypes_alignof_composite(env, m)) > int_of_num(0)",
    meson([thm("ctypes_align_attr_two_p"), thm("ctypes_alignof_composite_two_p"), thm("two_power_nat_pos")]),
  )
  lemma(
    "ctypes_bitsizeof_struct_incr",
    "∀ env : Ctypes_composite_env, ∀ m : Ctypes_members, ∀ cur : Int, cur <= ctypes_bitsizeof_struct(env, cur, m)",
    seq([
      @tactics.gen_tac,
      @tactics.thenl(@lists.list_induct_tac, @list.List([
        seq([rw([thm("ctypes_bitsizeof_struct")]), @int.int_arith_tac]),
        seq([
          @tactics.gen_tac,
          rw([thm("ctypes_bitsizeof_struct")]),
          @tactics.match_mp_tac(@int.thm("INT_LE_TRANS")),
          @tactics.exists_tac(tm("ctypes_next_field((env : Ctypes_composite_env), (cur : Int), (h : Ctypes_member))")),
          asm_rw([thm("ctypes_next_field_incr")]),
        ]),
      ])),
    ]),
  )
  lemma(
    "ctypes_sizeof_union_pos",
    "∀ env : Ctypes_composite_env, ∀ m : Ctypes_members, int_of_num(0) <= ctypes_sizeof_union(env, m)",
    seq([
      @tactics.gen_tac,
      @lists.list_induct_tac,
      asm_rw([thm("ctypes_sizeof_union"), @int.thm("INT_LE_MAX")]),
      @int.int_arith_tac,
    ]),
  )
}

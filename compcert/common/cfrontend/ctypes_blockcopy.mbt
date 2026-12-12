// Ctypes.v, legal alignments for block copies. See ctypes.mbt for the license.

///|
fn prove_ctypes_blockcopy() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let dim_align = ["archi_align_int64", "archi_align_float64", "archi_ptr64"].map(thm)
  let legal = (a : String) => [1, 2, 4, 8].map(n => "\{a} == int_of_num(\{n})").join(" || ")
  let pow = "two_power_nat((n : Num))"
  let cap = "min(int_of_num(8), \{pow})"
  let nat = @int.asm_arith_tac
  let calc = seq([@tactics.conv_tac(@calc_num.num_reduce_conv), @tactics.conv_tac(@int.int_reduce_conv), rw([])])
  let div = @int.thm("int_divides")
  let iex = (w : String) => seq([rw([div]), @tactics.exists_tac(tm(w)), rw([@int.thm("INT_MUL_RID"), @int.thm("INT_MUL_RZERO")])])
  let power_cap = "ctypes_blockcopy_power_alignment"
  lemma(power_cap,
    "∀ n : Num, (\{legal(cap)}) && divides(\{cap}, \{pow})",
    seq([
      gens, @tactics.thenl(@tactics.disj_cases_tac(@bool.spec(tm("3 <= (n : Num)"), @class.thm("EXCLUDED_MIDDLE"))), @list.List([
        seq([
          have("int_of_num(8) <= \{pow}", seq([
            have("two_p(int_of_num(3)) <= two_p(int_of_num((n : Num)))", seq([
              @tactics.match_mp_tac(thm("two_p_monotone")),
              asm_rw([@int.thm("INT_POS"), @int.thm("INT_OF_NUM_LE")]),
            ])),
            @tactics.first_assum(h => {
              guard @kernel.concl(h) == tm("two_p(int_of_num(3)) <= two_p(int_of_num((n : Num)))") else { raise Failure("expected the power comparison") }
              @tactics.mp_tac(@simp.rewrite_rule(@list.List([@equal.gsym(thm("two_power_nat_two_p")), thm("two_power_nat")]))(h))
            }),
            rw([thm("two_power_nat")]), calc,
          ])),
          asm_rw([@int.thm("INT_MIN")]),
          rw([div]), @tactics.exists_tac(tm("two_power_nat((n : Num) - 3)")),
          have("3 + ((n : Num) - 3) == n", nat),
          @tactics.first_assum(sum => {
            let expected = tm("3 + ((n : Num) - 3) == n")
            guard @kernel.concl(sum) == expected else { raise Failure("expected the exponent split") }
            let equation = specialize(@int.thm("INT_POW_ADD"), ["int_of_num(2)", "3", "(n : Num) - 3"])
            @tactics.mp_tac(@simp.rewrite_rule(@list.List([sum, @int.thm("INT_OF_NUM_POW")]))(equation))
          }),
          rw([thm("two_power_nat")]), calc,
        ]),
        seq([
          have("(n : Num) == 0 || n == 1 || n == 2", nat),
          @tactics.first_x_assum(h => {
            guard @kernel.concl(h) == tm("(n : Num) == 0 || n == 1 || n == 2") else { raise Failure("expected small exponent cases") }
            @tactics.strip_assume_tac(h)
          }),
          asm_rw([thm("two_power_nat"), @int.thm("INT_MIN")]), calc,
          iex("int_of_num(1)"),
        ]),
      ])),
    ]))
  let composite = "ctypes_blockcopy_composite_alignment"
  let cmp = "(co : Ctypes_composite)"
  let alignment = "ctypes_co_alignof(\{cmp})"
  let min = "min(int_of_num(8), \{alignment})"
  lemma(composite,
    "∀ co : Ctypes_composite, (\{legal(min)}) && divides(\{min}, \{alignment})",
    seq([
      gens, @tactics.mp_tac(specialize(thm("ctypes_co_alignof_two_p"), [cmp])),
      @tactics.disch_then(h => @tactics.choose_then(e => {
        let (_, r) = @kernel.dest_eq(@kernel.concl(e))
        let rule = @bool.spec(@kernel.rand(r), thm(power_cap))
        seq([rw([e]), @tactics.accept_tac(rule)])
      })(h)),
    ]))
  let valid_copy = "ctypes_alignof_blockcopy_1248"
  let sizeof_copy = "ctypes_sizeof_alignof_blockcopy_compat"
  let ce = "(env : Ctypes_composite_env)"
  let al = "ctypes_alignof_blockcopy(\{ce}, t)"
  let size = "ctypes_sizeof(\{ce}, t)"
  let divides_trans = @tactics.prove(tm("∀ a : Int, ∀ b : Int, ∀ c : Int, divides(a, b) && divides(b, c) → divides(a, c)"), seq([
    gens, rw([div]), strip(),
    @tactics.exists_tac(tm("(x : Int) * (x' : Int)")),
    asm_rw([@int.thm("INT_MUL_ASSOC")]),
  ]))
  let divides_mul = @tactics.prove(tm("∀ a : Int, ∀ b : Int, ∀ c : Int, divides(a, b) → divides(a, b * c)"), seq([
    gens, rw([div]), strip(),
    @tactics.exists_tac(tm("(x : Int) * (c : Int)")),
    asm_rw([@int.thm("INT_MUL_ASSOC")]),
  ]))
  let induct = specialize(thm("ctypes_type_induct"), [
    "(P : (Ctypes_type) -> Bool)", "(ts : List[Ctypes_type]) => T",
  ])
  let induct = @bool.gen_all(@simp.rewrite_rule(@list.List([]))(induct))
  let reduce = @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv))
  let opt = @ind_types.cases("option")
  let cases = @bool.ispec(tm("ptree_get((a0 : Positive), \{ce})"), opt)
  for compatibility in [false, true] {
    let reductions = [thm("ctypes_alignof_blockcopy"), thm("ctypes_sizeof")] + dim_align
    let basic = if compatibility { iex("int_of_num(1)") } else { rw([]) }
    let base = seq([gens, strip(), rw(reductions), basic])
    let by_case = (term : String, name : String) => seq([
      gens, cases_on(term, name), rw(reductions), reduce, rw([]), basic,
    ])
    let array = seq([
      gens, strip(), rw(reductions),
      if compatibility { seq([@tactics.match_mp_tac(divides_mul), asm_rw([])]) } else { asm_rw([]) },
    ])
    let use_co = @tactics.first_assum(h => {
      let (_, rhs) = @kernel.dest_eq(@kernel.concl(h))
      guard rhs is Comb(Const("SOME", _), co) else { raise Failure("expected the composite") }
      let co_rule = @bool.spec(co, thm(composite))
      if compatibility {
        seq([
          @tactics.match_mp_tac(divides_trans),
          @tactics.exists_tac(@kernel.mk_comb(tm("ctypes_co_alignof"), co)),
          rw([@bool.conjunct2(co_rule), thm("ctypes_co_sizeof_alignof")]),
        ])
      } else { @tactics.accept_tac(@bool.conjunct1(co_rule)) }
    })
    let co_case = seq([
      gens, rw(reductions),
      @tactics.thenl(@tactics.strip_assume_tac(cases), @list.List([
        seq([asm_rw([]), reduce, rw([]), if compatibility { iex("int_of_num(0)") } else { rw([]) }]),
        seq([asm_rw([]), reduce, use_co]),
      ])),
    ])
    lemma(if compatibility { sizeof_copy } else { valid_copy },
      "∀ env : Ctypes_composite_env, ∀ t : Ctypes_type, " +
        (if compatibility { "divides(\{al}, \{size})" } else { legal(al) }),
      seq([
        @tactics.gen_tac,
        @tactics.thenl(seq([@tactics.match_mp_tac(induct), @tactics.repeat_tac(@tactics.conj_tac)]),
          @list.List([base, by_case("(a0 : Ctypes_intsize)", "ctypes_intsize"), base,
            by_case("(a0 : Ctypes_floatsize)", "ctypes_floatsize"), base, array, base, co_case, co_case])),
      ]))
  }
}

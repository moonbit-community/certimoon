// CompCert's backend/Unusedglobproof.v (v3.18), initial memory. The
// permissions on corresponding definitions agree. A successful
// loadbytes exposes its getN contents through the HOL range test.

///|
fn prove_unusedglob_init_bytes() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let asm_rw = (facts : Array[@kernel.Thm]) => @simp.asm_rewrite_tac(@list.List(facts))
  let rewrite = (rules : Array[@kernel.Thm], fact : @kernel.Thm) => @simp.rewrite_rule(@list.List(rules))(fact)
  let list_rules = thm("list_forall2_rules")
  let ge = unusedglob_ge
  let tge = unusedglob_tge
  let init = "unusedglob_init_meminj(p, tp)"
  let pair = "(a : Memval) => (b : Memval) => memval_inject(\{init}, a, b)"
  let bytes = (i : String) => "list_forall2(\{pair}, genv_bytes_of_init_data(\{ge}, \{i}), genv_bytes_of_init_data(\{tge}, \{i}))"
  let z = unusedglob_zero
  let init_bytes = thm("genv_bytes_of_init_data")
  let mem = @lists.thm("MEM")
  let ref_init = thm("unusedglob_ref_init")
  let rules = [init_bytes, thm("archi_ptr64"), thm("inj_bytes_inject"), thm("repeat_Undef_inject_self")]
  let distinct = @ind_types.distinctness("option")
  let positive = "(id : Positive)"
  let prog = unusedglob_program
  let p = tm("(p : \{prog})")
  let tp = tm("(tp : \{prog})")
  let used = tm("(used : \{unusedglob_set})")
  let apply = unusedglob_apply
  let replicate_byte = @tactics.prove(
    tm("∀ f : \{unusedglob_inj}, ∀ n : Num, list_forall2((a : Memval) => (b : Memval) => memval_inject(f, a, b), REPLICATE(n, Byte(integers_zero)), REPLICATE(n, Byte(integers_zero)))"),
    seq([
      @tactics.gen_tac, @tactics.thenl(@nums.induct_tac, @list.List([
        rw([@lists.thm("REPLICATE"), @bool.conjunct1(list_rules)]),
        seq([
          rw([@lists.thm("REPLICATE")]),
          @tactics.first_assum(ih => {
            let f = tm("(f : \{unusedglob_inj})")
            let byte = tm("Byte(integers_zero)")
            let (_, args) = @basics.strip_comb(@kernel.concl(ih))
            let a = args.to_array()
            let rule = @bool.ispecl(@list.List([a[0], byte, a[1], byte, a[2]]), @bool.conjunct2(list_rules))
            let rule = @simp.rewrite_rule(@list.List([]))(rule)
            let byte_inj = @bool.specl(@list.List([f, tm("(integers_zero : Word[8])")]),
              @bool.conjunct1(thm("memval_inject_rules")))
            @tactics.accept_tac(@bool.mp(rule, @bool.conj(byte_inj, ih)))
          }),
        ]),
      ])),
    ]),
  )
  lemma(
    "unusedglob_bytes_of_init_addrof_inject",
    unusedglob_soundness + "(∀ id : Positive, ∀ ofs : Word[64], unusedglob_kept(used, id) → \{bytes("Init_addrof(id, ofs)")})",
    seq([
      gens, @tactics.disch_then(valid => @tactics.disch_then(transf => {
        let globals = @bool.specl(@list.List([p, tp, used]), thm("unusedglob_init_meminj_preserves_globals"))
        let safe = @bool.mp(@bool.mp(globals, valid), transf)
        let fields = @bool.conjuncts_rule(rewrite([thm("unusedglob_meminj_preserves_globals")], safe)).to_array()
        let targets = rewrite([thm("unusedglob_symbols_inject_2")], fields[1])
        let sources = rewrite([thm("unusedglob_symbols_inject_3")], fields[2])
        seq([
          gens, @tactics.disch_then(kept => {
            let b = tm("(b : Positive)")
            let tb = tm("(tb : Positive)")
            @tactics.disj_cases_then2(
              absent => @tactics.disj_cases_then2(
                missing => rw([absent, missing] + rules),
                @tactics.x_choose_then(tb)(found => {
                  let exists = @drule.match_mp(sources)(found)
                  @tactics.x_choose_then(b)(old => {
                    let falsehood = rewrite([absent, distinct, @equal.gsym(distinct)], @bool.conjunct1(old))
                    @tactics.contr_tac(falsehood)
                  })(exists)
                }),
              )(@bool.ispec(tm("genv_find_symbol(\{tge}, \{positive})"), @ind_types.cases("option"))),
              @tactics.x_choose_then(b)(found => {
                let exists = @bool.mp(@bool.mp(@bool.specl(@list.List([tm(positive), b]), targets), kept), found)
                @tactics.x_choose_then(tb)(target => {
                  let (lookup, mapping) = @bool.conj_pair(target)
                  seq([
                    rw([found, lookup] + rules),
                    @tactics.match_mp_tac(thm("inj_value_inject")),
                    rw([thm("val_inject_ptr_l")]), @tactics.exists_tac(tb), @tactics.exists_tac(tm(z)),
                    rw([mapping, @equal.gsym(thm("integers_zero")), thm("integers_add_zero")]),
                  ])
                })(exists)
              }),
            )(@bool.ispec(tm("genv_find_symbol(\{ge}, \{positive})"), @ind_types.cases("option")))
          }),
        ])
      })),
    ]),
  )
  lemma(
    "unusedglob_bytes_of_init_inject",
    unusedglob_soundness + "(∀ il : List[Init_data], (∀ id : Positive, unusedglob_ref_init(il, id) → unusedglob_kept(used, id)) → list_forall2(\{pair}, genv_bytes_of_init_data_list(\{ge}, il), genv_bytes_of_init_data_list(\{tge}, il)))",
    seq([
      gens, @tactics.disch_then(valid => @tactics.disch_then(transf => {
        let address = apply(@bool.specl(@list.List([p, tp, used]), thm("unusedglob_bytes_of_init_addrof_inject")), [valid, transf])
        let cons_append = @bool.ispec(tm(pair), thm("list_forall2_app"))
        let reduce_list = thm("genv_bytes_of_init_data_list")
        seq([
          @tactics.thenl(@lists.list_induct_tac, @list.List([
            rw([reduce_list, @bool.conjunct1(list_rules)]),
            @tactics.disch_then(kept => {
              let prove_ref = (known : @kernel.Thm, id : @kernel.Term, offset : @kernel.Term, in_list : @tactics.Tactic) => seq([
                @tactics.match_mp_tac(@bool.spec(id, known)), rw([ref_init]), @tactics.exists_tac(offset),
                rw([mem]), in_list,
              ])
              let relevant = @tactics.struct_cases_then(shape => seq([
                @tactics.subst1_tac(shape),
                @tactics.first(@list.List([
                  (g : @tactics.Goal) => {
                    let (_, args) = @basics.strip_comb(g.1)
                    let data = @kernel.rand(args.to_array()[1])
                    if !tailcall_head("Init_addrof", data) { raise Failure("expected Init_addrof") }
                    let id = @kernel.rand(@kernel.rator(data))
                    let offset = @kernel.rand(data)
                    seq([@tactics.match_mp_tac(address), prove_ref(rewrite([shape], kept), id, offset, rw([]))])(g)
                  },
                  seq([
                    rw([init_bytes, thm("archi_ptr64")]),
                    @tactics.first(@list.List([
                      @tactics.match_accept_tac(thm("inj_bytes_inject")),
                      @tactics.match_accept_tac(replicate_byte),
                    ])),
                  ]),
                ])),
              ]))(@bool.ispec(tm("(h : Init_data)"), @ind_types.cases("init_data")))
              let induction = @tactics.first_assum(ih => seq([
                @tactics.match_mp_tac(ih), @tactics.gen_tac,
                @tactics.disch_then(reference => {
                  let refs = rewrite([ref_init], reference)
                  @tactics.choose_then(member_tail => {
                    let data = @kernel.rand(@kernel.rator(@kernel.concl(member_tail)))
                    let id = @kernel.rand(@kernel.rator(data))
                    let offset = @kernel.rand(data)
                    prove_ref(kept, id, offset, rw([member_tail]))
                  })(refs)
                }),
              ]))
              seq([
                rw([reduce_list]),
                @tactics.thenl(@tactics.subgoal_then(tm(bytes("(h : Init_data)")), first =>
                  {
                    let cons = @drule.match_mp(cons_append)(first)
                    seq([@tactics.match_mp_tac(cons), induction])
                  },
                ), @list.List([relevant])),
              ])
            }),
          ])),
        ])
      })),
    ]),
  )
  let data = "(Memval, Ptree_tree[Memval])"
  let getn = thm("mem_getN")
  let pairwise = thm("list_forall2_cons_l")
  let list_inj = @ind_types.injectivity("list")
  let suc = @equal.gsym(@int.thm("INT_OF_NUM_SUC"))
  let arith = (s : String) => @tactics.prove(tm(s), @int.arith_tac)
  let impossible = arith("∀ p : Int, ∀ i : Int, p <= i → i < p + \{z} → F")
  let finish = arith("∀ p : Int, ∀ i : Int, ∀ n : Num, !(i == p) → p <= i → i < p + (int_of_num(n) + int_of_num(1)) → p + int_of_num(1) <= i && i < (p + int_of_num(1)) + int_of_num(n)")
  lemma(
    "unusedglob_mem_getN_forall2",
    "∀ p_rel : (Memval, Memval) -> Bool, ∀ c1 : \{data}, ∀ c2 : \{data}, ∀ i : Int, ∀ n : Num, ∀ p : Int, list_forall2(p_rel, mem_getN(n, p, c1), mem_getN(n, p, c2)) → p <= i → i < p + int_of_num(n) → p_rel(zmap_get(i, c1), zmap_get(i, c2))",
    seq([
      @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac, @tactics.gen_tac,
      @tactics.thenl(@nums.induct_tac, @list.List([
        meson([impossible]),
        seq([
          rw([getn, pairwise, list_inj, suc]), gens,
          @tactics.disch_then(@tactics.strip_assume_tac), subst_vars(),
          @tactics.thenl(@class.asm_cases_tac(tm("(i : Int) == p")), @list.List([
            asm_rw([]),
            seq([
              strip, @tactics.first_assum(ih => {
                let step = @bool.spec(tm("(p : Int) + int_of_num(1)"), ih)
                tailcall_apply_facts(step, 1, result => seq([
                  @tactics.mp_tac(result), meson([finish]),
                ]))
              }),
            ]),
          ])),
        ]),
      ])),
    ]),
  )
}

///|
fn prove_unusedglob_memory_injection() -> Unit raise {
  let tm = @common.tm
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let meson = (facts : Array[@kernel.Thm]) => @meson.asm_meson_tac(@list.List(facts))
  let rw_rule = (facts : Array[@kernel.Thm], h : @kernel.Thm) => @simp.rewrite_rule(@list.List(facts))(h)
  let apply = unusedglob_apply
  let strong = thm("unusedglob_init_meminj_invert_strong")
  let simple = thm("unusedglob_init_meminj_invert")
  let characterized = thm("genv_init_mem_characterization_gen")
  let initialized = thm("genv_globals_initialized")
  let perms = thm("mem_range_perm")
  let perm_cur = thm("mem_perm_cur")
  let perm_implies = thm("mem_perm_implies")
  let load = thm("mem_loadbytes")
  let option_inj = @ind_types.injectivity("option")
  let z = unusedglob_zero
  let gd = unusedglob_gd
  let prog = unusedglob_program
  let context = unusedglob_soundness
  let injection = "unusedglob_init_meminj(p, tp)"
  let variable_type = "Globvar[Unit]"
  let contents = "(a : Memval) => (b : Memval) => memval_inject(\{injection}, a, b)"
  let mem_context = "∀ m : Mem, ∀ tm : Mem, genv_init_mem(p) == SOME(m) → genv_init_mem(tp) == SOME(tm) → "
  let p = tm("(p : \{prog})")
  let tp = tm("(tp : \{prog})")
  let used = tm("(used : \{unusedglob_set})")
  let definition_type = tm("(gd : \{gd})")
  let gv = tm("(v : \{variable_type})")
  let zero = tm(z)
  let arith = (s : String) => @tactics.prove(tm(s), @int.arith_tac)
  let add_zero = arith("∀ x : Int, x + \{z} == x")
  let zero_add = arith("∀ x : Int, \{z} + x == x")
  let ge_zero = arith("\{z} >= \{z}")
  let zero_divides = @int.integer_rule(tm("∀ n : Int, divides(n, \{z})"))
  let under_context = (h : @kernel.Thm, valid : @kernel.Thm, transf : @kernel.Thm) =>
    apply(@bool.specl(@list.List([p, tp, used]), h), [valid, transf])
  let at_initial_mem = (run : (@kernel.Thm, @kernel.Thm, @kernel.Thm, @kernel.Thm) -> @tactics.Tactic raise) =>
    seq([
      gens, @tactics.disch_then(valid => @tactics.disch_then(transf => seq([
        gens, @tactics.disch_then(source => @tactics.disch_then(target => run(valid, transf, source, target))),
      ]))),
    ])
  let with_symbols = (whose : String, h : @kernel.Thm, next : (@kernel.Thm, @kernel.Thm, @kernel.Thm, @kernel.Term) -> @tactics.Tactic raise) => {
    let (zero, exists) = @bool.conj_pair(@drule.match_mp(simple)(h))
    let id = tm("(\{whose} : Positive)")
    @tactics.x_choose_then(id)(pair => {
      let (left, right) = @bool.conj_pair(pair)
      next(zero, left, right, id)
    })(exists)
  }
  let with_blocks = (strong : @kernel.Thm, source : @kernel.Thm, target : @kernel.Thm, mapping : @kernel.Thm,
    run : (@kernel.Thm, @kernel.Thm, @kernel.Thm, @kernel.Thm) -> @tactics.Tactic raise) => {
    let (offset, names) = @bool.conj_pair(@drule.match_mp(strong)(mapping))
    @tactics.choose_then(body =>
      @tactics.x_choose_then(definition_type)(related => {
        let facts = @bool.conjuncts_rule(related).to_array()
        let source_init = rw_rule([initialized], @drule.match_mp(characterized)(source))
        let target_init = rw_rule([initialized], @drule.match_mp(characterized)(target))
        run(offset, @drule.match_mp(source_init)(facts[2]), @drule.match_mp(target_init)(facts[3]), facts[4])
      })(body)
    )(names)
  }
  let cases_definition = (on_fun : @tactics.ThmTactic, on_var : @tactics.ThmTactic) =>
    @tactics.disj_cases_then2(
      @tactics.choose_then(on_fun), @tactics.x_choose_then(gv)(on_var),
    )(@bool.ispec(definition_type, @ind_types.cases("globdef")))
  let permission = "∀ b1 : Positive, ∀ b2 : Positive, ∀ ofs : Int, ∀ k : Perm_kind, ∀ prm : Permission, \{injection}(b1) == SOME((b2, \{z})) → (mem_perm(m, b1, ofs, k, prm) == mem_perm(tm, b2, ofs, k, prm))"
  lemma(
    "unusedglob_init_mem_perm",
    context + "(\{mem_context}(\{permission}))",
    at_initial_mem((valid, transf, source, target) => {
      let strong = under_context(strong, valid, transf)
      seq([
        gens, @tactics.disch_then(mapping => with_blocks(strong, source, target, mapping, (_, left, right, _) => {
          let compare = (shape : @kernel.Thm) =>
            meson([rw_rule([shape, perms], left), rw_rule([shape, perms], right), perm_cur, perm_implies])
          cases_definition(compare, compare)
        })),
      ])
    }),
  )
  let permission = thm("unusedglob_init_mem_perm")
  let var_perm = thm("genv_perm_globvar")
  let perm_cases = thm("perm_order_cases")
  let vol = tm("gvar_volatile((v : \{variable_type}))")
  let nonvolatile = @tactics.prove(
    tm("∀ v : \{variable_type}, perm_order(genv_perm_globvar(v), Readable) → !gvar_volatile(v)"),
    seq([
      gens, @class.asm_cases_tac(vol),
      @simp.asm_rewrite_tac(@list.List([var_perm])),
      rw([perm_cases]), meson([@ind_types.distinctness("permission")]),
    ]),
  )
  let size = "init_data_list_size(gvar_init((v : \{variable_type})))"
  let data = "(Memval, Ptree_tree[Memval])"
  let read_contents = (h : @kernel.Thm) => {
    let permit = @drule.match_mp(thm("mem_loadbytes_range_perm"))(h)
    rw_rule([load, permit, option_inj], h)
  }
  lemma(
    "unusedglob_init_mem_inj_1",
    context + "(\{mem_context}mem_mem_inj(\{injection}, m, tm))",
    at_initial_mem((valid, transf, source, target) => {
      let safe = under_context(strong, valid, transf)
      let permission = apply(under_context(permission, valid, transf), [source, target])
      let bytes = under_context(thm("unusedglob_bytes_of_init_inject"), valid, transf)
      let offset = (h : @kernel.Thm) => @bool.conjunct1(@drule.match_mp(simple)(h))
      let translate = seq([
        gens, @tactics.disch_then(mapped => {
          let zero = offset(mapped)
          let available = @drule.match_mp(permission)(rw_rule([zero], mapped)) catch {
            e => raise Failure("initial permission transfer: " + e.to_string())
          }
          rw([zero, add_zero, available])
        }),
      ])
      let aligned = seq([gens, @tactics.disch_then(h => rw([offset(h), zero_divides]))])
      let cells = seq([
        gens, @tactics.disch_then(mapping => @tactics.disch_then(readable =>
          with_blocks(safe, source, target, mapping, (offset, left, right, kept) => {
            cases_definition(
              shape => {
                let range = @bool.conjunct2(rw_rule([shape], left))
                let perm = @drule.match_mp(range)(readable)
                let bad = rw_rule([@ind_types.distinctness("permission")], @bool.conjunct2(perm))
                @tactics.contr_tac(bad)
              },
              shape => {
                let left = @bool.conjuncts_rule(rw_rule([shape], left)).to_array()
                let right = @bool.conjuncts_rule(rw_rule([shape], right)).to_array()
                let keep_vars = rw_rule([shape, thm("unusedglob_ref_def")], kept)
                let size_fact = @bool.spec(tm("gvar_init((v : \{variable_type}))"), thm("init_data_list_size_pos"))
                let length = @drule.match_mp(thm("Z2Nat_id"))(rw_rule([@int.thm("INT_GE")], size_fact)) catch {
                  e => raise Failure("initializer length: " + e.to_string())
                }
                let limits = @bool.conjuncts_rule(@drule.match_mp(left[1])(readable)).to_array()
                let no_vol = @drule.match_mp(nonvolatile)(limits[2]) catch { e => raise Failure("nonvolatile initializer: " + e.to_string()) }
                let load_src = read_contents(@bool.mp(left[3], no_vol))
                let load_dst = read_contents(@bool.mp(right[3], no_vol))
                let cs = tm("(pmap_get((b1 : Positive), mem_contents((m : Mem))) : \{data})")
                let ct = tm("(pmap_get((b2 : Positive), mem_contents((tm : Mem))) : \{data})")
                let count = tm("z_to_nat(\{size})")
                let theorem = @bool.ispecl(@list.List([tm(contents), cs, ct, tm("(ofs : Int)"), count, zero]), thm("unusedglob_mem_getN_forall2"))
                let point = rw_rule([zero_add, length, load_src, load_dst], theorem)
                let injected_bytes = @drule.match_mp(bytes)(keep_vars) catch { e => raise Failure("initializer bytes: " + e.to_string()) }
                let injected_cell = apply(point, [injected_bytes, limits[0], limits[1]]) catch {
                  e => raise Failure("initializer cell: " + e.to_string() + "\n" + @common.show(@kernel.concl(point)) + "\n" + @common.show(@kernel.concl(injected_bytes)))
                }
                seq([rw([offset, add_zero]), @tactics.accept_tac(injected_cell)])
              },
            )
          })
        )),
      ])
      seq([
        rw([thm("mem_mem_inj")]),
        @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([translate, aligned, cells])),
      ])
    }),
  )
  let inspect = (name : String, tactic : @tactics.Tactic) => {
    let checked : @tactics.Tactic = g => tactic(g) catch { e => raise Failure(name + ": " + e.to_string() + "\n" + @common.show(g.1)) }
    checked
  }
  let fresh = thm("genv_find_symbol_not_fresh")
  lemma(
    "unusedglob_init_mem_inj_2",
    context + "(\{mem_context}mem_inject(\{injection}, m, tm))",
    at_initial_mem((valid, transf, source, target) => {
      let mem_inj = apply(under_context(thm("unusedglob_init_mem_inj_1"), valid, transf), [source, target])
      let same_perm = apply(under_context(permission, valid, transf), [source, target])
      let zero_delta = (h : @kernel.Thm) => @bool.conjunct1(@drule.match_mp(simple)(h))
      let source_valid = @drule.match_mp(fresh)(source)
      let target_valid = @drule.match_mp(fresh)(target)
      let missing = seq([
        gens, @tactics.disch_then(invalid => {
          let entry = tm("unusedglob_init_meminj(p, tp, (b : Positive))")
          @tactics.disj_cases_then2(
            none => @tactics.accept_tac(none),
            @tactics.x_choose_then(tm("(pair : (Positive, Int))"))(mapped =>
              @tactics.choose_then(first => @tactics.choose_then(pair => {
                let lookup = rw_rule([pair], mapped)
                with_symbols("src_name", lookup, (_, left, _, _) => @tactics.contr_tac(
                  @bool.mp(@bool.not_elim(invalid), @drule.match_mp(source_valid)(left)),
                ))
              })(first))(@bool.ispec(tm("(pair : (Positive, Int))"), @pair.thm("PAIR_SURJECTIVE")))
            ),
          )(@bool.ispec(entry, @ind_types.cases("option")))
        }),
      ])
      let no_overlap = seq([
        rw([thm("mem_meminj_no_overlap")]), gens,
        @tactics.disch_then(neq => @tactics.disch_then(first => @tactics.disch_then(second =>
          with_symbols("name1", first, (_, fs1, ts1, id1) => with_symbols("name2", second, (_, fs2, ts2, id2) =>
            @tactics.thenl(@class.asm_cases_tac(@basics.mk_eq(id1, id2)), @list.List([
              @tactics.pop_assum(same => {
                let equal_blocks = rw_rule([option_inj],
                  @kernel.trans(@equal.sym(rw_rule([same], fs1)), fs2),
                )
                @tactics.contr_tac(@bool.mp(@bool.not_elim(neq), equal_blocks))
              }),
              @tactics.pop_assum(distinct => {
                let (_, first) = @kernel.dest_eq(@kernel.concl(ts1))
                let (_, second) = @kernel.dest_eq(@kernel.concl(ts2))
                let rule = @bool.ispecl(@list.List([tm(unusedglob_tge), id1, id2,
                  @kernel.rand(first), @kernel.rand(second)]), thm("genv_global_addresses_distinct"))
                let neq_target = @bool.mp(@bool.mp(@bool.mp(rule, distinct), ts1), ts2)
                rw([neq_target])
              }),
            ]))
          ))
        ))),
      ])
      let representable = seq([
        gens, @tactics.disch_then(h => rw([
          zero_delta(h), add_zero, ge_zero,
          @simp.rewrite_rule(@list.List([@words.thm("DIMINDEX_64")]))(
            @bool.ispec(tm("(ofs : Word[64])"), thm("integers_unsigned_range_2")),
          ),
        ])),
      ])
      let reverse_perm = seq([
        gens, @tactics.disch_then(h => {
          let eq = zero_delta(h)
          let available = @drule.match_mp(same_perm)(rw_rule([eq], h))
          seq([
            rw([eq, add_zero]),
            @tactics.disch_then(target => {
              let (_, args) = @basics.strip_comb(@kernel.concl(target))
              let a = args.to_array()
              let equivalent = @bool.specl(@list.List([a[2], a[3], a[4]]), available)
              seq([@tactics.disj1_tac, @tactics.accept_tac(@kernel.eq_mp(@equal.sym(equivalent), target))])
            }),
          ])
        }),
      ])
      seq([
        rw([thm("mem_inject"), mem_inj]),
        @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
          inspect("unmapped initial blocks", missing),
          inspect("target block", seq([
            gens, @tactics.disch_then(h => with_symbols("target_name", h, (_, _, right, _) =>
              @tactics.accept_tac(@drule.match_mp(target_valid)(right)),
            )),
          ])),
          inspect("no overlap", no_overlap),
          inspect("representable", representable),
          inspect("reverse permission", reverse_perm),
          inspect("negative offsets", seq([gens, @tactics.disch_then(h => rw([zero_delta(h)]))])),
        ])),
      ])
    }),
  )
}

// CompCert's common/Builtins0.v. These lemmas carry the obligations of
// builtin_sem across the list-of-values interface of the standard calls.

///|
fn builtin_list_cases(xs : String, head : String, tail : String) -> @tactics.Tactic raise {
  @tactics.disj_cases_then2(eq => @tactics.subst_all_tac(eq),
    @tactics.x_choose_then(tm("(\{head} : Val)"))(@tactics.x_choose_then(tm("(\{tail} : List[Val])"))(eq => @tactics.subst_all_tac(eq))))(
      @bool.ispec(tm("(\{xs} : List[Val])"), @lists.thm("list_CASES")))
}

///|
fn prove_builtins_args() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let f = "∀ f : \{injection_type}, "
  let opt = thm("val_opt_inject")
  let none = @ind_types.distinctness("option")
  let some = @ind_types.injectivity("option")
  let nil = @ind_types.distinctness("list")
  let cons = @ind_types.injectivity("list")
  let res = lemma(
    "val_opt_inject_result",
    f + "∀ r : Option[Val], ∀ s : Option[Val], val_opt_inject(f, r, s) == (∀ v : Val, r == SOME(v) → (∃ w : Val, s == SOME(w) && val_inject(f, v, w)))",
    seq([gens, @tactics.struct_cases_tac(@bool.ispec(tm("(r : Option[Val])"), @ind_types.cases("option"))),
      @tactics.struct_cases_tac(@bool.ispec(tm("(s : Option[Val])"), @ind_types.cases("option"))), rw([opt, none, some]), meson([])]),
  )
  let cons_l = lemma(
    "builtin_inject_list_cons",
    f + "∀ a : Val, ∀ xs : List[Val], ∀ ys : List[Val], val_inject_list(f, CONS(a, xs), ys) == (∃ b : Val, ∃ tail : List[Val], ys == CONS(b, tail) && val_inject(f, a, b) && val_inject_list(f, xs, tail))",
    seq([gens, builtin_list_cases("ys", "h", "t"), rw([thm("val_inject_list_nil"), thm("val_inject_list_cons"), nil, cons]), meson([])]),
  )
  for count in 1..=3 {
    let args = ["a", "b", "c"][:count].to_owned()
    let results = args.map(name => name + "'")
    let xs = builtin_list(args)
    let ys = builtin_list(results)
    let forall = args.map(a => "∀ \{a} : Val, ").join("")
    let exists = results.map(a => "∃ \{a} : Val, ").join("")
    let inj = args.map(a => "val_inject(f, \{a}, \{a}')").join(" && ")
    let shape = lemma(
      "builtin_inject_args\{count}",
      f + forall + "∀ ys : List[Val], val_inject_list(f, \{xs}, ys) == (\{exists}ys == \{ys} && \{inj})",
      seq([rw([cons_l, thm("val_inject_list_nil")]), meson([])]),
    )
    if count == 3 { continue }
    let ty = if count == 1 { "(Val) -> Option[Val]" } else { "(Val, Val) -> Option[Val]" }
    let apply = "builtin_apply\{count}"
    let r1 = "op(" + args.join(", ") + ")"
    let r2 = "op(" + results.join(", ") + ")"
    let forall2 = results.map(a => "∀ \{a} : Val, ").join("")
    let success = lemma(
      apply + "_result",
      "∀ op : \{ty}, ∀ xs : List[Val], ∀ v : Val, (\{apply}(op, xs) == SOME(v)) == (" + args.map(a => "∃ \{a} : Val, ").join("") + "xs == \{xs} && \{r1} == SOME(v))",
      seq([gens, builtin_list_cases("xs", "h", "t"), rw([thm(apply), nil, none]),
        builtin_list_cases("t", "h2", "t2"), rw([nil, cons, none]),
        if count == 2 { builtin_list_cases("t2", "h3", "t3") } else { @tactics.all_tac },
        rw([nil, cons, none]), meson([])]),
    )
    let _ = lemma(
      apply + "_inject",
      f + "∀ op : \{ty}, (" + forall + forall2 + "\{inj} → val_opt_inject(f, \{r1}, \{r2})) → (∀ xs : List[Val], ∀ ys : List[Val], val_inject_list(f, xs, ys) → val_opt_inject(f, \{apply}(op, xs), \{apply}(op, ys)))",
      seq([rw([res, success]), gens, @tactics.disch_then(ops => seq([gens, @tactics.disch_tac, gens, @tactics.strip_tac,
        subst_vars(), @tactics.first_x_assum(h => {
          let matched = @simp.rewrite_rule(ths([shape]))(h)
          if !@basics.is_exists(@kernel.concl(matched)) { raise Failure("expected injected arguments") }
          @tactics.strip_assume_tac(matched)
        }),
        subst_vars(), meson([ops])]))]),
    )
    let _ = lemma(
      apply + "_type",
      "∀ op : \{ty}, ∀ t : Xtype, (" + forall + "∀ v : Val, \{r1} == SOME(v) → val_has_rettype(v, t)) → (∀ xs : List[Val], ∀ v : Val, \{apply}(op, xs) == SOME(v) → val_has_rettype(v, t))",
      seq([rw([success]), meson([])]),
    )
  }
}

///|
fn prove_builtins_sem() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let sem = thm("standard_builtin_sem")
  let none = @ind_types.distinctness("option")
  let some = @ind_types.injectivity("option")
  let nil = @ind_types.distinctness("list")
  let cons = @ind_types.injectivity("list")
  let vi = @ind_types.injectivity("val")
  let vd = @ind_types.distinctness("val")
  let opts = thm("val_opt_inject")
  let injs = ["undef", "int", "long", "float", "single", "ptr"].map(k => thm("val_inject_\{k}_l"))
  let cases = (x : String, ty : String, name : String) => @tactics.struct_cases_tac(@bool.ispec(tm("(\{x} : \{ty})"), @ind_types.cases(name)))
  let selected = "val_normalize(if i == integers_zero { b } else { a }, t)"
  let select = lemma(
    "builtin_select_result",
    "∀ t : Typ, ∀ args : List[Val], ∀ v : Val, (standard_builtin_sem(BI_select(t), args) == SOME(v)) == (∃ i : Word[32], ∃ a : Val, ∃ b : Val, args == CONS(Vint(i), CONS(a, CONS(b, NIL))) && v == \{selected})",
    seq([gens, builtin_list_cases("args", "h", "tail"), rw([sem, nil, none]),
      cases("h", "Val", "val"), rw([nil, cons, vi, vd, none]), builtin_list_cases("tail", "a0", "l1"),
      rw([nil, cons, none]), builtin_list_cases("l1", "b0", "l2"), rw([nil, cons, none]),
      builtin_list_cases("l2", "c0", "l3"), rw([nil, cons, none, some]), meson([])]),
  )
  let select_inj = lemma(
    "builtin_select_inject",
    "∀ t : Typ, ∀ f : \{injection_type}, ∀ xs : List[Val], ∀ ys : List[Val], val_inject_list(f, xs, ys) → val_opt_inject(f, standard_builtin_sem(BI_select(t), xs), standard_builtin_sem(BI_select(t), ys))",
    seq([rw([thm("val_opt_inject_result"), select]), strip(), subst_vars(),
      @tactics.first_x_assum(h => {
        let th = @simp.rewrite_rule(ths([thm("builtin_inject_args3"), thm("val_inject_int_l")]))(h)
        if !@basics.is_exists(@kernel.concl(th)) { raise Failure("expected three injected arguments") }
        @tactics.strip_assume_tac(th)
      }), subst_vars(), @class.cond_cases_tac,
      asm_rw([cons, vi]), meson([thm("normalize_inject")])]),
  )
  let opt_long = @tactics.prove(tm("∀ f : \{injection_type}, ∀ r : Option[Word[64]], val_opt_inject(f, option_map(Vlong, r), option_map(Vlong, r))"),
    seq([gens, cases("r", "Option[Word[64]]", "option"), rw([thm("option_map"), opts] + injs)]))
  let long_type = @tactics.prove(tm("∀ r : Option[Word[64]], ∀ v : Val, option_map(Vlong, r) == SOME(v) → val_has_rettype(v, Xlong)"),
    seq([gens, cases("r", "Option[Word[64]]", "option"), rw([thm("option_map"), none, some]), strip(), subst_vars(), rw([thm("val_has_rettype")])]))
  let bswap16 = prove_builtin_bswap_type()
  let signature = [thm("standard_builtin_sig"), thm("sig_res")]
  // Value operators are shared with Values.v. The two pointer-aware
  // arithmetic cases use its addition and subtraction injection theorems.
  let operators = [
    (3, "select"), (1, "absf"), (1, "absfs"), (1, ""), (1, "negl"), (2, "addl"), (2, "subl"), (2, "mull'"),
    (1, ""), (1, ""), (1, ""), (0, ""), (2, "mullhu"), (2, "mullhs"), (2, "divls"), (2, "divlu"), (2, "modls"), (2, "modlu"),
    (2, "shll"), (2, "shrlu"), (2, "shrl"), (1, "longoffloat"), (1, "longuoffloat"), (1, ""), (1, ""), (1, ""), (1, ""),
  ]
  let branches : Array[@tactics.Tactic] = []
  let types : Array[@tactics.Tactic] = []
  for entry in operators {
    let (arity, op) = entry
    if arity == 0 {
      branches.push(rw([sem, opts]))
      types.push(rw([sem, none]))
    } else if arity == 3 {
      branches.push(@tactics.match_accept_tac(select_inj))
      types.push(seq([rw([select] + signature), strip(), subst_vars(), meson([thm("has_inj_type"), thm("normalize_type")])]))
    } else {
      let rules = if op == "" { [] } else { [thm("val_" + op)] }
      let scalar = if op == "addl" || op == "subl" {
        seq([rw([opts]), meson([thm(op + "_inject")])])
      } else {
        seq([gens, cases("a", "Val", "val"), if arity == 2 { cases("b", "Val", "val") } else { @tactics.all_tac },
          rw(injs), strip(), subst_vars(), rw([opt_long] + rules), @tactics.repeat_tac(@class.cond_cases_tac), asm_rw([opt_long, opts] + injs)])
      }
      branches.push(seq([@tactics.gen_tac, rw([sem]), @tactics.match_mp_tac(thm("builtin_apply\{arity}_inject")), scalar]))
      types.push(seq([rw([sem] + signature), @tactics.match_mp_tac(thm("builtin_apply\{arity}_type")), gens,
        cases("a", "Val", "val"), if arity == 2 { cases("b", "Val", "val") } else { @tactics.all_tac },
        rw([thm("archi_ptr64")] + rules + [none, some]), @tactics.repeat_tac(@class.cond_cases_tac),
        rw([none, some]), strip(), subst_vars(),
        if op == "longoffloat" || op == "longuoffloat" {
          meson([long_type])
        } else {
          seq([rw([thm("val_has_rettype"), thm("archi_ptr64")]), meson([bswap16])])
        }]))
    }
  }
  let standard = lemma(
    "standard_builtin_sem_inject",
    "∀ b : Standard_builtin, ∀ f : \{injection_type}, ∀ xs : List[Val], ∀ ys : List[Val], val_inject_list(f, xs, ys) → val_opt_inject(f, standard_builtin_sem(b, xs), standard_builtin_sem(b, ys))",
    seq([@tactics.gen_tac, @tactics.thenl(cases("b", "Standard_builtin", "standard_builtin"), @list.List(branches))]),
  )
  let full = lemma(
    "builtin_function_sem_inject",
    "∀ b : Builtin_function, ∀ xs : List[Val], ∀ v : Val, ∀ f : \{injection_type}, ∀ ys : List[Val], builtin_function_sem(b, xs) == SOME(v) → val_inject_list(f, xs, ys) → (∃ w : Val, builtin_function_sem(b, ys) == SOME(w) && val_inject(f, v, w))",
    seq([@tactics.gen_tac, cases("b", "Builtin_function", "builtin_function"), rw([thm("builtin_function_sem")]),
      meson([@simp.rewrite_rule(ths([thm("val_opt_inject_result")]))(standard)])]),
  )
  let _ = lemma(
    "builtin_function_sem_lessdef",
    "∀ b : Builtin_function, ∀ xs : List[Val], ∀ v : Val, ∀ ys : List[Val], builtin_function_sem(b, xs) == SOME(v) → val_lessdef_list(xs, ys) → (∃ w : Val, builtin_function_sem(b, ys) == SOME(w) && val_lessdef(v, w))",
    seq([rw([thm("val_inject_list_lessdef"), thm("val_inject_lessdef")]), meson([full])]),
  )
  let wt = lemma(
    "standard_builtin_sem_type",
    "∀ b : Standard_builtin, ∀ xs : List[Val], ∀ v : Val, standard_builtin_sem(b, xs) == SOME(v) → val_has_rettype(v, sig_res(standard_builtin_sig(b)))",
    seq([@tactics.gen_tac, @tactics.thenl(cases("b", "Standard_builtin", "standard_builtin"), @list.List(types))]),
  )
  let builtin_type = lemma(
    "builtin_function_sem_type",
    "∀ b : Builtin_function, ∀ xs : List[Val], ∀ v : Val, builtin_function_sem(b, xs) == SOME(v) → val_has_rettype(v, sig_res(builtin_function_sig(b)))",
    seq([@tactics.gen_tac, cases("b", "Builtin_function", "builtin_function"), rw([thm("builtin_function_sig"), thm("builtin_function_sem")]), meson([wt])]),
  )
  let _ = lemma(
    "builtin_function_sem_well_typed",
    "∀ b : Builtin_function, ∀ xs : List[Val], val_opt_has_rettype(builtin_function_sem(b, xs), sig_res(builtin_function_sig(b)))",
    seq([gens, @tactics.mp_tac(@bool.ispecl(@list.List([tm("(b : Builtin_function)"), tm("(xs : List[Val])")]), builtin_type)),
      @tactics.struct_cases_tac(@bool.ispec(tm("builtin_function_sem((b : Builtin_function), (xs : List[Val]))"), @ind_types.cases("option"))),
      rw([thm("val_opt_has_rettype"), none, some]), meson([])]),
  )
}

///|
fn prove_builtin_bswap_type() -> @kernel.Thm raise {
  let reduce = seq([@tactics.conv_tac(@calc_num.num_reduce_conv), @tactics.conv_tac(@int.int_reduce_conv)])
  let byte = @equal.conv_rule(@calc_num.num_reduce_conv, @simp.rewrite_rule(ths([@words.thm("DIMINDEX_8"), thm("two_power_nat_two_p"), thm("two_p_num")]))(
    @bool.ispec(tm("(h : Word[8])"), thm("integers_unsigned_range_2"))))
  let range = lemma(
    "int_of_bytes_range",
    "∀ l : List[Word[8]], int_of_num(0) <= int_of_bytes(l) && int_of_bytes(l) < two_p(int_of_num(LENGTH(l)) * int_of_num(8))",
    @tactics.thenl(@lists.list_induct_tac, @list.List([
      seq([rw([thm("int_of_bytes"), @lists.thm("LENGTH"), @int.thm("INT_MUL_LZERO"), thm("two_p_num")]), reduce]),
      seq([@tactics.repeat_tac(@tactics.gen_tac), rw([thm("int_of_bytes"), @lists.thm("LENGTH"), thm("two_p_bytes_S")]),
        @tactics.mp_tac(byte), asm_int_arith()]),
    ])),
  )
  let l = "REVERSE(encode_int(2, integers_unsigned((i : Word[32]))))"
  let n = "decode_int(\{l})"
  let t = "(integers_repr(\{n}) : Word[32])"
  lemma(
    "builtin_bswap16_zero_ext",
    "∀ i : Word[32], \{t} == integers_zero_ext(int_of_num(16), \{t})",
    seq([@tactics.gen_tac,
      have("int_of_num(0) <= \{n} && \{n} < int_of_num(65536)", seq([
        @tactics.mp_tac(@bool.ispec(tm("rev_if_be(\{l})"), range)),
        rw([thm("decode_int"), thm("rev_if_be_length"), @lists.thm("LENGTH_REVERSE"), thm("encode_int_length"), @int.thm("INT_OF_NUM_MUL"), thm("two_p_num")]), reduce,
      ])),
      have("integers_unsigned(\{t}) == \{n}", seq([@tactics.match_mp_tac(thm("integers_unsigned_repr")),
        rw([@words.thm("DIMINDEX_32"), thm("two_power_nat_two_p"), thm("two_p_num")]), reduce, asm_int_arith()])),
      asm_rw([thm("integers_zero_ext"), thm("zzero_ext"), thm("two_p_num")]), reduce, asm_simp([thm("Z_mod_small")]),
    ]),
  )
}

// CompCert's backend/Tailcallproof.v (v3.18), by Xavier Leroy, INRIA.
// Copyright INRIA. Distributed under the INRIA Non-Commercial License
// Agreement. Section parameters are explicit arguments. The linking
// instance TransfTailcallLink is omitted, as in Renumber.
// tailcall_transf_function_fields names the projection equalities used
// in Coq's internal-call case.

///|
fn define_tailcall_syntax_spec() -> Unit raise {
  def(
    "tailcall_return_measure_rec",
    (
      #|(tailcall_return_measure_rec : (Num, Ptree_tree[Rtl_instruction], Positive) -> Num)(0, c, pc) == 0 &&
      #|tailcall_return_measure_rec(SUC(n), c, pc) == (match ptree_get(pc, c) {
      #|  SOME(Inop(s)) => SUC(tailcall_return_measure_rec(n, c, s));
      #|  SOME(Iop(op, args, dst, s)) => SUC(tailcall_return_measure_rec(n, c, s));
      #|  rest => 0
      #|})
    ),
  )
  def(
    "tailcall_return_measure",
    "∀ c : Ptree_tree[Rtl_instruction], ∀ pc : Positive, tailcall_return_measure(c, pc) == tailcall_return_measure_rec(tailcall_niter, c, pc)",
  )
  relation("tailcall_is_return_spec", "(Rtl_function, Positive, Positive) -> Bool", [
    "ptree_get(pc, rtl_fn_code(f)) == SOME(Ireturn(NONE)) → tailcall_is_return_spec(f, pc, r)",
    "ptree_get(pc, rtl_fn_code(f)) == SOME(Ireturn(SOME(r))) → tailcall_is_return_spec(f, pc, r)",
    "ptree_get(pc, rtl_fn_code(f)) == SOME(Inop(s)) && tailcall_is_return_spec(f, s, r) && tailcall_return_measure(rtl_fn_code(f), s) < tailcall_return_measure(rtl_fn_code(f), pc) → tailcall_is_return_spec(f, pc, r)",
    "ptree_get(pc, rtl_fn_code(f)) == SOME(Iop(Omove, CONS(r, NIL), dst, s)) && tailcall_is_return_spec(f, s, dst) && tailcall_return_measure(rtl_fn_code(f), s) < tailcall_return_measure(rtl_fn_code(f), pc) → tailcall_is_return_spec(f, pc, r)",
  ])
  relation("tailcall_transf_instr_spec", "(Rtl_function, Rtl_instruction, Rtl_instruction) -> Bool", [
    "rtl_fn_stacksize(f) == int_of_num(0) && tailcall_is_return_spec(f, s, res) → tailcall_transf_instr_spec(f, Icall(sg, ros, args, res, s), Itailcall(sg, ros, args))",
    "tailcall_transf_instr_spec(f, instr, instr)",
  ])
}

///|
let tailcall_program_type = "Program[Fundef[Rtl_function], Unit]"

///|
let tailcall_regset_type = "(Val, Ptree_tree[Val])"

///|
let tailcall_context = "∀ p : \{tailcall_program_type}, ∀ tp : \{tailcall_program_type}, tailcall_match_prog(p, tp) → "

///|
fn define_tailcall_match_prog() -> Unit raise {
  let prog = tailcall_program_type
  let fd = "Fundef[Rtl_function]"
  def(
    "tailcall_match_prog",
    "∀ p : \{prog}, ∀ tp : \{prog}, tailcall_match_prog(p, tp) == match_program(linker_fundef, linker_unit, (ctx : \{prog}) => (f : \{fd}) => (tf : \{fd}) => tf == tailcall_transf_fundef(f), (x : Unit) => (y : Unit) => x == y, p, tp)",
  )
}

///|
fn prove_tailcall_globalenvs() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let ctx = tailcall_context
  let fd = "Fundef[Rtl_function]"
  let rs = tailcall_regset_type
  let translate = (name : String) => seq([
    rw([thm("tailcall_match_prog")]),
    gens,
    @tactics.disch_then(h => @tactics.accept_tac(@drule.match_mp(thm(name))(h))),
  ])
  lemma(
    "tailcall_transf_program_match",
    "∀ p : \{tailcall_program_type}, tailcall_match_prog(p, tailcall_transf_program(p))",
    rw([thm("tailcall_match_prog"), thm("tailcall_transf_program"), thm("match_transform_program")]),
  )
  lemma(
    "tailcall_symbols_preserved",
    ctx + "(∀ id : Positive, genv_find_symbol(genv_globalenv(tp), id) == genv_find_symbol(genv_globalenv(p), id))",
    translate("genv_find_symbol_transf"),
  )
  lemma(
    "tailcall_functions_translated",
    ctx + "(∀ v : Val, ∀ f : \{fd}, genv_find_funct(genv_globalenv(p), v) == SOME(f) → genv_find_funct(genv_globalenv(tp), v) == SOME(tailcall_transf_fundef(f)))",
    translate("genv_find_funct_transf"),
  )
  lemma(
    "tailcall_funct_ptr_translated",
    ctx + "(∀ b : Positive, ∀ f : \{fd}, genv_find_funct_ptr(genv_globalenv(p), b) == SOME(f) → genv_find_funct_ptr(genv_globalenv(tp), b) == SOME(tailcall_transf_fundef(f)))",
    translate("genv_find_funct_ptr_transf"),
  )
  lemma(
    "tailcall_senv_preserved",
    ctx + "senv_equiv(genv_to_senv(genv_globalenv(p)), genv_to_senv(genv_globalenv(tp)))",
    translate("genv_senv_transf"),
  )
  lemma(
    "tailcall_transf_function_fields",
    "∀ f : Rtl_function, rtl_fn_stacksize(tailcall_transf_function(f)) == rtl_fn_stacksize(f) && rtl_fn_entrypoint(tailcall_transf_function(f)) == rtl_fn_entrypoint(f) && rtl_fn_params(tailcall_transf_function(f)) == rtl_fn_params(f) && rtl_fn_sig(tailcall_transf_function(f)) == rtl_fn_sig(f)",
    seq([
      gens, rw([thm("tailcall_transf_function")]), @class.cond_cases_tac,
      rw([
        thm("rtl_transf_function"), thm("rtl_fn_stacksize"), thm("rtl_fn_entrypoint"),
        thm("rtl_fn_params"), thm("rtl_fn_sig"),
      ]),
    ]),
  )
  lemma(
    "tailcall_sig_preserved",
    "∀ f : Fundef[Rtl_function], rtl_funsig(tailcall_transf_fundef(f)) == rtl_funsig(f)",
    seq([
      gens, cases_on("f", fd, "fundef"),
      rw([thm("tailcall_transf_fundef"), thm("transf_fundef"), thm("rtl_funsig"), thm("tailcall_transf_function_fields")]),
    ]),
  )
  lemma(
    "tailcall_stacksize_preserved",
    "∀ f : Rtl_function, rtl_fn_stacksize(tailcall_transf_function(f)) == rtl_fn_stacksize(f)",
    rw([thm("tailcall_transf_function_fields")]),
  )
  lemma(
    "tailcall_find_function_translated",
    ctx + "(∀ ros : Sum[Positive, Positive], ∀ rs : \{rs}, ∀ rs' : \{rs}, ∀ f : \{fd}, rtl_find_function(genv_globalenv(p), ros, rs) == SOME(f) → regs_lessdef(rs, rs') → rtl_find_function(genv_globalenv(tp), ros, rs') == SOME(tailcall_transf_fundef(f)))",
    seq([
      gens,
      @tactics.disch_then(h => {
        let sym = @drule.match_mp(thm("tailcall_symbols_preserved"))(h)
        let functions = @drule.match_mp(thm("tailcall_functions_translated"))(h)
        let pointers = @drule.match_mp(thm("tailcall_funct_ptr_translated"))(h)
        seq([
          gens,
          @tactics.thenl(cases_on("ros", "Sum[Positive, Positive]", "sum"), @list.List([
            seq([
              rw([thm("rtl_find_function")]),
              @tactics.disch_then(hf => {
                let lookup = @kernel.dest_eq(@kernel.concl(hf)).0
                let (_, args) = @basics.strip_comb(@kernel.rand(lookup))
                let reg = args.to_array()[0]
                @tactics.choose_then(ptr => @tactics.disch_then(less => {
                  let point = @bool.ispec(reg, @simp.rewrite_rule(@list.List([thm("regs_lessdef")]))(less))
                  let same = @simp.rewrite_rule(@list.List([
                    ptr, thm("val_lessdef_iff"), @equal.gsym(@ind_types.distinctness("val")),
                  ]))(point)
                  let translated = @simp.rewrite_rule(@list.List([ptr]))(
                    @drule.match_mp(functions)(hf),
                  )
                  rw([@equal.sym(same), translated])
                }))(@drule.match_mp(thm("genv_find_funct_inv"))(hf))
              }),
            ]),
            seq([
              rw([thm("rtl_find_function"), sym]),
              @tactics.struct_cases_tac(@bool.ispec(
                @common.tm("genv_find_symbol(genv_globalenv((p : \{tailcall_program_type})), (a : Positive))"),
                @ind_types.cases("option"),
              )),
              rw([@ind_types.distinctness("option")]),
              @tactics.disch_then(hf => rw([@drule.match_mp(pointers)(hf)])),
            ]),
          ])),
        ])
      }),
    ]),
  )
}

///|
fn prove_tailcall_regs() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let refl = @bool.conjunct1(thm("val_lessdef_rules"))
  let init = thm("rtl_init_regs")
  let empty = rw([init, thm("regs_lessdef"), thm("pmap_gi"), refl])
  let asm_rw = @simp.asm_rewrite_tac(@list.List([]))
  lemma(
    "tailcall_regs_lessdef_init_regs",
    "∀ params : List[Positive], ∀ vl : List[Val], ∀ vl' : List[Val], val_lessdef_list(vl, vl') → regs_lessdef(rtl_init_regs(vl, params), rtl_init_regs(vl', params))",
    @tactics.thenl(@lists.list_induct_tac, @list.List([
      empty,
      seq([
        gens,
        cases_on("vl", "List[Val]", "list"),
        cases_on("vl'", "List[Val]", "list"),
        rw([
          init, thm("val_lessdef_list_nil"), thm("val_lessdef_list_cons"),
          @ind_types.distinctness("list"),
        ]),
        @tactics.first(@list.List([
          seq([
            @tactics.disch_then(@tactics.strip_assume_tac),
            @tactics.first_assum(h => @tactics.match_mp_tac(
              @drule.match_mp(thm("set_reg_lessdef"))(h),
            )),
            @tactics.first_assum(@tactics.match_mp_tac),
            asm_rw,
          ]),
          empty,
        ])),
      ]),
    ])),
  )
}

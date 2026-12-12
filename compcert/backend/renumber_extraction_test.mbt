// CompCert v3.18, Renumber.v and lib/Postorder.v, extracted under the
// INRIA non-commercial license of this module. Every equation passed to
// the extractor is a closed HOL theorem. Auxiliary case functions expose
// pattern matching on computed options and the postorder worklist.

///|
priv struct RenumberExtraction {
  ext : @extract.Extraction
  rules : Array[@kernel.Thm]
}

///|
let renumber_extraction_cache : Ref[RenumberExtraction?] = Ref::{ val: None, }

///|
fn renumber_extraction() -> RenumberExtraction raise {
  if renumber_extraction_cache.val is Some(data) {
    return data
  }
  @compcert_backend.load()
  let ext = @extract.Extraction::new()
  for
    ty in [
      "positive", "char", "1", "sum", "comparison", "typ", "xtype", "calling_convention",
      "signature", "memory_chunk", "external_function", "builtin_arg", "builtin_res",
      "condition", "operation", "addressing", "ptree_tree'", "ptree_tree", "rtl_instruction",
      "rtl_function", "fundef", "init_data", "globvar", "globdef", "program", "postorder_state",
    ] {
    ext.add_datatype(ty)
  }
  for
    (src, dst) in [
      ("char", "AsciiChar"),
      ("1", "CoqUnit"),
      ("ptree_tree'", "Tree1"),
      ("ptree_tree", "Tree"),
    ] {
    ext.rename_type(src, dst)
  }
  let facts : Array[@kernel.Thm] = []
  let conj = (lst : Array[@kernel.Thm]) => {
    let mut th = lst[lst.length() - 1]
    for i = lst.length() - 2; i >= 0; i = i - 1 {
      th = @bool.conj(lst[i], th)
    }
    th
  }
  let add = (th : @kernel.Thm) => {
    ext.add_definition(th)
    facts.push(th)
  }
  let the = @compcert_backend.thm
  for
    name in [
      "ptree_node", "ptree_empty", "ptree_get'", "ptree_get", "ptree_set0", "ptree_set'",
      "ptree_set", "ptree_rem'", "ptree_remove", "ptree_map1'", "ptree_map1", "prev_append",
      "prev", "ptree_fold'", "ptree_fold", "pos_succ", "pos_to_num", "plt", "positiveord_leb",
      "sort_merge", "sort_merge_list_to_stack", "sort_merge_stack", "sort_iter_merge",
      "sort_sort", "rtl_fn_code", "rtl_fn_sig", "rtl_fn_params", "rtl_fn_stacksize",
      "rtl_fn_entrypoint", "rtl_successors_map", "renumber_renum_cfg", "renumber_transf_function",
      "renumber_transf_fundef", "renumber_transf_program", "prog_defs", "prog_main",
      "prog_public", "transf_fundef", "transform_program",
    ] {
    add(the(name))
  }
  add(@lists.thm("MAP"))
  let term = @common.tm
  let rw = (rules : Array[@kernel.Thm]) => @simp.rewrite_tac(@list.List(rules))
  let prove = (s : String, facts : Array[@kernel.Thm]) => {
    @tactics.prove(term(s), rw(facts))
  }
  let equation = (s : String) => @define.define_(term(s))
  let list = "List[Positive]"
  let numbering = "Ptree_tree[Positive]"
  let graph = "Ptree_tree[List[Positive]]"
  let work = "List[(Positive, List[Positive])]"
  let code = "Ptree_tree[Rtl_instruction]"
  let opt_pc = equation(
    "(renumber_pc_option : (Option[Positive]) -> Positive)(NONE) == XH && renumber_pc_option(SOME(k)) == k",
  )
  add(opt_pc)
  let opts = @ind_types.cases("option")
  let opt_proof = (s : String, lookup : String, facts : Array[@kernel.Thm]) => {
    @tactics.prove(
      term(s),
      @tactics.every(
        @list.List([
          @tactics.repeat_tac(@tactics.gen_tac),
          rw(facts),
          @tactics.struct_cases_tac(@bool.ispec(term(lookup), opts)),
          rw(facts),
        ]),
      ),
    )
  }
  add(
    opt_proof(
      "∀ p : \{numbering}, ∀ pc : Positive, renumber_renum_pc(p, pc) == renumber_pc_option(ptree_get(pc, p))",
      "ptree_get((pc : Positive), (p : \{numbering}))",
      [the("renumber_renum_pc"), opt_pc],
    ),
  )
  let node_option = equation(
    "(renumber_node_option : (\{numbering}, \{code}, Rtl_instruction, Option[Positive]) -> \{code})(p, c, i, NONE) == c && renumber_node_option(p, c, i, SOME(k)) == ptree_set(k, renumber_renum_instr(p, i), c)",
  )
  add(node_option)
  add(
    opt_proof(
      "∀ p : \{numbering}, ∀ c : \{code}, ∀ pc : Positive, ∀ i : Rtl_instruction, renumber_renum_node(p, c, pc, i) == renumber_node_option(p, c, i, ptree_get(pc, p))",
      "ptree_get((pc : Positive), (p : \{numbering}))",
      [the("renumber_renum_node"), node_option],
    ),
  )
  let instruction_patterns = [
    "Inop(pc)", "Iop(op, args, res, pc)", "Iload(chunk, addr, args, dst, pc)", "Istore(chunk, addr, args, src, pc)",
    "Icall(sg, ros, args, res, pc)", "Itailcall(sg, ros, args)", "Ibuiltin(ef, args, res, pc)",
    "Icond(cond, args, yes, no)", "Ijumptable(arg, tbl)", "Ireturn(optreg)",
  ]
  for name in ["rtl_successors_instr", "renumber_renum_instr"] {
    let original = the(name)
    let clauses = instruction_patterns.map(pat => {
      let i = term(pat)
      let t = if name == "rtl_successors_instr" {
        @bool.ispec(i, original)
      } else {
        @bool.ispecl(@list.List([term("(pnum : \{numbering})"), i]), original)
      }
      @simp.rewrite_rule(@list.List([]))(t)
    })
    add(conj(clauses))
  }
  let init = equation(
    "(postorder_init_at : (\{graph}, Positive, Option[\{list}]) -> Postorder_state)(g, root, NONE) == Postorder_mkstate(g, NIL, ptree_empty, XH) && postorder_init_at(g, root, SOME(succs)) == Postorder_mkstate(ptree_remove(root, g), CONS((root, sort_sort(succs)), NIL), ptree_empty, XH)",
  )
  add(init)
  add(
    opt_proof(
      "∀ g : \{graph}, ∀ root : Positive, postorder_init_state(g, root) == postorder_init_at(g, root, ptree_get(root, g))",
      "ptree_get((root : Positive), (g : \{graph}))",
      [the("postorder_init_state"), init],
    ),
  )
  let result = "Sum[\{numbering}, Postorder_state]"
  let at = equation(
    "(postorder_visit_at : (\{graph}, Positive, Positive, \{list}, \{work}, \{numbering}, Positive, Option[\{list}]) -> \{result})(g, x, y, sx, w, m, n, NONE) == INR(Postorder_mkstate(g, CONS((x, sx), w), m, n)) && postorder_visit_at(g, x, y, sx, w, m, n, SOME(sy)) == INR(Postorder_mkstate(ptree_remove(y, g), CONS((y, sort_sort(sy)), CONS((x, sx), w)), m, n))",
  )
  add(at)
  let defs = [
    "postorder_transition", "postorder_wrk", "postorder_map", "postorder_gr", "postorder_next",
  ].map(the)
  let transition = [
    prove(
      "postorder_transition(Postorder_mkstate(g, NIL, m, n)) == INL(m)", defs,
    ),
    prove(
      "postorder_transition(Postorder_mkstate(g, CONS((x, NIL), w), m, n)) == INR(Postorder_mkstate(g, w, ptree_set(x, n, m), pos_succ(n)))",
      defs,
    ),
    opt_proof(
      "∀ g : \{graph}, ∀ x : Positive, ∀ y : Positive, ∀ sx : \{list}, ∀ w : \{work}, ∀ m : \{numbering}, ∀ n : Positive, postorder_transition(Postorder_mkstate(g, CONS((x, CONS(y, sx)), w), m, n)) == postorder_visit_at(g, x, y, sx, w, m, n, ptree_get(y, g))",
      "ptree_get((y : Positive), (g : \{graph}))",
      defs + [at],
    ),
  ]
  add(conj(transition))
  // The two proofs give the executable loop a single tail-recursive call.
  let dispatch = equation(
    "(postorder_loop : (\{result}) -> \{numbering})(INL(m)) == m && postorder_loop(INR(s)) == wfiter_iterate(postorder_transition, s)",
  )
  let unroll = @drule.match_mp(the("wfiter_unroll_iterate"))(
    @bool.conj(
      the("postorder_lt_state_wf"),
      the("postorder_transition_decreases"),
    ),
  )
  let run_eq = @tactics.prove(
    term(
      "∀ s : Postorder_state, postorder_loop(INR(s)) == postorder_loop(postorder_transition(s))",
    ),
    @tactics.every(
      @list.List([
        @tactics.gen_tac,
        rw([dispatch]),
        @tactics.conv_tac(
          @equal.land_conv(@simp.once_rewrite_conv(@list.List([unroll]))),
        ),
        @tactics.struct_cases_tac(
          @bool.ispec(
            term("postorder_transition((s : Postorder_state))"),
            @ind_types.cases("sum"),
          ),
        ),
        rw([dispatch]),
      ]),
    ),
  )
  let loop_done = @bool.gen_all(@bool.conjunct1(dispatch))
  add(@bool.conj(loop_done, run_eq))
  add(
    prove(
      "∀ g : \{graph}, ∀ root : Positive, postorder_postorder(g, root) == postorder_loop(INR(postorder_init_state(g, root)))",
      [the("postorder_postorder"), dispatch],
    ),
  )
  add(
    prove(
      "(∀ tr : (A) -> B, ∀ id : Positive, ∀ f : A, transform_program_globdef(tr, (id, (Gfun(f) : Globdef[A, V]))) == (id, Gfun(tr(f)))) && (∀ tr : (A) -> B, ∀ id : Positive, ∀ v : Globvar[V], transform_program_globdef(tr, (id, Gvar(v))) == (id, Gvar(v)))",
      [the("transform_program_globdef")],
    ),
  )
  let data : RenumberExtraction = { ext, rules: facts, }
  renumber_extraction_cache.val = Some(data)
  data
}

///|
test "extract the Renumber pass from closed HOL equations" (t : @test.Test) {
  t.write(renumber_extraction().ext.to_moonbit())
  t.snapshot(filename="renumber.mbt")
}

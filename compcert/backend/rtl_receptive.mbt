// CompCert v3.18, backend/RTL.v, exec_Iop', exec_Iload' and
// semantics_receptive. Only builtins and external functions can emit events.

///|
fn prove_rtl_receptive() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let meson = (facts : Array[@kernel.Thm]) => {
    @meson.asm_meson_tac(@list.List(facts))
  }
  let intro = @bool.conjuncts_rule(thm("rtl_step_rules")).to_array()
  let genv = "∀ ge : Genv[Fundef[Rtl_function], Unit], "
  let input = genv +
    "∀ s : List[Rtl_stackframe], ∀ f : Rtl_function, ∀ sp : Val, ∀ pc : Positive, ∀ rs : (Val, Ptree_tree[Val]), ∀ m : Mem, "
  let st = "State(s, f, sp, pc, rs, m)"
  let out = "State(s, f, sp, pc1, rs1, m)"
  let code = "ptree_get(pc, rtl_fn_code(f))"
  let vals = "MAP((r : Positive) => pmap_get(r, rs), args)"
  for
    (name, signature, premises, index) in [
      (
        "rtl_exec_Iop'",
        "∀ op : Operation, ∀ args : List[Positive], ∀ res : Positive, ∀ pc1 : Positive, ∀ rs1 : (Val, Ptree_tree[Val]), ∀ v : Val, ",
        "\{code} == SOME(Iop(op, args, res, pc1)) → eval_operation(ge, sp, op, \{vals}, m) == SOME(v) → rs1 == pmap_set(res, v, rs) → ",
        1,
      ),
      (
        "rtl_exec_Iload'",
        "∀ chunk : Memory_chunk, ∀ addr : Addressing, ∀ args : List[Positive], ∀ dst : Positive, ∀ pc1 : Positive, ∀ rs1 : (Val, Ptree_tree[Val]), ∀ a : Val, ∀ v : Val, ",
        "\{code} == SOME(Iload(chunk, addr, args, dst, pc1)) → eval_addressing(ge, sp, addr, \{vals}) == SOME(a) → mem_loadv(chunk, m, a) == SOME(v) → rs1 == pmap_set(dst, v, rs) → ",
        2,
      ),
    ] {
    lemma(
      name,
      input + signature + premises + "rtl_step(ge, \{st}, NIL, \{out})",
      seq([strip, subst_vars(), meson([intro[index]])]),
    )
  }
  let step = "rtl_step(ge, s, t1, s1)"
  let quant = genv +
    "∀ s : Rtl_state, ∀ t1 : List[Event], ∀ s1 : Rtl_state, "
  let invert = @tactics.disch_then(h => {
    seq([
      @tactics.assume_tac(h),
      @tactics.strip_assume_tac(
        @simp.rewrite_rule(@list.List([thm("rtl_step_cases")]))(h),
      ),
    ])
  })
  let silent = @simp.rewrite_rule(@list.List([thm("e0")]))(
    thm("match_traces_e0"),
  )
  let receptive = thm("external_call_receptive")
  let alternatives : Array[@tactics.Tactic] = []
  for i, rule in intro {
    let accept = if i == 6 || i == 11 {
      seq([
        @tactics.disch_tac,
        @tactics.first_assum(call => {
          @tactics.first_assum(matches => {
            @tactics.strip_assume_tac(
              @drule.match_mp(@drule.match_mp(receptive)(call))(matches),
            )
          })
        }),
        meson([rule]),
      ])
    } else {
      seq([
        rw([silent]),
        @tactics.disch_then(h => @tactics.subst1_tac(h)),
        meson([]),
      ])
    }
    alternatives.push(seq([subst_vars(), accept]))
  }
  lemma(
    "rtl_step_receptive",
    quant +
    "∀ t2 : List[Event], \{step} → match_traces(genv_to_senv(ge), t1, t2) → (∃ s2 : Rtl_state, rtl_step(ge, s, t2, s2))",
    seq([gens, @tactics.thenl(invert, @list.List(alternatives))]),
  )
  lemma(
    "rtl_step_trace_length",
    quant + "\{step} → LENGTH(t1) <= 1",
    seq([
      gens,
      invert,
      subst_vars(),
      rw([@lists.thm("LENGTH")]),
      @tactics.try_tac(@tactics.conv_tac(@calc_num.num_reduce_conv)),
      meson([thm("external_call_trace_length")]),
    ]),
  )
  lemma(
    "rtl_semantics_receptive",
    "∀ p : Program[Fundef[Rtl_function], Unit], smallstep_receptive(rtl_semantics(p))",
    seq([
      rw(
        [
          "smallstep_receptive", "smallstep_single_events", "smallstep_run", "rtl_semantics",
          "smallstep_semantics", "smallstep_semantics_gen", "smallstep_step", "smallstep_globalenv",
          "smallstep_symbolenv",
        ].map(thm),
      ),
      meson([thm("rtl_step_receptive"), thm("rtl_step_trace_length")]),
    ]),
  )
}

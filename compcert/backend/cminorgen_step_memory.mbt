// CompCert v3.18, Cminorgenproof.v, memory effects of individual
// steps. See cminorgen.mbt for the license.

///|
fn prove_cminorgen_store_stack() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let store = @tactics.prove(@common.tm((
    #|∀ chunk : Memory_chunk, ∀ m : Mem, ∀ a : Val, ∀ v : Val, ∀ m' : Mem,
    #|mem_storev(chunk, m, a, v) == SOME(m') →
    #|  (∃ b : Positive, ∃ ofs : Int, mem_store(chunk, m, b, ofs, v) == SOME(m'))
  )), seq([
    gens, cases_on("a", "Val", "val"), rw([thm("mem_storev")]),
    @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv)),
    @tactics.repeat_tac(@class.cond_cases_tac), rw([@ind_types.distinctness("option")]),
    strip, op_meson([]),
  ]))
  let unpack = (h : @kernel.Thm, f : @tactics.ThmTactic) =>
    @tactics.choose_then(b => @tactics.choose_then(f)(b))(@drule.match_mp(store)(h))
  lemma("cminorgen_match_callstack_storev",
    cminorgen_stack_args + (
      #|∀ cs : Cminorgen_callstack, ∀ chunk : Memory_chunk, ∀ a : Val, ∀ ta : Val, ∀ v : Val, ∀ tv : Val,
      #|∀ m' : Mem, ∀ tm' : Mem,
      #|mem_storev(chunk, m, a, v) == SOME(m') → mem_storev(chunk, tm, ta, tv) == SOME(tm') →
      #|cminorgen_match_callstack(ge, f, m, tm, cs, mem_nextblock(m), mem_nextblock(tm)) →
      #|cminorgen_match_callstack(ge, f, m', tm', cs, mem_nextblock(m'), mem_nextblock(tm'))
    ),
    seq([
      gens, cminorgen_intros(3, h => unpack(h[0], src =>
        seq([@tactics.assume_tac(src), unpack(h[1], dst => {
          let nb = (proof : @kernel.Thm) => cminorgen_apply("mem_nextblock_store", [proof])
          let perm1 = cminorgen_apply("mem_perm_store_2", [src])
          let perm2 = cminorgen_apply("mem_perm_store_1", [dst])
          let incr = @bool.spec(@common.tm("(f : \{op_injection_type})"), thm("inject_incr_refl"))
          let inv = cminorgen_apply("cminorgen_match_callstack_invariant", [h[2], incr])
          let apply = @bool.specl(@list.List([@common.tm("(m' : Mem)"), @common.tm("(tm' : Mem)")]), inv)
          seq([
            @tactics.assume_tac(dst), rw([nb(src), nb(dst)]), cminorgen_premises(apply), strip, op_meson([perm1, perm2]),
          ])
        })]))),
    ]))
}

///|
fn prove_cminorgen_optvar() -> Unit raise {
  lemma("cminorgen_match_callstack_set_optvar",
    "∀ optid : Option[Positive], " + cminorgen_stack_args + cminorgen_frame_args + (
      $|∀ cs : Cminorgen_callstack, ∀ v : Val, ∀ tv : Val, val_inject(f, v, tv) →
      $|cminorgen_match_callstack(ge, f, m, tm, CONS(\{cminorgen_frame_term}, cs), mem_nextblock(m), mem_nextblock(tm)) →
      $|cminorgen_match_callstack(ge, f, m, tm,
      $|  CONS(Cminorgen_Frame(ce, tf, e, cminor_set_optvar(optid, v, le), cminor_set_optvar(optid, tv, te), sp, lo, hi), cs),
      $|  mem_nextblock(m), mem_nextblock(tm))
    ),
    seq([
      @tactics.repeat_tac(@tactics.gen_tac), cases_on("optid", "Option[Positive]", "option"),
      rw([thm("cminor_set_optvar")]), @tactics.repeat_tac(@tactics.strip_tac),
      op_meson([thm("cminorgen_match_callstack_set_temp")]),
    ]))
}

///|
/// Both builtins and external functions extend the injection. Preserve
/// existing frames using the unchanged out-of-reach locations before
/// increasing the two bounds to the new nextblocks.
fn prove_cminorgen_external() -> Unit raise {
  lemma("cminorgen_external_call",
    (
      $|∀ p : Csharpminor_program, ∀ tp : Cminor_program, ∀ f : \{op_injection_type},
      $|∀ m : Mem, ∀ tm : Mem, ∀ cs : Cminorgen_callstack, ∀ ef : External_function,
      $|∀ args : List[Val], ∀ targs : List[Val], ∀ t : List[Event], ∀ v : Val, ∀ m' : Mem,
      $|cminorgen_match_prog(p, tp) →
      $|cminorgen_match_callstack(genv_globalenv(p), f, m, tm, cs, mem_nextblock(m), mem_nextblock(tm)) →
      $|mem_inject(f, m, tm) → external_call(ef, genv_to_senv(genv_globalenv(p)), args, m, t, v, m') →
      $|val_inject_list(f, args, targs) →
      $| (∃ g : \{op_injection_type}, ∃ tv : Val, ∃ tm' : Mem,
      $|  external_call(ef, genv_to_senv(genv_globalenv(tp)), targs, tm, t, tv, tm') &&
      $|  val_inject(g, v, tv) && mem_inject(g, m', tm') &&
      $|  cminorgen_match_callstack(genv_globalenv(p), g, m', tm', cs, mem_nextblock(m'), mem_nextblock(tm')))
    ),
    seq([
      @tactics.repeat_tac(@tactics.gen_tac), cminorgen_intros(5, h => {
        let globals = cminorgen_apply("cminorgen_match_callstack_match_globalenvs", [h[1]])
        let senv = cminorgen_apply("cminorgen_senv_preserved", [h[0]])
        @tactics.choose_then(gl => {
          let kept = cminorgen_apply("cminorgen_inj_preserves_globals", [gl])
          let call = cminorgen_apply("external_call_mem_inject", [kept, h[3], h[2], h[4]])
          @tactics.choose_then(g => @tactics.choose_then(v => @tactics.choose_then(post => {
            let fields = @bool.conjuncts_rule(post).to_array()
            let dst = cminorgen_apply("external_call_symbols_preserved", [senv, fields[0]])
            let perms = cminorgen_apply("external_call_max_perm", [h[3]])
            let args = @basics.strip_comb(@kernel.concl(h[1])).1
            let refl = (i : Int) => @bool.spec(args.unsafe_nth(i), thm("Ple_refl"))
            let saved = cminorgen_apply("cminorgen_match_callstack_external_call",
              [fields[4], fields[5], fields[6], perms, h[1], refl(5), refl(6)])
            let next = (ec : @kernel.Thm) => cminorgen_apply("external_call_nextblock", [ec])
            let stack = cminorgen_apply("cminorgen_match_callstack_incr_bound", [saved, next(h[3]), next(dst)])
            let inj = @basics.strip_comb(@kernel.concl(fields[1])).1
            seq([
              @tactics.exists_tac(inj.unsafe_nth(0)), @tactics.exists_tac(inj.unsafe_nth(2)),
              @tactics.exists_tac(@kernel.rand(@kernel.concl(dst))),
              @tactics.accept_tac(cminorgen_join([dst, fields[1], fields[2], stack])),
            ])
          })(v))(g))(call)
        })(globals)
      }),
    ]))
}

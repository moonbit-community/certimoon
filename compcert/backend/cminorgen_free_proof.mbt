// Cminorgenproof.v, freeing a complete frame. See cminorgen.mbt for
// the license. Factor the simultaneous free into source-only frees
// followed by one target free. The intermediate injection is unchanged.

///|
fn prove_cminorgen_free_blocks() -> Unit raise {
  let args = "∀ e : Csharpminor_env, ∀ b : Positive, ∀ lo : Int, ∀ sz : Int, "
  let in_blocks = "MEM(((b, lo), sz), csharpminor_blocks_of_env(e))"
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  lemma("cminorgen_in_blocks_of_env_iff",
    args + "\{in_blocks} == (∃ id : Positive, ptree_get(id, e) == SOME((b, sz)) && lo == int_of_num(0))",
    seq([
      rw([thm("csharpminor_blocks_of_env"), @lists.thm("MEM_MAP"), @pair.thm("EXISTS_PAIR_THM"),
          thm("csharpminor_block_of_binding")]),
      @tactics.conv_tac(@equal.depth_conv(@ind_types.match_conv)), rw([@pair.thm("PAIR_EQ")]),
      @tactics.repeat_tac(@tactics.gen_tac), @tactics.eq_tac, strip, subst_vars(),
      op_meson([thm("ptree_elements_complete"), thm("ptree_elements_correct")]),
    ]))
  lemma("cminorgen_in_blocks_of_env",
    (
      #|∀ e : Csharpminor_env, ∀ id : Positive, ∀ b : Positive, ∀ sz : Int,
      #|ptree_get(id, e) == SOME((b, sz)) → MEM(((b, int_of_num(0)), sz), csharpminor_blocks_of_env(e))
    ),
    seq([rw([thm("cminorgen_in_blocks_of_env_iff")]), op_meson([])]))
  let blocks = "List[((Positive, Int), Int)]"
  let l = "∀ l : \{blocks}, ∀ m : Mem, ∀ m' : Mem, "
  let induction = @tactics.match_mp_tac(@ind_types.thm("list_INDUCT"))
  let unfold = rw([@pair.thm("FORALL_PAIR_THM"), @bool.conjunct1(thm("mem_free_list")),
    thm("cminorgen_free_list_cons"), @ind_types.injectivity("option"), @lists.thm("MEM")])
  lemma("cminorgen_free_list_inject_left",
    l + (
      $|∀ f : \{op_injection_type}, ∀ tm : Mem,
      $|mem_free_list(m, l) == SOME(m') → mem_inject(f, m, tm) → mem_inject(f, m', tm)
    ),
    seq([induction, unfold, strip, subst_vars(), op_meson([thm("mem_free_left_inject")])]))
  lemma("cminorgen_free_list_no_perm",
    l + (
      #|mem_free_list(m, l) == SOME(m') →
      #|  (∀ b : Positive, ∀ lo : Int, ∀ hi : Int, ∀ x : Int, ∀ k : Perm_kind, ∀ p : Permission,
      #|    MEM(((b, lo), hi), l) → lo <= x && x < hi → !mem_perm(m', b, x, k, p))
    ),
    seq([
      induction, unfold, rw([@pair.thm("PAIR_EQ")]), strip, subst_vars(),
      op_meson([thm("mem_perm_free_2"), thm("cminorgen_perm_freelist")]),
    ]))
}

///|
fn prove_cminorgen_freeable_frame() -> Unit raise {
  let inj = op_injection_type
  let tm = @common.tm
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let c = "∀ f : \{inj}, ∀ m : Mem, ∀ tm : Mem, ∀ sp : Positive, "
  let mapped = "f(b) == SOME((sp, d))"
  let range = "mem_range_perm(m, b, int_of_num(0), sz, Cur, Freeable)"
  let offset = tm("(ofs : Int) - (d : Int)")
  let add_back = @tactics.prove(tm("∀ x : Int, ∀ y : Int, x - y + y == x"), @int.int_arith_tac)
  lemma("cminorgen_mapped_freeable",
    c + (
      $|∀ b : Positive, ∀ d : Int, ∀ sz : Int, ∀ ofs : Int,
      $|\{mapped} → mem_inject(f, m, tm) → \{range} → d <= ofs && ofs < d + sz →
      $|  mem_perm(tm, sp, ofs, Cur, Freeable)
    ),
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(map => @tactics.disch_then(inj_th => {
        let rule = @drule.match_mp(@drule.match_mp(thm("mem_perm_inject"))(map))(inj_th)
        let instance = @bool.specl(@list.List([offset, tm("Cur"), tm("Freeable")]), rule)
        let perm = @simp.rewrite_rule(@list.List([add_back]))(instance)
        @tactics.disch_then(r => {
          let fields = @simp.rewrite_rule(@list.List([thm("mem_range_perm")]))(r)
          seq([strip, @tactics.match_mp_tac(perm), @tactics.match_mp_tac(@bool.spec(offset, fields)),
            @int.asm_int_arith_tac])
        })
      })),
    ]))
  let vars = "∀ e : Csharpminor_env, ∀ m' : Mem, "
  let free = "mem_free_list(m, csharpminor_blocks_of_env(e)) == SOME(m')"
  lemma("cminorgen_reachable_freeable",
    c + vars + (
      $|∀ ofs : Int, mem_inject(f, m, tm) → \{free} → cminorgen_is_reachable_from_env(f, e, sp, ofs) →
      $|  mem_perm(tm, sp, ofs, Cur, Freeable)
    ),
    seq([
      rw([thm("cminorgen_is_reachable_from_env")]), strip,
      @tactics.first_assum(h => {
        let all = @drule.match_mp(thm("cminorgen_free_list_freeable"))(h)
        @tactics.first_assum(entry => {
          let present = @drule.match_mp(thm("cminorgen_in_blocks_of_env"))(entry)
          let freeable = @drule.match_mp(all)(present)
          op_meson([freeable, thm("cminorgen_mapped_freeable")])
        })
      }),
    ]))
  lemma("cminorgen_freeable_frame",
    c + vars + (
      $|∀ sz : Int, mem_inject(f, m, tm) → \{free} → cminorgen_padding_freeable(f, e, tm, sp, sz) →
      $|  (∃ tm' : Mem, mem_free(tm, sp, int_of_num(0), sz) == SOME(tm'))
    ),
    seq([
      rw([thm("cminorgen_padding_freeable")]), strip,
      @tactics.match_mp_tac(thm("mem_range_perm_free")), rw([thm("mem_range_perm")]),
      strip, op_meson([thm("cminorgen_reachable_freeable")]),
    ]))
  let env = "∀ ce : Cminorgen_compilenv, ∀ lo : Positive, ∀ hi : Positive, "
  let matched = "cminorgen_match_env(f, ce, e, sp, lo, hi)"
  lemma("cminorgen_no_perm_after_free",
    vars + (
      $|∀ m : Mem, ∀ id : Positive, ∀ b : Positive, ∀ sz : Int, ∀ x : Int, ∀ k : Perm_kind, ∀ p : Permission,
      $|\{free} → cminorgen_match_bounds(e, m) → ptree_get(id, e) == SOME((b, sz)) → !mem_perm(m', b, x, k, p)
    ),
    seq([
      rw([thm("cminorgen_match_bounds")]), strip,
      @tactics.first_assum(h => {
        let removed = @drule.match_mp(thm("cminorgen_free_list_no_perm"))(h)
        let before = @drule.match_mp(thm("cminorgen_perm_freelist"))(h)
        @tactics.first_assum(entry => {
          let present = @drule.match_mp(thm("cminorgen_in_blocks_of_env"))(entry)
          op_meson([@drule.match_mp(removed)(present), before, thm("mem_perm_max")])
        })
      }),
    ]))
  lemma("cminorgen_free_frame_inject",
    c + vars + env + (
      $|∀ sz : Int, ∀ tm' : Mem, mem_inject(f, m, tm) → \{free} →
      $|mem_free(tm, sp, int_of_num(0), sz) == SOME(tm') → \{matched} →
      $|cminorgen_match_bounds(e, m) → mem_inject(f, m', tm')
    ),
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @tactics.disch_then(inject => @tactics.disch_then(freed => @tactics.disch_then(target => {
        let interim = @drule.match_mp(@drule.match_mp(thm("cminorgen_free_list_inject_left"))(freed))(inject)
        let final_step = @drule.match_mp(@drule.match_mp(thm("mem_free_right_inject"))(interim))(target)
        let removed = @drule.match_mp(thm("cminorgen_no_perm_after_free"))(freed)
        @tactics.disch_then(h => {
          let inv = @drule.match_mp(thm("cminorgen_me_inv"))(h)
          seq([@tactics.disch_tac, @tactics.match_mp_tac(final_step), strip, op_meson([inv, removed])])
        })
      }))),
    ]))
}

///|
fn prove_cminorgen_callstack_freelist() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let strip = @tactics.repeat_tac(@tactics.strip_tac)
  let apply = cminorgen_apply
  let frame = cminorgen_frame_term
  let args = cminorgen_stack_args + cminorgen_frame_args + "∀ cs : Cminorgen_callstack, ∀ m' : Mem, "
  let free = "mem_free_list(m, csharpminor_blocks_of_env(e)) == SOME(m')"
  let target = "mem_free(tm, sp, int_of_num(0), cminor_fn_stackspace(tf)) == SOME(tm')"
  lemma("cminorgen_stack_change_free",
    (
      $|∀ f : \{op_injection_type}, ∀ m : Mem, ∀ tm : Mem, ∀ l : List[((Positive, Int), Int)],
      $|∀ lo : Positive, ∀ sp : Positive, ∀ sz : Int, ∀ m' : Mem, ∀ tm' : Mem,
      $|mem_free_list(m, l) == SOME(m') → mem_free(tm, sp, int_of_num(0), sz) == SOME(tm') →
      $|  cminorgen_stack_change(f, m, tm, f, m', tm', lo, sp)
    ),
    seq([
      gens, @tactics.disch_then(source => @tactics.disch_then(dest => {
        let left = apply("cminorgen_perm_freelist", [source])
        let right = apply("mem_perm_free_1", [dest])
        seq([rw([thm("cminorgen_stack_change"), thm("inject_incr_refl")]), strip,
          op_meson([left, right, thm("Plt_ne")])])
      })),
    ]))
  lemma("cminorgen_match_callstack_freelist",
    args + (
      $|mem_inject(f, m, tm) → \{free} →
      $|cminorgen_match_callstack(ge, f, m, tm, CONS(\{frame}, cs), mem_nextblock(m), mem_nextblock(tm)) →
      $|  (∃ tm' : Mem, \{target} &&
      $|    cminorgen_match_callstack(ge, f, m', tm', cs, mem_nextblock(m'), mem_nextblock(tm')) &&
      $|    mem_inject(f, m', tm'))
    ),
    seq([
      gens, rw([thm("cminorgen_match_callstack_cons")]),
      @tactics.disch_then(inject => @tactics.disch_then(source => @tactics.disch_then(h => {
        let frame = @bool.conjuncts_rule(h).to_array()
        let freeable = apply("cminorgen_freeable_frame", [inject, source, frame[5]])
        let bound = apply("Ple_trans", [apply("cminorgen_me_low_high", [frame[3]]), frame[0]])
        let tbound = apply("Plt_Ple", [frame[1]])
        @tactics.choose_then(dest => {
          let next = @kernel.rand(@kernel.rand(@kernel.concl(dest)))
          let result = apply("cminorgen_free_frame_inject", [inject, source, dest, frame[3], frame[4]])
          let nextblock = [apply("cminorgen_nextblock_freelist", [source]), apply("mem_nextblock_free", [dest])]
          let stack = apply("cminorgen_match_callstack_change", [frame[6]])
          let change = @bool.specl(@list.List([
            @common.tm("(f : \{op_injection_type})"), @common.tm("(lo : Positive)"),
          ]), apply("cminorgen_stack_change_free", [source, dest]))
          let enlarged = apply("cminorgen_match_callstack_incr_bound",
            [@drule.match_mp(stack)(change), bound, tbound])
          seq([@tactics.exists_tac(next), rw(nextblock + [dest, result, enlarged])])
        })(freeable)
      }))),
    ]))
}

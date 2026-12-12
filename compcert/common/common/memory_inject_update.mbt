// CompCert's common/Memory.v (v3.18), preservation of memory injections
// and of the neutral injections used by Globalenvs' initialization proofs.

///|
fn prove_memory_inject_neutral_updates() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let mp = (name : String, h : @kernel.Thm) => @drule.match_mp(thm(name))(h)
  let neutral = thm("mem_inject_neutral")
  let flat = @tactics.prove(
    tm("∀ thr : Positive, ∀ b : Positive, plt(b, thr) → mem_flat_inj(thr, b) == SOME((b, int_of_num(0)))"),
    rw([thm("mem_flat_inj_some")]),
  )
  let _ = lemma(
    "mem_alloc_inject_neutral",
    "∀ thr : Positive, ∀ m : Mem, ∀ lo : Int, ∀ hi : Int, ∀ b : Positive, ∀ m' : Mem, mem_alloc(m, lo, hi) == (m', b) → mem_inject_neutral(thr, m) → plt(mem_nextblock(m), thr) → mem_inject_neutral(thr, m')",
    seq([gens, rw([neutral]), @tactics.disch_then(allocation => @tactics.disch_then(inj => @tactics.disch_then(bound => {
      let right = inj_match(thm("mem_alloc_right_inj"), [inj, allocation])
      let mapped = @drule.match_mp(flat)(@simp.rewrite_rule(ths([@equal.gsym(mp("mem_alloc_result", allocation))]))(bound))
      let left = inj_match(thm("mem_alloc_left_inj"), [right, allocation])
      seq([
        @tactics.match_mp_tac(left), @tactics.assume_tac(mp("mem_perm_alloc_2", allocation)),
        rw([mapped, @ind_types.injectivity("option"), @pair.thm("PAIR_EQ")]),
        strip(), subst_vars(), rw([thm("mem_inj_offset_aligned"), @int.thm("INT_ADD_RID"), @int.integer_rule(tm("∀ n : Int, divides(n, int_of_num(0))"))]),
        meson([thm("mem_perm_implies"), @bool.conjunct1(@bool.conjunct2(thm("perm_order_rules")))]),
      ])
    })))]),
  )
  let _ = lemma(
    "mem_store_inject_neutral",
    "∀ chunk : Memory_chunk, ∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ v : Val, ∀ m' : Mem, ∀ thr : Positive, mem_store(chunk, m, b, ofs, v) == SOME(m') → mem_inject_neutral(thr, m) → plt(b, thr) → val_inject(mem_flat_inj(thr), v, v) → mem_inject_neutral(thr, m')",
    seq([gens, rw([neutral]), @tactics.disch_then(step => @tactics.disch_then(inj => @tactics.disch_then(bound => @tactics.disch_then(value => {
      let disjoint = @bool.ispecl(@list.List([tm("(thr : Positive)"), tm("(m : Mem)")]), thm("mem_flat_inj_no_overlap"))
      let result = inj_match(thm("mem_store_mapped_inj"), [inj, step, disjoint, @drule.match_mp(flat)(bound), value])
      seq([@tactics.strip_assume_tac(@simp.rewrite_rule(ths([@int.thm("INT_ADD_RID")]))(result)), meson([step, @ind_types.injectivity("option")])])
    }))))]),
  )
  let _ = lemma(
    "mem_drop_inject_neutral",
    "∀ m : Mem, ∀ b : Positive, ∀ lo : Int, ∀ hi : Int, ∀ p : Permission, ∀ m' : Mem, ∀ thr : Positive, mem_drop_perm(m, b, lo, hi, p) == SOME(m') → mem_inject_neutral(thr, m) → plt(b, thr) → mem_inject_neutral(thr, m')",
    seq([gens, rw([neutral]), @tactics.disch_then(step => @tactics.disch_then(inj => @tactics.disch_then(bound => {
      let disjoint = @bool.ispecl(@list.List([tm("(thr : Positive)"), tm("(m : Mem)")]), thm("mem_flat_inj_no_overlap"))
      let result = inj_match(thm("mem_drop_mapped_inj_result"), [inj, step, disjoint, @drule.match_mp(flat)(bound)])
      @tactics.accept_tac(@drule.match_mp(@simp.rewrite_rule(ths([@int.thm("INT_ADD_RID")]))(result))(step))
    })))]),
  )
}

///|
fn prove_memory_inject_writes() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let mp = (name : String, h : @kernel.Thm) => @drule.match_mp(thm(name))(h)
  let same = lemma(
    "mem_inject_same_access",
    inj_env + "∀ n1 : Mem, ∀ n2 : Mem, mem_inject(f, m1, m2) → mem_mem_inj(f, n1, n2) → mem_access(n1) == mem_access(m1) → mem_nextblock(n1) == mem_nextblock(m1) → mem_access(n2) == mem_access(m2) → mem_nextblock(n2) == mem_nextblock(m2) → mem_inject(f, n1, n2)",
    seq([gens, @tactics.disch_then(old => @tactics.disch_then(mi => {
      let inherited = @bool.conjunct2(@simp.rewrite_rule(ths([thm("mem_inject")]))(old))
      seq([@tactics.repeat_tac(@tactics.disch_tac), rw([thm("mem_inject"), mi]), @tactics.mp_tac(inherited),
        asm_rw([thm("mem_meminj_no_overlap"), thm("mem_perm"), thm("mem_valid_block")])])
    }))]),
  )
  let reflect = (field : String, m : String) => @kernel.refl(tm("\{field}((\{m} : Mem))"))
  let env = "∀ f : \{injection_type}, ∀ m1 : Mem, ∀ m2 : Mem, "
  let inj = "mem_inject(f, m1, m2) → "
  for op in ["store", "storebytes"] {
    let typed = op == "store"
    let chunk = if typed { "∀ chunk : Memory_chunk, " } else { "" }
    let element = if typed { "Val" } else { "List[Memval]" }
    let data = if typed { "val_inject(f, v1, v2)" } else { "list_forall2((x : Memval) => (y : Memval) => memval_inject(f, x, y), v1, v2)" }
    let write = (m : String, b : String, x : String, v : String, n : String) => {
      let args = if typed { "chunk, " } else { "" }
      "mem_\{op}(\{args}\{m}, \{b}, \{x}, \{v}) == SOME(\{n})"
    }
    let access = "mem_\{op}_access"
    let next = "mem_nextblock_\{op}"
    let args = env + chunk + "∀ b1 : Positive, ∀ ofs : Int, ∀ v1 : \{element}, ∀ n1 : Mem, "
    let source = write("m1", "b1", "ofs", "v1", "n1")
    let target = write("m2", "b2", "ofs + delta", "v2", "n2")
    let _ = lemma(
      "mem_\{op}_mapped_inject",
      args + "∀ b2 : Positive, ∀ delta : Int, ∀ v2 : \{element}, " + inj + "\{source} → f(b1) == SOME((b2, delta)) → \{data} → (∃ n2 : Mem, \{target} && mem_inject(f, n1, n2))",
      seq([gens, @tactics.disch_then(old => @tactics.disch_then(source => @tactics.disch_then(map => @tactics.disch_then(values => {
        let result = inj_match(thm("mem_\{op}_mapped_inj"), [mp("mem_mi_inj", old), source, mp("mem_mi_no_overlap", old), map, values])
        let n2 = tm("(n2 : Mem)")
        @tactics.x_choose_then(n2)(pair => {
          let target = @bool.conjunct1(pair)
          let full = inj_match(same, [old, @bool.conjunct2(pair), mp(access, source), mp(next, source), mp(access, target), mp(next, target)])
          seq([@tactics.exists_tac(n2), @tactics.accept_tac(@bool.conj(target, full))])
        })(result)
      }))))]),
    )
    let _ = lemma(
      "mem_\{op}_unmapped_inject",
      args + inj + "\{source} → f(b1) == NONE → mem_inject(f, n1, m2)",
      seq([gens, @tactics.disch_then(old => @tactics.disch_then(source => @tactics.disch_then(none => {
        let result = inj_match(thm("mem_\{op}_unmapped_inj"), [mp("mem_mi_inj", old), source, none])
        @tactics.accept_tac(inj_match(same, [old, result, mp(access, source), mp(next, source), reflect("mem_access", "m2"), reflect("mem_nextblock", "m2")]))
      })))]),
    )
    let size = if typed { "size_chunk(chunk)" } else { "int_of_num(LENGTH(v))" }
    let excluded = "(∀ b' : Positive, ∀ d : Int, ∀ x : Int, f(b') == SOME((b, d)) → mem_perm(m1, b', x, Cur, Readable) → !(ofs <= x + d && x + d < ofs + \{size}))"
    let _ = lemma(
      "mem_\{op}_outside_inject",
      env + chunk + "∀ b : Positive, ∀ ofs : Int, ∀ v : \{element}, ∀ n2 : Mem, " + inj + "\{excluded} → \{write("m2", "b", "ofs", "v", "n2")} → mem_inject(f, m1, n2)",
      seq([gens, @tactics.disch_then(old => @tactics.disch_then(safe => @tactics.disch_then(target => {
        let result = inj_match(thm("mem_\{op}_outside_inj"), [mp("mem_mi_inj", old), safe, target])
        @tactics.accept_tac(inj_match(same, [old, result, reflect("mem_access", "m1"), reflect("mem_nextblock", "m1"), mp(access, target), mp(next, target)]))
      })))]),
    )
  }
  let _ = lemma(
    "mem_storebytes_empty_inject",
    env + "∀ b1 : Positive, ∀ ofs1 : Int, ∀ n1 : Mem, ∀ b2 : Positive, ∀ ofs2 : Int, ∀ n2 : Mem, " + inj + "mem_storebytes(m1, b1, ofs1, NIL) == SOME(n1) → mem_storebytes(m2, b2, ofs2, NIL) == SOME(n2) → mem_inject(f, n1, n2)",
    seq([gens, @tactics.disch_then(old => @tactics.disch_then(source => @tactics.disch_then(target => {
      let result = inj_match(thm("mem_storebytes_empty_inj"), [mp("mem_mi_inj", old), source, target])
      @tactics.accept_tac(inj_match(same, [old, result, mp("mem_storebytes_access", source), mp("mem_nextblock_storebytes", source), mp("mem_storebytes_access", target), mp("mem_nextblock_storebytes", target)]))
    })))]),
  )
  let storev = thm("mem_storev")
  let _ = lemma(
    "mem_storev_mapped_inject",
    env + "∀ chunk : Memory_chunk, ∀ a1 : Val, ∀ v1 : Val, ∀ n1 : Mem, ∀ a2 : Val, ∀ v2 : Val, " + inj + "mem_storev(chunk, m1, a1, v1) == SOME(n1) → val_inject(f, a1, a2) → val_inject(f, v1, v2) → (∃ n2 : Mem, mem_storev(chunk, m2, a2, v2) == SOME(n2) && mem_inject(f, n1, n2))",
    seq([
      gens, @tactics.disch_tac, @tactics.struct_cases_tac(@bool.ispec(tm("(a1 : Val)"), @ind_types.cases("val"))),
      rw([storev, @ind_types.distinctness("option"), thm("val_inject_ptr_l")]),
      @class.cond_cases_tac, asm_rw([@ind_types.distinctness("option")]), strip(), subst_vars(),
      have("mem_valid_access(m1, chunk, (a0 : Positive), integers_unsigned((a1' : Word[64])), Nonempty)",
        meson([thm("mem_store_valid_access_3"), thm("mem_valid_access_implies"), thm("perm_order_rules")])),
      have("integers_unsigned(integers_add((a1' : Word[64]), integers_repr((delta : Int)))) + size_chunk(chunk) <= two_power_nat(64)", meson([thm("mem_address_inject_below")])),
      have("integers_unsigned(integers_add((a1' : Word[64]), integers_repr((delta : Int)))) == integers_unsigned(a1') + delta", meson([thm("mem_address_inject'")])),
      asm_rw([]), meson([thm("mem_store_mapped_inject")]),
    ]),
  )
}

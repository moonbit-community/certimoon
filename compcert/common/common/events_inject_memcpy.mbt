// CompCert v3.18, common/Events.v, the memory injection clause of
// extcall_memcpy_ok. Positive copies translate the two accessed ranges.
// An empty copy can use offsets outside both allocated ranges.

///|
/// Consume the constructor fields in order. Global environments and blocks
/// absent from a premise are fixed by the goal or by subsequent fields.
fn event_apply_copy(rule : @kernel.Thm, fields : Int) -> @tactics.Tactic {
  if fields == 0 {
    @tactics.match_accept_tac(rule)
  } else {
    @tactics.first_assum(h => event_apply_copy(@drule.match_mp(rule)(h), fields - 1))
  }
}

///|
fn prove_event_memcpy_inject() -> Unit raise {
  let mp = (name : String, fact : @kernel.Thm) => @drule.match_mp(thm(name))(fact)
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let base = "∀ f : \{injection_type}, ∀ m : Mem, ∀ u : Mem, "
  let source = "∀ s : Positive, ∀ src : Int, ∀ sz : Int, ∀ d : Positive, ∀ dst : Int, ∀ bytes : List[Memval], ∀ n : Mem, "
  let mapped = "∀ s' : Positive, ∀ ds : Int, ∀ d' : Positive, ∀ dd : Int, "
  let read = "mem_loadbytes(m, s, src, sz) == SOME(bytes)"
  let write = "mem_storebytes(m, d, dst, bytes) == SOME(n)"
  let sm = "f(s) == SOME((s', ds))"
  let dm = "f(d) == SOME((d', dd))"
  let inj = "mem_inject(f, m, u)"
  let unchanged = "mem_unchanged_on(loc_unmapped(f), m, n) && mem_unchanged_on(loc_out_of_reach(f, m), u, u2)"
  let l = "int_of_num(LENGTH(bytes))"
  let len = lemma("event_copy_length", "∀ m : Mem, ∀ s : Positive, ∀ src : Int, ∀ sz : Int, ∀ bytes : List[Memval], \{read} → int_of_num(0) <= sz → \{l} == sz",
    seq([gens, @tactics.disch_then(h => rw([mp("mem_loadbytes_length", h)])), meson([thm("Z2Nat_id")])]))
  let positive = "sz > int_of_num(0)"
  let area = (b : String, x : String) => "mem_range_perm(m, \{b}, \{x}, \{x} + sz, Cur, Nonempty)"
  let ranges = lemma("event_copy_ranges", "∀ m : Mem, " + source + "\{read} → \{write} → \{positive} → \{area("s", "src")} && \{area("d", "dst")}",
    seq([gens, @tactics.disch_then(rd => @tactics.disch_then(wr => @tactics.disch_then(pos => {
      let count = inj_match(len, [rd, @bool.mp(@bool.ispec(tm("(sz : Int)"), int_arith_rule("∀ sz : Int, sz > int_of_num(0) → int_of_num(0) <= sz")), pos)])
      let writable = @simp.rewrite_rule(ths([count]))(mp("mem_storebytes_range_perm", wr))
      meson([mp("mem_loadbytes_range_perm", rd), writable, thm("mem_range_perm_implies"), thm("perm_order_rules")])
    })))]))
  let copy = lemma("event_copy_mapped_bytes", base + source + mapped + "\{inj} → \{read} → \{sm} → \{write} → \{dm} → (∃ bytes2 : List[Memval], ∃ u2 : Mem, mem_loadbytes(u, s', src + ds, sz) == SOME(bytes2) && mem_storebytes(u, d', dst + dd, bytes2) == SOME(u2) && mem_inject(f, n, u2) && \{unchanged})",
    seq([gens, @tactics.disch_then(old => @tactics.disch_then(rd => @tactics.disch_then(srcmap => @tactics.disch_then(wr => @tactics.disch_then(dstmap => {
      let outside = inj_match(thm("event_mapped_interval"), [dstmap, mp("extcall_storebytes_in_bounds", wr)])
      return seq([@tactics.assume_tac(old), @tactics.assume_tac(wr), @tactics.assume_tac(dstmap),
        event_fields(inj_match(thm("mem_loadbytes_inject"), [old, rd, srcmap])), event_forward(thm("mem_storebytes_mapped_inject"), 4),
        @tactics.exists_tac(tm("(bytes2 : List[Memval])")), @tactics.exists_tac(tm("(n2 : Mem)")), asm_rw([]),
        @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([@tactics.match_mp_tac(mp("mem_storebytes_unchanged_on", wr)), meson([mp("event_mapped_location", dstmap)])]),
          seq([@tactics.first_assum(h => @tactics.match_mp_tac(mp("mem_storebytes_unchanged_on", h))),
            @tactics.first_assum(h => rw([@equal.gsym(mp("list_forall2_length", h))])),
            gens, @tactics.disch_tac, @tactics.match_mp_tac(outside), asm_int_arith()]),
        ]))])
    })))))]))
  let nil_frame = lemma("event_copy_empty_frame", "∀ p : (Positive, Int) -> Bool, ∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ n : Mem, mem_storebytes(m, b, ofs, NIL) == SOME(n) → mem_unchanged_on(p, m, n)",
    seq([gens, @tactics.disch_then(h => @tactics.match_mp_tac(mp("mem_storebytes_unchanged_on", h))), rw([@lists.thm("LENGTH"), @int.thm("INT_ADD_RID")]), int_arith()]))
  let empty_exists = lemma("event_copy_empty_store", "∀ u : Mem, ∀ d' : Positive, ∀ dst' : Int, ∃ u2 : Mem, mem_storebytes(u, d', dst', NIL) == SOME(u2)",
    seq([gens, @tactics.match_mp_tac(thm("mem_range_perm_storebytes")), rw([thm("mem_range_perm"), @lists.thm("LENGTH"), @int.thm("INT_ADD_RID")]), int_arith()]))
  let empty = lemma("event_copy_empty_inject", base + "∀ d : Positive, ∀ dst : Int, ∀ n : Mem, ∀ d' : Positive, ∀ dst' : Int, \{inj} → mem_storebytes(m, d, dst, NIL) == SOME(n) → (∃ u2 : Mem, mem_storebytes(u, d', dst', NIL) == SOME(u2) && mem_inject(f, n, u2) && \{unchanged})",
    meson([empty_exists, thm("mem_storebytes_empty_inject"), nil_frame]))
  let u = (o : String) => "integers_unsigned((\{o} : Word[64]))"
  let shift = (o : String, k : String) => "integers_add((\{o} : Word[64]), integers_repr(\{k}))"
  let src = u("os")
  let dst = u("od")
  let src2 = u(shift("os", "ds"))
  let dst2 = u(shift("od", "dd"))
  let allowed = "(al == int_of_num(1) || al == int_of_num(2) || al == int_of_num(4) || al == int_of_num(8))"
  let sep = "(!(s == d) || \{src} == \{dst} || \{src} + sz <= \{dst} || \{dst} + sz <= \{src})"
  let sep2 = "(!((s' : Positive) == d') || \{src} + ds == \{dst} + dd || \{src} + ds + sz <= \{dst} + dd || \{dst} + dd + sz <= \{src} + ds)"
  let call = "extcall_memcpy_sem(sz, al, ge, CONS(Vptr(d', \{shift("od", "dd")}), CONS(Vptr(s', \{shift("os", "ds")}), NIL)), u, e0, Vundef, u2)"
  let ptr_inputs = base + "∀ ge : Senv, ∀ sz : Int, ∀ al : Int, ∀ s : Positive, ∀ os : Word[64], ∀ d : Positive, ∀ od : Word[64], ∀ bytes : List[Memval], ∀ n : Mem, " + mapped
  let lb = "mem_loadbytes(m, s, \{src}, sz) == SOME(bytes)"
  let sb = "mem_storebytes(m, d, \{dst}, bytes) == SOME(n)"
  let post = "(∃ u2 : Mem, \{call} && mem_inject(f, n, u2) && \{unchanged})"
  let at_base = @tactics.prove(tm("∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ sz : Int, mem_range_perm(m, b, ofs, ofs + sz, Cur, Nonempty) → sz > int_of_num(0) → mem_perm(m, b, ofs, Cur, Nonempty)"),
    seq([rw([thm("mem_range_perm")]), meson([int_arith_rule("∀ x : Int, ∀ n : Int, n > int_of_num(0) → x <= x && x < x+n")])]))
  let conditions = "\{allowed} → sz >= int_of_num(0) → divides(al, sz) → (\{positive} → divides(al, \{src})) → (\{positive} → divides(al, \{dst})) → \{sep} → "
  let facts = "\{inj} → \{sm} → \{dm} → \{lb} → \{sb} → "
  let keep = @tactics.repeat_tac(@tactics.disch_tac)
  let rule = thm("extcall_memcpy_sem_rules")
  let inst = (h : @kernel.Thm, args : Array[String]) => @bool.ispecl(@list.List(args.map(tm)), h)
  let injection = ["(f : \{injection_type})", "(m : Mem)", "(u : Mem)"]
  let inside = (b : String, x : String) => event_apply_copy(inst(at_base, ["(m : Mem)", "(\{b} : Positive)", x, "(sz : Int)"]), 2)
  let translate = (b : String, o : String, b2 : String, d : String) => event_apply_copy(inst(thm("mem_address_inject"),
    injection + ["(\{b} : Positive)", "(\{o} : Word[64])", "(\{b2} : Positive)", "(\{d} : Int)"]), 3)
  let alignment = (b : String, x : String, b2 : String, d : String) => event_apply_copy(inst(thm("mem_aligned_area_inject"),
    injection + ["(\{b} : Positive)", x, "(al : Int)", "(sz : Int)", "(\{b2} : Positive)", "(\{d} : Int)"]), 7)
  let consequence = @tactics.first_assum(imp => @tactics.first_assum(arg => @tactics.accept_tac(@drule.match_mp(imp)(arg))))
  let max_range = @tactics.first_assum(h => @tactics.match_accept_tac(mp("mem_range_perm_max", h)))
  let disjoint = inst(thm("mem_disjoint_or_equal_inject"), injection + [
    "(s : Positive)", "(s' : Positive)", "(ds : Int)", "(d : Positive)", "(d' : Positive)", "(dd : Int)", src, dst, "(sz : Int)",
  ])
  let pos = lemma("event_copy_positive_call", ptr_inputs + conditions + facts + "\{positive} → \{post}",
    seq([gens, keep, event_forward(ranges, 3),
      have("mem_perm(m, s, \{src}, Cur, Nonempty)", inside("s", src)),
      have("mem_perm(m, d, \{dst}, Cur, Nonempty)", inside("d", dst)),
      have("\{src2} == \{src} + ds", translate("s", "os", "s'", "ds")),
      have("\{dst2} == \{dst} + dd", translate("d", "od", "d'", "dd")),
      have("divides(al, \{src})", consequence), have("divides(al, \{dst})", consequence),
      have("divides(al, \{src} + ds)", alignment("s", src, "s'", "ds")),
      have("divides(al, \{dst} + dd)", alignment("d", dst, "d'", "dd")),
      have("mem_range_perm(m, s, \{src}, \{src} + sz, Max, Nonempty)", max_range),
      have("mem_range_perm(m, d, \{dst}, \{dst} + sz, Max, Nonempty)", max_range),
      have(sep2, event_apply_copy(disjoint, 7)),
      event_forward(copy, 5), @tactics.exists_tac(tm("(u2 : Mem)")), asm_rw([]),
      @tactics.match_mp_tac(rule), @tactics.exists_tac(tm("(bytes2 : List[Memval])")), asm_rw([])]))
  let z = "int_of_num(0)"
  let nil_load = @bool.gen_all(@bool.mp(@bool.ispecl(@list.List([tm("(m : Mem)"), tm("(b : Positive)"), tm("(ofs : Int)"), tm(z)]), thm("mem_loadbytes_empty")), int_arith_rule("\{z} <= \{z}")))
  let zero = lemma("event_copy_zero_call", ptr_inputs + conditions + facts + "sz == \{z} → \{post}",
    seq([gens, keep, subst_vars(),
      have("bytes == (NIL : List[Memval])", meson([nil_load, @ind_types.injectivity("option")])),
      subst_vars(), event_forward(@bool.ispecl(@list.List(["(f : \{injection_type})", "(m : Mem)", "(u : Mem)", "(d : Positive)", dst, "(n : Mem)", "(d' : Positive)", dst2].map(tm)), empty), 2),
      @tactics.exists_tac(tm("(u2 : Mem)")), asm_rw([]),
      @tactics.match_mp_tac(rule), @tactics.exists_tac(tm("(NIL : List[Memval])")),
      asm_rw([nil_load, int_arith_rule("!(\{z} > \{z})"), @int.thm("INT_ADD_RID")]),
      meson([int_arith_rule("∀ a : Int, ∀ b : Int, a <= b || b <= a")])]))
  let _ = lemma("extcall_memcpy_sem_inject", "∀ sz : Int, ∀ al : Int, " + event_inject_body("extcall_memcpy_sem(sz, al)", false),
    seq([gens, @tactics.disch_tac, @tactics.disch_then(h => event_cases(@simp.rewrite_rule(ths([thm("extcall_memcpy_sem_cases")]))(h))), subst_vars(),
      @tactics.disch_tac, rw([thm("builtin_inject_args2"), thm("val_inject_ptr_l")]), @tactics.disch_then(event_fields), subst_vars(),
      @tactics.exists_tac(tm("Vundef")), rw([thm("val_inject_undef_l")]),
      @class.asm_cases_tac(tm("(sz : Int) == int_of_num(0)")),
      @tactics.first(@list.List([
        event_apply_copy(zero, 12),
        seq([have("(sz : Int) > int_of_num(0)", asm_int_arith()), event_apply_copy(pos, 12)]),
      ]))]))
}

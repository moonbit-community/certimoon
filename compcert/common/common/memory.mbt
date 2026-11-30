// CompCert's common/Memory.v (v3.18), module Mem: the memory model.
//
// Differences from Coq:
// - Mem.x is mem_x (Mem.perm is mem_perm, Mem.nextblock is
//   mem_nextblock); the fields mem_contents and mem_access keep their
//   names. The notation m#b is pmap_get(b, m), and ZMap.t is lib's zmap.
// - The record mem' is the HOL type Mem, a subtype of its three data
//   fields whose proof fields are the predicate mem_wf. mkmem takes the
//   data fields alone, and its proof fields are a hypothesis of
//   mem_mkmem_fields (the fields of mkmem). mem_wf_fields says that a
//   memory state's fields satisfy mem_wf, and access_max,
//   nextblock_noaccess and contents_default are the lemmas mem_access_max,
//   mem_nextblock_noaccess and mem_contents_default. mem_ext (memory
//   states with the same data fields are equal) stands for Coq's record
//   equality with proof irrelevance, which mkmem_ext also uses.
// - perm_order' and perm_order'' are defined by one equation per
//   constructor, Coq's `_` written out.
// - Coq's Props are Bool, so the lemmas that decide them (perm_order_dec,
//   perm_order'_dec, perm_dec, range_perm_dec, valid_access_dec) are not
//   ported: HOL's `if` takes the Prop itself. valid_pointer is perm at
//   Cur and Nonempty, and the `= true` of its lemmas is dropped.
// - Not yet ported: everything from empty (line 357) on.

///|
let mem_c : String = "((Memval, Ptree_tree[Memval]), Ptree_tree[(Memval, Ptree_tree[Memval])])"

///|
let mem_f : String = "((Int, Perm_kind) -> Option[Permission])"

///|
let mem_a : String = "(\{mem_f}, Ptree_tree[\{mem_f}])"

///|
fn define_memory() -> Unit raise {
  let _ = def(
    "mem_perm_order'",
    "(mem_perm_order' : (Option[Permission], Permission) -> Bool)(SOME(p'), p) == perm_order(p', p) && mem_perm_order'(NONE, p) == false",
  )
  let _ = def(
    "mem_perm_order''",
    "(mem_perm_order'' : (Option[Permission], Option[Permission]) -> Bool)(SOME(p1), SOME(p2)) == perm_order(p1, p2) && mem_perm_order''(SOME(p1), NONE) == true && mem_perm_order''(NONE, NONE) == true && mem_perm_order''(NONE, SOME(p2)) == false",
  )
  let wf = def(
    "mem_wf",
    "∀ c : \{mem_c}, ∀ a : \{mem_a}, ∀ nb : Positive, mem_wf(c, a, nb) == ((∀ b : Positive, ∀ ofs : Int, mem_perm_order''(pmap_get(b, a)(ofs, Max), pmap_get(b, a)(ofs, Cur))) && (∀ b : Positive, ∀ ofs : Int, ∀ k : Perm_kind, !plt(b, nb) → pmap_get(b, a)(ofs, k) == NONE) && (∀ b : Positive, FST(pmap_get(b, c)) == Undef))",
  )
  // the witness is Coq's empty; its proof uses definitions alone, so that
  // a check session (where lemmas are assumptions) can define the type
  let exists = @decl.prove(
    tm(
      "∃ r : (\{mem_c}, \{mem_a}, Positive), mem_wf(FST(r), FST(SND(r)), SND(SND(r)))",
    ),
    seq([
      @tactics.exists_tac(
        tm(
          "((pmap_init(zmap_init(Undef)) : \{mem_c}), (pmap_init((ofs : Int) => (k : Perm_kind) => (NONE : Option[Permission])) : \{mem_a}), XH)",
        ),
      ),
      rw([
        wf,
        @pair.fst(),
        @pair.snd(),
        @lib.thm("pmap_get"),
        @lib.thm("pmap_init"),
        @lib.thm("ptree_empty"),
        @lib.thm("ptree_get"),
        @lib.thm("zmap_init"),
        @lib.thm("imap_init"),
        thm("mem_perm_order''"),
      ]),
    ]),
  )
  let tybij = @class.new_type_definition("mem", ("mk_mem", "dest_mem"), exists)
  record("mem_tybij", tybij, kind="datatype")
  let _ = def(
    "mkmem",
    "∀ c : \{mem_c}, ∀ a : \{mem_a}, ∀ nb : Positive, mkmem(c, a, nb) == mk_mem((c, a, nb))",
  )
  let _ = def("mem_contents", "∀ m : Mem, mem_contents(m) == FST(dest_mem(m))")
  let _ = def("mem_access", "∀ m : Mem, mem_access(m) == FST(SND(dest_mem(m)))")
  let _ = def("mem_nextblock", "∀ m : Mem, mem_nextblock(m) == SND(SND(dest_mem(m)))")
  let _ = def(
    "mem_valid_block",
    "∀ m : Mem, ∀ b : Positive, mem_valid_block(m, b) == plt(b, mem_nextblock(m))",
  )
  let _ = def(
    "mem_perm",
    "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, mem_perm(m, b, ofs, k, p) == mem_perm_order'(pmap_get(b, mem_access(m))(ofs, k), p)",
  )
  let _ = def(
    "mem_range_perm",
    "∀ m : Mem, ∀ b : Positive, ∀ lo : Int, ∀ hi : Int, ∀ k : Perm_kind, ∀ p : Permission, mem_range_perm(m, b, lo, hi, k, p) == (∀ ofs : Int, lo <= ofs && ofs < hi → mem_perm(m, b, ofs, k, p))",
  )
  let _ = def(
    "mem_valid_access",
    "∀ m : Mem, ∀ chunk : Memory_chunk, ∀ b : Positive, ∀ ofs : Int, ∀ p : Permission, mem_valid_access(m, chunk, b, ofs, p) == (mem_range_perm(m, b, ofs, ofs + size_chunk(chunk), Cur, p) && divides(align_chunk(chunk), ofs))",
  )
  let _ = def(
    "mem_valid_pointer",
    "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, mem_valid_pointer(m, b, ofs) == mem_perm(m, b, ofs, Cur, Nonempty)",
  )
  let _ = def(
    "mem_weak_valid_pointer",
    "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, mem_weak_valid_pointer(m, b, ofs) == (mem_valid_pointer(m, b, ofs) || mem_valid_pointer(m, b, ofs - int_of_num(1)))",
  )
}

///|
fn prove_memory() -> Unit raise {
  let tybij = thm("mem_tybij")
  let wf = thm("mem_wf")
  let fields = [thm("mem_contents"), thm("mem_access"), thm("mem_nextblock")]
  let mkmem = thm("mkmem")
  let pairs = [@pair.fst(), @pair.snd()]
  let po1 = thm("mem_perm_order'")
  let po2 = thm("mem_perm_order''")
  let perm = thm("mem_perm")
  let valid_block = thm("mem_valid_block")
  let range_perm = thm("mem_range_perm")
  let valid_access = thm("mem_valid_access")
  let valid_pointer = thm("mem_valid_pointer")
  let weak_valid_pointer = thm("mem_weak_valid_pointer")
  let trans = thm("perm_order_trans")
  let po_rules = thm("perm_order_rules")
  let cases_on = (v : String, ty : String, name : String) => seq([
    @tactics.x_gen_tac(tm("(\{v} : \{ty})")),
    @tactics.struct_cases_tac(@bool.ispec(tm("(\{v} : \{ty})"), @ind_types.cases(name))),
  ])
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  // the record: its proof fields, the fields of mkmem, and equality
  let wf_fields = lemma(
    "mem_wf_fields",
    "∀ m : Mem, mem_wf(mem_contents(m), mem_access(m), mem_nextblock(m))",
    seq([rw(fields), meson([tybij])]),
  )
  let wf_th = @decl.rewrite_rule(ths([wf]))(wf_fields)
  let access_max = lemma(
    "mem_access_max",
    "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, mem_perm_order''(pmap_get(b, mem_access(m))(ofs, Max), pmap_get(b, mem_access(m))(ofs, Cur))",
    meson([wf_th]),
  )
  let noaccess = lemma(
    "mem_nextblock_noaccess",
    "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ k : Perm_kind, !plt(b, mem_nextblock(m)) → pmap_get(b, mem_access(m))(ofs, k) == NONE",
    meson([wf_th]),
  )
  let _ = lemma(
    "mem_contents_default",
    "∀ m : Mem, ∀ b : Positive, FST(pmap_get(b, mem_contents(m))) == Undef",
    meson([wf_th]),
  )
  let _ = lemma(
    "mem_mkmem_fields",
    "∀ c : \{mem_c}, ∀ a : \{mem_a}, ∀ nb : Positive, mem_wf(c, a, nb) → mem_contents(mkmem(c, a, nb)) == c && mem_access(mkmem(c, a, nb)) == a && mem_nextblock(mkmem(c, a, nb)) == nb",
    seq([
      strip(),
      have(
        "dest_mem(mk_mem(((c : \{mem_c}), (a : \{mem_a}), (nb : Positive)))) == (c, a, nb)",
        asm_rw([@equal.gsym(@bool.conjunct2(tybij))] + pairs),
      ),
      asm_rw(fields + [mkmem] + pairs),
    ]),
  )
  let _ = lemma(
    "mem_ext",
    "∀ m1 : Mem, ∀ m2 : Mem, mem_contents(m1) == mem_contents(m2) && mem_access(m1) == mem_access(m2) && mem_nextblock(m1) == mem_nextblock(m2) → m1 == m2",
    seq([
      strip(),
      have(
        "∀ m : Mem, dest_mem(m) == (mem_contents(m), mem_access(m), mem_nextblock(m))",
        rw(fields + [@pair.pair()]),
      ),
      @decl.once_rewrite_tac(ths([@equal.gsym(@bool.conjunct1(tybij))])),
      @tactics.ap_term_tac,
      asm_rw([@pair.pair_eq()]),
    ]),
  )
  let _ = lemma(
    "mkmem_ext",
    "∀ cont1 : \{mem_c}, ∀ cont2 : \{mem_c}, ∀ acc1 : \{mem_a}, ∀ acc2 : \{mem_a}, ∀ next1 : Positive, ∀ next2 : Positive, cont1 == cont2 → acc1 == acc2 → next1 == next2 → mkmem(cont1, acc1, next1) == mkmem(cont2, acc2, next2)",
    seq([strip(), asm_rw([])]),
  )
  // validity of blocks and permissions
  let _ = lemma(
    "mem_valid_not_valid_diff",
    "∀ m : Mem, ∀ b : Positive, ∀ b' : Positive, mem_valid_block(m, b) → !mem_valid_block(m, b') → !(b == b')",
    meson([]),
  )
  let implies = lemma(
    "mem_perm_implies",
    "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p1 : Permission, ∀ p2 : Permission, mem_perm(m, b, ofs, k, p1) → perm_order(p1, p2) → mem_perm(m, b, ofs, k, p2)",
    seq([
      rw([perm]),
      gens,
      @tactics.spec_tac(tm("pmap_get(b, mem_access(m))(ofs, k)"), tm("(po : Option[Permission])")),
      cases_on("po", "Option[Permission]", "option"),
      rw([po1]),
      meson([trans]),
    ]),
  )
  let cur_max = lemma(
    "mem_perm_cur_max",
    "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ p : Permission, mem_perm(m, b, ofs, Cur, p) → mem_perm(m, b, ofs, Max, p)",
    seq([
      have(
        "∀ po1 : Option[Permission], ∀ po2 : Option[Permission], ∀ p : Permission, mem_perm_order'(po2, p) → mem_perm_order''(po1, po2) → mem_perm_order'(po1, p)",
        seq([
          cases_on("po1", "Option[Permission]", "option"),
          cases_on("po2", "Option[Permission]", "option"),
          rw([po1, po2]),
          meson([trans]),
        ]),
      ),
      rw([perm]),
      @decl.asm_meson_tac(ths([access_max])),
    ]),
  )
  let cur = lemma(
    "mem_perm_cur",
    "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, mem_perm(m, b, ofs, Cur, p) → mem_perm(m, b, ofs, k, p)",
    seq([
      gens,
      @tactics.struct_cases_tac(@bool.ispec(tm("(k : Perm_kind)"), @ind_types.cases("perm_kind"))),
      meson([cur_max]),
    ]),
  )
  let max = lemma(
    "mem_perm_max",
    "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, mem_perm(m, b, ofs, k, p) → mem_perm(m, b, ofs, Max, p)",
    seq([
      gens,
      @tactics.struct_cases_tac(@bool.ispec(tm("(k : Perm_kind)"), @ind_types.cases("perm_kind"))),
      meson([cur_max]),
    ]),
  )
  // perm_order' at NONE is false
  let none = @decl.rewrite_rule(ths([]))(@bool.conjunct2(po1))
  let perm_valid_block = lemma(
    "mem_perm_valid_block",
    "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, mem_perm(m, b, ofs, k, p) → mem_valid_block(m, b)",
    seq([rw([perm, valid_block]), meson([noaccess, none])]),
  )
  // ranges and accesses
  let range_implies = lemma(
    "mem_range_perm_implies",
    "∀ m : Mem, ∀ b : Positive, ∀ lo : Int, ∀ hi : Int, ∀ k : Perm_kind, ∀ p1 : Permission, ∀ p2 : Permission, mem_range_perm(m, b, lo, hi, k, p1) → perm_order(p1, p2) → mem_range_perm(m, b, lo, hi, k, p2)",
    seq([rw([range_perm]), meson([implies])]),
  )
  let _ = lemma(
    "mem_range_perm_cur",
    "∀ m : Mem, ∀ b : Positive, ∀ lo : Int, ∀ hi : Int, ∀ k : Perm_kind, ∀ p : Permission, mem_range_perm(m, b, lo, hi, Cur, p) → mem_range_perm(m, b, lo, hi, k, p)",
    seq([rw([range_perm]), meson([cur])]),
  )
  let _ = lemma(
    "mem_range_perm_max",
    "∀ m : Mem, ∀ b : Positive, ∀ lo : Int, ∀ hi : Int, ∀ k : Perm_kind, ∀ p : Permission, mem_range_perm(m, b, lo, hi, k, p) → mem_range_perm(m, b, lo, hi, Max, p)",
    seq([rw([range_perm]), meson([max])]),
  )
  let va_implies = lemma(
    "mem_valid_access_implies",
    "∀ m : Mem, ∀ chunk : Memory_chunk, ∀ b : Positive, ∀ ofs : Int, ∀ p1 : Permission, ∀ p2 : Permission, mem_valid_access(m, chunk, b, ofs, p1) → perm_order(p1, p2) → mem_valid_access(m, chunk, b, ofs, p2)",
    seq([rw([valid_access]), meson([range_implies])]),
  )
  let _ = lemma(
    "mem_valid_access_freeable_any",
    "∀ m : Mem, ∀ chunk : Memory_chunk, ∀ b : Positive, ∀ ofs : Int, ∀ p : Permission, mem_valid_access(m, chunk, b, ofs, Freeable) → mem_valid_access(m, chunk, b, ofs, p)",
    meson([va_implies, po_rules]),
  )
  // the first byte of an access is in its range
  let first = @decl.match_mp(int_arith_rule("∀ s : Int, ∀ x : Int, s > int_of_num(0) → x <= x && x < x + s"))(
    @bool.spec_all(thm("size_chunk_pos")),
  )
  let _ = lemma(
    "mem_valid_access_valid_block",
    "∀ m : Mem, ∀ chunk : Memory_chunk, ∀ b : Positive, ∀ ofs : Int, mem_valid_access(m, chunk, b, ofs, Nonempty) → mem_valid_block(m, b)",
    seq([rw([valid_access, range_perm]), meson([perm_valid_block, first])]),
  )
  let _ = lemma(
    "mem_valid_access_perm",
    "∀ m : Mem, ∀ chunk : Memory_chunk, ∀ b : Positive, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, mem_valid_access(m, chunk, b, ofs, p) → mem_perm(m, b, ofs, k, p)",
    seq([rw([valid_access, range_perm]), meson([cur, first])]),
  )
  let dtrans = @int.integer_rule(tm("∀ a : Int, ∀ b : Int, ∀ c : Int, divides(a, b) && divides(b, c) → divides(a, c)"))
  let _ = lemma(
    "mem_valid_access_compat",
    "∀ m : Mem, ∀ chunk1 : Memory_chunk, ∀ chunk2 : Memory_chunk, ∀ b : Positive, ∀ ofs : Int, ∀ p : Permission, size_chunk(chunk1) == size_chunk(chunk2) → align_chunk(chunk2) <= align_chunk(chunk1) → mem_valid_access(m, chunk1, b, ofs, p) → mem_valid_access(m, chunk2, b, ofs, p)",
    seq([rw([valid_access]), strip(), @decl.asm_meson_tac(ths([thm("align_le_divides"), dtrans]))]),
  )
  // valid pointers
  let vp_perm = lemma(
    "mem_valid_pointer_nonempty_perm",
    "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, mem_valid_pointer(m, b, ofs) == mem_perm(m, b, ofs, Cur, Nonempty)",
    rw([valid_pointer]),
  )
  let _ = lemma(
    "mem_valid_pointer_valid_access",
    "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, mem_valid_pointer(m, b, ofs) == mem_valid_access(m, Mint8unsigned, b, ofs, Nonempty)",
    seq([
      rw([
        vp_perm,
        valid_access,
        range_perm,
        thm("size_chunk"),
        thm("align_chunk"),
        @int.integer_rule(tm("∀ x : Int, divides(int_of_num(1), x)")),
        int_arith_rule("∀ x : Int, ∀ y : Int, (y <= x && x < y + int_of_num(1)) == (x == y)"),
      ]),
      meson([]),
    ]),
  )
  let wvp_spec = lemma(
    "mem_weak_valid_pointer_spec",
    "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, mem_weak_valid_pointer(m, b, ofs) == (mem_valid_pointer(m, b, ofs) || mem_valid_pointer(m, b, ofs - int_of_num(1)))",
    rw([weak_valid_pointer]),
  )
  let _ = lemma(
    "mem_valid_pointer_implies",
    "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, mem_valid_pointer(m, b, ofs) → mem_weak_valid_pointer(m, b, ofs)",
    seq([rw([wvp_spec]), meson([])]),
  )
}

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
// - The obligations of empty, alloc and unchecked_free (their proof fields)
//   are the lemmas mem_empty_wf, mem_alloc_wf and mem_unchecked_free_wf.
// - The variables and hypothesis of the sections ALLOC and FREE lead each
//   of their statements. eq_block b' b is b' == b, and range_perm_free's
//   {m2 | ..} is ∃ m2. Not in Coq: mem_alloc_contents and mem_alloc_access
//   (the fields alloc changes) and mem_free_perm (the permissions after
//   free), which the proofs of the section use.
// - free_list is mem_free_list. Its triples (b, lo, hi) are ((b, lo), hi),
//   as Coq nests them. The lemmas about it (perm_free_list,
//   free_list_left_inject) are not ported: the slice does not use them.
// - getN and setN are mem_getN and mem_setN; ZMap.get and ZMap.set are
//   lib's zmap_get and zmap_set. Ptrofs.unsigned is integers_unsigned at
//   Word[64], and Ptrofs.modulus is two_power_nat(64), as in values.mbt.
// - Z2Nat_id and Z2Nat_inj_add are Coq's Z2Nat.id and Z2Nat.inj_add, from
//   the standard library.
// - load_int64_split, loadv_int64_split, store_int64_split and
//   storev_int64_split are not ported: they assume Archi.ptr64 = false,
//   and the port fixes ptr64 to true (as memdata.mbt leaves out the 64-bit
//   lemmas they would use).
// - Not ported because the slice's proofs do not use them:
//   - stores: setN_in, getN_in, load_store_overlap,
//     compat_pointer_chunks_true, load_pointer_store,
//     load_store_pointer_overlap, load_store_pointer_mismatch,
//     store_similar_chunks, store_bool_unsigned_8,
//     store_signed_unsigned_8, store_signed_unsigned_16,
//     store_int8_zero_ext, store_int8_sign_ext, store_int16_zero_ext,
//     store_int16_sign_ext;
//   - byte stores: setN_concat, storebytes_concat, storebytes_split;
//   - extensions: store_outside_extends, storebytes_outside_extends,
//     free_left_extends, free_right_extends;
//   - injections: free_inject;
//   - compositions of injections and extensions: mem_inj_compose,
//     inject_compose, val_lessdef_inject_compose,
//     val_inject_lessdef_compose, extends_inject_compose,
//     inject_extends_compose, extends_extends_compose.
//   Memory.v's other lemmas are ported across the memory*.mbt files.
// - store and storev and their properties are in memory_store.mbt.
//   The byte writes, typed/byte equivalence and disjoint reads are in
//   memory_storebytes.mbt. memory_drop.mbt and memory_unchanged.mbt cover
//   permission drops and unchanged_on. memory_inj*.mbt covers generic
//   and full injections, including updated memories and pointer arithmetic.
//   memory_extends*.mbt specializes the identity injection to extensions.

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
        @pair.thm("FST"),
        @pair.thm("SND"),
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
  // operations over memory states
  let _ = def(
    "mem_empty",
    "mem_empty == mkmem(pmap_init(zmap_init(Undef)), pmap_init((ofs : Int) => (k : Perm_kind) => (NONE : Option[Permission])), XH)",
  )
  let _ = def(
    "mem_alloc",
    "∀ m : Mem, ∀ lo : Int, ∀ hi : Int, mem_alloc(m, lo, hi) == (mkmem(pmap_set(mem_nextblock(m), zmap_init(Undef), mem_contents(m)), pmap_set(mem_nextblock(m), \{alloc_perm("lo", "hi")}, mem_access(m)), pos_succ(mem_nextblock(m))), mem_nextblock(m))",
  )
  let _ = def(
    "mem_unchecked_free",
    "∀ m : Mem, ∀ b : Positive, ∀ lo : Int, ∀ hi : Int, mem_unchecked_free(m, b, lo, hi) == mkmem(mem_contents(m), pmap_set(b, \{free_perm("m", "b", "lo", "hi")}, mem_access(m)), mem_nextblock(m))",
  )
  let _ = def(
    "mem_free",
    "∀ m : Mem, ∀ b : Positive, ∀ lo : Int, ∀ hi : Int, mem_free(m, b, lo, hi) == (if mem_range_perm(m, b, lo, hi, Cur, Freeable) { SOME(mem_unchecked_free(m, b, lo, hi)) } else { NONE })",
  )
  let _ = def(
    "mem_free_list",
    "(mem_free_list : (Mem, List[((Positive, Int), Int)]) -> Option[Mem])(m, NIL) == SOME(m) && mem_free_list(m, CONS(range, rest)) == (match range { ((b, lo), hi) => match mem_free(m, b, lo, hi) { NONE => NONE; SOME(m') => mem_free_list(m', rest) } })",
  )
  // memory reads
  let zm = "(Memval, Ptree_tree[Memval])"
  let _ = def(
    "mem_getN",
    "(mem_getN : (Num, Int, \{zm}) -> List[Memval])(0, p, c) == NIL && mem_getN(SUC(n), p, c) == CONS(zmap_get(p, c), mem_getN(n, p + int_of_num(1), c))",
  )
  let _ = def(
    "mem_load",
    "∀ chunk : Memory_chunk, ∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, mem_load(chunk, m, b, ofs) == (if mem_valid_access(m, chunk, b, ofs, Readable) { SOME(decode_val(chunk, mem_getN(size_chunk_nat(chunk), ofs, pmap_get(b, mem_contents(m))))) } else { NONE })",
  )
  let _ = def(
    "mem_loadv",
    "∀ chunk : Memory_chunk, ∀ m : Mem, ∀ addr : Val, mem_loadv(chunk, m, addr) == (match addr { Vptr(b, ofs) => (if integers_unsigned(ofs) + size_chunk(chunk) <= two_power_nat(64) { mem_load(chunk, m, b, integers_unsigned(ofs)) } else { NONE }); v1 => NONE })",
  )
  let _ = def(
    "mem_loadbytes",
    "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ n : Int, mem_loadbytes(m, b, ofs, n) == (if mem_range_perm(m, b, ofs, ofs + n, Cur, Readable) { SOME(mem_getN(z_to_nat(n), ofs, pmap_get(b, mem_contents(m)))) } else { NONE })",
  )
  // memory writes
  let _ = def(
    "mem_setN",
    "(mem_setN : (List[Memval], Int, \{zm}) -> \{zm})(NIL, p, c) == c && mem_setN(CONS(v, vl), p, c) == mem_setN(vl, p + int_of_num(1), zmap_set(p, v, c))",
  )
  define_memory_store()
  define_memory_storebytes()
  define_memory_drop()
  define_memory_unchanged()
  define_memory_inj()
  define_memory_inj_alloc()
  define_memory_extends()
  define_memory_inject()
  define_memory_inject_alloc()
}

///|
/// The permissions of a block alloc allocates between lo and hi.
fn alloc_perm(lo : String, hi : String) -> String {
  "((ofs : Int) => (k : Perm_kind) => (if \{lo} <= ofs && ofs < \{hi} { SOME(Freeable) } else { (NONE : Option[Permission]) }))"
}

///|
/// The permissions of block b of m once unchecked_free frees it between lo
/// and hi.
fn free_perm(m : String, b : String, lo : String, hi : String) -> String {
  "((ofs : Int) => (k : Perm_kind) => (if \{lo} <= ofs && ofs < \{hi} { (NONE : Option[Permission]) } else { pmap_get(\{b}, mem_access(\{m}))(ofs, k) }))"
}

///|
fn prove_memory() -> Unit raise {
  let tybij = thm("mem_tybij")
  let wf = thm("mem_wf")
  let fields = [thm("mem_contents"), thm("mem_access"), thm("mem_nextblock")]
  let mkmem = thm("mkmem")
  let pairs = [@pair.thm("FST"), @pair.thm("SND")]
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
  let contents_default = lemma(
    "mem_contents_default",
    "∀ m : Mem, ∀ b : Positive, FST(pmap_get(b, mem_contents(m))) == Undef",
    meson([wf_th]),
  )
  let mkmem_fields = lemma(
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
        rw(fields + [@pair.thm("PAIR")]),
      ),
      @decl.once_rewrite_tac(ths([@equal.gsym(@bool.conjunct1(tybij))])),
      @tactics.ap_term_tac,
      asm_rw([@pair.thm("PAIR_EQ")]),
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
  prove_memory_ops(
    mkmem_fields, access_max, noaccess, contents_default, none, first, [po1, po_rules],
  )
  prove_memory_loads()
  prove_memory_store()
  prove_memory_storebytes()
  prove_memory_drop()
  prove_memory_unchanged()
  prove_memory_inj()
  prove_memory_inj_store()
  prove_memory_inj_alloc()
  prove_memory_inj_free_drop()
  prove_memory_extends()
  prove_memory_extends_updates()
  prove_memory_inject()
  prove_memory_inject_pointers()
  prove_memory_inject_areas()
  prove_memory_inject_writes()
  prove_memory_inject_neutral_updates()
  prove_memory_inject_free()
  prove_memory_inject_alloc()
}

///|
/// Memory.v's empty, alloc, unchecked_free and free, and their properties
/// that do not involve load.
fn prove_memory_ops(
  mkmem_fields : @kernel.Thm,
  access_max : @kernel.Thm,
  noaccess : @kernel.Thm,
  contents_default : @kernel.Thm,
  none : @kernel.Thm,
  first : @kernel.Thm,
  po_simp : Array[@kernel.Thm],
) -> Unit raise {
  let wf = thm("mem_wf")
  let po2 = thm("mem_perm_order''")
  let perm = thm("mem_perm")
  let valid_block = thm("mem_valid_block")
  let range_perm = thm("mem_range_perm")
  let valid_access = thm("mem_valid_access")
  let empty = thm("mem_empty")
  let alloc = thm("mem_alloc")
  let unchecked_free = thm("mem_unchecked_free")
  let free = thm("mem_free")
  let gss = @lib.thm("pmap_gss")
  let gso = @lib.thm("pmap_gso")
  let zinit = [@lib.thm("zmap_init"), @lib.thm("imap_init"), @lib.thm("pmap_init"), @pair.thm("FST")]
  let plt_succ = @lib.thm("Plt_succ")
  let plt_strict = @lib.thm("Plt_strict")
  let size_pos = @bool.spec_all(thm("size_chunk_pos"))
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let option_inj = @ind_types.injectivity("option")
  let option_distinct = @ind_types.distinctness("option")
  // the hypothesis h of the goal `h → ..`, through the lemmas `facts`
  // whose antecedent it is, as assumptions
  let from_hyp = (facts : Array[@kernel.Thm]) => seq([
    gens,
    @tactics.disch_then(h => {
      let tacs = []
      for f in facts {
        tacs.push(@tactics.assume_tac(@decl.match_mp(f)(h)))
      }
      seq(tacs)
    }),
  ])
  // the proof fields of empty, alloc and unchecked_free (Coq's obligations)
  let empty_wf = lemma(
    "mem_empty_wf",
    "mem_wf(pmap_init(zmap_init(Undef)), pmap_init((ofs : Int) => (k : Perm_kind) => (NONE : Option[Permission])), XH)",
    rw([wf, @lib.thm("pmap_gi"), po2] + zinit),
  )
  let alloc_wf = lemma(
    "mem_alloc_wf",
    "∀ m : Mem, ∀ lo : Int, ∀ hi : Int, mem_wf(pmap_set(mem_nextblock(m), zmap_init(Undef), mem_contents(m)), pmap_set(mem_nextblock(m), \{alloc_perm("lo", "hi")}, mem_access(m)), pos_succ(mem_nextblock(m)))",
    seq([
      gens,
      rw([wf]),
      @tactics.repeat_tac(@tactics.conj_tac),
      gens,
      @class.asm_cases_tac(tm("(b : Positive) == mem_nextblock(m)")),
      asm_simp([gss, gso, plt_succ, access_max, contents_default] + zinit),
      @tactics.repeat_tac(@class.cond_cases_tac),
      asm_simp([po2] + po_simp),
      meson([noaccess, @lib.thm("Plt_trans_succ")]),
    ]),
  )
  let free_wf = lemma(
    "mem_unchecked_free_wf",
    "∀ m : Mem, ∀ bf : Positive, ∀ lo : Int, ∀ hi : Int, mem_wf(mem_contents(m), pmap_set(bf, \{free_perm("m", "bf", "lo", "hi")}, mem_access(m)), mem_nextblock(m))",
    seq([
      gens,
      rw([wf]),
      @tactics.repeat_tac(@tactics.conj_tac),
      gens,
      @class.asm_cases_tac(tm("(b : Positive) == bf")),
      asm_simp([gss, gso, access_max, contents_default]),
      @tactics.repeat_tac(@class.cond_cases_tac),
      asm_simp([po2, access_max]),
      meson([noaccess]),
    ]),
  )
  let empty_fields = @decl.match_mp(mkmem_fields)(empty_wf)
  let alloc_fields = @decl.match_mp(mkmem_fields)(@bool.spec_all(alloc_wf))
  let free_fields = @decl.match_mp(mkmem_fields)(@bool.spec_all(free_wf))
  // the empty memory state
  let _ = lemma("mem_nextblock_empty", "mem_nextblock(mem_empty) == XH", rw([empty, empty_fields]))
  let perm_empty = lemma(
    "mem_perm_empty",
    "∀ b : Positive, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, !mem_perm(mem_empty, b, ofs, k, p)",
    rw([perm, empty, empty_fields, @lib.thm("pmap_gi"), none]),
  )
  let _ = lemma(
    "mem_valid_access_empty",
    "∀ chunk : Memory_chunk, ∀ b : Positive, ∀ ofs : Int, ∀ p : Permission, !mem_valid_access(mem_empty, chunk, b, ofs, p)",
    seq([rw([valid_access, range_perm]), meson([perm_empty, first])]),
  )
  // alloc, with Coq's section ALLOC: m1, lo, hi, m2, b and its hypothesis
  // ALLOC lead each statement
  let al = "∀ m1 : Mem, ∀ lo : Int, ∀ hi : Int, ∀ m2 : Mem, ∀ b : Positive, mem_alloc(m1, lo, hi) == (m2, b) → "
  let alloc_tac = seq([gens, rw([alloc, @pair.thm("PAIR_EQ")]), strip(), subst_vars(), rw([alloc_fields])])
  let _ = lemma(
    "mem_alloc_contents",
    al + "mem_contents(m2) == pmap_set(b, zmap_init(Undef), mem_contents(m1))",
    alloc_tac,
  )
  let alloc_access = lemma(
    "mem_alloc_access",
    al + "mem_access(m2) == pmap_set(b, \{alloc_perm("lo", "hi")}, mem_access(m1))",
    alloc_tac,
  )
  let nextblock_alloc = lemma(
    "mem_nextblock_alloc",
    al + "mem_nextblock(m2) == pos_succ(mem_nextblock(m1))",
    alloc_tac,
  )
  let alloc_result = lemma("mem_alloc_result", al + "b == mem_nextblock(m1)", alloc_tac)
  let _ = lemma(
    "mem_valid_block_alloc",
    al + "(∀ b' : Positive, mem_valid_block(m1, b') → mem_valid_block(m2, b'))",
    seq([from_hyp([nextblock_alloc]), asm_rw([valid_block]), meson([@lib.thm("Plt_trans_succ")])]),
  )
  let _ = lemma(
    "mem_fresh_block_alloc",
    al + "!mem_valid_block(m1, b)",
    seq([from_hyp([alloc_result]), asm_rw([valid_block, plt_strict])]),
  )
  let _ = lemma(
    "mem_valid_new_block",
    al + "mem_valid_block(m2, b)",
    seq([from_hyp([alloc_result, nextblock_alloc]), asm_rw([valid_block, plt_succ])]),
  )
  let _ = lemma(
    "mem_valid_block_alloc_inv",
    al + "(∀ b' : Positive, mem_valid_block(m2, b') → b' == b || mem_valid_block(m1, b'))",
    seq([from_hyp([alloc_result, nextblock_alloc]), asm_rw([valid_block]), meson([@lib.thm("Plt_succ_inv")])]),
  )
  let by_block = (v : String, b : String, rules : Array[@kernel.Thm]) => seq([
    gens,
    @class.asm_cases_tac(tm("(\{v} : Positive) == \{b}")),
    asm_simp([gss, gso] + rules),
  ])
  let perm_alloc_1 = lemma(
    "mem_perm_alloc_1",
    al + "(∀ b' : Positive, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, mem_perm(m1, b', ofs, k, p) → mem_perm(m2, b', ofs, k, p))",
    seq([
      from_hyp([alloc_result, alloc_access]),
      asm_rw([perm]),
      by_block("b'", "mem_nextblock(m1)", [noaccess, plt_strict, none]),
    ]),
  )
  let perm_alloc_2 = lemma(
    "mem_perm_alloc_2",
    al + "(∀ ofs : Int, ∀ k : Perm_kind, lo <= ofs && ofs < hi → mem_perm(m2, b, ofs, k, Freeable))",
    seq([from_hyp([alloc_result, alloc_access]), asm_rw([perm, gss]), strip(), asm_simp(po_simp)]),
  )
  let perm_alloc_inv = lemma(
    "mem_perm_alloc_inv",
    al + "(∀ b' : Positive, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, mem_perm(m2, b', ofs, k, p) → (if b' == b { lo <= ofs && ofs < hi } else { mem_perm(m1, b', ofs, k, p) }))",
    seq([
      from_hyp([alloc_result, alloc_access]),
      asm_rw([perm]),
      by_block("b'", "mem_nextblock(m1)", []),
      @class.cond_cases_tac,
      asm_simp([none] + po_simp),
    ]),
  )
  let perm_alloc_3 = lemma(
    "mem_perm_alloc_3",
    al + "(∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, mem_perm(m2, b, ofs, k, p) → lo <= ofs && ofs < hi)",
    meson([perm_alloc_inv]),
  )
  let perm_alloc_4 = lemma(
    "mem_perm_alloc_4",
    al + "(∀ b' : Positive, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, mem_perm(m2, b', ofs, k, p) → !(b' == b) → mem_perm(m1, b', ofs, k, p))",
    meson([perm_alloc_inv]),
  )
  let _ = lemma(
    "mem_valid_access_alloc_other",
    al + "(∀ chunk : Memory_chunk, ∀ b' : Positive, ∀ ofs : Int, ∀ p : Permission, mem_valid_access(m1, chunk, b', ofs, p) → mem_valid_access(m2, chunk, b', ofs, p))",
    seq([rw([valid_access, range_perm]), meson([perm_alloc_1])]),
  )
  let _ = lemma(
    "mem_valid_access_alloc_same",
    al + "(∀ chunk : Memory_chunk, ∀ ofs : Int, lo <= ofs → ofs + size_chunk(chunk) <= hi → divides(align_chunk(chunk), ofs) → mem_valid_access(m2, chunk, b, ofs, Freeable))",
    seq([
      rw([valid_access, range_perm]),
      meson([
        perm_alloc_2,
        int_arith_rule(
          "∀ lo : Int, ∀ hi : Int, ∀ ofs : Int, ∀ s : Int, ∀ x : Int, lo <= ofs → ofs + s <= hi → ofs <= x && x < ofs + s → lo <= x && x < hi",
        ),
      ]),
    ]),
  )
  let last = @decl.match_mp(
    int_arith_rule("∀ s : Int, ∀ x : Int, s > int_of_num(0) → x <= x + s - int_of_num(1) && x + s - int_of_num(1) < x + s"),
  )(size_pos)
  let _ = lemma(
    "mem_valid_access_alloc_inv",
    al + "(∀ chunk : Memory_chunk, ∀ b' : Positive, ∀ ofs : Int, ∀ p : Permission, mem_valid_access(m2, chunk, b', ofs, p) → (if b' == b { lo <= ofs && ofs + size_chunk(chunk) <= hi && divides(align_chunk(chunk), ofs) } else { mem_valid_access(m1, chunk, b', ofs, p) }))",
    seq([
      gens,
      @tactics.disch_then(h => {
        let same = @decl.match_mp(perm_alloc_3)(h)
        let other = @decl.match_mp(perm_alloc_4)(h)
        seq([
          rw([valid_access, range_perm]),
          gens,
          @tactics.thenl(@class.asm_cases_tac(tm("(b' : Positive) == b")), @list.List([
            seq([
              subst_vars(),
              rw([]),
              @tactics.strip_tac,
              @tactics.assume_tac(same),
              have("(lo : Int) <= ofs && ofs < hi", meson([first])),
              have(
                "lo <= ofs + size_chunk(chunk) - int_of_num(1) && ofs + size_chunk(chunk) - int_of_num(1) < hi",
                meson([last]),
              ),
              meson([
                int_arith_rule(
                  "∀ lo : Int, ∀ hi : Int, ∀ x : Int, ∀ s : Int, lo <= x && x < hi → lo <= x + s - int_of_num(1) && x + s - int_of_num(1) < hi → lo <= x && x + s <= hi",
                ),
              ]),
            ]),
            seq([asm_rw([]), @tactics.assume_tac(other), meson([])]),
          ])),
        ])
      }),
    ]),
  )
  // free, with Coq's section FREE: m1, bf, lo, hi, m2 and its hypothesis
  // FREE lead each statement
  let _ = lemma(
    "mem_range_perm_free",
    "∀ m1 : Mem, ∀ b : Positive, ∀ lo : Int, ∀ hi : Int, mem_range_perm(m1, b, lo, hi, Cur, Freeable) → (∃ m2 : Mem, mem_free(m1, b, lo, hi) == SOME(m2))",
    seq([strip(), asm_rw([free]), meson([])]),
  )
  let fr = "∀ m1 : Mem, ∀ bf : Positive, ∀ lo : Int, ∀ hi : Int, ∀ m2 : Mem, mem_free(m1, bf, lo, hi) == SOME(m2) → "
  let _ = lemma(
    "mem_free_range_perm",
    fr + "mem_range_perm(m1, bf, lo, hi, Cur, Freeable)",
    seq([gens, rw([free]), @class.cond_cases_tac, asm_rw([option_distinct])]),
  )
  let free_result = lemma(
    "mem_free_result",
    fr + "m2 == mem_unchecked_free(m1, bf, lo, hi)",
    seq([gens, rw([free]), @class.cond_cases_tac, asm_rw([option_distinct, option_inj]), meson([])]),
  )
  let free_tac = seq([
    gens,
    @tactics.disch_then(h => @tactics.subst_all_tac(@decl.match_mp(free_result)(h))),
    rw([unchecked_free, free_fields]),
  ])
  let _ = lemma("mem_nextblock_free", fr + "mem_nextblock(m2) == mem_nextblock(m1)", free_tac)
  let _ = lemma(
    "mem_valid_block_free_1",
    fr + "(∀ b : Positive, mem_valid_block(m1, b) → mem_valid_block(m2, b))",
    seq([free_tac, rw([valid_block, unchecked_free, free_fields])]),
  )
  let _ = lemma(
    "mem_valid_block_free_2",
    fr + "(∀ b : Positive, mem_valid_block(m2, b) → mem_valid_block(m1, b))",
    seq([free_tac, rw([valid_block, unchecked_free, free_fields])]),
  )
  // the permissions after free, which the lemmas below unfold
  let free_perm_th = lemma(
    "mem_free_perm",
    fr + "(∀ b : Positive, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, mem_perm(m2, b, ofs, k, p) == (!(b == bf && lo <= ofs && ofs < hi) && mem_perm(m1, b, ofs, k, p)))",
    seq([
      free_tac,
      rw([perm, unchecked_free, free_fields]),
      by_block("b", "bf", []),
      @tactics.try_tac(@class.cond_cases_tac),
      asm_simp([none]),
    ]),
  )
  let by_free_perm = (rules : Array[@kernel.Thm]) => seq([
    gens,
    @tactics.disch_then(h => rw([@decl.match_mp(free_perm_th)(h)])),
    meson(rules),
  ])
  let lt_le = int_arith_rule("∀ x : Int, ∀ y : Int, (x < y) == !(y <= x)")
  let _ = lemma(
    "mem_perm_free_1",
    fr + "(∀ b : Positive, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, !(b == bf) || ofs < lo || hi <= ofs → mem_perm(m1, b, ofs, k, p) → mem_perm(m2, b, ofs, k, p))",
    seq([
      gens,
      @tactics.disch_then(h => rw([@decl.match_mp(free_perm_th)(h), lt_le])),
      meson([]),
    ]),
  )
  let perm_free_2 = lemma(
    "mem_perm_free_2",
    fr + "(∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, lo <= ofs && ofs < hi → !mem_perm(m2, bf, ofs, k, p))",
    by_free_perm([]),
  )
  let perm_free_3 = lemma(
    "mem_perm_free_3",
    fr + "(∀ b : Positive, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, mem_perm(m2, b, ofs, k, p) → mem_perm(m1, b, ofs, k, p))",
    by_free_perm([]),
  )
  let _ = lemma(
    "mem_perm_free_inv",
    fr + "(∀ b : Positive, ∀ ofs : Int, ∀ k : Perm_kind, ∀ p : Permission, mem_perm(m1, b, ofs, k, p) → (b == bf && lo <= ofs && ofs < hi) || mem_perm(m2, b, ofs, k, p))",
    by_free_perm([]),
  )
  let _ = lemma(
    "mem_valid_access_free_1",
    fr + "(∀ chunk : Memory_chunk, ∀ b : Positive, ∀ ofs : Int, ∀ p : Permission, mem_valid_access(m1, chunk, b, ofs, p) → !(b == bf) || lo >= hi || ofs + size_chunk(chunk) <= lo || hi <= ofs → mem_valid_access(m2, chunk, b, ofs, p))",
    seq([
      gens,
      rw([valid_access, range_perm]),
      @tactics.disch_then(h => rw([@decl.match_mp(free_perm_th)(h)])),
      gens,
      // MESON does better without the equation
      @tactics.spec_tac(tm("(b : Positive) == bf"), tm("(e : Bool)")),
      strip(),
      meson([
        int_arith_rule(
          "∀ lo : Int, ∀ hi : Int, ∀ ofs : Int, ∀ s : Int, ∀ x : Int, lo >= hi || ofs + s <= lo || hi <= ofs → ofs <= x && x < ofs + s → !(lo <= x && x < hi)",
        ),
      ]),
    ]),
  )
  // an access that overlaps [lo, hi) has a byte in it
  let byte_in = @decl.prove(
    tm(
      "∀ lo : Int, ∀ hi : Int, ∀ ofs : Int, ∀ s : Int, s > int_of_num(0) → lo < hi → ofs + s > lo → ofs < hi → (∃ x : Int, ofs <= x && x < ofs + s && lo <= x && x < hi)",
    ),
    seq([
      strip(),
      @tactics.exists_tac(tm("if (ofs : Int) < lo { (lo : Int) } else { ofs }")),
      @class.cond_cases_tac,
      asm_int_arith(),
    ]),
  )
  let va_free_2 = lemma(
    "mem_valid_access_free_2",
    fr + "(∀ chunk : Memory_chunk, ∀ ofs : Int, ∀ p : Permission, lo < hi → ofs + size_chunk(chunk) > lo → ofs < hi → !mem_valid_access(m2, chunk, bf, ofs, p))",
    seq([
      gens,
      @tactics.disch_then(h => @tactics.assume_tac(@decl.match_mp(perm_free_2)(h))),
      rw([valid_access, range_perm]),
      strip(),
      meson([@decl.match_mp(byte_in)(size_pos)]),
    ]),
  )
  let _ = lemma(
    "mem_valid_access_free_inv_1",
    fr + "(∀ chunk : Memory_chunk, ∀ b : Positive, ∀ ofs : Int, ∀ p : Permission, mem_valid_access(m2, chunk, b, ofs, p) → mem_valid_access(m1, chunk, b, ofs, p))",
    seq([rw([valid_access, range_perm]), meson([perm_free_3])]),
  )
  let _ = lemma(
    "mem_valid_access_free_inv_2",
    fr + "(∀ chunk : Memory_chunk, ∀ ofs : Int, ∀ p : Permission, mem_valid_access(m2, chunk, bf, ofs, p) → lo >= hi || ofs + size_chunk(chunk) <= lo || hi <= ofs)",
    meson([
      va_free_2,
      int_arith_rule(
        "∀ lo : Int, ∀ hi : Int, ∀ ofs : Int, ∀ s : Int, lo >= hi || ofs + s <= lo || hi <= ofs || (lo < hi && ofs + s > lo && ofs < hi)",
      ),
    ]),
  )
}

///|
/// Memory.v's getN and setN with their remarks, load, loadv and
/// loadbytes with their properties, and the properties of alloc and free
/// that involve them.
fn prove_memory_loads() -> Unit raise {
  let zm = "(Memval, Ptree_tree[Memval])"
  let getN = thm("mem_getN")
  let setN = thm("mem_setN")
  let load = thm("mem_load")
  let loadbytes = thm("mem_loadbytes")
  let range_perm = thm("mem_range_perm")
  let length = @lists.thm("LENGTH")
  // &(SUC n) is &n + &1
  let suc = @equal.gsym(@int.thm("INT_OF_NUM_SUC"))
  let option_inj = @ind_types.injectivity("option")
  let option_distinct = @ind_types.distinctness("option")
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let int_ge = int_arith_rule("∀ x : Int, ∀ y : Int, (x >= y) == (y <= x)")
  // Z2Nat.id and Z2Nat.inj_add, from Coq's standard library
  let z2nat_id = lemma(
    "Z2Nat_id",
    "∀ n : Int, int_of_num(0) <= n → int_of_num(z_to_nat(n)) == n",
    seq([
      strip(),
      have("max(n, int_of_num(0)) == n", asm_int_arith()),
      asm_rw([@lib.thm("z_to_nat")]),
      @decl.match_mp_tac(@int.thm("INT_OF_NUM_OF_INT")),
      asm_int_arith(),
    ]),
  )
  let z2nat_add = lemma(
    "Z2Nat_inj_add",
    "∀ a : Int, ∀ b : Int, int_of_num(0) <= a → int_of_num(0) <= b → z_to_nat(a + b) == z_to_nat(a) + z_to_nat(b)",
    seq([
      strip(),
      have("int_of_num(0) <= (a : Int) + b", asm_int_arith()),
      @decl.once_rewrite_tac(ths([@equal.gsym(@int.thm("INT_OF_NUM_EQ"))])),
      rw([@equal.gsym(@int.thm("INT_OF_NUM_ADD"))]),
      asm_simp([z2nat_id]),
    ]),
  )
  // getN and setN
  let setN_other = lemma(
    "mem_setN_other",
    "∀ vl : List[Memval], ∀ c : \{zm}, ∀ p : Int, ∀ q : Int, (∀ r : Int, p <= r && r < p + int_of_num(LENGTH(vl)) → !(r == q)) → zmap_get(q, mem_setN(vl, p, c)) == zmap_get(q, c)",
    seq([
      @lists.list_induct_tac,
      rw([setN, length, suc]),
      strip(),
      have(
        "!((q : Int) == p)",
        seq([@tactics.first_assum(th => @tactics.mp_tac(@bool.ispec(tm("(p : Int)"), th))), int_arith()]),
      ),
      have(
        "∀ r : Int, (p : Int) + int_of_num(1) <= r && r < p + int_of_num(1) + int_of_num(LENGTH((t : List[Memval]))) → !(r == q)",
        seq([
          @tactics.gen_tac,
          @tactics.first_assum(th => @tactics.mp_tac(@bool.ispec(tm("(r : Int)"), th))),
          int_arith(),
        ]),
      ),
      asm_simp([@lib.thm("zmap_gso")]),
    ]),
  )
  let setN_outside = lemma(
    "mem_setN_outside",
    "∀ vl : List[Memval], ∀ c : \{zm}, ∀ p : Int, ∀ q : Int, q < p || q >= p + int_of_num(LENGTH(vl)) → zmap_get(q, mem_setN(vl, p, c)) == zmap_get(q, c)",
    seq([strip(), @decl.match_mp_tac(setN_other), strip(), asm_int_arith()]),
  )
  let _ = lemma(
    "mem_getN_setN_same",
    "∀ vl : List[Memval], ∀ p : Int, ∀ c : \{zm}, mem_getN(LENGTH(vl), p, mem_setN(vl, p, c)) == vl",
    seq([
      @lists.list_induct_tac,
      asm_simp([getN, setN, length, setN_outside, @lib.thm("zmap_gss"), int_arith_rule("∀ p : Int, p < p + int_of_num(1)")]),
    ]),
  )
  // the n most recent assumptions, by linear arithmetic
  let last_arith = (n : Int) => {
    let tacs = []
    for _ in 0..<n {
      tacs.push(@tactics.first_x_assum(th => @tactics.mp_tac(th)))
    }
    tacs.push(rw([suc]))
    tacs.push(int_arith())
    seq(tacs)
  }
  let getN_exten = lemma(
    "mem_getN_exten",
    "∀ c1 : \{zm}, ∀ c2 : \{zm}, ∀ n : Num, ∀ p : Int, (∀ i : Int, p <= i && i < p + int_of_num(n) → zmap_get(i, c1) == zmap_get(i, c2)) → mem_getN(n, p, c1) == mem_getN(n, p, c2)",
    seq([
      @tactics.gen_tac,
      @tactics.gen_tac,
      @nums.induct_tac,
      rw([getN, @ind_types.injectivity("list")]),
      strip(),
      @tactics.first_assum(th => @decl.match_mp_tac(th)),
      @tactics.try_tac(last_arith(0)),
      strip(),
      @tactics.first_assum(th => @decl.match_mp_tac(th)),
      last_arith(2),
    ]),
  )
  let intv = [@lib.thm("intv_disjoint"), @lib.thm("intv_In"), @pair.thm("FST"), @pair.thm("SND")]
  let getN_setN_disjoint = lemma(
    "mem_getN_setN_disjoint",
    "∀ vl : List[Memval], ∀ q : Int, ∀ c : \{zm}, ∀ n : Num, ∀ p : Int, intv_disjoint((p, p + int_of_num(n)), (q, q + int_of_num(LENGTH(vl)))) → mem_getN(n, p, mem_setN(vl, q, c)) == mem_getN(n, p, c)",
    seq([
      rw(intv),
      strip(),
      @decl.match_mp_tac(getN_exten),
      strip(),
      @decl.match_mp_tac(setN_other),
      strip(),
      subst_vars(),
      meson([]),
    ]),
  )
  let _ = lemma(
    "mem_getN_setN_outside",
    "∀ vl : List[Memval], ∀ q : Int, ∀ c : \{zm}, ∀ n : Num, ∀ p : Int, p + int_of_num(n) <= q || q + int_of_num(LENGTH(vl)) <= p → mem_getN(n, p, mem_setN(vl, q, c)) == mem_getN(n, p, c)",
    seq([
      strip(),
      @decl.match_mp_tac(getN_setN_disjoint),
      @decl.match_mp_tac(@lib.thm("intv_disjoint_range")),
      asm_rw([@pair.thm("FST"), @pair.thm("SND")]),
    ]),
  )
  let _ = lemma(
    "mem_setN_default",
    "∀ vl : List[Memval], ∀ q : Int, ∀ c : \{zm}, FST(mem_setN(vl, q, c)) == FST(c)",
    seq([
      @lists.list_induct_tac,
      asm_rw([setN, @lib.thm("zmap_set"), @lib.thm("imap_set"), @lib.thm("pmap_set"), @pair.thm("FST")]),
    ]),
  )
  // load
  let ld = "∀ m : Mem, ∀ chunk : Memory_chunk, ∀ b : Positive, ∀ ofs : Int, "
  let valid_access_load = lemma(
    "mem_valid_access_load",
    ld + "mem_valid_access(m, chunk, b, ofs, Readable) → (∃ v : Val, mem_load(chunk, m, b, ofs) == SOME(v))",
    seq([strip(), asm_rw([load]), meson([])]),
  )
  let load_valid_access = lemma(
    "mem_load_valid_access",
    ld + "∀ v : Val, mem_load(chunk, m, b, ofs) == SOME(v) → mem_valid_access(m, chunk, b, ofs, Readable)",
    seq([gens, rw([load]), @class.cond_cases_tac, asm_rw([option_distinct])]),
  )
  let load_result = lemma(
    "mem_load_result",
    "∀ chunk : Memory_chunk, ∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ v : Val, mem_load(chunk, m, b, ofs) == SOME(v) → v == decode_val(chunk, mem_getN(size_chunk_nat(chunk), ofs, pmap_get(b, mem_contents(m))))",
    seq([gens, rw([load]), @class.cond_cases_tac, asm_rw([option_distinct, option_inj]), meson([])]),
  )
  let from_load = (facts : Array[@kernel.Thm]) => seq([
    gens,
    @tactics.disch_then(h => @tactics.subst_all_tac(@decl.match_mp(load_result)(h))),
    rw(facts),
  ])
  let _ = lemma(
    "mem_load_type",
    ld + "∀ v : Val, mem_load(chunk, m, b, ofs) == SOME(v) → val_has_type(v, type_of_chunk(chunk))",
    from_load([thm("decode_val_type")]),
  )
  let _ = lemma(
    "mem_load_xtype",
    ld + "∀ v : Val, mem_load(chunk, m, b, ofs) == SOME(v) → val_has_rettype(v, xtype_of_chunk(chunk))",
    from_load([thm("decode_val_xtype")]),
  )
  let ext = (k : String, n : String) => "v == val_\{k}_ext(int_of_num(\{n}), v)"
  let _ = lemma(
    "mem_load_cast",
    ld + "∀ v : Val, mem_load(chunk, m, b, ofs) == SOME(v) → (match chunk { Mbool => v == val_norm_bool(v); Mint8signed => \{ext("sign", "8")}; Mint8unsigned => \{ext("zero", "8")}; Mint16signed => \{ext("sign", "16")}; Mint16unsigned => \{ext("zero", "16")}; c1 => T })",
    from_load([thm("decode_val_cast")]),
  )
  // the cases of proj_bytes in decode_val
  let decode_cases = (rules : Array[@kernel.Thm]) => seq([
    @tactics.gen_tac,
    rw([thm("decode_val")]),
    @tactics.struct_cases_tac(@bool.ispec(tm("proj_bytes((cl : List[Memval]))"), @ind_types.cases("option"))),
    asm_simp(rules),
    @tactics.try_tac(seq([@class.cond_cases_tac, rw([])])),
  ])
  let same_access = rw([load, thm("mem_valid_access"), thm("size_chunk"), thm("align_chunk"), thm("size_chunk_nat")])
  let _ = lemma(
    "mem_load_bool_int8_unsigned",
    "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, mem_load(Mbool, m, b, ofs) == option_map(val_norm_bool, mem_load(Mint8unsigned, m, b, ofs))",
    seq([
      have(
        "∀ cl : List[Memval], decode_val(Mbool, cl) == val_norm_bool(decode_val(Mint8unsigned, cl))",
        decode_cases([thm("val_norm_bool")]),
      ),
      same_access,
      gens,
      @class.cond_cases_tac,
      asm_rw([@lib.thm("option_map")]),
    ]),
  )
  for bits in ["8", "16"] {
    let _ = lemma(
      "mem_load_int\{bits}_signed_unsigned",
      "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, mem_load(Mint\{bits}signed, m, b, ofs) == option_map(val_sign_ext(int_of_num(\{bits})), mem_load(Mint\{bits}unsigned, m, b, ofs))",
      seq([
        have(
          "∀ cl : List[Memval], decode_val(Mint\{bits}signed, cl) == val_sign_ext(int_of_num(\{bits}), decode_val(Mint\{bits}unsigned, cl))",
          decode_cases([
            thm("val_sign_ext"),
            @lib.thm("integers_sign_ext_zero_ext"),
            int_arith_rule("int_of_num(0) < int_of_num(\{bits})"),
          ]),
        ),
        same_access,
        gens,
        @class.cond_cases_tac,
        asm_rw([@lib.thm("option_map")]),
      ]),
    )
  }
  let _ = lemma(
    "mem_loadv_load",
    "∀ chunk : Memory_chunk, ∀ b : Positive, ∀ ofs : Word[64], ∀ v : Val, ∀ m : Mem, mem_loadv(chunk, m, Vptr(b, ofs)) == SOME(v) → mem_load(chunk, m, b, integers_unsigned(ofs)) == SOME(v)",
    seq([gens, rw([thm("mem_loadv")]), @class.cond_cases_tac, rw([option_distinct])]),
  )
  // loadbytes
  let lb = "∀ m : Mem, ∀ b : Positive, ∀ ofs : Int, "
  let _ = lemma(
    "mem_range_perm_loadbytes",
    lb + "∀ len : Int, mem_range_perm(m, b, ofs, ofs + len, Cur, Readable) → (∃ bytes : List[Memval], mem_loadbytes(m, b, ofs, len) == SOME(bytes))",
    seq([strip(), asm_rw([loadbytes]), meson([])]),
  )
  let lb_range_perm = lemma(
    "mem_loadbytes_range_perm",
    lb + "∀ len : Int, ∀ bytes : List[Memval], mem_loadbytes(m, b, ofs, len) == SOME(bytes) → mem_range_perm(m, b, ofs, ofs + len, Cur, Readable)",
    seq([gens, rw([loadbytes]), @class.cond_cases_tac, asm_rw([option_distinct])]),
  )
  // the bytes loadbytes reads (not in Coq, which unfolds loadbytes)
  let lb_result = @decl.prove(
    tm(
      lb + "∀ n : Int, ∀ bytes : List[Memval], mem_loadbytes(m, b, ofs, n) == SOME(bytes) → bytes == mem_getN(z_to_nat(n), ofs, pmap_get(b, mem_contents(m)))",
    ),
    seq([gens, rw([loadbytes]), @class.cond_cases_tac, asm_rw([option_distinct, option_inj]), meson([])]),
  )
  let _ = lemma(
    "mem_loadbytes_load",
    "∀ chunk : Memory_chunk, " + lb + "∀ bytes : List[Memval], mem_loadbytes(m, b, ofs, size_chunk(chunk)) == SOME(bytes) → divides(align_chunk(chunk), ofs) → mem_load(chunk, m, b, ofs) == SOME(decode_val(chunk, bytes))",
    seq([
      gens,
      rw([loadbytes, load, thm("mem_valid_access"), thm("size_chunk_nat")]),
      @class.cond_cases_tac,
      asm_rw([option_distinct, option_inj]),
      strip(),
      asm_rw([]),
    ]),
  )
  let _ = lemma(
    "mem_load_loadbytes",
    "∀ chunk : Memory_chunk, " + lb + "∀ v : Val, mem_load(chunk, m, b, ofs) == SOME(v) → (∃ bytes : List[Memval], mem_loadbytes(m, b, ofs, size_chunk(chunk)) == SOME(bytes) && v == decode_val(chunk, bytes))",
    seq([
      gens,
      rw([load, loadbytes, thm("mem_valid_access"), thm("size_chunk_nat")]),
      @class.cond_cases_tac,
      asm_rw([option_distinct, option_inj]),
      meson([]),
    ]),
  )
  let getN_length = lemma(
    "mem_getN_length",
    "∀ c : \{zm}, ∀ n : Num, ∀ p : Int, LENGTH(mem_getN(n, p, c)) == n",
    seq([@tactics.gen_tac, @nums.induct_tac, asm_rw([getN, length])]),
  )
  let _ = lemma(
    "mem_loadbytes_length",
    lb + "∀ n : Int, ∀ bytes : List[Memval], mem_loadbytes(m, b, ofs, n) == SOME(bytes) → LENGTH(bytes) == z_to_nat(n)",
    seq([gens, @tactics.disch_then(h => @tactics.subst_all_tac(@decl.match_mp(lb_result)(h))), rw([getN_length])]),
  )
  let _ = lemma(
    "mem_loadbytes_empty",
    lb + "∀ n : Int, n <= int_of_num(0) → mem_loadbytes(m, b, ofs, n) == SOME(NIL)",
    seq([
      strip(),
      have(
        "mem_range_perm(m, b, ofs, ofs + n, Cur, Readable)",
        seq([
          rw([range_perm]),
          meson([int_arith_rule("∀ n : Int, ∀ ofs : Int, ∀ x : Int, n <= int_of_num(0) → !(ofs <= x && x < ofs + n)")]),
        ]),
      ),
      asm_simp([loadbytes, @lib.thm("Z_to_nat_neg"), getN]),
    ]),
  )
  let getN_concat = lemma(
    "mem_getN_concat",
    "∀ c : \{zm}, ∀ n1 : Num, ∀ n2 : Num, ∀ p : Int, mem_getN(n1 + n2, p, c) == APPEND(mem_getN(n1, p, c), mem_getN(n2, p + int_of_num(n1), c))",
    seq([
      @tactics.gen_tac,
      @nums.induct_tac,
      asm_rw([
        getN,
        @arith.thm("ADD_CLAUSES"),
        @lists.thm("APPEND"),
        suc,
        @int.thm("INT_ADD_RID"),
        int_arith_rule("∀ p : Int, ∀ x : Int, p + int_of_num(1) + x == p + (x + int_of_num(1))"),
      ]),
    ]),
  )
  let concat_rules = [loadbytes, z2nat_add, getN_concat, z2nat_id]
  let _ = lemma(
    "mem_loadbytes_concat",
    lb + "∀ n1 : Int, ∀ n2 : Int, ∀ bytes1 : List[Memval], ∀ bytes2 : List[Memval], mem_loadbytes(m, b, ofs, n1) == SOME(bytes1) → mem_loadbytes(m, b, ofs + n1, n2) == SOME(bytes2) → n1 >= int_of_num(0) → n2 >= int_of_num(0) → mem_loadbytes(m, b, ofs, n1 + n2) == SOME(APPEND(bytes1, bytes2))",
    seq([
      gens,
      @tactics.disch_then(h1 => @tactics.disch_then(h2 => seq([
        @tactics.assume_tac(@decl.match_mp(lb_range_perm)(h1)),
        @tactics.assume_tac(@decl.match_mp(lb_range_perm)(h2)),
        @tactics.subst_all_tac(@decl.match_mp(lb_result)(h1)),
        @tactics.subst_all_tac(@decl.match_mp(lb_result)(h2)),
      ]))),
      rw([int_ge]),
      strip(),
      have(
        "mem_range_perm(m, b, ofs, ofs + (n1 + n2), Cur, Readable)",
        meson([
          range_perm,
          int_arith_rule(
            "∀ ofs : Int, ∀ n1 : Int, ∀ n2 : Int, ∀ x : Int, ofs <= x && x < ofs + (n1 + n2) → (ofs <= x && x < ofs + n1) || (ofs + n1 <= x && x < ofs + n1 + n2)",
          ),
        ]),
      ),
      asm_simp(concat_rules),
    ]),
  )
  let _ = lemma(
    "mem_loadbytes_split",
    lb + "∀ n1 : Int, ∀ n2 : Int, ∀ bytes : List[Memval], mem_loadbytes(m, b, ofs, n1 + n2) == SOME(bytes) → n1 >= int_of_num(0) → n2 >= int_of_num(0) → (∃ bytes1 : List[Memval], ∃ bytes2 : List[Memval], mem_loadbytes(m, b, ofs, n1) == SOME(bytes1) && mem_loadbytes(m, b, ofs + n1, n2) == SOME(bytes2) && bytes == APPEND(bytes1, bytes2))",
    seq([
      gens,
      @tactics.disch_then(h => seq([
        @tactics.assume_tac(@decl.match_mp(lb_range_perm)(h)),
        @tactics.subst_all_tac(@decl.match_mp(lb_result)(h)),
      ])),
      rw([int_ge]),
      strip(),
      have(
        "mem_range_perm(m, b, ofs, ofs + n1, Cur, Readable)",
        meson([
          range_perm,
          int_arith_rule(
            "∀ ofs : Int, ∀ n1 : Int, ∀ n2 : Int, ∀ x : Int, int_of_num(0) <= n2 → ofs <= x && x < ofs + n1 → ofs <= x && x < ofs + (n1 + n2)",
          ),
        ]),
      ),
      have(
        "mem_range_perm(m, b, ofs + n1, ofs + n1 + n2, Cur, Readable)",
        meson([
          range_perm,
          int_arith_rule(
            "∀ ofs : Int, ∀ n1 : Int, ∀ n2 : Int, ∀ x : Int, int_of_num(0) <= n1 → ofs + n1 <= x && x < ofs + n1 + n2 → ofs <= x && x < ofs + (n1 + n2)",
          ),
        ]),
      ),
      asm_simp(concat_rules),
      @tactics.try_tac(meson([])),
    ]),
  )
  let _ = lemma(
    "mem_load_rep",
    "∀ ch : Memory_chunk, ∀ m1 : Mem, ∀ m2 : Mem, ∀ b : Positive, ∀ ofs : Int, ∀ v1 : Val, ∀ v2 : Val, (∀ z : Int, int_of_num(0) <= z && z < size_chunk(ch) → zmap_get(ofs + z, pmap_get(b, mem_contents(m1))) == zmap_get(ofs + z, pmap_get(b, mem_contents(m2)))) → mem_load(ch, m1, b, ofs) == SOME(v1) → mem_load(ch, m2, b, ofs) == SOME(v2) → v1 == v2",
    seq([
      gens,
      @tactics.disch_then(hz => @tactics.disch_then(h1 => @tactics.disch_then(h2 => seq([
        @tactics.assume_tac(hz),
        @tactics.subst_all_tac(@decl.match_mp(load_result)(h1)),
        @tactics.subst_all_tac(@decl.match_mp(load_result)(h2)),
      ])))),
      @tactics.ap_term_tac,
      @decl.match_mp_tac(getN_exten),
      strip(),
      have(
        "int_of_num(0) <= (i : Int) - ofs && i - ofs < int_of_num(size_chunk_nat(ch))",
        last_arith(2),
      ),
      @tactics.first_x_assum(th => @tactics.mp_tac(
        @decl.rewrite_rule(ths([thm("size_chunk_conv")]))(@bool.ispec(tm("(i : Int) - ofs"), th)),
      )),
      rw([int_arith_rule("∀ a : Int, ∀ b : Int, a + (b - a) == b")]),
      asm_rw([]),
    ]),
  )
  prove_memory_alloc_free_loads(load_valid_access, valid_access_load, load_result, lb_result, lb_range_perm)
}

///|
/// The properties of alloc and free (sections ALLOC and FREE) that
/// involve load and loadbytes.
fn prove_memory_alloc_free_loads(
  load_valid_access : @kernel.Thm,
  valid_access_load : @kernel.Thm,
  load_result : @kernel.Thm,
  lb_result : @kernel.Thm,
  lb_range_perm : @kernel.Thm,
) -> Unit raise {
  let load = thm("mem_load")
  let loadbytes = thm("mem_loadbytes")
  let range_perm = thm("mem_range_perm")
  let pmap_gso = @lib.thm("pmap_gso")
  let pmap_gss = @lib.thm("pmap_gss")
  let option_inj = @ind_types.injectivity("option")
  let option_distinct = @ind_types.distinctness("option")
  let po_rules = thm("perm_order_rules")
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  // the facts `facts` of the hypothesis h of the goal `h → ..`, as
  // assumptions
  let from_hyp = (facts : Array[(@kernel.Thm) -> @kernel.Thm raise]) => seq([
    gens,
    @tactics.disch_then(h => {
      let tacs = []
      for f in facts {
        tacs.push(@tactics.assume_tac(f(h)))
      }
      seq(tacs)
    }),
  ])
  let mp = (th : @kernel.Thm) => (h : @kernel.Thm) => @decl.match_mp(th)(h)
  // b' is not the block alloc returns, when it is valid before
  let not_new = have(
    "!((b' : Positive) == b)",
    seq([strip(), subst_vars(), meson([])]),
  )
  // alloc
  let al = "∀ m1 : Mem, ∀ lo : Int, ∀ hi : Int, ∀ m2 : Mem, ∀ b : Positive, mem_alloc(m1, lo, hi) == (m2, b) → "
  let load_alloc_unchanged = lemma(
    "mem_load_alloc_unchanged",
    al + "(∀ chunk : Memory_chunk, ∀ b' : Positive, ∀ ofs : Int, mem_valid_block(m1, b') → mem_load(chunk, m2, b', ofs) == mem_load(chunk, m1, b', ofs))",
    seq([
      from_hyp([
        mp(thm("mem_valid_access_alloc_other")),
        mp(thm("mem_valid_access_alloc_inv")),
        mp(thm("mem_alloc_contents")),
        mp(thm("mem_fresh_block_alloc")),
      ]),
      strip(),
      not_new,
      have(
        "mem_valid_access(m2, chunk, b', ofs, Readable) == mem_valid_access(m1, chunk, b', ofs, Readable)",
        meson([]),
      ),
      asm_simp([load, pmap_gso]),
    ]),
  )
  let load_alloc_same = lemma(
    "mem_load_alloc_same",
    al + "(∀ chunk : Memory_chunk, ∀ ofs : Int, ∀ v : Val, mem_load(chunk, m2, b, ofs) == SOME(v) → v == Vundef)",
    seq([
      from_hyp([mp(thm("mem_alloc_contents"))]),
      gens,
      @tactics.disch_then(h => @tactics.subst_all_tac(@decl.match_mp(load_result)(h))),
      @tactics.strip_assume_tac(@bool.ispec(tm("(chunk : Memory_chunk)"), thm("size_chunk_nat_pos"))),
      asm_rw([pmap_gss, thm("mem_getN"), @lib.thm("zmap_gi"), thm("decode_val_undef")]),
    ]),
  )
  let _ = lemma(
    "mem_load_alloc_other",
    al + "(∀ chunk : Memory_chunk, ∀ b' : Positive, ∀ ofs : Int, ∀ v : Val, mem_load(chunk, m1, b', ofs) == SOME(v) → mem_load(chunk, m2, b', ofs) == SOME(v))",
    seq([
      from_hyp([mp(load_alloc_unchanged)]),
      strip(),
      have(
        "mem_valid_block(m1, b')",
        meson([load_valid_access, thm("mem_valid_access_valid_block"), thm("mem_valid_access_implies"), po_rules]),
      ),
      asm_simp([]),
    ]),
  )
  let _ = lemma(
    "mem_load_alloc_same'",
    al + "(∀ chunk : Memory_chunk, ∀ ofs : Int, lo <= ofs → ofs + size_chunk(chunk) <= hi → divides(align_chunk(chunk), ofs) → mem_load(chunk, m2, b, ofs) == SOME(Vundef))",
    seq([
      from_hyp([mp(thm("mem_valid_access_alloc_same")), mp(load_alloc_same)]),
      strip(),
      have(
        "mem_valid_access(m2, chunk, b, ofs, Readable)",
        meson([thm("mem_valid_access_implies"), po_rules]),
      ),
      @tactics.thenl(
        @tactics.subgoal_then(
          tm("∃ v : Val, mem_load(chunk, m2, b, ofs) == SOME(v)"),
          th => @tactics.strip_assume_tac(th),
        ),
        @list.List([meson([valid_access_load]), @tactics.all_tac]),
      ),
      asm_rw([option_inj]),
      // chunk and ofs are not in the conclusion v == Vundef
      @tactics.first_x_assum(th => @decl.match_mp_tac(th)),
      meson([]),
    ]),
  )
  let _ = lemma(
    "mem_loadbytes_alloc_unchanged",
    al + "(∀ b' : Positive, ∀ ofs : Int, ∀ n : Int, mem_valid_block(m1, b') → mem_loadbytes(m2, b', ofs, n) == mem_loadbytes(m1, b', ofs, n))",
    seq([
      from_hyp([
        mp(thm("mem_perm_alloc_1")),
        mp(thm("mem_perm_alloc_4")),
        mp(thm("mem_alloc_contents")),
        mp(thm("mem_fresh_block_alloc")),
      ]),
      strip(),
      not_new,
      have(
        "mem_range_perm(m2, b', ofs, ofs + n, Cur, Readable) == mem_range_perm(m1, b', ofs, ofs + n, Cur, Readable)",
        seq([rw([range_perm]), meson([])]),
      ),
      asm_simp([loadbytes, pmap_gso]),
    ]),
  )
  let _ = lemma(
    "mem_loadbytes_alloc_same",
    al + "(∀ n : Int, ∀ ofs : Int, ∀ bytes : List[Memval], ∀ byte : Memval, mem_loadbytes(m2, b, ofs, n) == SOME(bytes) → MEM(byte, bytes) → byte == Undef)",
    seq([
      from_hyp([mp(thm("mem_alloc_contents"))]),
      gens,
      @tactics.disch_then(h => @tactics.subst_all_tac(@decl.match_mp(lb_result)(h))),
      asm_rw([pmap_gss]),
      @tactics.spec_tac(tm("(ofs : Int)"), tm("(p : Int)")),
      @tactics.spec_tac(tm("z_to_nat(n)"), tm("(k : Num)")),
      @nums.induct_tac,
      asm_rw([thm("mem_getN"), @lists.thm("MEM"), @lib.thm("zmap_gi")]),
      meson([]),
    ]),
  )
  // free
  let fr = "∀ m1 : Mem, ∀ bf : Positive, ∀ lo : Int, ∀ hi : Int, ∀ m2 : Mem, mem_free(m1, bf, lo, hi) == SOME(m2) → "
  // free leaves the contents
  let free_fields = @decl.match_mp(thm("mem_mkmem_fields"))(@bool.spec_all(thm("mem_unchecked_free_wf")))
  let contents_free = (h : @kernel.Thm) => @decl.rewrite_rule(ths([thm("mem_unchecked_free"), free_fields]))(
    @equal.ap_term(tm("mem_contents"), @decl.match_mp(thm("mem_free_result"))(h)),
  )
  let _ = lemma(
    "mem_load_free",
    fr + "(∀ chunk : Memory_chunk, ∀ b : Positive, ∀ ofs : Int, !(b == bf) || lo >= hi || ofs + size_chunk(chunk) <= lo || hi <= ofs → mem_load(chunk, m2, b, ofs) == mem_load(chunk, m1, b, ofs))",
    seq([
      from_hyp([mp(thm("mem_valid_access_free_1")), mp(thm("mem_valid_access_free_inv_1")), contents_free]),
      gens,
      @tactics.disch_tac,
      have(
        "mem_valid_access(m2, chunk, b, ofs, Readable) == mem_valid_access(m1, chunk, b, ofs, Readable)",
        meson([]),
      ),
      asm_simp([load]),
    ]),
  )
  let _ = lemma(
    "mem_load_free_2",
    fr + "(∀ chunk : Memory_chunk, ∀ b : Positive, ∀ ofs : Int, ∀ v : Val, mem_load(chunk, m2, b, ofs) == SOME(v) → mem_load(chunk, m1, b, ofs) == SOME(v))",
    seq([
      from_hyp([mp(thm("mem_valid_access_free_inv_1")), contents_free]),
      gens,
      @tactics.disch_then(h => seq([
        @tactics.assume_tac(@decl.match_mp(load_valid_access)(h)),
        @tactics.subst_all_tac(@decl.match_mp(load_result)(h)),
      ])),
      have("mem_valid_access(m1, chunk, b, ofs, Readable)", meson([])),
      asm_simp([load]),
    ]),
  )
  let _ = lemma(
    "mem_loadbytes_free",
    fr + "(∀ b : Positive, ∀ ofs : Int, ∀ n : Int, !(b == bf) || lo >= hi || ofs + n <= lo || hi <= ofs → mem_loadbytes(m2, b, ofs, n) == mem_loadbytes(m1, b, ofs, n))",
    seq([
      gens,
      rw([loadbytes, range_perm]),
      @tactics.disch_then(h => seq([
        rw([@decl.match_mp(thm("mem_free_perm"))(h)]),
        @tactics.assume_tac(contents_free(h)),
      ])),
      gens,
      // MESON does better without the equation
      @tactics.spec_tac(tm("(b : Positive) == bf"), tm("(e : Bool)")),
      @tactics.gen_tac,
      @tactics.disch_tac,
      have(
        "(∀ x : Int, ofs <= x && x < ofs + n → !(e && lo <= x && x < hi) && mem_perm(m1, b, x, Cur, Readable)) == (∀ x : Int, ofs <= x && x < ofs + n → mem_perm(m1, b, x, Cur, Readable))",
        meson([
          int_arith_rule(
            "∀ lo : Int, ∀ hi : Int, ∀ ofs : Int, ∀ s : Int, ∀ x : Int, lo >= hi || ofs + s <= lo || hi <= ofs → ofs <= x && x < ofs + s → !(lo <= x && x < hi)",
          ),
        ]),
      ),
      asm_simp([]),
    ]),
  )
  let _ = lemma(
    "mem_loadbytes_free_2",
    fr + "(∀ b : Positive, ∀ ofs : Int, ∀ n : Int, ∀ bytes : List[Memval], mem_loadbytes(m2, b, ofs, n) == SOME(bytes) → mem_loadbytes(m1, b, ofs, n) == SOME(bytes))",
    seq([
      from_hyp([mp(thm("mem_perm_free_3")), contents_free]),
      gens,
      @tactics.disch_then(h => seq([
        @tactics.assume_tac(@decl.match_mp(lb_range_perm)(h)),
        @tactics.subst_all_tac(@decl.match_mp(lb_result)(h)),
      ])),
      have("mem_range_perm(m1, b, ofs, ofs + n, Cur, Readable)", meson([range_perm])),
      asm_simp([loadbytes]),
    ]),
  )
}

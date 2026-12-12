// CompCert's common/Memdata.v (v3.18): memory chunks, memory values, and the
// encoding and decoding of values as lists of memory values.
//
// Differences from Coq:
// - byte is Word[8] (lib/integers.mbt), and Byte.x is integers_x at that
//   type. Z.divide a b is HOL's int_divides(a, b) (b == a * x for some x).
// - quantity_eq, Val.eq and Nat.eqb are HOL's equality. Coq's
//   List.repeat x n is REPLICATE(n, x).
// - proj_bytes and check_value are primitive recursive (on the list and on
//   n), with Coq's nested patterns as a match on the head.
// - Nat2Z_id (Coq's Nat2Z.id, from the standard library) and Z_mod_small
//   and Z_mod_lt (Coq's Z.mod_small and Z_mod_lt) are proved here, as are
//   helpers that Coq gets by computation: two_p_bytes_S (two_p(8 (n + 1))
//   is 256 two_p(8 n)), two_p_bytes_pos, byte_unsigned_repr_eq
//   (integers_unsigned_repr_eq at Word[8], with the modulus 256),
//   inj_value_rec_length, and the tactic divides_num (int_divides on
//   numerals).
// - decode_encode_val (a Prop by a match on v1, chunk1 and chunk2) is
//   defined by one equation per constructor of v1, each a match on
//   (chunk1, chunk2) with the or-patterns written out. decode_val_cast's
//   `let v := decode_val chunk l` is written out. The helpers
//   proj_bytes_replicate_undef and proj_value_replicate_undef (a list of
//   Undef holds no bytes and no value) stand for Coq's computation.
// - memval_lessdef takes its arguments (Coq's is memval_inject inject_id).
//   The helpers memval_inject_undef_l, memval_inject_byte_l and
//   memval_inject_frag_l stand for Coq's inversion of memval_inject on its
//   left value, val_inject_determ (an injection maps a defined value to
//   one value) for its inversion of two val_injects, and encode_val_undef
//   (encode_val at Vundef, by chunk) for its computation.
//   check_value_undef's `= false` is a negation.
// - The shapes of encodings and decodings are in memdata_shape.mbt.
// - Not ported: the lemmas that break a 64-bit access into two 32-bit ones
//   (int_of_bytes_append, length_proj_bytes, proj_bytes_append,
//   decode_val_int64, bytes_of_int_append, bytes_of_int64 and
//   encode_val_int64). decode_val_int64 and encode_val_int64 assume
//   Archi.ptr64 = false, and the port fixes ptr64 to true (archi.mbt); the
//   other five serve only their proofs.

///|
fn define_memdata() -> Unit raise {
  let _ = def(
    "size_chunk",
    "(size_chunk : (Memory_chunk) -> Int)(Mbool) == int_of_num(1) && size_chunk(Mint8signed) == int_of_num(1) && size_chunk(Mint8unsigned) == int_of_num(1) && size_chunk(Mint16signed) == int_of_num(2) && size_chunk(Mint16unsigned) == int_of_num(2) && size_chunk(Mint32) == int_of_num(4) && size_chunk(Mint64) == int_of_num(8) && size_chunk(Mfloat32) == int_of_num(4) && size_chunk(Mfloat64) == int_of_num(8) && size_chunk(Many32) == int_of_num(4) && size_chunk(Many64) == int_of_num(8)",
  )
  let _ = def(
    "size_chunk_nat",
    "∀ chunk : Memory_chunk, size_chunk_nat(chunk) == z_to_nat(size_chunk(chunk))",
  )
  let _ = def(
    "align_chunk",
    "(align_chunk : (Memory_chunk) -> Int)(Mbool) == int_of_num(1) && align_chunk(Mint8signed) == int_of_num(1) && align_chunk(Mint8unsigned) == int_of_num(1) && align_chunk(Mint16signed) == int_of_num(2) && align_chunk(Mint16unsigned) == int_of_num(2) && align_chunk(Mint32) == int_of_num(4) && align_chunk(Mint64) == archi_align_int64 && align_chunk(Mfloat32) == int_of_num(4) && align_chunk(Mfloat64) == archi_align_float64 && align_chunk(Many32) == int_of_num(4) && align_chunk(Many64) == max(archi_align_int64, archi_align_float64)",
  )
  let _ = def(
    "min_safe_alignment",
    "∀ sz : Int, min_safe_alignment(sz) == (if sz < int_of_num(2) { int_of_num(1) } else { if sz < int_of_num(4) { int_of_num(2) } else { if sz < int_of_num(8) { int_of_num(4) } else { int_of_num(8) } } })",
  )
  let _ = datatype("quantity", "enum Quantity { Q32; Q64 }")
  let _ = def(
    "size_quantity_nat",
    "(size_quantity_nat : (Quantity) -> Num)(Q32) == 4 && size_quantity_nat(Q64) == 8",
  )
  let _ = datatype(
    "memval",
    "enum Memval { Undef; Byte(Word[8]); Fragment(Val, Quantity, Num) }",
  )
  // encoding and decoding integers
  let _ = def(
    "bytes_of_int",
    "(bytes_of_int : (Num, Int) -> List[Word[8]])(0, x) == NIL && bytes_of_int(SUC(m), x) == CONS(integers_repr(x), bytes_of_int(m, zdiv(x, int_of_num(256))))",
  )
  let _ = def(
    "int_of_bytes",
    "(int_of_bytes : (List[Word[8]]) -> Int)(NIL) == int_of_num(0) && int_of_bytes(CONS(b, l)) == integers_unsigned(b) + int_of_bytes(l) * int_of_num(256)",
  )
  let _ = def(
    "rev_if_be",
    "∀ l : List[Word[8]], rev_if_be(l) == (if archi_big_endian { REVERSE(l) } else { l })",
  )
  let _ = def(
    "encode_int",
    "∀ sz : Num, ∀ x : Int, encode_int(sz, x) == rev_if_be(bytes_of_int(sz, x))",
  )
  let _ = def("decode_int", "∀ b : List[Word[8]], decode_int(b) == int_of_bytes(rev_if_be(b))")
  // encoding and decoding values
  let _ = def("inj_bytes", "∀ bl : List[Word[8]], inj_bytes(bl) == MAP(Byte, bl)")
  let _ = def(
    "proj_bytes",
    "(proj_bytes : (List[Memval]) -> Option[List[Word[8]]])(NIL) == SOME(NIL) && proj_bytes(CONS(mv, vl)) == (match mv { Byte(b) => (match proj_bytes(vl) { NONE => NONE; SOME(bl) => SOME(CONS(b, bl)) }); w => NONE })",
  )
  let _ = def(
    "inj_value_rec",
    "(inj_value_rec : (Num, Val, Quantity) -> List[Memval])(0, v, q) == NIL && inj_value_rec(SUC(m), v, q) == CONS(Fragment(v, q, m), inj_value_rec(m, v, q))",
  )
  let _ = def(
    "inj_value",
    "∀ q : Quantity, ∀ v : Val, inj_value(q, v) == inj_value_rec(size_quantity_nat(q), v, q)",
  )
  let _ = def(
    "check_value",
    "(check_value : (Num, Val, Quantity, List[Memval]) -> Bool)(0, v, q, vl) == (match vl { NIL => T; w => F }) && check_value(SUC(m), v, q, vl) == (match vl { CONS(Fragment(v1, q1, m1), vl1) => v == v1 && q == q1 && m == m1 && check_value(m, v, q, vl1); w => F })",
  )
  let _ = def(
    "proj_value",
    "∀ q : Quantity, ∀ vl : List[Memval], proj_value(q, vl) == (match vl { CONS(Fragment(v, q1, n), vl1) => (if check_value(size_quantity_nat(q), v, q, vl) { v } else { Vundef }); w => Vundef })",
  )
  let int_bytes = (n : String, x : String) => "inj_bytes(encode_int(\{n}, integers_unsigned(\{x})))"
  let _ = def(
    "encode_val",
    "∀ chunk : Memory_chunk, ∀ v : Val, encode_val(chunk, v) == (match (v, chunk) { (Vint(n), Mbool) => \{int_bytes("1", "n")}; (Vint(n), Mint8signed) => \{int_bytes("1", "n")}; (Vint(n), Mint8unsigned) => \{int_bytes("1", "n")}; (Vint(n), Mint16signed) => \{int_bytes("2", "n")}; (Vint(n), Mint16unsigned) => \{int_bytes("2", "n")}; (Vint(n), Mint32) => \{int_bytes("4", "n")}; (Vptr(b, ofs), Mint32) => (if archi_ptr64 { REPLICATE(4, Undef) } else { inj_value(Q32, v) }); (Vlong(n1), Mint64) => \{int_bytes("8", "n1")}; (Vptr(b, ofs), Mint64) => (if archi_ptr64 { inj_value(Q64, v) } else { REPLICATE(8, Undef) }); (Vsingle(f1), Mfloat32) => \{int_bytes("4", "float32_to_bits(f1)")}; (Vfloat(f), Mfloat64) => \{int_bytes("8", "float_to_bits(f)")}; (v1, Many32) => inj_value(Q32, v); (v1, Many64) => inj_value(Q64, v); (v1, c1) => REPLICATE(size_chunk_nat(chunk), Undef) })",
  )
  let r = "integers_repr(decode_int(bl))"
  let _ = def(
    "decode_val",
    "∀ chunk : Memory_chunk, ∀ vl : List[Memval], decode_val(chunk, vl) == (match proj_bytes(vl) { SOME(bl) => (match chunk { Mbool => val_norm_bool(Vint(integers_zero_ext(int_of_num(8), \{r}))); Mint8signed => Vint(integers_sign_ext(int_of_num(8), \{r})); Mint8unsigned => Vint(integers_zero_ext(int_of_num(8), \{r})); Mint16signed => Vint(integers_sign_ext(int_of_num(16), \{r})); Mint16unsigned => Vint(integers_zero_ext(int_of_num(16), \{r})); Mint32 => Vint(\{r}); Mint64 => Vlong(\{r}); Mfloat32 => Vsingle(float32_of_bits(\{r})); Mfloat64 => Vfloat(float_of_bits(\{r})); Many32 => Vundef; Many64 => Vundef }); NONE => (match chunk { Mint32 => (if archi_ptr64 { Vundef } else { val_load_result(chunk, proj_value(Q32, vl)) }); Many32 => val_load_result(chunk, proj_value(Q32, vl)); Mint64 => (if archi_ptr64 { val_load_result(chunk, proj_value(Q64, vl)) } else { Vundef }); Many64 => val_load_result(chunk, proj_value(Q64, vl)); c1 => Vundef }) })",
  )
}

///|
/// Memdata.v lines 511-548: what decode_val gives back after encode_val, as
/// a relation between the value stored, the two chunks and the value read.
fn define_memdata_decode_encode() -> Unit raise {
  let all = [
    "Mbool", "Mint8signed", "Mint8unsigned", "Mint16signed", "Mint16unsigned", "Mint32",
    "Mint64", "Mfloat32", "Mfloat64", "Many32", "Many64",
  ]
  let except = (xs : Array[String]) => all.filter(c => !xs.contains(c))
  // arms of `match (c1, c2)`: (c1s, c2s or [] for any, the relation)
  let arms = (rows : Array[(Array[String], Array[String], String)], dflt : String) => {
    let out = []
    for row in rows {
      let (c1s, c2s, rel) = row
      for c1 in c1s {
        if c2s.is_empty() {
          out.push("(\{c1}, e2) => \{rel}")
        } else {
          for c2 in c2s {
            out.push("(\{c1}, \{c2}) => \{rel}")
          }
        }
      }
    }
    out.push("(e1, e2) => \{dflt}")
    "(match (c1, c2) { " + out.join("; ") + " })"
  }
  let small = ["Mbool", "Mint8signed", "Mint8unsigned"]
  let vint = arms(
    [
      (small, ["Mint8signed"], "v2 == Vint(integers_sign_ext(int_of_num(8), n))"),
      (small, ["Mint8unsigned"], "v2 == Vint(integers_zero_ext(int_of_num(8), n))"),
      (small, ["Mbool"], "v2 == val_norm_bool(Vint(integers_zero_ext(int_of_num(8), n)))"),
      (["Mint16signed", "Mint16unsigned"], ["Mint16signed"], "v2 == Vint(integers_sign_ext(int_of_num(16), n))"),
      (["Mint16signed", "Mint16unsigned"], ["Mint16unsigned"], "v2 == Vint(integers_zero_ext(int_of_num(16), n))"),
      (["Mint32"], ["Mint32"], "v2 == Vint(n)"),
      (["Many32"], ["Many32"], "v2 == Vint(n)"),
      (["Mint32"], ["Mfloat32"], "v2 == Vsingle(float32_of_bits(n))"),
      (["Many64"], ["Many64"], "v2 == Vint(n)"),
      (["Mint64", "Mfloat32", "Mfloat64", "Many64"], [], "v2 == Vundef"),
    ],
    "T",
  )
  let p32 = "v2 == (if archi_ptr64 { Vundef } else { Vptr(b, ofs) })"
  let p64 = "v2 == (if archi_ptr64 { Vptr(b, ofs) } else { Vundef })"
  let vptr = arms(
    [
      (["Mint32", "Many32"], ["Mint32", "Many32"], p32),
      (["Mint64"], ["Mint64", "Many64"], p64),
      (["Many64"], ["Many64"], "v2 == Vptr(b, ofs)"),
      (["Many64"], ["Mint64"], p64),
    ],
    "v2 == Vundef",
  )
  let vlong = arms(
    [
      (["Mint64"], ["Mint64"], "v2 == Vlong(n)"),
      (["Mint64"], ["Mfloat64"], "v2 == Vfloat(float_of_bits(n))"),
      (["Many64"], ["Many64"], "v2 == Vlong(n)"),
      (except(["Mint64", "Many64"]), [], "v2 == Vundef"),
    ],
    "T",
  )
  let vfloat = arms(
    [
      (["Mfloat64"], ["Mfloat64"], "v2 == Vfloat(f)"),
      (["Mfloat64"], ["Mint64"], "v2 == Vlong(float_to_bits(f))"),
      (["Many64"], ["Many64"], "v2 == Vfloat(f)"),
      (except(["Mfloat64", "Many64"]), [], "v2 == Vundef"),
    ],
    "T",
  )
  let vsingle = arms(
    [
      (["Mfloat32"], ["Mfloat32"], "v2 == Vsingle(f)"),
      (["Mfloat32"], ["Mint32"], "v2 == Vint(float32_to_bits(f))"),
      (["Many32"], ["Many32"], "v2 == Vsingle(f)"),
      (["Many64"], ["Many64"], "v2 == Vsingle(f)"),
      (except(["Mfloat32", "Many32"]), [], "v2 == Vundef"),
    ],
    "T",
  )
  let d = "decode_encode_val"
  let _ = def(
    d,
    "(\{d} : (Val, Memory_chunk, Memory_chunk, Val) -> Bool)(Vundef, c1, c2, v2) == (v2 == Vundef) && \{d}(Vint(n), c1, c2, v2) == \{vint} && \{d}(Vlong(n1), c1, c2, v2) == \{vlong.replace_all(old="(n)", new="(n1)")} && \{d}(Vfloat(f), c1, c2, v2) == \{vfloat} && \{d}(Vsingle(f1), c1, c2, v2) == \{vsingle.replace_all(old="(f)", new="(f1)")} && \{d}(Vptr(b, ofs), c1, c2, v2) == \{vptr}",
  )
}

///|
/// For a goal `int_divides(int_of_num(a), int_of_num(b))` with a dividing
/// b: the witness b div a, and the arithmetic.
fn divides_num() -> @tactics.Tactic {
  g => {
    let divides = @int.thm("int_divides")
    let (_, args) = @basics.strip_comb(g.1)
    let (a, b) = match args {
      More(a, tail=More(b, tail=Empty)) => (a, b)
      _ => raise Failure("divides_num: not int_divides(a, b)")
    }
    seq([
      rw([divides]),
      @tactics.exists_tac(tm("div(\{show(b)}, \{show(a)})")),
      @tactics.conv_tac(@int.int_reduce_conv),
    ])(g)
  }
}

///|
fn prove_memdata() -> Unit raise {
  let ptr64 = thm("archi_ptr64")
  let cases_on = (v : String, ty : String, name : String) => @tactics.struct_cases_tac(
    @bool.ispec(tm("(\{v} : \{ty})"), @ind_types.cases(name)),
  )
  let chunk_cases = seq([@tactics.gen_tac, cases_on("chunk", "Memory_chunk", "memory_chunk")])
  let reduce = @tactics.conv_tac(@int.int_reduce_conv)
  let size_chunk = thm("size_chunk")
  let size_chunk_nat = thm("size_chunk_nat")
  let nat2z = lemma(
    "Nat2Z_id",
    "∀ n : Num, z_to_nat(int_of_num(n)) == n",
    rw([
      thm("z_to_nat"),
      int_arith_rule("∀ n : Num, max(int_of_num(n), int_of_num(0)) == int_of_num(n)"),
      @int.thm("NUM_OF_INT_OF_NUM"),
    ]),
  )
  let _ = lemma(
    "size_chunk_pos",
    "∀ chunk : Memory_chunk, size_chunk(chunk) > int_of_num(0)",
    seq([chunk_cases, rw([size_chunk]), reduce]),
  )
  let _ = lemma(
    "size_chunk_conv",
    "∀ chunk : Memory_chunk, size_chunk(chunk) == int_of_num(size_chunk_nat(chunk))",
    seq([chunk_cases, rw([size_chunk_nat, size_chunk, nat2z])]),
  )
  let _ = lemma(
    "size_chunk_nat_pos",
    "∀ chunk : Memory_chunk, ∃ n : Num, size_chunk_nat(chunk) == SUC(n)",
    seq([
      @tactics.gen_tac,
      @tactics.exists_tac(tm("size_chunk_nat((chunk : Memory_chunk)) - 1")),
      cases_on("chunk", "Memory_chunk", "memory_chunk"),
      rw([size_chunk_nat, size_chunk, nat2z]),
      arith(),
    ]),
  )
  let _ = lemma(
    "size_chunk_Mptr",
    "size_chunk(mptr) == (if archi_ptr64 { int_of_num(8) } else { int_of_num(4) })",
    rw([thm("mptr"), ptr64, size_chunk]),
  )
  let align_chunk = thm("align_chunk")
  let aligns = [
    align_chunk,
    thm("archi_align_int64"),
    thm("archi_align_float64"),
    int_arith_rule("max(int_of_num(8), int_of_num(8)) == int_of_num(8)"),
  ]
  let _ = lemma(
    "align_chunk_pos",
    "∀ chunk : Memory_chunk, align_chunk(chunk) > int_of_num(0)",
    seq([chunk_cases, rw(aligns), reduce]),
  )
  let _ = lemma(
    "align_chunk_Mptr",
    "align_chunk(mptr) == (if archi_ptr64 { int_of_num(8) } else { int_of_num(4) })",
    rw([thm("mptr"), ptr64] + aligns),
  )
  let _ = lemma(
    "align_size_chunk_divides",
    "∀ chunk : Memory_chunk, int_divides(align_chunk(chunk), size_chunk(chunk))",
    seq([chunk_cases, rw([size_chunk] + aligns), divides_num()]),
  )
  let _ = lemma(
    "align_le_divides",
    "∀ chunk1 : Memory_chunk, ∀ chunk2 : Memory_chunk, align_chunk(chunk1) <= align_chunk(chunk2) → int_divides(align_chunk(chunk1), align_chunk(chunk2))",
    seq([
      @tactics.gen_tac,
      cases_on("chunk1", "Memory_chunk", "memory_chunk"),
      @tactics.gen_tac,
      cases_on("chunk2", "Memory_chunk", "memory_chunk"),
      rw(aligns),
      reduce,
      rw([]),
      divides_num(),
    ]),
  )
  let _ = lemma(
    "align_chunk_max",
    "∀ chunk : Memory_chunk, int_divides(align_chunk(chunk), int_of_num(8))",
    seq([chunk_cases, rw(aligns), divides_num()]),
  )
  let min_safe = thm("min_safe_alignment")
  // the branches of min_safe_alignment whose conditions contradict
  let contr = @tactics.try_tac(seq([have("F", asm_int_arith()), meson([])]))
  let min_cases = seq([rw([min_safe]), @tactics.repeat_tac(@class.cond_cases_tac), contr])
  let _ = lemma(
    "min_safe_alignment_pos",
    "∀ sz : Int, min_safe_alignment(sz) > int_of_num(0)",
    seq([@tactics.gen_tac, min_cases, reduce]),
  )
  let _ = lemma(
    "min_safe_alignment_sound",
    "∀ sz : Int, ∀ chunk : Memory_chunk, size_chunk(chunk) <= sz → int_divides(align_chunk(chunk), min_safe_alignment(sz))",
    seq([
      @tactics.gen_tac,
      chunk_cases,
      rw([size_chunk] + aligns),
      strip(),
      min_cases,
      divides_num(),
    ]),
  )
  let _ = lemma(
    "min_safe_alignment_8",
    "∀ sz : Int, int_divides(min_safe_alignment(sz), int_of_num(8))",
    seq([@tactics.gen_tac, min_cases, divides_num()]),
  )
  let _ = lemma(
    "min_safe_alignment_mono",
    "∀ sz1 : Int, ∀ sz2 : Int, sz1 <= sz2 → int_divides(min_safe_alignment(sz1), min_safe_alignment(sz2))",
    seq([strip(), min_cases, divides_num()]),
  )
  let size_quantity_nat = thm("size_quantity_nat")
  let size_quantity_pos = lemma(
    "size_quantity_nat_pos",
    "∀ q : Quantity, ∃ n : Num, size_quantity_nat(q) == SUC(n)",
    seq([
      @tactics.gen_tac,
      @tactics.exists_tac(tm("size_quantity_nat((q : Quantity)) - 1")),
      cases_on("q", "Quantity", "quantity"),
      rw([size_quantity_nat]),
      arith(),
    ]),
  )
  prove_memdata_ints()
  prove_memdata_values(size_quantity_pos)
  prove_memdata_decode_encode()
}

///|
/// Memdata.v lines 213-362: encoding and decoding integers.
fn prove_memdata_ints() -> Unit raise {
  let bytes_of_int = thm("bytes_of_int")
  let int_of_bytes = thm("int_of_bytes")
  let rev_if_be = thm("rev_if_be")
  let big_endian = thm("archi_big_endian")
  let list_inj = @ind_types.injectivity("list")
  let length_bytes = lemma(
    "length_bytes_of_int",
    "∀ n : Num, ∀ x : Int, LENGTH(bytes_of_int(n, x)) == n",
    seq([@nums.induct_tac, asm_rw([bytes_of_int, @lists.thm("LENGTH")])]),
  )
  let rev_length = lemma(
    "rev_if_be_length",
    "∀ l : List[Word[8]], LENGTH(rev_if_be(l)) == LENGTH(l)",
    rw([rev_if_be, big_endian]),
  )
  let _ = lemma(
    "encode_int_length",
    "∀ sz : Num, ∀ x : Int, LENGTH(encode_int(sz, x)) == sz",
    rw([thm("encode_int"), rev_length, length_bytes]),
  )
  let z_mod_small = lemma(
    "Z_mod_small",
    "∀ a : Int, ∀ b : Int, int_of_num(0) <= a && a < b → zmod(a, b) == a",
    seq([
      strip(),
      @tactics.match_mp_tac(@simp.rewrite_rule(ths([@theorems.thm("IMP_IMP")]))(thm("Zmod_unique"))),
      @tactics.exists_tac(tm("int_of_num(0)")),
      asm_int_arith(),
    ]),
  )
  let z_mod_lt = lemma(
    "Z_mod_lt",
    "∀ a : Int, ∀ b : Int, b > int_of_num(0) → int_of_num(0) <= zmod(a, b) && zmod(a, b) < b",
    seq([
      strip(),
      have("int_of_num(0) < (b : Int)", asm_int_arith()),
      asm_simp([thm("zmod_pos")]),
      @tactics.mp_tac(@bool.ispec(tm("(b : Int)"), @bool.ispec(tm("(a : Int)"), @int.thm("INT_DIVISION")))),
      asm_int_arith(),
    ]),
  )
  let tp8 = int_arith_rule("int_of_num(256) > int_of_num(0)")
  let two_p_S = lemma(
    "two_p_bytes_S",
    "∀ n : Num, two_p(int_of_num(SUC(n)) * int_of_num(8)) == two_p(int_of_num(n) * int_of_num(8)) * int_of_num(256)",
    seq([
      rw([@int.thm("INT_OF_NUM_MUL"), thm("two_p_num"), @int.thm("INT_OF_NUM_EQ")]),
      rw([arith_rule("∀ n : Num, SUC(n) * 8 == n * 8 + 8"), @arith.thm("EXP_ADD")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
  let two_p_pos = lemma(
    "two_p_bytes_pos",
    "∀ n : Num, two_p(int_of_num(n) * int_of_num(8)) > int_of_num(0)",
    seq([
      @tactics.gen_tac,
      @tactics.match_mp_tac(thm("two_p_gt_ZERO")),
      rw([@int.thm("INT_OF_NUM_MUL"), @int.thm("INT_OF_NUM_LE")]),
      arith(),
    ]),
  )
  // unsigned(repr(x)) at Word[8] is x mod 256
  let byte_repr = lemma(
    "byte_unsigned_repr_eq",
    "∀ x : Int, integers_unsigned((integers_repr(x) : Word[8])) == zmod(x, int_of_num(256))",
    seq([
      rw([thm("integers_unsigned_repr_eq"), thm("two_power_nat_two_p"), @words.thm("DIMINDEX_8"), thm("two_p_num")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      rw([]),
    ]),
  )
  let div_mod = thm("Z_div_mod_eq")
  let imp_imp = (th : @kernel.Thm) => @simp.rewrite_rule(ths([@theorems.thm("IMP_IMP")]))(th)
  let zmod_unique = imp_imp(thm("Zmod_unique"))
  let zdiv_unique = imp_imp(thm("Zdiv_unique"))
  let p = "two_p(int_of_num((n : Num)) * int_of_num(8))"
  let i256 = "int_of_num(256)"
  let facts = (ths_ : Array[@kernel.Thm]) => seq(ths_.map(th => @tactics.mp_tac(th)))
  let spec2 = (a : String, b : String, th : @kernel.Thm) => @bool.ispec(tm(b), @bool.ispec(tm(a), th))
  let of_bytes = lemma(
    "int_of_bytes_of_int",
    "∀ n : Num, ∀ x : Int, int_of_bytes(bytes_of_int(n, x)) == zmod(x, two_p(int_of_num(n) * int_of_num(8)))",
    @tactics.thenl(
      @nums.induct_tac,
      @list.List([
        // zmod(x, 1) is 0
        seq([
          @tactics.gen_tac,
          rw([bytes_of_int, int_of_bytes, @int.thm("INT_MUL_LZERO"), thm("two_p_num")]),
          @tactics.conv_tac(@calc_num.num_reduce_conv),
          @simp.once_rewrite_tac(ths([@theorems.thm("EQ_SYM_EQ")])),
          @tactics.match_mp_tac(zmod_unique),
          @tactics.exists_tac(tm("(x : Int)")),
          int_arith(),
        ]),
        // x mod (256 P) is (x mod 256) + ((x / 256) mod P) 256
        seq([
          strip(),
          asm_rw([bytes_of_int, int_of_bytes, byte_repr, two_p_S]),
          @simp.once_rewrite_tac(ths([@theorems.thm("EQ_SYM_EQ")])),
          @tactics.match_mp_tac(zmod_unique),
          @tactics.exists_tac(tm("zdiv(zdiv((x : Int), \{i256}), \{p})")),
          facts([
            spec2("(x : Int)", i256, div_mod),
            spec2("zdiv((x : Int), \{i256})", p, div_mod),
            spec2("(x : Int)", i256, z_mod_lt),
            spec2("zdiv((x : Int), \{i256})", p, z_mod_lt),
            @bool.ispec(tm("(n : Num)"), two_p_pos),
            tp8,
          ]),
          int_arith(),
        ]),
      ]),
    ),
  )
  let involutive = lemma(
    "rev_if_be_involutive",
    "∀ l : List[Word[8]], rev_if_be(rev_if_be(l)) == l",
    rw([rev_if_be, big_endian]),
  )
  let dec_enc = lemma(
    "decode_encode_int",
    "∀ n : Num, ∀ x : Int, decode_int(encode_int(n, x)) == zmod(x, two_p(int_of_num(n) * int_of_num(8)))",
    rw([thm("decode_int"), thm("encode_int"), involutive, of_bytes]),
  )
  let reduce = @tactics.conv_tac(@int.int_reduce_conv)
  // decode_encode_int_1 and _2: zero_ext 8 and 16
  for c in [("1", "8"), ("2", "16")] {
    let (sz, bits) = c
    let _ = lemma(
      "decode_encode_int_\{sz}",
      "∀ x : Word[32], (integers_repr(decode_int(encode_int(\{sz}, integers_unsigned(x)))) : Word[32]) == integers_zero_ext(int_of_num(\{bits}), x)",
      seq([
        @tactics.gen_tac,
        rw([dec_enc]),
        reduce,
        have(
          "integers_unsigned(integers_zero_ext(int_of_num(\{bits}), (x : Word[32]))) == zmod(integers_unsigned(x), two_p(int_of_num(\{bits})))",
          seq([@tactics.match_mp_tac(thm("integers_zero_ext_mod")), rw([@words.thm("DIMINDEX_32")]), reduce]),
        ),
        @tactics.first_x_assum(th => rw([@equal.gsym(th), thm("integers_repr_unsigned")])),
      ]),
    )
  }
  // decode_encode_int_4 and _8: the identity
  for c in [("4", "32", @words.thm("DIMINDEX_32")), ("8", "64", @words.thm("DIMINDEX_64"))] {
    let (sz, bits, dim) = c
    let w = "Word[\{bits}]"
    let _ = lemma(
      "decode_encode_int_\{sz}",
      "∀ x : \{w}, (integers_repr(decode_int(encode_int(\{sz}, integers_unsigned(x)))) : \{w}) == x",
      seq([
        @tactics.gen_tac,
        rw([dec_enc]),
        reduce,
        have(
          "zmod(integers_unsigned((x : \{w})), two_p(int_of_num(\{bits}))) == integers_unsigned(x)",
          seq([
            @tactics.match_mp_tac(z_mod_small),
            @tactics.mp_tac(@bool.ispec(tm("(x : \{w})"), thm("integers_unsigned_range"))),
            rw([thm("two_power_nat_two_p"), dim]),
          ]),
        ),
        asm_rw([thm("integers_repr_unsigned")]),
      ]),
    )
  }
  let eqmod = thm("eqmod")
  let bytes_mod = lemma(
    "bytes_of_int_mod",
    "∀ n : Num, ∀ x : Int, ∀ y : Int, eqmod(two_p(int_of_num(n) * int_of_num(8)), x, y) → bytes_of_int(n, x) == bytes_of_int(n, y)",
    seq([
      @nums.induct_tac,
      rw([bytes_of_int, list_inj]),
      // the hypotheses, but not the conjunction
      seq([@tactics.strip_tac, @tactics.strip_tac, @tactics.strip_tac]),
      @tactics.pop_assum(th => @tactics.assume_tac(@simp.rewrite_rule(ths([two_p_S]))(th))),
      @tactics.thenl(
        @tactics.conj_tac,
        @list.List([
          // the first byte: x and y agree modulo 256
          seq([
            @tactics.match_mp_tac(thm("integers_eqm_samerepr")),
            rw([thm("two_power_nat_two_p"), @words.thm("DIMINDEX_8"), thm("two_p_num")]),
            @tactics.conv_tac(@calc_num.num_reduce_conv),
            @tactics.match_mp_tac(thm("eqmod_divides")),
            @tactics.exists_tac(tm("\{p} * \{i256}")),
            @tactics.thenl(
              @tactics.conj_tac,
              @list.List([
                @tactics.first_assum(th => @tactics.accept_tac(th)),
                seq([@tactics.exists_tac(tm(p)), int_arith()]),
              ]),
            ),
          ]),
          // the rest: x / 256 and y / 256 agree modulo P
          seq([
            @tactics.first_x_assum(th => @tactics.match_mp_tac(th)),
            @tactics.first_x_assum(th => @tactics.strip_assume_tac(@simp.rewrite_rule(ths([eqmod]))(th))),
            rw([eqmod]),
            @tactics.exists_tac(tm("(k : Int)")),
            @tactics.match_mp_tac(zdiv_unique),
            @tactics.exists_tac(tm("zmod((y : Int), \{i256})")),
            facts([spec2("(y : Int)", i256, div_mod), spec2("(y : Int)", i256, z_mod_lt), tp8]),
            asm_int_arith(),
          ]),
        ]),
      ),
    ]),
  )
  for c in [("8", "1"), ("16", "2")] {
    let (bits, sz) = c
    let _ = lemma(
      "encode_int_\{bits}_mod",
      "∀ x : Int, ∀ y : Int, eqmod(two_p(int_of_num(\{bits})), x, y) → encode_int(\{sz}, x) == encode_int(\{sz}, y)",
      seq([
        strip(),
        rw([thm("encode_int")]),
        @tactics.ap_term_tac,
        @tactics.match_mp_tac(bytes_mod),
        reduce,
        @tactics.first_assum(th => @tactics.accept_tac(th)),
      ]),
    )
  }
}

///|
/// Memdata.v lines 363-517: encoding and decoding values.
fn prove_memdata_values(size_quantity_pos : @kernel.Thm) -> Unit raise {
  let ptr64 = thm("archi_ptr64")
  let cases_on = (v : String, ty : String, name : String) => @tactics.struct_cases_tac(
    @bool.ispec(tm("(\{v} : \{ty})"), @ind_types.cases(name)),
  )
  let inj_bytes = thm("inj_bytes")
  let proj_bytes = thm("proj_bytes")
  let inj_value = thm("inj_value")
  let inj_value_rec = thm("inj_value_rec")
  let check_value = thm("check_value")
  let proj_value = thm("proj_value")
  let list_inj = @ind_types.injectivity("list")
  let option_inj = @ind_types.injectivity("option")
  let option_distinct = @ind_types.distinctness("option")
  let size_pos = (q : String) => @tactics.strip_assume_tac(@bool.ispec(tm("(\{q} : Quantity)"), size_quantity_pos))
  let length_inj = lemma(
    "length_inj_bytes",
    "∀ bl : List[Word[8]], LENGTH(inj_bytes(bl)) == LENGTH(bl)",
    rw([inj_bytes, @lists.thm("LENGTH_MAP")]),
  )
  let _ = lemma(
    "proj_inj_bytes",
    "∀ bl : List[Word[8]], proj_bytes(inj_bytes(bl)) == SOME(bl)",
    seq([rw([inj_bytes]), @lists.list_induct_tac, asm_rw([@lists.thm("MAP"), proj_bytes])]),
  )
  let _ = lemma(
    "inj_proj_bytes",
    "∀ cl : List[Memval], ∀ bl : List[Word[8]], proj_bytes(cl) == SOME(bl) → cl == inj_bytes(bl)",
    seq([
      rw([inj_bytes]),
      @tactics.thenl(
        @lists.list_induct_tac,
        @list.List([
          seq([rw([proj_bytes, option_inj]), strip(), subst_vars(), rw([@lists.thm("MAP")])]),
          seq([
            @tactics.pop_assum(th => @tactics.mp_tac(th)),
            cases_on("h", "Memval", "memval"),
            rw([proj_bytes, option_distinct]),
            cases_on("proj_bytes((t : List[Memval]))", "Option[List[Word[8]]]", "option"),
            rw([option_inj, option_distinct]),
            strip(),
            subst_vars(),
            rw([@lists.thm("MAP"), list_inj]),
            @tactics.first_x_assum(th => @tactics.match_mp_tac(th)),
            rw([]),
          ]),
        ]),
      ),
    ]),
  )
  let rec_length = lemma(
    "inj_value_rec_length",
    "∀ n : Num, ∀ v : Val, ∀ q : Quantity, LENGTH(inj_value_rec(n, v, q)) == n",
    seq([@nums.induct_tac, asm_rw([inj_value_rec, @lists.thm("LENGTH")])]),
  )
  let _ = lemma(
    "encode_val_length",
    "∀ chunk : Memory_chunk, ∀ v : Val, LENGTH(encode_val(chunk, v)) == size_chunk_nat(chunk)",
    seq([
      @tactics.gen_tac,
      cases_on("chunk", "Memory_chunk", "memory_chunk"),
      @tactics.gen_tac,
      cases_on("v", "Val", "val"),
      rw([
        thm("encode_val"),
        length_inj,
        thm("encode_int_length"),
        ptr64,
        inj_value,
        rec_length,
        thm("size_quantity_nat"),
        @lists.thm("LENGTH_REPLICATE"),
        thm("size_chunk_nat"),
        thm("size_chunk"),
        thm("Nat2Z_id"),
      ]),
    ]),
  )
  let check_inj = lemma(
    "check_inj_value",
    "∀ v : Val, ∀ q : Quantity, ∀ n : Num, check_value(n, v, q, inj_value_rec(n, v, q))",
    seq([@tactics.gen_tac, @tactics.gen_tac, @nums.induct_tac, asm_rw([check_value, inj_value_rec])]),
  )
  let _ = lemma(
    "proj_inj_value",
    "∀ q : Quantity, ∀ v : Val, proj_value(q, inj_value(q, v)) == v",
    seq([
      @tactics.gen_tac,
      @tactics.gen_tac,
      size_pos("q"),
      asm_rw([proj_value, inj_value, inj_value_rec, check_value, check_inj]),
    ]),
  )
  let _ = lemma(
    "in_inj_value",
    "∀ mv : Memval, ∀ v : Val, ∀ q : Quantity, MEM(mv, inj_value(q, v)) → (∃ n : Num, mv == Fragment(v, q, n))",
    seq([
      @tactics.gen_tac,
      @tactics.gen_tac,
      @tactics.gen_tac,
      rw([inj_value]),
      @tactics.spec_tac(tm("size_quantity_nat((q : Quantity))"), tm("(k : Num)")),
      @nums.induct_tac,
      rw([inj_value_rec, @lists.thm("MEM")]),
      meson([]),
    ]),
  )
  let _ = lemma(
    "proj_inj_value_mismatch",
    "∀ q1 : Quantity, ∀ q2 : Quantity, ∀ v : Val, !(q1 == q2) → proj_value(q1, inj_value(q2, v)) == Vundef",
    seq([
      strip(),
      size_pos("q1"),
      size_pos("q2"),
      asm_rw([proj_value, inj_value, inj_value_rec, check_value]),
    ]),
  )
  let _ = lemma(
    "decode_val_undef",
    "∀ bl : List[Memval], ∀ chunk : Memory_chunk, decode_val(chunk, CONS(Undef, bl)) == Vundef",
    seq([
      @tactics.gen_tac,
      @tactics.gen_tac,
      cases_on("chunk", "Memory_chunk", "memory_chunk"),
      rw([thm("decode_val"), proj_bytes, ptr64, proj_value, thm("val_load_result")]),
    ]),
  )
  let _ = lemma(
    "proj_bytes_inj_value",
    "∀ q : Quantity, ∀ v : Val, proj_bytes(inj_value(q, v)) == NONE",
    seq([@tactics.gen_tac, @tactics.gen_tac, size_pos("q"), asm_rw([inj_value, inj_value_rec, proj_bytes])]),
  )
}

///|
/// Memdata.v lines 549-679: decoding after encoding, and the types and
/// casts of decoded values.
fn prove_memdata_decode_encode() -> Unit raise {
  let ptr64 = thm("archi_ptr64")
  let cases_on = (v : String, ty : String, name : String) => @tactics.struct_cases_tac(
    @bool.ispec(tm("(\{v} : \{ty})"), @ind_types.cases(name)),
  )
  let chunk_cases = (c : String) => seq([@tactics.gen_tac, cases_on(c, "Memory_chunk", "memory_chunk")])
  let val_cases = (v : String) => seq([@tactics.gen_tac, cases_on(v, "Val", "val")])
  let num_pos = (s : String) => seq([
    strip(),
    have("(n : Num) == SUC(n - 1)", seq([@tactics.pop_assum(th => @tactics.mp_tac(th)), arith()])),
    @tactics.first_x_assum(th => @simp.once_rewrite_tac(ths([th]))),
    rw([@lists.thm("REPLICATE"), thm(s)]),
  ])
  // Coq computes these: a list of Undef holds no bytes and no fragments
  let bytes_undef = lemma(
    "proj_bytes_replicate_undef",
    "∀ n : Num, 0 < n → proj_bytes(REPLICATE(n, Undef)) == NONE",
    num_pos("proj_bytes"),
  )
  let value_undef = lemma(
    "proj_value_replicate_undef",
    "∀ q : Quantity, ∀ n : Num, 0 < n → proj_value(q, REPLICATE(n, Undef)) == Vundef",
    num_pos("proj_value"),
  )
  let quantity_distinct = @ind_types.distinctness("quantity")
  let small_num = arith_rule("0 < 1 && 0 < 2 && 0 < 4 && 0 < 8")
  let small = int_arith_rule(
    "int_of_num(0) < int_of_num(8) && int_of_num(0) < int_of_num(16) && int_of_num(0) <= int_of_num(8) && int_of_num(0) <= int_of_num(16)",
  )
  let load_result = thm("val_load_result")
  let decode_val = thm("decode_val")
  let encode_val = thm("encode_val")
  let dev = thm("decode_encode_val")
  let _ = lemma(
    "decode_encode_val_general",
    "∀ v : Val, ∀ chunk1 : Memory_chunk, ∀ chunk2 : Memory_chunk, decode_encode_val(v, chunk1, chunk2, decode_val(chunk2, encode_val(chunk1, v)))",
    seq([
      val_cases("v"),
      chunk_cases("chunk1"),
      chunk_cases("chunk2"),
      rw([
        dev,
        encode_val,
        decode_val,
        ptr64,
        thm("size_chunk_nat"),
        thm("size_chunk"),
        thm("Nat2Z_id"),
        thm("proj_inj_bytes"),
        thm("proj_bytes_inj_value"),
        thm("proj_inj_value"),
      ]),
      asm_simp([
        bytes_undef,
        value_undef,
        thm("proj_inj_value_mismatch"),
        quantity_distinct,
        @equal.gsym(quantity_distinct),
        small_num,
        small,
        load_result,
        ptr64,
        thm("decode_encode_int_1"),
        thm("decode_encode_int_2"),
        thm("decode_encode_int_4"),
        thm("decode_encode_int_8"),
        thm("integers_sign_ext_zero_ext"),
        thm("integers_zero_ext_idem"),
        thm("integers_sign_ext_idem"),
        thm("float_of_to_bits"),
        thm("float32_of_to_bits"),
      ]),
    ]),
  )
  let typ_distinct = @ind_types.distinctness("typ")
  let _ = lemma(
    "decode_encode_val_similar",
    "∀ v1 : Val, ∀ chunk1 : Memory_chunk, ∀ chunk2 : Memory_chunk, ∀ v2 : Val, type_of_chunk(chunk1) == type_of_chunk(chunk2) → size_chunk(chunk1) == size_chunk(chunk2) → decode_encode_val(v1, chunk1, chunk2, v2) → v2 == val_load_result(chunk2, v1)",
    seq([
      @tactics.gen_tac,
      chunk_cases("chunk1"),
      chunk_cases("chunk2"),
      @tactics.gen_tac,
      rw([thm("type_of_chunk"), thm("size_chunk"), typ_distinct, @equal.gsym(typ_distinct)]),
      @tactics.conv_tac(@int.int_reduce_conv),
      rw([]),
      cases_on("v1", "Val", "val"),
      rw([dev, load_result, ptr64]),
      strip(),
      asm_rw([]),
    ]),
  )
  let xtype = lemma(
    "decode_val_xtype",
    "∀ chunk : Memory_chunk, ∀ cl : List[Memval], val_has_rettype(decode_val(chunk, cl), xtype_of_chunk(chunk))",
    seq([
      @tactics.gen_tac,
      @tactics.gen_tac,
      rw([decode_val]),
      cases_on("proj_bytes((cl : List[Memval]))", "Option[List[Word[8]]]", "option"),
      rw([]),
      cases_on("chunk", "Memory_chunk", "memory_chunk"),
      rw([ptr64, thm("load_result_xtype")]),
      // Mbool: norm_bool gives Vundef, Vfalse or Vtrue
      @tactics.try_tac(
        @tactics.strip_assume_tac(
          @bool.ispec(
            tm("Vint(integers_zero_ext(int_of_num(8), integers_repr(decode_int((a : List[Word[8]])))))"),
            thm("norm_bool_cases"),
          ),
        ),
      ),
      asm_simp([
        thm("val_has_rettype"),
        thm("xtype_of_chunk"),
        thm("vtrue"),
        thm("vfalse"),
        ptr64,
        thm("integers_sign_ext_idem"),
        thm("integers_zero_ext_idem"),
        small,
      ]),
    ]),
  )
  let _ = lemma(
    "decode_val_type",
    "∀ chunk : Memory_chunk, ∀ cl : List[Memval], val_has_type(decode_val(chunk, cl), type_of_chunk(chunk))",
    meson([xtype, thm("has_proj_xtype"), thm("proj_xtype_of_chunk")]),
  )
  for bits in ["8", "16"] {
    let _ = lemma(
      "encode_val_int\{bits}_signed_unsigned",
      "∀ v : Val, encode_val(Mint\{bits}signed, v) == encode_val(Mint\{bits}unsigned, v)",
      seq([val_cases("v"), rw([encode_val, thm("size_chunk_nat"), thm("size_chunk")])]),
    )
    let ext = [
      ("zero", "unsigned", "integers_eqmod_zero_ext"),
      ("sign", "signed", "integers_eqmod_sign_ext'"),
    ]
    for e in ext {
      let (kind, chunk, eqmod_ext) = e
      let _ = lemma(
        "encode_val_int\{bits}_\{kind}_ext",
        "∀ n : Word[32], encode_val(Mint\{bits}\{chunk}, Vint(integers_\{kind}_ext(int_of_num(\{bits}), n))) == encode_val(Mint\{bits}\{chunk}, Vint(n))",
        seq([
          @tactics.gen_tac,
          rw([encode_val]),
          @tactics.ap_term_tac,
          @tactics.match_mp_tac(thm("encode_int_\{bits}_mod")),
          @tactics.match_mp_tac(thm(eqmod_ext)),
          rw([@words.thm("DIMINDEX_32")]),
          @tactics.conv_tac(@int.int_reduce_conv),
        ]),
      )
    }
  }
  let ext = (k : String, n : String) => "decode_val(chunk, l) == val_\{k}_ext(int_of_num(\{n}), decode_val(chunk, l))"
  let _ = lemma(
    "decode_val_cast",
    "∀ chunk : Memory_chunk, ∀ l : List[Memval], (match chunk { Mbool => decode_val(chunk, l) == val_norm_bool(decode_val(chunk, l)); Mint8signed => \{ext("sign", "8")}; Mint8unsigned => \{ext("zero", "8")}; Mint16signed => \{ext("sign", "16")}; Mint16unsigned => \{ext("zero", "16")}; c1 => T })",
    seq([
      chunk_cases("chunk"),
      @tactics.gen_tac,
      rw([decode_val]),
      cases_on("proj_bytes((l : List[Memval]))", "Option[List[Word[8]]]", "option"),
      asm_simp([
        thm("val_sign_ext"),
        thm("val_zero_ext"),
        thm("norm_bool_idem"),
        thm("integers_sign_ext_idem"),
        thm("integers_zero_ext_idem"),
        small,
      ]),
      // Mbool with no bytes: norm_bool(Vundef) is Vundef
      rw([thm("val_norm_bool"), thm("val_is_bool"), thm("vtrue"), thm("vfalse"), @ind_types.distinctness("val")]),
    ]),
  )
}

///|
/// Memdata.v lines 809-1001: memory values related by a memory injection.
fn define_memdata_inject() -> Unit raise {
  let m = "(Positive) -> Option[(Positive, Int)]"
  let _ = inductive("memval_inject", [("memval_inject", "(\{m}, Memval, Memval) -> Bool")], [
    "memval_inject(f, Byte(n), Byte(n))",
    "val_inject(f, v1, v2) → memval_inject(f, Fragment(v1, q, n), Fragment(v2, q, n))",
    "memval_inject(f, Undef, mv)",
  ])
  let _ = def(
    "memval_lessdef",
    "∀ mv1 : Memval, ∀ mv2 : Memval, memval_lessdef(mv1, mv2) == memval_inject(inject_id, mv1, mv2)",
  )
}

///|
fn prove_memdata_inject() -> Unit raise {
  let m = "(Positive) -> Option[(Positive, Int)]"
  let ptr64 = thm("archi_ptr64")
  let cases_on = (v : String, ty : String, name : String) => @tactics.struct_cases_tac(
    @bool.ispec(tm("(\{v} : \{ty})"), @ind_types.cases(name)),
  )
  // cases on t, keeping t == NONE or t == SOME(a) as an assumption
  let eq_cases = (t : String, ty : String, name : String) => seq([
    @tactics.mp_tac(@bool.ispec(tm("(\{t} : \{ty})"), @ind_types.cases(name))),
    @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
  ])
  // an assumption ∀ x, t == SOME(x) → p, applied to an assumption t == SOME(w)
  let apply_ih = @tactics.first_x_assum(ih => @tactics.first_assum(eqn => @tactics.assume_tac(@drule.match_mp(ih)(eqn))))
  let mv_cases = (v : String) => seq([@tactics.gen_tac, cases_on(v, "Memval", "memval")])
  let memval_distinct = @ind_types.distinctness("memval")
  let memval_inj = @ind_types.injectivity("memval")
  let val_distinct = @ind_types.distinctness("val")
  let option_distinct = @ind_types.distinctness("option")
  let option_inj = @ind_types.injectivity("option")
  let list_inj = @ind_types.injectivity("list")
  let mi_cases = thm("memval_inject_cases")
  let by_cases = seq([strip(), @simp.once_rewrite_tac(ths([mi_cases])), rw([memval_distinct, memval_inj]), meson([])])
  // Coq inverts memval_inject on its left value
  let mv = "∀ f : \{m}, ∀ mv : Memval, "
  let inj_l = [
    lemma("memval_inject_undef_l", mv + "memval_inject(f, Undef, mv)", by_cases),
    lemma("memval_inject_byte_l", mv + "∀ b : Word[8], memval_inject(f, Byte(b), mv) == (mv == Byte(b))", by_cases),
    lemma(
      "memval_inject_frag_l",
      mv + "∀ v : Val, ∀ q : Quantity, ∀ n : Num, memval_inject(f, Fragment(v, q, n), mv) == (∃ v2 : Val, mv == Fragment(v2, q, n) && val_inject(f, v, v2))",
      by_cases,
    ),
  ]
  let val_l = [
    thm("val_inject_undef_l"),
    thm("val_inject_int_l"),
    thm("val_inject_long_l"),
    thm("val_inject_float_l"),
    thm("val_inject_single_l"),
    thm("val_inject_ptr_l"),
  ]
  let nil_l = thm("list_forall2_nil_l")
  let cons_l = thm("list_forall2_cons_l")
  let f2_induct = thm("list_forall2_induct_at")
  let proj_bytes = thm("proj_bytes")
  let check_value = thm("check_value")
  let proj_value = thm("proj_value")
  let mi = (f : String) => "(a : Memval) => (b : Memval) => memval_inject(\{f}, a, b)"
  let f = "∀ f : \{m}, "
  let _ = lemma(
    "memval_inject_incr",
    f + "∀ f' : \{m}, ∀ v1 : Memval, ∀ v2 : Memval, memval_inject(f, v1, v2) → inject_incr(f, f') → memval_inject(f', v1, v2)",
    seq([
      @tactics.gen_tac,
      @tactics.gen_tac,
      mv_cases("v1"),
      rw(inj_l),
      meson([thm("val_inject_incr")]),
    ]),
  )
  // Coq gets this by inversion: an injection maps a defined value to one value
  let determ = lemma(
    "val_inject_determ",
    "∀ mi : \{m}, ∀ v : Val, ∀ v1 : Val, ∀ v2 : Val, val_inject(mi, v, v1) → val_inject(mi, v, v2) → !(v == Vundef) → v1 == v2",
    seq([
      @tactics.gen_tac,
      @tactics.gen_tac,
      cases_on("v", "Val", "val"),
      rw(val_l + [val_distinct]),
      strip(),
      same_injection(),
      rw([]),
    ]),
  )
  let bytes_inject = lemma(
    "proj_bytes_inject",
    f + "∀ vl : List[Memval], ∀ vl' : List[Memval], list_forall2(\{mi("f")}, vl, vl') → (∀ bl : List[Word[8]], proj_bytes(vl) == SOME(bl) → proj_bytes(vl') == SOME(bl))",
    seq([
      @tactics.gen_tac,
      @tactics.match_mp_tac(f2_induct),
      // the NIL case goes in the rewriting
      rw([]),
      mv_cases("x"),
      rw(inj_l + [proj_bytes, option_distinct]),
      strip(),
      subst_vars(),
      rw([proj_bytes]),
      @tactics.pop_assum(th => @tactics.mp_tac(th)),
      eq_cases("proj_bytes((xs : List[Memval]))", "Option[List[Word[8]]]", "option"),
      asm_rw([option_distinct, option_inj]),
      apply_ih,
      asm_rw([option_inj]),
    ]),
  )
  let check_inject = lemma(
    "check_value_inject",
    f + "∀ vl : List[Memval], ∀ vl' : List[Memval], list_forall2(\{mi("f")}, vl, vl') → (∀ v : Val, ∀ v' : Val, ∀ q : Quantity, ∀ n : Num, check_value(n, v, q, vl) → val_inject(f, v, v') → !(v == Vundef) → check_value(n, v', q, vl'))",
    seq([
      @tactics.gen_tac,
      @tactics.match_mp_tac(f2_induct),
      rw([]),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([@tactics.repeat_tac(@tactics.gen_tac), cases_on("n", "Num", "num"), rw([check_value])]),
        seq([
          mv_cases("x"),
          rw(inj_l),
          strip(),
          subst_vars(),
          @tactics.pop_assum(th => @tactics.mp_tac(th)),
          @tactics.pop_assum(th => @tactics.mp_tac(th)),
          @tactics.pop_assum(th => @tactics.mp_tac(th)),
          cases_on("n", "Num", "num"),
          rw([check_value]),
          strip(),
          subst_vars(),
          meson([determ]),
        ]),
      ])),
    ]),
  )
  let value_inject = lemma(
    "proj_value_inject",
    f + "∀ q : Quantity, ∀ vl1 : List[Memval], ∀ vl2 : List[Memval], list_forall2(\{mi("f")}, vl1, vl2) → val_inject(f, proj_value(q, vl1), proj_value(q, vl2))",
    seq([
      @tactics.gen_tac,
      @tactics.gen_tac,
      @tactics.match_mp_tac(f2_induct),
      rw([]),
      @tactics.thenl(@tactics.conj_tac, @list.List([
        rw([proj_value, thm("val_inject_undef_l")]),
        seq([
          mv_cases("x"),
          rw(inj_l),
          strip(),
          subst_vars(),
          rw([proj_value, thm("val_inject_undef_l")]),
          // a fragment on the left: the lists as check_value_inject takes them
          have(
            "list_forall2(\{mi("f")}, CONS(Fragment((a0 : Val), (a1 : Quantity), (a2 : Num)), (xs : List[Memval])), CONS(Fragment((v2 : Val), a1, a2), (ys : List[Memval])))",
            seq([rw([cons_l, list_inj] + inj_l), meson([])]),
          ),
          @class.asm_cases_tac(tm("(a0 : Val) == Vundef")),
          subst_vars(),
          @tactics.repeat_tac(@class.cond_cases_tac),
          rw([thm("val_inject_undef_l")]),
          @tactics.try_tac(@tactics.first_assum(th => @tactics.accept_tac(th))),
          meson([check_inject]),
        ]),
      ])),
    ]),
  )
  let mem = @lists.thm("MEM")
  let back = @tactics.repeat_tac(@tactics.pop_assum(th => @tactics.mp_tac(th)))
  let not_inject = lemma(
    "proj_bytes_not_inject",
    f + "∀ vl : List[Memval], ∀ vl' : List[Memval], list_forall2(\{mi("f")}, vl, vl') → proj_bytes(vl) == NONE → !(proj_bytes(vl') == NONE) → MEM(Undef, vl)",
    seq([
      @tactics.gen_tac,
      @tactics.match_mp_tac(f2_induct),
      // the NIL case goes in the rewriting
      rw([proj_bytes, option_distinct]),
      mv_cases("x"),
      rw(inj_l),
      strip(),
      subst_vars(),
      back,
      rw([proj_bytes, option_distinct, mem, memval_distinct]),
      eq_cases("proj_bytes((xs : List[Memval]))", "Option[List[Word[8]]]", "option"),
      eq_cases("proj_bytes((ys : List[Memval]))", "Option[List[Word[8]]]", "option"),
      asm_rw([option_distinct]),
      strip(),
      meson([]),
    ]),
  )
  let check_undef = lemma(
    "check_value_undef",
    "∀ n : Num, ∀ q : Quantity, ∀ v : Val, ∀ vl : List[Memval], MEM(Undef, vl) → !check_value(n, v, q, vl)",
    seq([
      @nums.induct_tac,
      @tactics.gen_tac,
      @tactics.gen_tac,
      @lists.list_induct_tac,
      rw([check_value, mem]),
      cases_on("h", "Memval", "memval"),
      rw([memval_distinct]),
      meson([]),
    ]),
  )
  let value_undef = lemma(
    "proj_value_undef",
    "∀ q : Quantity, ∀ vl : List[Memval], MEM(Undef, vl) → proj_value(q, vl) == Vundef",
    seq([
      @tactics.gen_tac,
      @lists.list_induct_tac,
      rw([proj_value]),
      cases_on("h", "Memval", "memval"),
      rw([]),
      strip(),
      asm_simp([check_undef]),
    ]),
  )
  let val_norm = [thm("val_norm_bool"), thm("val_is_bool"), thm("vtrue"), thm("vfalse"), val_distinct]
  let chunk_split = cases_on("chunk", "Memory_chunk", "memory_chunk")
  let _ = lemma(
    "decode_val_inject",
    f + "∀ vl1 : List[Memval], ∀ vl2 : List[Memval], ∀ chunk : Memory_chunk, list_forall2(\{mi("f")}, vl1, vl2) → val_inject(f, decode_val(chunk, vl1), decode_val(chunk, vl2))",
    seq([
      strip(),
      rw([thm("decode_val")]),
      @tactics.thenl(
        eq_cases("proj_bytes((vl1 : List[Memval]))", "Option[List[Word[8]]]", "option"),
        @list.List([
          @tactics.thenl(
            eq_cases("proj_bytes((vl2 : List[Memval]))", "Option[List[Word[8]]]", "option"),
            @list.List([
              // no bytes on either side: the fragments decode to related values
              seq([
                asm_rw([]),
                chunk_split,
                rw([ptr64]),
                asm_simp([thm("load_result_inject"), value_inject] + val_l),
              ]),
              // bytes on the right only: the left holds an Undef
              seq([
                @tactics.first_assum(h => @tactics.mp_tac(@drule.match_mp(not_inject)(h))),
                asm_rw([option_distinct]),
                strip(),
                asm_rw([]),
                chunk_split,
                rw([ptr64]),
                asm_simp([value_undef, thm("val_load_result")] + val_l),
              ]),
            ]),
          ),
          // bytes on the left: the same bytes on the right
          seq([
            @tactics.first_assum(h => @tactics.first_assum(e => @tactics.assume_tac(
              @drule.match_mp(@drule.match_mp(bytes_inject)(h))(e),
            ))),
            asm_rw([]),
            chunk_split,
            rw(val_norm),
            @tactics.repeat_tac(@class.cond_cases_tac),
            rw(val_l),
          ]),
        ]),
      ),
    ]),
  )
  // encoding values related by an injection
  let replicate = @lists.thm("REPLICATE")
  let inj_bytes_inject = lemma(
    "inj_bytes_inject",
    f + "∀ bl : List[Word[8]], list_forall2(\{mi("f")}, inj_bytes(bl), inj_bytes(bl))",
    seq([
      @tactics.gen_tac,
      rw([thm("inj_bytes")]),
      @lists.list_induct_tac,
      rw([@lists.thm("MAP"), nil_l, cons_l, list_inj] + inj_l),
      meson([]),
    ]),
  )
  let undef_any = lemma(
    "repeat_Undef_inject_any",
    f + "∀ vl : List[Memval], list_forall2(\{mi("f")}, REPLICATE(LENGTH(vl), Undef), vl)",
    seq([
      @tactics.gen_tac,
      @lists.list_induct_tac,
      rw([@lists.thm("LENGTH"), replicate, nil_l, cons_l, list_inj] + inj_l),
      meson([]),
    ]),
  )
  let undef_encode = lemma(
    "repeat_Undef_inject_encode_val",
    f + "∀ chunk : Memory_chunk, ∀ v : Val, list_forall2(\{mi("f")}, REPLICATE(size_chunk_nat(chunk), Undef), encode_val(chunk, v))",
    meson([thm("encode_val_length"), undef_any]),
  )
  let undef_self = lemma(
    "repeat_Undef_inject_self",
    f + "∀ n : Num, list_forall2(\{mi("f")}, REPLICATE(n, Undef), REPLICATE(n, Undef))",
    seq([
      @tactics.gen_tac,
      @nums.induct_tac,
      rw([replicate, nil_l, cons_l, list_inj] + inj_l),
      meson([]),
    ]),
  )
  let value_inj = lemma(
    "inj_value_inject",
    f + "∀ v1 : Val, ∀ v2 : Val, ∀ q : Quantity, val_inject(f, v1, v2) → list_forall2(\{mi("f")}, inj_value(q, v1), inj_value(q, v2))",
    seq([
      strip(),
      rw([thm("inj_value")]),
      @tactics.spec_tac(tm("size_quantity_nat((q : Quantity))"), tm("(k : Num)")),
      @nums.induct_tac,
      rw([thm("inj_value_rec"), nil_l, cons_l, list_inj] + inj_l),
      meson([]),
    ]),
  )
  let encode_val = thm("encode_val")
  // what encode_val gives for Vundef, by chunk
  let encode_undef = lemma(
    "encode_val_undef",
    "∀ chunk : Memory_chunk, encode_val(chunk, Vundef) == (match chunk { Many32 => inj_value(Q32, Vundef); Many64 => inj_value(Q64, Vundef); c1 => REPLICATE(size_chunk_nat(chunk), Undef) })",
    seq([@tactics.gen_tac, chunk_split, rw([encode_val])]),
  )
  let _ = lemma(
    "encode_val_inject",
    f + "∀ v1 : Val, ∀ v2 : Val, ∀ chunk : Memory_chunk, val_inject(f, v1, v2) → list_forall2(\{mi("f")}, encode_val(chunk, v1), encode_val(chunk, v2))",
    seq([
      @tactics.gen_tac,
      @tactics.gen_tac,
      @tactics.thenl(
        cases_on("v1", "Val", "val"),
        @list.List([
          // Vundef: Undefs, or the fragments of Vundef in Many32 and Many64
          seq([
            @tactics.gen_tac,
            @tactics.gen_tac,
            chunk_split,
            rw([encode_undef]),
            strip(),
            @tactics.try_tac(@tactics.match_accept_tac(undef_encode)),
            cases_on("v2", "Val", "val"),
            rw([encode_val]),
            asm_simp([value_inj] + val_l),
          ]),
        ]) +
        @list.List(
          Array::make(
            5,
            seq([
              @tactics.gen_tac,
              @tactics.gen_tac,
              @tactics.disch_tac,
              @tactics.first_assum(th => @tactics.strip_assume_tac(@simp.rewrite_rule(ths(val_l))(th))),
              subst_vars(),
              chunk_split,
              rw([encode_val, ptr64]),
              asm_simp([inj_bytes_inject, undef_self, value_inj]),
            ]),
          ),
        ),
      ),
    ]),
  )
  let _ = lemma(
    "memval_lessdef_refl",
    "∀ mv : Memval, memval_lessdef(mv, mv)",
    seq([
      mv_cases("mv"),
      rw([thm("memval_lessdef"), memval_inj, thm("val_inject_id"), thm("val_lessdef_iff")] + inj_l),
      meson([]),
    ]),
  )
  let _ = lemma(
    "memval_inject_compose",
    f + "∀ f' : \{m}, ∀ v1 : Memval, ∀ v2 : Memval, ∀ v3 : Memval, memval_inject(f, v1, v2) → memval_inject(f', v2, v3) → memval_inject((b : Positive) => compose_meminj(f, f', b), v1, v3)",
    seq([
      @tactics.gen_tac,
      @tactics.gen_tac,
      mv_cases("v1"),
      @tactics.gen_tac,
      @tactics.gen_tac,
      rw(inj_l),
      @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      subst_vars(),
      rw(inj_l),
      strip(),
      subst_vars(),
      rw(inj_l + [memval_inj]),
      meson([thm("val_inject_compose")]),
    ]),
  )
}

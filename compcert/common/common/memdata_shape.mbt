// CompCert's common/Memdata.v (v3.18), lines 681–806. The shape rules
// distinguish bytes, undefined values, and complete pointer fragments.
// MEM is Coq's In. inj_value_rec_member exposes the index bound on each
// fragment. check_value_inv recovers the exact fragment list accepted by
// check_value. The shape_encoding_* and shape_decoding_* helpers name Coq's
// local assertions about inj_value, byte lists, Undef and proj_value.

///|
let fragment_chunk : String = "(chunk == Mint32 || chunk == Many32 || chunk == Mint64 || chunk == Many64)"

///|
let byte_source : String = "(match v { Vint(i) => T; Vlong(l) => T; Vfloat(f) => T; Vsingle(s) => T; w => F })"

///|
let byte_result : String = "(match v { Vptr(b, ofs) => F; w => T })"

///|
fn define_memdata_shapes() -> Unit raise {
  let _ = def(
    "quantity_chunk",
    "∀ chunk : Memory_chunk, quantity_chunk(chunk) == (match chunk { Mint64 => Q64; Mfloat64 => Q64; Many64 => Q64; c => Q32 })",
  )
  let fragments = "\{fragment_chunk} && q == quantity_chunk(chunk) && SUC(i) == size_quantity_nat(q) && (∀ mv : Memval, MEM(mv, mvl) → (∃ j : Num, mv == Fragment(v, q, j) && !(SUC(j) == size_quantity_nat(q))))"
  let bytes = "(∀ mv : Memval, MEM(mv, mvl) → (∃ b' : Word[8], mv == Byte(b')))"
  let _ = inductive("shape_encoding", [("shape_encoding", "(Memory_chunk, Val, List[Memval]) -> Bool")], [
    "\{fragments} → shape_encoding(chunk, v, CONS(Fragment(v, q, i), mvl))",
    "\{byte_source} && \{bytes} → shape_encoding(chunk, v, CONS(Byte(b), mvl))",
    "(∀ mv : Memval, MEM(mv, mvl) → mv == Undef) → shape_encoding(chunk, v, CONS(Undef, mvl))",
  ])
  let _ = inductive("shape_decoding", [("shape_decoding", "(Memory_chunk, List[Memval], Val) -> Bool")], [
    "\{fragments} → shape_decoding(chunk, CONS(Fragment(v, q, i), mvl), val_load_result(chunk, v))",
    "\{byte_result} && \{bytes} → shape_decoding(chunk, CONS(Byte(b), mvl), v)",
    "shape_decoding(chunk, mvl, Vundef)",
  ])
}

///|
fn prove_memdata_shapes() -> Unit raise {
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let cases_on = (s : String, ty : String, name : String) => @tactics.struct_cases_tac(
    @bool.ispec(tm("(\{s} : \{ty})"), @ind_types.cases(name)),
  )
  let index_bound = lemma(
    "inj_value_rec_member",
    "∀ n : Num, ∀ v : Val, ∀ q : Quantity, ∀ mv : Memval, MEM(mv, inj_value_rec(n, v, q)) → (∃ j : Num, mv == Fragment(v, q, j) && j < n)",
    seq([
      @nums.induct_tac, rw([thm("inj_value_rec"), @lists.thm("MEM")]),
      meson([arith_rule("∀ n : Num, n < SUC(n)"), arith_rule("∀ j : Num, ∀ n : Num, j < n → j < SUC(n)")]),
    ]),
  )
  let inv = lemma(
    "check_value_inv",
    "∀ n : Num, ∀ v : Val, ∀ q : Quantity, ∀ vl : List[Memval], check_value(n, v, q, vl) → vl == inj_value_rec(n, v, q)",
    seq([
      @nums.induct_tac, gens, cases_on("vl", "List[Memval]", "list"),
      rw([thm("check_value"), thm("inj_value_rec")]),
      cases_on("a0", "Memval", "memval"),
      rw([thm("check_value"), @ind_types.injectivity("list"), @ind_types.injectivity("memval")]),
      strip(), subst_vars(), meson([]),
    ]),
  )
  let er = thm("shape_encoding_rules")
  let dr = thm("shape_decoding_rules")
  let fragment = (rule : @kernel.Thm) => seq([
    gens, @tactics.disch_tac,
    @tactics.strip_assume_tac(@bool.ispec(tm("(q : Quantity)"), thm("size_quantity_nat_pos"))),
    asm_rw([thm("inj_value"), thm("inj_value_rec")]),
    @tactics.match_mp_tac(rule), asm_rw([]),
    meson([index_bound, arith_rule("∀ j : Num, ∀ n : Num, j < n → !(SUC(j) == SUC(n))")]),
  ])
  let frag_hyp = "∀ chunk : Memory_chunk, ∀ q : Quantity, ∀ v : Val, (\{fragment_chunk} && q == quantity_chunk(chunk)) → "
  let enc_frag = lemma("shape_encoding_inj_value", frag_hyp + "shape_encoding(chunk, v, inj_value(q, v))", fragment(@bool.conjunct1(er)))
  let dec_frag = lemma("shape_decoding_inj_value", frag_hyp + "shape_decoding(chunk, inj_value(q, v), val_load_result(chunk, v))", fragment(@bool.conjunct1(dr)))
  let enc_bytes = lemma(
    "shape_encoding_inj_bytes",
    "∀ bl : List[Word[8]], ∀ chunk : Memory_chunk, ∀ v : Val, !(LENGTH(bl) == 0) && \{byte_source} → shape_encoding(chunk, v, inj_bytes(bl))",
    seq([
      gens, cases_on("bl", "List[Word[8]]", "list"), rw([@lists.thm("LENGTH"), thm("inj_bytes"), @lists.thm("MAP")]),
      @tactics.strip_tac, @tactics.match_mp_tac(@bool.conjunct1(@bool.conjunct2(er))),
      asm_rw([@lists.thm("MEM_MAP")]), meson([]),
    ]),
  )
  let enc_undef = lemma(
    "shape_encoding_replicate_undef",
    "∀ chunk : Memory_chunk, ∀ v : Val, ∀ n : Num, !(n == 0) → shape_encoding(chunk, v, REPLICATE(n, Undef))",
    seq([
      gens, cases_on("n", "Num", "num"), rw([@lists.thm("REPLICATE"), @nums.thm("NOT_SUC")]),
      @tactics.match_mp_tac(@bool.conjunct2(@bool.conjunct2(er))), rw([@lists.thm("MEM_REPLICATE")]), meson([]),
    ]),
  )
  let _ = lemma(
    "encode_val_shape",
    "∀ chunk : Memory_chunk, ∀ v : Val, shape_encoding(chunk, v, encode_val(chunk, v))",
    seq([
      gens, cases_on("chunk", "Memory_chunk", "memory_chunk"), cases_on("v", "Val", "val"),
      rw([thm("encode_val"), thm("archi_ptr64"), thm("size_chunk_nat"), thm("size_chunk"), thm("Nat2Z_id")]),
      @tactics.first(@list.List([@tactics.match_mp_tac(enc_frag), @tactics.match_mp_tac(enc_bytes), @tactics.match_mp_tac(enc_undef)])),
      rw([thm("quantity_chunk"), thm("encode_int_length")]), @tactics.conv_tac(@calc_num.num_reduce_conv),
    ]),
  )
  let dec_bytes = lemma(
    "shape_decoding_proj_bytes",
    "∀ mv1 : Memval, ∀ mvl : List[Memval], ∀ bl : List[Word[8]], proj_bytes(CONS(mv1, mvl)) == SOME(bl) → (∀ chunk : Memory_chunk, ∀ v : Val, \{byte_result} → shape_decoding(chunk, CONS(mv1, mvl), v))",
    seq([
      gens, cases_on("mv1", "Memval", "memval"), rw([thm("proj_bytes"), @ind_types.distinctness("option")]),
      @tactics.strip_assume_tac(@bool.ispec(tm("proj_bytes((mvl : List[Memval]))"), @ind_types.cases("option"))),
      asm_rw([@ind_types.distinctness("option")]), @tactics.disch_then(_ => @tactics.all_tac),
      gens, @tactics.disch_tac, @tactics.match_mp_tac(@bool.conjunct1(@bool.conjunct2(dr))),
      asm_rw([]),
      @tactics.first_x_assum(h => @tactics.subst1_tac(@drule.match_mp(thm("inj_proj_bytes"))(h))),
      rw([thm("inj_bytes"), @lists.thm("MEM_MAP")]), meson([]),
    ]),
  )
  let undef = @bool.conjunct2(@bool.conjunct2(dr))
  let dec_proj = lemma(
    "shape_decoding_proj_value",
    "∀ chunk : Memory_chunk, ∀ q : Quantity, ∀ mv1 : Memval, ∀ mvl : List[Memval], (\{fragment_chunk} && q == quantity_chunk(chunk)) → shape_decoding(chunk, CONS(mv1, mvl), val_load_result(chunk, proj_value(q, CONS(mv1, mvl))))",
    seq([
      gens, @tactics.disch_tac, cases_on("mv1", "Memval", "memval"), rw([thm("proj_value")]),
      @tactics.try_tac(@class.cond_cases_tac),
      @tactics.try_tac(seq([
        @tactics.first_assum(h => @tactics.subst1_tac(@drule.match_mp(inv)(h))),
        rw([@equal.gsym(thm("inj_value"))]), @tactics.match_mp_tac(dec_frag), asm_rw([]),
      ])),
      cases_on("chunk", "Memory_chunk", "memory_chunk"), rw([thm("val_load_result"), undef]),
    ]),
  )
  let _ = lemma(
    "decode_val_shape",
    "∀ chunk : Memory_chunk, ∀ mv1 : Memval, ∀ mvl : List[Memval], shape_decoding(chunk, CONS(mv1, mvl), decode_val(chunk, CONS(mv1, mvl)))",
    seq([
      gens, rw([thm("decode_val")]),
      @tactics.strip_assume_tac(@bool.ispec(tm("proj_bytes(CONS((mv1 : Memval), mvl))"), @ind_types.cases("option"))),
      asm_rw([]), cases_on("chunk", "Memory_chunk", "memory_chunk"), rw([thm("archi_ptr64"), undef]),
      @tactics.try_tac(seq([@tactics.match_mp_tac(dec_proj), rw([thm("quantity_chunk")])])),
      @tactics.first_assum(h => @tactics.match_mp_tac(@drule.match_mp(dec_bytes)(h))),
      rw([thm("val_norm_bool")]), @tactics.try_tac(@class.cond_cases_tac), rw([]),
    ]),
  )
}

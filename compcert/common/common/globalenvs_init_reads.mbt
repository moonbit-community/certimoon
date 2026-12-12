// CompCert's common/Globalenvs.v (v3.18), byte and typed readback.
// List.repeat is HOL REPLICATE. The pointer cases use RV64's Mptr;
// the Boolean recursive predicates use the ordinary HOL list recursor.
//
// genv_encode_zero_byte, genv_proj_bytes_zero and genv_decode_int_zero
// make the Coq proof's byte computations explicit.
// genv_readbytes_as_zero_nonpos, genv_readbytes_as_zero_succ and
// genv_store_zeros_nat_loadbytes follow its induction on the byte count.
// genv_readbytes_as_zero_read_as_zero lifts the zeros to typed reads.
// genv_store_init_data_list_regions, genv_readbytes_as_zero_unchanged,
// genv_readbytes_as_zero_subrange and genv_read_as_zero_subrange
// expose the regions used by the list induction. genv_load_after_init_store
// and genv_read_init_space prove the two forms of head readback.

///|
fn define_genv_init_reads() -> Unit raise {
  let ge = "∀ ge : Genv[F, V], "
  let loc = "∀ m : Mem, ∀ b : Positive, ∀ p : Int, "
  let byte = "Byte((integers_zero : Word[8]))"
  let bytes = "REPLICATE(n, \{byte})"
  let _ = def(
    "genv_readbytes_as_zero",
    loc + "∀ len : Int, genv_readbytes_as_zero(m, b, p, len) == (∀ q : Int, ∀ n : Num, p <= q → q + int_of_num(n) <= p + len → mem_loadbytes(m, b, q, int_of_num(n)) == SOME(\{bytes}))",
  )
  let encode = (size : String, value : String) => "inj_bytes(encode_int(\{size}, integers_unsigned(\{value})))"
  let _ = def(
    "genv_bytes_of_init_data",
    ge + "∀ i : Init_data, genv_bytes_of_init_data(ge, i) == (match i { Init_int8(n) => \{encode("1", "n")}; Init_int16(n) => \{encode("2", "n")}; Init_int32(n) => \{encode("4", "n")}; Init_int64(n) => \{encode("8", "n")}; Init_float32(n) => \{encode("4", "float32_to_bits(n)")}; Init_float64(n) => \{encode("8", "float_to_bits(n)")}; Init_space(n) => REPLICATE(z_to_nat(n), \{byte}); Init_addrof(id, ofs) => (match genv_find_symbol(ge, id) { SOME(b) => inj_value((if archi_ptr64 { Q64 } else { Q32 }), Vptr(b, ofs)); NONE => REPLICATE((if archi_ptr64 { 8 } else { 4 }), Undef) }) })",
  )
  let rec_bytes = @recursion.new_recursive_definition(@ind_types.thm("list_RECURSION"))(
    tm("(genv_bytes_of_init_data_list : (Genv[F, V], List[Init_data]) -> List[Memval])(ge, NIL) == NIL && genv_bytes_of_init_data_list(ge, CONS(i, il)) == APPEND(genv_bytes_of_init_data(ge, i), genv_bytes_of_init_data_list(ge, il))"),
  )
  record("genv_bytes_of_init_data_list", rec_bytes, kind="definition")
  let value = "match chunk { Mbool => vzero; Mint8unsigned => vzero; Mint8signed => vzero; Mint16unsigned => vzero; Mint16signed => vzero; Mint32 => vzero; Mint64 => Vlong(integers_zero); Mfloat32 => Vsingle(float32_zero); Mfloat64 => Vfloat(float_zero); Many32 => Vundef; Many64 => Vundef }"
  let _ = def(
    "genv_read_as_zero",
    loc + "∀ len : Int, genv_read_as_zero(m, b, p, len) == (∀ chunk : Memory_chunk, ∀ q : Int, p <= q → q + size_chunk(chunk) <= p + len → divides(align_chunk(chunk), q) → mem_load(chunk, m, b, q) == SOME(\{value}))",
  )
  let load = (chunk : String, v : String) => "mem_load(\{chunk}, m, b, p) == SOME(\{v})"
  let init = "match i { Init_int8(n) => \{load("Mint8unsigned", "Vint(integers_zero_ext(int_of_num(8), n))")}; Init_int16(n) => \{load("Mint16unsigned", "Vint(integers_zero_ext(int_of_num(16), n))")}; Init_int32(n) => \{load("Mint32", "Vint(n)")}; Init_int64(n) => \{load("Mint64", "Vlong(n)")}; Init_float32(n) => \{load("Mfloat32", "Vsingle(n)")}; Init_float64(n) => \{load("Mfloat64", "Vfloat(n)")}; Init_space(n) => genv_read_as_zero(m, b, p, n); Init_addrof(id, ofs) => (∃ b' : Positive, genv_find_symbol(ge, id) == SOME(b') && \{load("mptr", "Vptr(b', ofs)")}) }"
  let rec_load = @recursion.new_recursive_definition(@ind_types.thm("list_RECURSION"))(
    tm("(genv_load_store_init_data : (Genv[F, V], Mem, Positive, Int, List[Init_data]) -> Bool)(ge, m, b, p, NIL) == T && genv_load_store_init_data(ge, m, b, p, CONS(i, il)) == ((\{init}) && genv_load_store_init_data(ge, m, b, p + init_data_size(i), il))"),
  )
  record("genv_load_store_init_data", rec_load, kind="definition")
}

///|
fn prove_genv_init_reads() -> Unit raise {
  let ge = "∀ ge : Genv[F, V], "
  let loc = "∀ m : Mem, ∀ b : Positive, ∀ p : Int, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let z0 = "int_of_num(0)"
  let z1 = "int_of_num(1)"
  let byte = "Byte((integers_zero : Word[8]))"
  let suc_left = @tactics.prove(tm("∀ n : Num, int_of_num(SUC(n)) == \{z1} + int_of_num(n)"),
    seq([rw([@equal.gsym(@int.thm("INT_OF_NUM_SUC"))]), int_arith()]))
  let read = thm("genv_readbytes_as_zero")
  let size = thm("init_data_size")
  let size_addrof = lemma(
    "genv_init_data_size_addrof",
    "∀ id : Positive, ∀ ofs : Word[64], init_data_size(Init_addrof(id, ofs)) == size_chunk(mptr)",
    rw([size, thm("size_chunk_Mptr")]),
  )
  let empty = thm("mem_loadbytes_empty")
  let replicate = @lists.thm("REPLICATE")
  let empty_read = lemma(
    "genv_readbytes_as_zero_nonpos",
    loc + "∀ len : Int, len <= \{z0} → genv_readbytes_as_zero(m, b, p, len)",
    seq([
      rw([read]), strip(),
      have("(n : Num) == 0", seq([rw([@equal.gsym(@int.thm("INT_OF_NUM_EQ"))]), asm_int_arith()])),
      asm_simp([empty, replicate, int_arith_rule("\{z0} <= \{z0}")]),
    ]),
  )
  // A zero byte at the first offset can be concatenated with a zero tail.
  let step = lemma(
    "genv_readbytes_as_zero_succ",
    loc + "∀ len : Int, mem_loadbytes(m, b, p, \{z1}) == SOME(CONS(\{byte}, NIL)) → genv_readbytes_as_zero(m, b, p + \{z1}, len) → genv_readbytes_as_zero(m, b, p, \{z1} + len)",
    seq([
      gens, @tactics.disch_then(first => seq([rw([read]), @tactics.disch_then(tail => seq([
        gens, @tactics.disch_tac, @tactics.disch_tac,
        @tactics.thenl(@class.asm_cases_tac(tm("(q : Int) == (p : Int)")), @list.List([
          seq([
            subst_vars(),
            @tactics.disj_cases_then2(h => @tactics.subst_all_tac(h), @tactics.x_choose_then(tm("(k : Num)"))(h => @tactics.subst_all_tac(h)))(
              @bool.spec(tm("(n : Num)"), @nums.thm("num_CASES")),
            ),
            asm_simp([empty, replicate, int_arith_rule("\{z0} <= \{z0}")]),
            rw([suc_left]),
            have("mem_loadbytes((m : Mem), (b : Positive), (p : Int) + \{z1}, int_of_num((k : Num))) == SOME(REPLICATE(k, \{byte}))", seq([
              genv_apply(@bool.specl(@list.List([tm("(p : Int) + \{z1}"), tm("(k : Num)")]), tail)),
              @tactics.first_x_assum(h => @tactics.mp_tac(h)), rw([suc_left]), int_arith(),
            ])),
            @tactics.pop_assum(rest => seq([
              @tactics.mp_tac(@drule.match_mp(@drule.match_mp(thm("mem_loadbytes_concat"))(first))(rest)),
              rw([@lists.thm("APPEND"), int_arith_rule("\{z0} <= \{z1}"), int_arith_rule("∀ k : Num, \{z0} <= int_of_num(k)"), @int.thm("INT_GE")]),
            ])),
          ]),
          meson([tail, int_arith_rule("∀ p : Int, ∀ q : Int, p <= q → !(q == p) → p + \{z1} <= q"),
            int_arith_rule("∀ p : Int, ∀ l : Int, p + (\{z1} + l) == p + \{z1} + l")]),
        ])),
      ]))])),
    ]),
  )
  let zeros_nat = thm("store_zeros_nat")
  let encode_zero = lemma(
    "genv_encode_zero_byte",
    "encode_val(Mint8unsigned, vzero) == CONS(\{byte}, NIL)",
    seq([
      rw([thm("encode_val"), thm("vzero"), thm("integers_unsigned_zero"), thm("encode_int"), thm("rev_if_be"), thm("archi_big_endian")]),
      @tactics.subst1_tac(@equal.gsym(@calc_num.num_suc_conv(tm("SUC(0)")))),
      rw([thm("bytes_of_int"), thm("inj_bytes"), @lists.thm("MAP"), @equal.gsym(thm("integers_zero"))]),
    ]),
  )
  let zero_nat = lemma(
    "genv_store_zeros_nat_loadbytes",
    "∀ n : Num, " + loc + "∀ m' : Mem, store_zeros_nat(n, m, b, p) == SOME(m') → genv_readbytes_as_zero(m', b, p, int_of_num(n))",
    @tactics.thenl(@nums.induct_tac, @list.List([
      asm_simp([empty_read, int_arith_rule("\{z0} <= \{z0}")]),
      seq([
        gens, rw([zeros_nat, suc_left]),
        genv_init_cases("mem_store", @ind_types.cases("option")), asm_rw([@ind_types.distinctness("option")]),
        @tactics.disch_then(h => seq([
          @tactics.first_assum(ih => @tactics.assume_tac(@drule.match_mp(ih)(h))),
          genv_apply(step),
          @tactics.thenl(@tactics.conj_tac, @list.List([
            genv_result("mem_store", write => seq([
              genv_apply(thm("mem_loadbytes_unchanged_on")),
              @tactics.exists_tac(tm("((b0 : Positive) => (ofs : Int) => ofs == (p : Int))")),
              @tactics.exists_tac(@kernel.rand(@kernel.rand(@kernel.concl(write)))),
              rw([]), @tactics.repeat_tac(@tactics.conj_tac),
              @tactics.first(@list.List([
                seq([@tactics.match_mp_tac(@drule.match_mp(thm("genv_store_zeros_nat_unchanged"))(h)), rw([]), int_arith()]),
                int_arith(),
                rw([@simp.rewrite_rule(ths([thm("size_chunk"), encode_zero]))(@drule.match_mp(thm("mem_loadbytes_store_same"))(write))]),
              ])),
            ])),
            asm_rw([]),
          ])),
        ])),
      ]),
    ])),
  )
  let _ = lemma(
    "genv_store_zeros_loadbytes",
    loc + "∀ n : Int, ∀ m' : Mem, store_zeros(m, b, p, n) == SOME(m') → genv_readbytes_as_zero(m', b, p, n)",
    seq([
      gens, @tactics.thenl(@class.asm_cases_tac(tm("(n : Int) <= \{z0}")), @list.List([
        asm_simp([empty_read]),
        seq([
          have("\{z0} <= (n : Int)", asm_int_arith()), rw([thm("store_zeros")]),
          @tactics.disch_then(h => @tactics.mp_tac(@drule.match_mp(zero_nat)(h))),
          asm_simp([thm("Z2Nat_id")]),
        ]),
      ])),
    ]),
  )
  let _ = lemma(
    "genv_store_init_data_loadbytes",
    ge + loc + "∀ i : Init_data, ∀ m' : Mem, genv_store_init_data(ge, m, b, p, i) == SOME(m') → genv_readbytes_as_zero(m, b, p, init_data_size(i)) → mem_loadbytes(m', b, p, init_data_size(i)) == SOME(genv_bytes_of_init_data(ge, i))",
    seq([
      gens, @tactics.struct_cases_tac(@bool.ispec(tm("(i : Init_data)"), @ind_types.cases("init_data"))),
      rw([thm("genv_store_init_data"), thm("genv_bytes_of_init_data"), size_addrof, size, @ind_types.injectivity("option")]),
      @tactics.try_tac(seq([genv_init_cases("genv_find_symbol", @ind_types.cases("option")), asm_rw([@ind_types.distinctness("option")])])),
      @tactics.first(@list.List([
        @tactics.disch_then(h => rw([
          @simp.rewrite_rule(ths([thm("encode_val"), thm("mptr"), thm("archi_ptr64"), thm("size_chunk")]))(
            @drule.match_mp(thm("mem_loadbytes_store_same"))(h),
          ), thm("mptr"), thm("archi_ptr64"), thm("size_chunk"),
        ])),
        seq([
          @tactics.disch_tac, subst_vars(), rw([read, thm("z_to_nat")]),
          have("int_of_num(num_of_int(max((a : Int), \{z0}))) == max(a, \{z0})",
            seq([@tactics.match_mp_tac(@int.thm("INT_OF_NUM_OF_INT")), int_arith()])),
          @tactics.disch_then(h => @tactics.mp_tac(@bool.spec(tm("num_of_int(max((a : Int), \{z0}))"), @bool.spec(tm("(p : Int)"), h)))),
          asm_rw([]), meson([int_arith_rule("∀ p : Int, p <= p")]),
        ]),
      ])),
    ]),
  )
}

///|
fn prove_genv_init_typed_reads() -> Unit raise {
  let ge = "∀ ge : Genv[F, V], "
  let loc = "∀ m : Mem, ∀ b : Positive, ∀ p : Int, "
  let gens = @tactics.repeat_tac(@tactics.gen_tac)
  let z0 = "int_of_num(0)"
  let read = thm("genv_read_as_zero")
  let readbytes = thm("genv_readbytes_as_zero")
  let size = thm("init_data_size")
  let list_size = thm("init_data_list_size")
  let stores = thm("genv_store_init_data_list")
  let one = thm("genv_store_init_data")
  let size_addrof = thm("genv_init_data_size_addrof")
  let unc = thm("genv_store_init_data_unchanged")
  let unc_list = thm("genv_store_init_data_list_unchanged")
  let list_pos = @simp.rewrite_rule(ths([@int.thm("INT_GE")]))(thm("init_data_list_size_pos"))
  let datum_pos = @simp.rewrite_rule(ths([@int.thm("INT_GE")]))(thm("init_data_size_pos"))
  let mp = (rule : @kernel.Thm, step : @kernel.Thm) => @drule.match_mp(rule)(step)
  let case_store = seq([
    gens, rw([stores]), genv_init_cases("genv_store_init_data", @ind_types.cases("option")),
    asm_rw([@ind_types.distinctness("option")]),
  ])
  let hs = "init_data_size((h : Init_data))"
  let ts = "init_data_list_size((t : List[Init_data]))"
  let right = "((p : Int) + \{hs})"
  let pre = "((b0 : Positive) => (i : Int) => i < \{right})"
  let post = "((b0 : Positive) => (i : Int) => \{right} <= i)"
  let loc_at = "((a : Mem), (b : Positive), \{right}, \{ts})"
  let regions = lemma(
    "genv_store_init_data_list_regions",
    ge + loc + "∀ h : Init_data, ∀ a : Mem, ∀ t : List[Init_data], ∀ m' : Mem, genv_store_init_data(ge, m, b, p, h) == SOME(a) → genv_store_init_data_list(ge, a, b, p + init_data_size(h), t) == SOME(m') → (mem_unchanged_on(\{pre}, a, m') && mem_unchanged_on(\{post}, m, a))",
    seq([gens, @tactics.disch_then(head => @tactics.disch_then(tail =>
      @tactics.thenl(@tactics.conj_tac, @list.List([
        seq([@tactics.match_mp_tac(mp(unc_list, tail)), rw([]), int_arith()]),
        seq([@tactics.match_mp_tac(mp(unc, head)), rw([]), int_arith()]),
      ])),
    ))]),
  )
  let bytes_list = thm("genv_bytes_of_init_data_list")
  let zero_subrange = (name : String, rule : @kernel.Thm) => lemma(
    name + "_subrange",
    loc + "∀ len : Int, ∀ q : Int, ∀ n : Int, \{name}(m, b, p, len) → p <= q → q + n <= p + len → \{name}(m, b, q, n)",
    seq([rw([rule]), meson([
      int_arith_rule("∀ p : Int, ∀ q : Int, ∀ r : Int, p <= q → q <= r → p <= r"),
    ])]),
  )
  let bytes_subrange = zero_subrange("genv_readbytes_as_zero", readbytes)
  let read_subrange = zero_subrange("genv_read_as_zero", read)
  let bytes_keep = lemma(
    "genv_readbytes_as_zero_unchanged",
    "∀ pred : (Positive, Int) -> Bool, " + loc + "∀ len : Int, ∀ m' : Mem, genv_readbytes_as_zero(m, b, p, len) → mem_unchanged_on(pred, m, m') → (∀ i : Int, p <= i && i < p + len → pred(b, i)) → genv_readbytes_as_zero(m', b, p, len)",
    seq([
      gens, @tactics.disch_tac, @tactics.disch_then(h => seq([
        rw([readbytes]), @tactics.disch_tac, gens, strip(),
        meson([readbytes, mp(thm("mem_loadbytes_unchanged_on"), h),
          int_arith_rule("∀ p : Int, ∀ q : Int, ∀ c : Int, ∀ len : Int, ∀ i : Int, p <= q → q + c <= p + len → q <= i && i < q + c → p <= i && i < p + len")]),
      ])),
    ]),
  )
  let le_refl = int_arith_rule("∀ p : Int, p <= p")
  let plus_le = int_arith_rule("∀ p : Int, ∀ n : Int, \{z0} <= n → p <= p + n")
  let plus_assoc = int_arith_rule("∀ p : Int, ∀ n : Int, ∀ l : Int, p + n + l == p + (n + l)")
  let sub_suffix = (predicate : String, sub : @kernel.Thm, init : @kernel.Thm) => have(
    "\{predicate}((m : Mem), (b : Positive), \{right}, \{ts})",
    seq([genv_apply(mp(sub, init)), rw([plus_assoc, le_refl]), asm_simp([plus_le, datum_pos])]),
  )
  let carry_suffix = (predicate : String, keep : @kernel.Thm, unch : @kernel.Thm) => have(
    "\{predicate}\{loc_at}",
    seq([
      genv_apply(@bool.specl(@list.List([
        tm(post), tm("(m : Mem)"), tm("(b : Positive)"), tm(right), tm(ts), tm("(a : Mem)"),
      ]), keep)),
      asm_rw([unch]), int_arith(),
    ]),
  )
  let unc_head = (fact : @kernel.Thm) => @bool.conjunct2(fact)
  let unc_tail = (fact : @kernel.Thm) => @bool.conjunct1(fact)
  let _ = lemma(
    "genv_store_init_data_list_loadbytes",
    ge + "∀ b : Positive, ∀ il : List[Init_data], ∀ m : Mem, ∀ p : Int, ∀ m' : Mem, genv_store_init_data_list(ge, m, b, p, il) == SOME(m') → genv_readbytes_as_zero(m, b, p, init_data_list_size(il)) → mem_loadbytes(m', b, p, init_data_list_size(il)) == SOME(genv_bytes_of_init_data_list(ge, il))",
    seq([@tactics.gen_tac, @tactics.gen_tac, @tactics.thenl(@lists.list_induct_tac, @list.List([
      asm_simp([list_size, bytes_list, thm("mem_loadbytes_empty"), int_arith_rule("\{z0} <= \{z0}")]),
      seq([
        case_store, rw([list_size, bytes_list]),
        @tactics.disch_then(tail => genv_result("genv_store_init_data", head => {
          let unch = mp(mp(regions, head), tail)
          @tactics.disch_then(init => seq([
            have("genv_readbytes_as_zero((m : Mem), (b : Positive), (p : Int), \{hs})", seq([
              genv_apply(mp(bytes_subrange, init)), rw([le_refl]),
              @tactics.mp_tac(@bool.spec(tm("(t : List[Init_data])"), list_pos)), int_arith(),
            ])),
            have("mem_loadbytes((a : Mem), (b : Positive), (p : Int), \{hs}) == SOME(genv_bytes_of_init_data((ge : Genv[F, V]), (h : Init_data)))",
              seq([@tactics.match_mp_tac(mp(thm("genv_store_init_data_loadbytes"), head)), asm_rw([])])),
            sub_suffix("genv_readbytes_as_zero", bytes_subrange, init),
            carry_suffix("genv_readbytes_as_zero", bytes_keep, unc_head(unch)),
            genv_apply(thm("mem_loadbytes_concat")),
            @tactics.thenl(@tactics.repeat_tac(@tactics.conj_tac), @list.List([
              seq([genv_apply(mp(thm("mem_loadbytes_unchanged_on"), unc_tail(unch))), asm_rw([]), int_arith()]),
              seq([@tactics.first_assum(ih => @tactics.match_mp_tac(mp(ih, tail))), asm_rw([])]),
              @tactics.match_accept_tac(thm("init_data_size_pos")),
              @tactics.match_accept_tac(thm("init_data_list_size_pos")),
            ])),
          ]))
        })),
      ]),
    ]))]),
  )
  let read_keep = lemma(
    "genv_read_as_zero_unchanged",
    "∀ pred : (Positive, Int) -> Bool, " + loc + "∀ len : Int, ∀ m' : Mem, genv_read_as_zero(m, b, p, len) → mem_unchanged_on(pred, m, m') → (∀ i : Int, p <= i && i < p + len → pred(b, i)) → genv_read_as_zero(m', b, p, len)",
    seq([
      gens, @tactics.disch_tac,
      @tactics.disch_then(h => seq([
        rw([read]), @tactics.disch_tac, gens, strip(),
        meson([read, mp(thm("mem_load_unchanged_on"), h),
          int_arith_rule("∀ p : Int, ∀ q : Int, ∀ c : Int, ∀ len : Int, ∀ i : Int, p <= q → q + c <= p + len → q <= i && i < q + c → p <= i && i < p + len")]),
      ])),
    ]),
  )
  let size_conv = thm("size_chunk_conv")
  let byte = "Byte((integers_zero : Word[8]))"
  let replicate = @lists.thm("REPLICATE")
  let bytes_zero = lemma(
    "genv_proj_bytes_zero",
    "∀ n : Num, proj_bytes(REPLICATE(n, \{byte})) == SOME(REPLICATE(n, (integers_zero : Word[8])))",
    seq([@nums.induct_tac, rw([replicate, thm("proj_bytes")]), asm_rw([])]),
  )
  let decode_zero = lemma(
    "genv_decode_int_zero",
    "∀ n : Num, decode_int(REPLICATE(n, (integers_zero : Word[8]))) == \{z0}",
    seq([
      rw([thm("decode_int"), thm("rev_if_be"), thm("archi_big_endian")]),
      @nums.induct_tac, rw([replicate, thm("int_of_bytes"), thm("integers_unsigned_zero")]),
      asm_rw([]), int_arith(),
    ]),
  )
  let decoded = lemma(
    "genv_readbytes_as_zero_read_as_zero",
    loc + "∀ len : Int, genv_readbytes_as_zero(m, b, p, len) → genv_read_as_zero(m, b, p, len)",
    seq([
      rw([read]), gens, rw([readbytes]), @tactics.disch_then(zero => seq([
        gens, strip(),
        @tactics.mp_tac(@bool.specl(@list.List([tm("(q : Int)"), tm("size_chunk_nat((chunk : Memory_chunk))")]), zero)),
        rw([@equal.gsym(size_conv)]), asm_rw([]),
        @tactics.disch_then(bytes => @tactics.mp_tac(mp(thm("mem_loadbytes_load"), bytes))), asm_rw([]),
      ])),
      @tactics.struct_cases_tac(@bool.ispec(tm("(chunk : Memory_chunk)"), @ind_types.cases("memory_chunk"))),
      rw([thm("decode_val"), bytes_zero, decode_zero, @equal.gsym(thm("integers_zero")),
        thm("float32_of_bits"), thm("float_of_bits"), thm("float32_zero"), thm("float_zero"), thm("vzero"),
        thm("integers_zero_ext"), thm("integers_sign_ext"), thm("integers_unsigned_zero"),
        thm("zzero_ext"), thm("zsign_ext"), thm("zmod"), thm("zdiv"), @int.thm("INT_DIV_ZERO"),
        @int.thm("INT_NEG_0"), @int.thm("INT_MUL_RZERO"), @int.thm("INT_SUB_RZERO"),
        thm("two_p"), @int.thm("NUM_OF_INT_OF_NUM"), thm("val_norm_bool"), thm("val_is_bool"), thm("vfalse")]),
      @tactics.conv_tac(@int.int_reduce_conv),
      rw([@int.thm("NUM_OF_INT_OF_NUM")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @tactics.conv_tac(@int.int_reduce_conv),
      rw([@equal.gsym(thm("integers_zero")), @ind_types.injectivity("option")]),
    ]),
  )
  let _ = lemma(
    "genv_store_zeros_read_as_zero",
    loc + "∀ n : Int, ∀ m' : Mem, store_zeros(m, b, p, n) == SOME(m') → genv_read_as_zero(m', b, p, n)",
    meson([decoded, thm("genv_store_zeros_loadbytes")]),
  )
  let load_tail = lemma(
    "genv_load_after_init_store",
    ge + "∀ chunk : Memory_chunk, ∀ v : Val, " + loc + "∀ m1 : Mem, ∀ il : List[Init_data], ∀ m' : Mem, mem_store(chunk, m, b, p, v) == SOME(m1) → genv_store_init_data_list(ge, m1, b, p + size_chunk(chunk), il) == SOME(m') → mem_load(chunk, m', b, p) == SOME(val_load_result(chunk, v))",
    seq([
      gens, @tactics.disch_then(head => @tactics.disch_then(tail => seq([
        genv_apply(thm("mem_load_unchanged_on")),
        @tactics.exists_tac(tm("((b0 : Positive) => (i : Int) => i < (p : Int) + size_chunk((chunk : Memory_chunk)))")),
        @tactics.exists_tac(tm("(m1 : Mem)")), rw([]), @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(@list.List([
          genv_close(seq([@tactics.match_mp_tac(mp(unc_list, tail)), rw([]), int_arith()])),
          int_arith(),
          @tactics.match_accept_tac(mp(thm("mem_load_store_same"), head)),
        ])),
      ]))),
    ]),
  )
  let read_space = lemma(
    "genv_read_init_space",
    loc + "∀ n : Int, ∀ len : Int, ∀ m' : Mem, genv_read_as_zero(m, b, p, max(n, \{z0}) + len) → \{z0} <= len → mem_unchanged_on((b0 : Positive) => (i : Int) => i < p + max(n, \{z0}), m, m') → genv_read_as_zero(m', b, p, n)",
    seq([
      gens, @tactics.disch_then(init => seq([
        @tactics.disch_tac, @tactics.disch_tac,
        genv_apply(@bool.specl(@list.List([
          tm("((b0 : Positive) => (i : Int) => i < (p : Int) + max((n : Int), \{z0}))"),
          tm("(m : Mem)"), tm("(b : Positive)"), tm("(p : Int)"), tm("(n : Int)"), tm("(m' : Mem)"),
        ]), read_keep)),
        asm_rw([]), @tactics.thenl(@tactics.conj_tac, @list.List([
          seq([
            genv_apply(mp(read_subrange, init)), rw([le_refl]),
            @tactics.undisch_tac(tm("\{z0} <= (len : Int)")), int_arith(),
          ]),
          int_arith(),
        ])),
      ])),
    ]),
  )
  let _ = lemma(
    "genv_store_init_data_list_charact",
    ge + "∀ b : Positive, ∀ il : List[Init_data], ∀ m : Mem, ∀ p : Int, ∀ m' : Mem, genv_store_init_data_list(ge, m, b, p, il) == SOME(m') → genv_read_as_zero(m, b, p, init_data_list_size(il)) → genv_load_store_init_data(ge, m', b, p, il)",
    seq([@tactics.gen_tac, @tactics.gen_tac, @tactics.thenl(@lists.list_induct_tac, @list.List([
      rw([thm("genv_load_store_init_data")]),
      seq([
        case_store, rw([thm("genv_load_store_init_data"), list_size]),
        @tactics.disch_then(tail => genv_result("genv_store_init_data", head => {
          let unch = mp(mp(regions, head), tail)
          @tactics.disch_then(init => seq([
            @tactics.assume_tac(init),
            sub_suffix("genv_read_as_zero", read_subrange, init),
            carry_suffix("genv_read_as_zero", read_keep, unc_head(unch)),
            @tactics.thenl(@tactics.conj_tac, @list.List([
              seq([
                @tactics.mp_tac(head), @tactics.mp_tac(tail), @tactics.mp_tac(unc_tail(unch)), @tactics.mp_tac(init),
                @tactics.struct_cases_tac(@bool.ispec(tm("(h : Init_data)"), @ind_types.cases("init_data"))),
                rw([one, size_addrof, size, @ind_types.injectivity("option")]),
                @tactics.try_tac(seq([genv_init_cases("genv_find_symbol", @ind_types.cases("option")), asm_rw([@ind_types.distinctness("option"), @ind_types.injectivity("option")])])),
                @tactics.disch_tac, @tactics.disch_tac,
                @tactics.disch_then(rest => @tactics.first(@list.List([
                  @tactics.disch_then(write => {
                    let reductions = [thm("size_chunk"), thm("size_chunk_Mptr"), thm("val_load_result"), thm("archi_ptr64"), thm("mptr")]
                    let result = @drule.match_mp(@simp.rewrite_rule(ths(reductions))(mp(load_tail, write)))(
                      @simp.rewrite_rule(ths(reductions))(rest),
                    )
                    seq([
                      rw(reductions),
                      @tactics.try_tac(genv_result("genv_find_symbol", sym =>
                        @tactics.exists_tac(@kernel.rand(@kernel.rand(@kernel.concl(sym)))),
                      )),
                      asm_rw([result]),
                    ])
                  }),
                  seq([
                    @tactics.disch_tac, subst_vars(),
                    genv_apply(read_space),
                    @tactics.exists_tac(tm("(a : Mem)")),
                    @tactics.exists_tac(tm(ts)),
                    asm_rw([list_pos]),
                  ]),
                ]))),
              ]),
              seq([@tactics.first_assum(ih => @tactics.match_mp_tac(mp(ih, tail))), asm_rw([])]),
            ])),
          ]))
        })),
      ]),
    ]))]),
  )
}

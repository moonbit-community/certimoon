// Little-endian lane equations. Only a complete 16-byte slice is needed
// for a load. Packing reduces each arithmetic result modulo its lane size.

///|
fn prove_simd_lanes() -> Unit raise {
  let w = bulk_bytes
  let calc = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let bounds = lemma(
    "num_of_bytes_length_bound",
    "∀ bs : \{w}, num_of_bytes(bs) < EXP(256,LENGTH(bs))",
    seq([
      @lists.list_induct_tac,
      term_rw([@wasm.thm("num_of_bytes"),@lists.thm("LENGTH"),@arith.thm("EXP")]),
      calc,
      @tactics.mp_tac(term_at(thm("val_byte_bound"),["(h : Word[8])"])),
      @int.asm_arith_tac,
    ]),
  )
  let byte = lemma(
    "le_byte_split",
    "∀ b : Word[8], ∀ n : Num, (word(val(b)+256*n) : Word[8]) == b && DIV(val(b)+256*n,256) == n",
    seq([
      bulk_strip(),
      term_rw([@equal.gsym(@words.thm("VAL_EQ")),@words.thm("VAL_WORD"),@words.thm("DIMINDEX_8"),
        arith("∀ m : Num, ∀ n : Num, m+256*n == 256*n+m")]),
      calc,
      @simp.simp_tac(ths([@arith.thm("DIV_MULT_ADD"),@arith.thm("MOD_MULT_ADD"),arith("!(256 == 0)"),
        @arith.thm("MOD_LT"),@arith.thm("DIV_LT"),thm("val_byte_bound"),@arith.thm("ADD_CLAUSES")])),
    ]),
  )
  let le = lemma(
    "le_bytes_num_of_bytes",
    "∀ bs : \{w}, le_bytes(LENGTH(bs),num_of_bytes(bs)) == bs",
    seq([
      @lists.list_induct_tac,
      term_asm([@lists.thm("LENGTH"),@wasm.thm("num_of_bytes"),@wasm.thm("le_bytes"),byte]),
    ]),
  )
  let _ = lemma(
    "serialise_deserialise_v128",
    "∀ bs : \{w}, LENGTH(bs) == 16 → serialise_v128(deserialise_v128(bs)) == bs",
    seq([
      bulk_strip(),
      @tactics.mp_tac(term_at(bounds,["(bs : \{w})"])),
      @tactics.mp_tac(term_at(le,["(bs : \{w})"])),
      term_asm(["serialise_v128","deserialise_v128","dest_mk_v128"].map(@wasm.thm) +
        [@words.thm("VAL_WORD"),@words.thm("DIMINDEX_128")]),
      calc,
      bulk_strip(),
      @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
    ]),
  )
  let _ = lemma(
    "deserialise_serialise_v128",
    "∀ v : V128, deserialise_v128(serialise_v128(v)) == v",
    seq([
      @tactics.gen_tac,
      @tactics.mp_tac(term_at(@words.thm("VAL_BOUND"),["dest_v128((v : V128))"])),
      term_rw([@wasm.thm("deserialise_v128"),@wasm.thm("serialise_v128"),
        thm("num_of_le_bytes"),@words.thm("DIMINDEX_128")]),
      calc,
      bulk_strip(),
      @simp.asm_simp_tac(ths([@arith.thm("MOD_LT"),@words.thm("WORD_VAL"),@bool.conjunct1(@wasm.thm("v128_typedef"))])),
    ]),
  )
  let _ = lemma(
    "v128_load_byte",
    "∀ xs : \{w}, ∀ j : Num, ∀ i : Num, j+16 <= LENGTH(xs) && i < 16 → v128_u8(deserialise_v128(take(16,drop(j,xs))),i) == val(EL(j+i,xs))",
    seq([
      bulk_strip(),
      have("16 <= LENGTH(drop((j : Num),(xs : \{w})))", seq([term_rw([thm("length_drop")]),@int.asm_arith_tac])),
      have("(j : Num)+(i : Num) < LENGTH((xs : \{w}))", @int.asm_arith_tac),
      @simp.asm_simp_tac(ths([@wasm.thm("v128_u8"),thm("serialise_deserialise_v128"),
        thm("length_take"),thm("el_take"),thm("el_drop")])),
    ]),
  )
  let compute = @wasm.compute_conv([])
  for (width, count, base) in [(16,8,"65536"),(32,4,"4294967296")] {
    let size = width / 8
    let pack = "v128_pack\{width}"
    let lane = "v128_u\{width}"
    let shape = "Svi(I\{width}_\{count})"
    let pack_bytes = lemma(
      "serialise_" + pack,
      "∀ f : (Num) -> Num, serialise_v128(\{pack}(f)) == concat([" +
      Array::makei(count,i => "le_bytes(\{size},f(\{i}))").join(",") + "])",
      seq([
        term_rw([@wasm.thm(pack)]),
        @tactics.gen_tac,
        @tactics.match_mp_tac(thm("serialise_deserialise_v128")),
        term_rw([@wasm.thm("concat"),@lists.thm("LENGTH_APPEND"),@lists.thm("LENGTH"),@wasm.thm("le_bytes_length")]),
        calc,
      ]),
    )
    let cases = arith("∀ i : Num, i < \{count} → (" +
      Array::makei(count,i => "i == \{i}").join(" || ") + ")")
    let lane_bytes = lemma(
      pack + "_bytes",
      "∀ f : (Num) -> Num, ∀ i : Num, i < \{count} → lane_bytes(\{shape},i,ConstVec128(\{pack}(f))) == le_bytes(\{size},f(i))",
      seq([
        bulk_strip(),
        term_rw([@wasm.thm("lane_bytes"),@wasm.thm("bits_vec"),pack_bytes]),
        @tactics.first_assum(t => @tactics.struct_cases_tac(@drule.match_mp(cases)(t))),
        @tactics.conv_tac(compute),
      ]),
    )
    let get = lemma(
      pack + "_lane",
      "∀ f : (Num) -> Num, ∀ i : Num, i < \{count} → \{lane}(\{pack}(f),i) == MOD(f(i),\{base})",
      seq([
        bulk_strip(),
        @simp.asm_simp_tac(ths([@wasm.thm(lane),lane_bytes,thm("num_of_le_bytes")])),
        calc,
        term_rw([]),
      ]),
    )
    let _ = lemma(
      "v128_zero\{width}",
      "∀ i : Num, i < \{count} → \{lane}(mk_v128(word(0)),i) == 0",
      seq([
        bulk_strip(),
        @tactics.first_assum(t => @tactics.struct_cases_tac(@drule.match_mp(cases)(t))),
        @tactics.conv_tac(compute),
      ]),
    )
    let ops = if width == 16 {
      [
        ("I16x8_extend_low_i8x16_u", "v128_u8(x,i)", false),
        ("I16x8_extend_high_i8x16_u", "v128_u8(x,i+8)", false),
        ("I16x8_extadd_pairwise_i8x16_u", "v128_u8(x,2*i)+v128_u8(x,2*i+1)", false),
        ("I16x8_add", "v128_u16(x,i)+v128_u16(y,i)", true),
      ]
    } else {
      [
        ("I32x4_extadd_pairwise_i16x8_u", "v128_u16(x,2*i)+v128_u16(x,2*i+1)", false),
        ("I32x4_add", "v128_u32(x,i)+v128_u32(y,i)", true),
        ("I32x4_extmul_low_i16x8_u", "v128_u16(x,i)*v128_u16(y,i)", true),
        ("I32x4_extmul_high_i16x8_u", "v128_u16(x,i+4)*v128_u16(y,i+4)", true),
      ]
    }
    for (op,rhs,binary) in ops {
      let vars = if binary { "∀ y : V128, " } else { "" }
      let app = if binary { "v128_bin(\{op},x,y)" } else { "app_unop_vec_v(\{op},x)" }
      let _ = lemma(
        "lane_" + op.to_lower(),
        "∀ x : V128, \{vars}∀ i : Num, i < \{count} → \{lane}(\{app},i) == MOD(\{rhs},\{base})",
        seq([
          bulk_strip(),
          @simp.asm_simp_tac(ths([@wasm.thm("app_unop_vec_v"),@wasm.thm("v128_bin"),get])),
        ]),
      )
    }
  }
}

// Connect the protocol's bit-level observations to Wasm i32 cells. No
// alignment assumption is needed, including at the last four bytes.

///|
fn sd_cell_rules() -> Unit raise {
  let l = @lists.thm
  let w = @words.thm
  let calc = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let num = @tactics.conv_tac(@words.word_reduce_conv)
  let p = "(prefix : \{bs})"
  let z = "(suffix : \{bs})"
  let x = "(x : Word[32])"
  let xs = "(xs : \{bs})"
  let i = "(i : Num)"
  def("sd_at", "sd_at((state : \{bs}),\{i}) == le_bits(state,8*i,32)")
  let _ = lemma(
    "sd_flush_bytes",
    "∀ n : Num, ∀ k : Num, le_bytes(n,k) == flush_bytes(n,k)",
    seq([@nums.induct_tac, arw([@wasm.thm("le_bytes"), thm("flush_bytes")])]),
  )
  let _ = lemma(
    "sd_pack_four",
    "∀ xs : \{bs}, LENGTH(xs) == 4 → serialise_i32(deserialise_i32(xs)) == xs",
    seq([
      strip,
      @tactics.mp_tac(at("num_of_bytes_length_bound", [xs])),
      @tactics.mp_tac(at("le_bytes_num_of_bytes", [xs])),
      arw([
        @wasm.thm("serialise_i32"),
        @wasm.thm("deserialise_i32"),
        w("VAL_WORD"),
        w("DIMINDEX_32"),
      ]),
      calc,
      strip,
      @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
    ]),
  )
  let _ = lemma(
    "sd_at_pack",
    "∀ prefix : \{bs}, ∀ suffix : \{bs}, ∀ x : Word[32], " +
    "sd_at(APPEND(prefix,APPEND(serialise_i32(x),suffix)),LENGTH(prefix)) == val(x)",
    seq([
      gen,
      @tactics.mp_tac(at("flush_bytes_read", ["4", "val(\{x})", p, z])),
      @tactics.mp_tac(@bool.ispec(tm(x), w("VAL_BOUND"))),
      rw([
        thm("sd_at"),
        @wasm.thm("serialise_i32"),
        thm("sd_flush_bytes"),
        w("DIMINDEX_32"),
      ]),
      calc,
      @tactics.disch_tac,
      arw([]),
    ]),
    kind="theorem",
  )
  let mid = "take(4,drop(\{i},\{xs}))"
  let _ = lemma(
    "sd_at_slice",
    "∀ xs : \{bs}, ∀ i : Num, i+4 <= LENGTH(xs) → " +
    "sd_at(xs,i) == val(deserialise_i32(\{mid}))",
    seq([
      strip,
      @logic.have("\{i} <= LENGTH(\{xs})", @int.asm_arith_tac),
      @logic.have(
        "LENGTH(\{mid}) == 4",
        seq([@tactics.match_mp_tac(thm("bulk_slice_length")), arw([])]),
      ),
      @tactics.mp_tac(
        at("sd_at_pack", [
          "take(\{i},\{xs})",
          "drop(4,drop(\{i},\{xs}))",
          "deserialise_i32(\{mid})",
        ]),
      ),
      @simp.asm_simp_tac(
        ths([thm("sd_pack_four"), thm("length_take"), thm("bulk_join")]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_at_word",
    "∀ xs : \{bs}, ∀ i : Num, i+4 <= LENGTH(xs) → " +
    "serialise_i32(word(sd_at(xs,i))) == \{mid}",
    seq([
      strip,
      @simp.asm_simp_tac(
        ths([
          thm("sd_at_slice"),
          w("WORD_VAL"),
          thm("sd_pack_four"),
          thm("bulk_slice_length"),
        ]),
      ),
    ]),
  )
  let _ = lemma(
    "sd_at_bound",
    "∀ xs : \{bs}, ∀ i : Num, sd_at(xs,i) < 4294967296",
    seq([
      gen,
      @tactics.mp_tac(at("le_bits_bound", ["32", xs, "8*\{i}"])),
      rw([thm("sd_at")]),
      calc,
      rw([]),
    ]),
  )
  def(
    "sd_write",
    "sd_write(\{xs},\{i},\{x}) == APPEND(take(i,xs),APPEND(serialise_i32(x),drop(4,drop(i,xs))))",
  )
  let _ = lemma(
    "sd_write_view",
    "∀ xs : \{bs}, ∀ i : Num, ∀ x : Word[32], i+4 <= LENGTH(xs) → " +
    "LENGTH(sd_write(xs,i,x)) == LENGTH(xs) && sd_at(sd_write(xs,i,x),i) == val(x)",
    seq([
      strip,
      @logic.have("\{i} <= LENGTH(\{xs})", @int.asm_arith_tac),
      @tactics.mp_tac(
        at("sd_at_pack", ["take(\{i},\{xs})", "drop(4,drop(\{i},\{xs}))", x]),
      ),
      @simp.asm_simp_tac(
        ths([
          thm("sd_write"),
          thm("length_take"),
          thm("length_drop"),
          l("LENGTH_APPEND"),
          thm("serialise_i32_length"),
        ]),
      ),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
  let _ = lemma(
    "zval",
    "∀ m : Num, m < 4294967296 → val((word(m) : Word[32])) == m",
    seq([
      strip,
      rw([w("VAL_WORD"), w("DIMINDEX_32")]),
      calc,
      @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
    ]),
  )
  let _ = lemma(
    "sd_val_word",
    "∀ n : Num, n < 4294967296 → val((word(n) : Word[32])) == n",
    seq([
      strip,
      rw([w("VAL_WORD"), w("DIMINDEX_32")]),
      calc,
      @simp.asm_simp_tac(ths([@arith.thm("MOD_LT")])),
    ]),
  )
  let _ = lemma(
    "sd_cell_val",
    "∀ xs : \{bs}, ∀ i : Num, val((word(sd_at(xs,i)) : Word[32])) == sd_at(xs,i)",
    seq([
      gen,
      @tactics.match_mp_tac(thm("sd_val_word")),
      @tactics.match_accept_tac(thm("sd_at_bound")),
    ]),
  )
  let _ = lemma(
    "sd_val_zx8",
    "∀ b : Word[8], val((word_zx(b) : Word[32])) == val(b)",
    seq([
      gen,
      @tactics.mp_tac(at("val_byte_bound", ["(b : Word[8])"])),
      rw([w("word_zx"), w("VAL_WORD"), w("DIMINDEX_32")]),
      calc,
      strip,
      @tactics.match_mp_tac(@arith.thm("MOD_LT")),
      @int.asm_arith_tac,
    ]),
  )
  for (op, b) in [("and", "&&"), ("or", "||")] {
    let _ = lemma(
      "sd_bool_" + op,
      "∀ a : Bool, ∀ b : Bool, word_\{op}(wasm_bool(a),wasm_bool(b)) == wasm_bool(a \{b} b)",
      seq([
        gen,
        @class.bool_cases_tac(tm("(a : Bool)")),
        @class.bool_cases_tac(tm("(b : Bool)")),
        rw([@wasm.thm("wasm_bool")]),
        num,
        rw([]),
      ]),
    )
  }
  let _ = lemma(
    "sd_low_mask",
    "∀ n : Num, n < 16 → val((word_sub(word_jshl(word(1),word(n)),word(1)) : Word[32])) == EXP(2,n)-1",
    seq([@tactics.conv_tac(@calc_num.expand_cases_conv), num, calc, rw([])]),
  )
  let _ = lemma(
    "sd_zero_byte",
    "∀ n : Num, ∀ j : Num, j < n → EL(j,REPLICATE(n,(word(0) : Word[8]))) == word(0)",
    seq([
      @nums.induct_tac,
      @nums.induct_tac,
      rw([
        l("REPLICATE"),
        l("EL"),
        l("TL"),
        l("HD"),
        @arith.thm("LT_SUC"),
        arith("∀ i : Num, !(i < 0)"),
      ]),
      @tactics.first_assum(t => @tactics.match_accept_tac(t)),
    ]),
  )
  let _ = lemma(
    "sd_at_octets",
    "∀ xs : \{bs}, ∀ i : Num, sd_at(xs,i) == " +
    "zbyte(xs,i)+256*zbyte(xs,i+1)+65536*(zbyte(xs,i+2)+256*zbyte(xs,i+2+1))",
    seq([
      gen,
      @tactics.mp_tac(
        at("store_read_split", ["16", sd_xs, "8*(i : Num)", "16"]),
      ),
      calc,
      rw([
        thm("sd_at"),
        arith("∀ i : Num, 8*i+16 == 8*(i+2)"),
        thm("store_read16"),
      ]),
    ]),
  )
  let _ = lemma(
    "sd_drop_twice",
    "∀ n : Num, ∀ xs : \{bs}, ∀ i : Num, drop(n,drop(i,xs)) == drop(i+n,xs)",
    seq([
      @nums.induct_tac,
      rw([@wasm.thm("drop"), @arith.thm("ADD_CLAUSES")]),
      @lists.list_induct_tac,
      @nums.induct_tac,
      arw([@wasm.thm("drop"), @arith.thm("ADD_CLAUSES")]),
    ]),
  )
  let _ = lemma(
    "sd_el_fill",
    "∀ n : Num, ∀ j : Num, ∀ x : A, j < n → EL(j,REPLICATE(n,x)) == x",
    seq([
      @nums.induct_tac,
      @nums.induct_tac,
      rw([
        l("REPLICATE"),
        l("EL"),
        l("TL"),
        l("HD"),
        @arith.thm("LT_SUC"),
        arith("∀ i : Num, !(i < 0)"),
      ]),
      strip,
      @tactics.first_assum(t => @tactics.match_mp_tac(t)),
      arw([]),
    ]),
  )
  sd_cell_access()
}

///|
fn sd_cell_access() -> Unit raise {
  let v = "(v : List[Value])"
  let l = "(l : List[Value])"
  let p = word("p")
  let j = word("j")
  let xs = "(xs : \{bs})"
  let i = "val(\{j})"
  let a = "val(\{p})"
  let x = word("x")
  let old = word("word(sd_at(\{xs},\{i}))")
  let frame = region([
    "pts(\{a},take(\{i},\{xs}))",
    "pts(\{a}+\{i}+4,drop(4,drop(\{i},\{xs})))",
  ])
  let mem = (data : String) => region(["pts(\{a},\{data})"])
  let addr = "word_add(\{p},\{j})"
  for store in [false, true] {
    let op = if store { "store" } else { "load" }
    let opcode = if store { "Store" } else { "Load" }
    let extra = if store { [x] } else { [] }
    let slots = [v, l, "\{a}+\{i}", old, frame, addr, "(al : Num)", "0"] + extra
    let rule = normal(at("st_cell_" + op, slots))
    let stack = "APPEND(v,\{values([addr]+extra)})"
    let after = if store { "v" } else { "APPEND(v,\{values([old])})" }
    let next = if store { "sd_write(\{xs},\{i},\{x})" } else { xs }
    let _ = lemma(
      "sd_cell_" + op,
      "∀ v : List[Value], ∀ l : List[Value], ∀ p : Word[32], ∀ j : Word[32], ∀ xs : \{bs}, ∀ al : Num, ∀ fp : \{rty}, " +
      (if store { "∀ x : Word[32], " } else { "" }) +
      "val(p)+LENGTH(xs) <= 4294967296 && val(j)+4 <= LENGTH(xs) → " +
      "sl_triple(st(\{stack},l,\{mem(xs)}),[\{opcode}(T_i32,NONE,al,0)],st(\{after},l,\{mem(next)}))",
      seq([
        strip,
        @logic.have(
          "\{a}+\{i} < 4294967296 && \{i} <= LENGTH(\{xs})",
          @int.asm_arith_tac,
        ),
        @logic.split_conjs(),
        @tactics.mp_tac(rule),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([
            @simp.asm_simp_tac(
              ths([thm("val_add_nowrap"), @arith.thm("ADD_CLAUSES")]),
            ),
            @tactics.all_tac,
          ]),
        ),
        @tactics.mp_tac(at("bulk_focus", [a, xs, i, "4"])),
        @tactics.thenl(
          @tactics.ants_tac,
          @list.List([arw([]), @tactics.disch_tac]),
        ),
        @simp.asm_simp_tac(
          ths([
            thm("sd_write"),
            thm("bulk_splice"),
            thm("sd_at_word"),
            thm("serialise_i32_length"),
            thm("star_assoc"),
            @class.thm("ETA_AX"),
          ]),
        ),
      ]),
    )
  }
}

// The symbol vector holds packed little-endian u16s. The three rows
// above it hold u32s. Keep byte addressing explicit for both views.

///|
fn sd_half_rules() -> Unit raise {
  let w = @wasm.thm
  let l = @lists.thm
  let a = @arith.thm
  let xs = "(xs : \{bs})"
  let i = "(i : Num)"
  let calc = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let two = arith("2 == SUC(SUC(0))")
  let four = arith("4 == SUC(SUC(SUC(SUC(0))))")
  let _ = lemma(
    "sd_half_pack",
    "∀ x : Word[32], bytes_takefill(zero_byte,tp_num_length(Tp_i16),serialise_i32(x)) == le_bytes(2,val(x))",
    rw([
      w("tp_num_length"),
      four,
      two,
      w("serialise_i32"),
      w("le_bytes"),
      w("bytes_takefill"),
      w("takefill"),
    ]),
  )
  let _ = lemma(
    "sd_half_length",
    "∀ n : Num, LENGTH(le_bytes(2,n)) == 2",
    rw([two, w("le_bytes"), l("LENGTH")]),
  )
  let _ = lemma(
    "sd_pad_bytes",
    "∀ xs : \{bs}, num_of_bytes(takefill(zero_byte,LENGTH(xs)+2,xs)) == num_of_bytes(xs)",
    seq([
      @lists.list_induct_tac,
      arw([l("LENGTH"), a("ADD_CLAUSES"), w("takefill"), w("num_of_bytes")]),
      rw([
        two,
        w("zero_byte"),
        w("takefill"),
        w("num_of_bytes"),
        @words.thm("VAL_WORD_0"),
        a("MULT_CLAUSES"),
        a("ADD_CLAUSES"),
      ]),
    ]),
  )
  let _ = lemma(
    "sd_half_unpack",
    "∀ xs : \{bs}, LENGTH(xs) == 2 → deserialise_i32(sign_extend(U,4,xs)) == word(num_of_bytes(xs))",
    seq([
      strip,
      @tactics.mp_tac(at("sd_pad_bytes", [xs])),
      arw([w("sign_extend"), w("deserialise_i32"), w("bytes_takefill")]),
      calc,
      @tactics.disch_tac,
      arw([]),
    ]),
  )
  let _ = lemma(
    "sd_half_bits",
    "∀ xs : \{bs}, ∀ i : Num, i+2 <= LENGTH(xs) → num_of_bytes(take(2,drop(i,xs))) == le_bits(xs,8*i,16)",
    seq([
      strip,
      @logic.have("\{i} <= LENGTH(\{xs})", @int.asm_arith_tac),
      @logic.have(
        "LENGTH(take(2,drop(\{i},\{xs}))) == 2",
        seq([@tactics.match_mp_tac(thm("bulk_slice_length")), arw([])]),
      ),
      @tactics.mp_tac(
        at("flush_bytes_read", [
          "2",
          "num_of_bytes(take(2,drop(\{i},\{xs})))",
          "take(\{i},\{xs})",
          "drop(2,drop(\{i},\{xs}))",
        ]),
      ),
      @tactics.mp_tac(at("le_bytes_num_of_bytes", ["take(2,drop(\{i},\{xs}))"])),
      @tactics.mp_tac(
        at("num_of_bytes_length_bound", ["take(2,drop(\{i},\{xs}))"]),
      ),
      @simp.asm_simp_tac(ths([thm("sd_flush_bytes"), thm("length_take")])),
      calc,
      @tactics.disch_tac,
      @tactics.disch_tac,
      arw([thm("bulk_join")]),
      @tactics.disch_tac,
      arw([]),
    ]),
  )
  let v = "(v : List[Value])"
  let lc = "(l : List[Value])"
  let k = word("k")
  let al = "(al : Num)"
  let off = "(off : Num)"
  let x = word("x")
  let old = "(old : \{bs})"
  let bare = "(vs0 : List[Value]) => (ls : List[Value]) => (gs : List[Value]) => (ms : Num) => (h : \{heap}) => " +
    "vs0 == \{v} && ls == \{lc} && (fp : \{rty})(gs,ms,h)"
  let mem = (s : String) => region(["pts((base : Num),\{s})"])
  let vars = "∀ v : List[Value], ∀ l : List[Value], ∀ base : Num, ∀ old : \{bs}, ∀ fp : \{rty}, ∀ k : Word[32], ∀ al : Num, ∀ off : Num, "
  for write in [false, true] {
    let op = if write { "store" } else { "load" }
    let args = [bare, k, al, off, "Tp_i16", if write { x } else { "U" }, old]
    let rule = at("sl_" + op + "_packed_i32", args)
    let part = parts(@basics.dest_imp(@kernel.concl(rule)).1)
    let entry = "st(APPEND(v,\{values(if write {["k","x"]} else {["k"]})}),l,\{mem(old)})"
    let after = if write {
      "[Store(T_i32,SOME(Tp_i16),al,off)],st(v,l,\{mem("le_bytes(2,val(x))")})"
    } else {
      "[Load(T_i32,SOME((Tp_i16,U)),al,off)],st(APPEND(v,\{values(["word(num_of_bytes(old))"])}),l,\{mem(old)})"
    }
    let entail = seq([
      gen,
      rw([thm("st"), thm("star_pure_r"), @class.thm("ETA_AX")]),
      strip,
      @logic.subst_vars(),
      @tactics.try_tac(sd_witness([v])),
      @tactics.rule_assum_tac(@simp.rewrite_rule(ths([thm("sd_half_pack")]))),
      @simp.asm_simp_tac(
        ths([
          thm("sd_half_unpack"),
          thm("sd_half_pack"),
          thm("star_pure_r"),
          @class.thm("ETA_AX"),
        ]),
      ),
    ])
    let _ = lemma(
      "sd_" + op + "16_cell",
      vars +
      (if write { "∀ x : Word[32], " } else { "" }) +
      "LENGTH(old) == 2 && val(k)+off == base → sl_triple(\{entry},\{after})",
      seq([
        strip,
        @tactics.match_mp_tac(thm("sl_conseq")),
        @tactics.exists_tac(part[0]),
        @tactics.exists_tac(part[2]),
        @tactics.repeat_tac(@tactics.conj_tac),
        @tactics.first(
          @list.List([
            @logic.solve(
              seq([@tactics.match_mp_tac(rule), arw([w("tp_num_length")])]),
            ),
            entail,
          ]),
        ),
      ]),
    )
  }
}

///|
fn sd_table_access() -> Unit raise {
  let v = "(v : List[Value])"
  let l = "(l : List[Value])"
  let p = word("p")
  let j = word("j")
  let xs = "(xs : \{bs})"
  let off = "(off : Num)"
  let i = "val(\{j})+\{off}"
  let a = "val(\{p})"
  let x = word("x")
  let mem = (data : String) => region(["pts(\{a},\{data})"])
  let addr = "word_add(\{p},\{j})"
  for bytes in [2, 4] {
    let packed = bytes == 2
    let frame = region([
      "pts(\{a},take(\{i},\{xs}))",
      "pts(\{a}+(\{i})+\{bytes},drop(\{bytes},drop(\{i},\{xs})))",
    ])
    let mid = "take(2,drop(\{i},\{xs}))"
    let old = if packed { mid } else { word("word(sd_at(\{xs},\{i}))") }
    for store in [false, true] {
      let op = if store { "store" } else { "load" }
      let opcode = if store { "Store" } else { "Load" }
      let extra = if store { [x] } else { [] }
      let slots = [v, l, "\{a}+(\{i})", old, frame, addr, "(al : Num)", off] +
        extra
      let rule = normal(
        at(if packed { "sd_" + op + "16_cell" } else { "st_cell_" + op }, slots),
      )
      let stack = "APPEND(v,\{values([addr]+extra)})"
      let load = if packed { "word(le_bits(\{xs},8*(\{i}),16))" } else { old }
      let after = if store { "v" } else { "APPEND(v,\{values([load])})" }
      let next = if !store {
        xs
      } else if packed {
        "APPEND(take(\{i},\{xs}),APPEND(le_bytes(2,val(\{x})),drop(2,drop(\{i},\{xs}))))"
      } else {
        "sd_write(\{xs},\{i},\{x})"
      }
      let size = if !packed {
        "NONE"
      } else if store {
        "SOME(Tp_i16)"
      } else {
        "SOME((Tp_i16,U))"
      }
      let _ = lemma(
        "sd_table_" + op + "\{bytes*8}",
        "∀ v : List[Value], ∀ l : List[Value], ∀ p : Word[32], ∀ j : Word[32], ∀ xs : \{bs}, ∀ al : Num, ∀ off : Num, ∀ fp : \{rty}, " +
        (if store { "∀ x : Word[32], " } else { "" }) +
        "val(p)+LENGTH(xs) <= 4294967296 && val(j)+off+\{bytes} <= LENGTH(xs) → " +
        "sl_triple(st(\{stack},l,\{mem(xs)}),[\{opcode}(T_i32,\{size},al,off)],st(\{after},l,\{mem(next)}))",
        seq([
          strip,
          @logic.have(
            "\{a}+val(\{j}) < 4294967296 && \{i} <= LENGTH(\{xs})",
            @int.asm_arith_tac,
          ),
          @logic.split_conjs(),
          @tactics.mp_tac(rule),
          @tactics.thenl(
            @tactics.ants_tac,
            @list.List([
              @simp.asm_simp_tac(
                ths([
                  thm("val_add_nowrap"),
                  thm("bulk_slice_length"),
                  @arith.thm("ADD_ASSOC"),
                ]),
              ),
              @tactics.all_tac,
            ]),
          ),
          sd_fact("bulk_focus", [a, xs, i, bytes.to_string()], arw([])),
          @simp.asm_simp_tac(
            ths([
              thm("sd_write"),
              thm("bulk_splice"),
              thm("sd_at_word"),
              thm("sd_half_bits"),
              thm("serialise_i32_length"),
              thm("sd_half_length"),
              thm("star_assoc"),
              @class.thm("ETA_AX"),
            ]),
          ),
        ]),
      )
    }
  }
}

// Relate the two bytes set by initialization to the checker observations.
// All bytes after the initialized header remain universally quantified.

///|
fn sd_initial_state() -> Unit raise {
  let l = @lists.thm
  let calc = @tactics.conv_tac(@calc_num.num_reduce_conv)
  let zero = lemma(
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
  let widths = [
    thm("sd_initial"),
    thm("length_list_update"),
    l("LENGTH_REPLICATE"),
  ]
  let initial = "APPEND(sd_initial,tail)"
  let _ = lemma("sd_initial_length", "LENGTH(sd_initial) == 256", rw(widths))
  let byte = lemma(
    "sd_initial_byte",
    "∀ tail : \{bs}, ∀ i : Num, i < 256 → " +
    "zbyte(\{initial},i) == (if i == 45 { 128 } else if i == 12 { 1 } else { 0 })",
    seq([
      strip,
      arw([thm("zbyte"), l("EL_APPEND"), thm("sd_initial_length")]),
      @class.asm_cases_tac(tm("(i : Num) == 45")),
      @class.asm_cases_tac(tm("(i : Num) == 12")),
      @simp.asm_simp_tac(
        ths(
          widths +
          [
            thm("el_list_update_other"),
            thm("el_list_update"),
            zero,
            arith("45 < 256 && 12 < 256 && !(12 == 45) && !(45 == 12)"),
          ],
        ),
      ),
      @tactics.conv_tac(@words.word_reduce_conv),
      calc,
      rw([]),
      @int.asm_arith_tac,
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
  let tail = "(tail : \{bs})"
  let cells = Array::makei(140, i => {
    let at_byte = @bool.ispecl(@list.List([tm(tail), tm(i.to_string())]), byte)
    let test_ = @basics.dest_imp(@kernel.concl(at_byte)).0
    let bound = @tactics.prove(test_, seq([calc, rw([])]))
    @simp.rewrite_rule(ths([]))(
      @equal.conv_rule(@calc_num.num_reduce_conv, @bool.mp(at_byte, bound)),
    )
  })
  let _ = lemma(
    "sd_initial_cells",
    "∀ tail : \{bs}, " +
    Array::makei(35, i => i * 4)
    .map(i => {
      "sd_at(\{initial},\{i}) == " +
      (if i == 12 { "1" } else if i == 44 { "32768" } else { "0" })
    })
    .join(" && "),
    seq([gen, rw([thm("sd_at_octets")]), calc, rw(cells), calc, rw([])]),
  )
  let _ = lemma(
    "sd_initial_valid",
    "∀ tail : \{bs}, sd_valid(\{initial}) && sd_at(\{initial},12) == 1 && sd_at(\{initial},40) == 0",
    seq([
      gen,
      rw(["sd_valid", "sd_common", "sd_private", "sd_at_octets"].map(thm)),
      calc,
      rw(cells),
      calc,
      rw([]),
    ]),
    kind="theorem",
  )
  // Also prove initial bytes & validity for Zlib (format=1, phase=12) and Gzip (format=2, phase=15).
  for is_gzip in [false, true] {
    let tag = if is_gzip { "gzip" } else { "zlib" }
    let init_name = "sd_initial_" + tag
    let init_buf = "APPEND(\{init_name},tail)"
    let ws = [thm(init_name), thm("length_list_update"), l("LENGTH_REPLICATE")]
    let len_th = lemma("\{init_name}_length", "LENGTH(\{init_name}) == 256", rw(ws))
    let expected = if is_gzip {
      "if i == 12 { 15 } else if i == 45 { 128 } else if i == 24 { 2 } else { 0 }"
    } else {
      "if i == 36 { 1 } else if i == 12 { 12 } else if i == 45 { 128 } else if i == 24 { 1 } else { 0 }"
    }
    let byte_f = lemma(
      "\{init_name}_byte",
      "∀ tail : \{bs}, ∀ i : Num, i < 256 → zbyte(\{init_buf},i) == (\{expected})",
      seq([
        strip,
        arw([thm("zbyte"), l("EL_APPEND"), len_th]),
        @class.asm_cases_tac(tm("(i : Num) == 36")),
        @class.asm_cases_tac(tm("(i : Num) == 12")),
        @class.asm_cases_tac(tm("(i : Num) == 45")),
        @class.asm_cases_tac(tm("(i : Num) == 24")),
        @simp.asm_simp_tac(
          ths(
            ws +
            [
              thm("el_list_update_other"),
              thm("el_list_update"),
              zero,
              arith(
                "36 < 256 && 12 < 256 && 45 < 256 && 24 < 256 && " +
                "!(36 == 12) && !(36 == 45) && !(36 == 24) && " +
                "!(12 == 36) && !(12 == 45) && !(12 == 24) && " +
                "!(45 == 36) && !(45 == 12) && !(45 == 24) && " +
                "!(24 == 36) && !(24 == 12) && !(24 == 45)",
              ),
            ],
          ),
        ),
        @tactics.conv_tac(@words.word_reduce_conv),
        calc,
        rw([]),
        @int.asm_arith_tac,
      ]),
    )
    let fcells = Array::makei(140, i => {
      let at_byte = @bool.ispecl(
        @list.List([tm(tail), tm(i.to_string())]),
        byte_f,
      )
      let test_ = @basics.dest_imp(@kernel.concl(at_byte)).0
      let bound = @tactics.prove(test_, seq([calc, rw([])]))
      @simp.rewrite_rule(ths([]))(
        @equal.conv_rule(@calc_num.num_reduce_conv, @bool.mp(at_byte, bound)),
      )
    })
    let cell_val = (off : Int32) => {
      if is_gzip {
        if off == 12 {
          "15"
        } else if off == 24 {
          "2"
        } else if off == 44 {
          "32768"
        } else {
          "0"
        }
      } else if off == 12 {
        "12"
      } else if off == 24 {
        "1"
      } else if off == 36 {
        "1"
      } else if off == 44 {
        "32768"
      } else {
        "0"
      }
    }
    let _ = lemma(
      "\{init_name}_cells",
      "∀ tail : \{bs}, " +
      Array::makei(35, i => i * 4)
      .map(i => "sd_at(\{init_buf},\{i}) == \{cell_val(i)}")
      .join(" && "),
      seq([gen, rw([thm("sd_at_octets")]), calc, rw(fcells), calc, rw([])]),
    )
    let _ = lemma(
      "\{init_name}_valid",
      "∀ tail : \{bs}, sd_valid(\{init_buf})",
      seq([
        gen,
        rw(["sd_valid", "sd_common", "sd_private", "sd_at_octets"].map(thm)),
        calc,
        rw(fcells),
        calc,
        rw([]),
      ]),
      kind="theorem",
    )
  }
}

///|
fn sd_live_checks() -> Unit raise {
  let args = "∀ rep : \{sd_rep}, ∀ state : \{bs}, ∀ seed : \{bs}, ∀ v : StreamDecState, "
  let live = "sd_live(rep,state,seed,v)"
  let _ = lemma(
    "sd_live_header",
    args +
    live +
    " → 40960 <= LENGTH(state) && sd_valid(state) && 1 <= sd_at(state,12) && sd_at(state,12) <= 9",
    seq([
      rw([thm("sd_live")]),
      gen,
      @tactics.thenl(
        @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
        @list.List([
          seq([
            @tactics.mp_tac(at("sd_initial_valid", ["(tail : \{bs})"])),
            arw([@lists.thm("LENGTH_APPEND"), thm("sd_initial_length")]),
            strip,
            arw([]),
            @int.asm_arith_tac,
          ]),
          seq([arw([]), @int.asm_arith_tac]),
        ]),
      ),
    ]),
    kind="theorem",
  )
  let actual = @term_syntax.print_term(
    sd_at_call(tm("\{sd_slice_result(0)} == word(0)")),
  )
  let _ = lemma(
    "sd_active_gate",
    args +
    "∀ p : Word[32], ∀ input : \{bs}, ∀ dst0 : \{bs}, " +
    "∀ i : Word[32], ∀ n : Word[32], ∀ off : Word[32], ∀ cap : Word[32], ∀ eof : Word[32], " +
    "\{live} && \{sd_allocation("p","state")} && LENGTH(input) < 2147483648 && LENGTH(dst0) < 2147483648 && " +
    "val(i)+val(n) <= LENGTH(input) && val(off)+val(cap) <= LENGTH(dst0) && val(eof) <= 1 → " +
    "sd_room(p,state) && !word_ilt((word(LENGTH(state)) : Word[32]),word(40960)) && (\{actual}) && " +
    "!((word(sd_at(state,12)) : Word[32]) == word(11)) && !((word(sd_at(state,12)) : Word[32]) == word(10))",
    seq([
      gen,
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      sd_fact(
        "sd_live_header",
        [
          "(rep : \{sd_rep})",
          sd_state,
          "(seed : \{bs})",
          "(v : StreamDecState)",
        ],
        arw([]),
      ),
      @simp.asm_simp_tac(
        ths([thm("sd_gate_at_call"), thm("sd_gate_size"), thm("sd_room")]),
      ),
      rw([@equal.gsym(@words.thm("VAL_EQ")), thm("sd_cell_val")]),
      @tactics.conv_tac(@words.word_reduce_conv),
      @int.asm_arith_tac,
    ]),
    kind="theorem",
  )
}

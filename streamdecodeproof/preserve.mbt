// Offset 12 is the saved phase. The two I/O counters, the call's EOF
// flag and the return status are observations of one call and do not
// participate in the suspended command.

///|
fn sd_scratch_rules() -> Unit raise {
  let a = "(a : Num)"
  let i = "(i : Num)"
  let s = "(state : \{bs})"
  let x = word("x")
  let write = "sd_write(\{s},\{a},\{x})"
  let env = "∀ state : \{bs}, ∀ a : Num, ∀ x : Word[32], "
  let l = @lists.thm
  let _ = lemma(
    "sd_write_later",
    env +
    "∀ i : Num, a+4 <= LENGTH(state) && a+4 <= i → EL(i,\{write}) == EL(i,state)",
    seq([
      strip,
      @logic.have(
        "\{a} <= LENGTH(\{s}) && !(\{i} < a) && !(i-a < 4) && !(i < a+4) && i-a-4 == i-(a+4)",
        @int.asm_arith_tac,
      ),
      @logic.split_conjs(),
      @tactics.mp_tac(
        @equal.ap_term(
          tm("(ys : \{bs}) => EL(\{i},ys)"),
          at("bulk_join", [s, "\{a}+4"]),
        ),
      ),
      @logic.beta_goal(),
      @simp.asm_simp_tac(
        ths([
          thm("sd_write"),
          thm("length_take"),
          l("EL_APPEND"),
          thm("serialise_i32_length"),
          thm("sd_drop_twice"),
        ]),
      ),
    ]),
  )
  let safe = "120 <= LENGTH(state) && a+4 <= 36"
  let _ = lemma(
    "sd_write_high_bits",
    "∀ n : Num, " +
    env +
    "∀ p : Num, \{safe} && 8*36 <= p → le_bits(\{write},p,n) == le_bits(state,p,n)",
    seq([
      @nums.induct_tac,
      rw([thm("le_bits")]),
      gen,
      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
      @logic.have(
        "8*36 <= (p : Num)+1 && \{a}+4 <= DIV(p,8)",
        seq([
          @tactics.mp_tac(
            @bool.ispecl(
              @list.List([tm("(p : Num)"), tm("8")]),
              @arith.thm("DIVISION"),
            ),
          ),
          rw([arith("!(8 == 0)")]),
          @int.asm_arith_tac,
        ]),
      ),
      @logic.split_conjs(),
      sd_fact(
        "sd_write_later",
        [s, a, x, "DIV((p : Num),8)"],
        @int.asm_arith_tac,
      ),
      @simp.asm_simp_tac(ths([thm("stream_bit")])),
    ]),
  )
  let _ = lemma(
    "sd_write_ring",
    env + "\{safe} → sd_ring(\{write}) == sd_ring(state)",
    seq([
      gen,
      @tactics.disch_tac,
      rw([@class.thm("FUN_EQ_THM"), thm("sd_ring")]),
      gen,
      @tactics.match_mp_tac(thm("sd_write_later")),
      @int.asm_arith_tac,
    ]),
  )
  let _ = lemma(
    "sd_write_widths",
    env +
    "∀ base : Num, \{safe} && 256 <= base → (∀ lens : \{sd_ns}, sd_widths(\{write},base,lens) == sd_widths(state,base,lens))",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.have(
        "∀ i : Num, EL((base : Num)+i,\{write}) == EL(base+i,state)",
        seq([
          gen,
          @tactics.match_mp_tac(thm("sd_write_later")),
          @int.asm_arith_tac,
        ]),
      ),
      arw([thm("sd_widths"), thm("zbyte")]),
    ]),
  )
  let _ = lemma(
    "sd_write_tree",
    env +
    "∀ base : Num, \{safe} && 640 <= base → (∀ lens : \{sd_ns}, ∀ limit : Num, sd_canonical(\{write},base,lens,limit) == sd_canonical(state,base,lens,limit))",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.have(
        "∀ i : Num, ∀ n : Num, le_bits(\{write},8*((base : Num)+i),n) == le_bits(state,8*(base+i),n)",
        seq([
          gen,
          @tactics.match_mp_tac(thm("sd_write_high_bits")),
          @int.asm_arith_tac,
        ]),
      ),
      @logic.have(
        "le_bits(\{write},8*(base : Num),32) == le_bits(state,8*base,32)",
        seq([
          @tactics.match_mp_tac(thm("sd_write_high_bits")),
          @int.asm_arith_tac,
        ]),
      ),
      arw([
        thm("sd_canonical"),
        thm("sd_at"),
        @equal.gsym(@arith.thm("ADD_ASSOC")),
      ]),
    ]),
  )
}

///|
fn sd_preserve_residual() -> Unit raise {
  let s = "(state : \{bs})"
  let a = "(a : Num)"
  let x = word("x")
  let v = "(v : StreamDecState)"
  let seed = "(seed : \{bs})"
  let c = "(c : \{bs})"
  let out = "(out : \{bs})"
  let vars = "∀ state : \{bs}, ∀ v : StreamDecState, ∀ seed : \{bs}, ∀ c : \{bs}, ∀ out : \{bs}, "
  let entry = [s, a, x]
  let check = "120 <= LENGTH(state) && (a == 0 || a == 4 || a == 20 || a == 32)"
  let hold = [
    12, 16, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92, 96, 100, 104,
    108, 112, 116,
  ]
  let views = hold.map(i => {
    sd_fact("sd_write_other32", entry + [i.to_string()], @int.asm_arith_tac)
  })
  let data = [256, 576].map(i => {
    sd_fact("sd_write_widths", entry + [i.to_string()], @int.asm_arith_tac)
  })
  let tables = [640, 4096, 5120].map(i => {
    sd_fact("sd_write_tree", entry + [i.to_string()], @int.asm_arith_tac)
  })
  let deps = [
    "sd_residual", "sd_history", "sd_command", "sd_header_prefix", "sd_token_prefix",
    "sd_distance_prefix", "sd_alphabets", "sd_stored_prefix", "sd_dynamic_prefix",
    "sd_rle_prefix", "sd_field_prefix", "sd_code_prefix",
  ].map(thm)
  let _ = lemma(
    "sd_metadata_write",
    vars +
    "∀ a : Num, ∀ x : Word[32], \{check} → " +
    "(sd_residual(sd_write(state,a,x),v,seed,c,out) == sd_residual(state,v,seed,c,out))",
    seq([
      gen,
      @tactics.disch_tac,
      seq(views),
      seq(data),
      seq(tables),
      sd_fact("sd_write_ring", entry, @int.asm_arith_tac),
      arw(deps),
    ]),
    kind="theorem",
  )
  let next = "sd_write(\{sd_cleared(s)},20,\{word("eof")})"
  let _ = lemma(
    "sd_resumed_entry",
    vars +
    "∀ eof : Word[32], 40960 <= LENGTH(state) && sd_residual(state,v,seed,c,out) → " +
    "sd_residual(\{next},v,seed,c,out) && sd_at(\{next},0) == 0 && sd_at(\{next},4) == 0 && sd_at(\{next},20) == val(eof) && LENGTH(\{next}) == LENGTH(state)",
    seq([
      gen,
      @tactics.disch_then(u => @tactics.strip_assume_tac(u)),
      seq(
        [0, 4, 20].mapi((j, i) => {
          let prev = [s, "sd_write(\{s},0,word(0))", sd_cleared(s)][j]
          let value = if i == 20 { word("eof") } else { word("word(0)") }
          let args = [prev, i.to_string(), value]
          seq(
            [
              sd_fact("sd_write_view", args, @int.asm_arith_tac),
              sd_fact(
                "sd_metadata_write",
                [prev, v, seed, c, out, i.to_string(), value],
                @int.asm_arith_tac,
              ),
            ] +
            [0, 4][:j]
            .to_owned()
            .map(k => {
              sd_fact(
                "sd_write_other32",
                args + [k.to_string()],
                @int.asm_arith_tac,
              )
            }),
          )
        }),
      ),
      arw([@words.thm("VAL_WORD_0")]),
    ]),
    kind="theorem",
  )
}

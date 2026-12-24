// Split the physical allocation at cell boundaries. The local phase
// shadows byte 12, whose unmodified word stays in the caller's frame.

///|
fn sd_payload_addresses() -> Unit raise {
  let p = word("p")
  let offsets = Array::makei(30, i => 4 * i) + [8192]
  let _ = lemma(
    "sd_payload_addresses",
    "∀ p : Word[32], val(p)+40960 <= 4294967296 → " +
    offsets.map(i => "val(word_add(p,word(\{i}))) == val(p)+\{i}").join(" && "),
    seq([
      gen,
      @tactics.disch_tac,
      @tactics.thenl(
        @tactics.repeat_tac(@tactics.conj_tac),
        @list.List(
          offsets.map(i => {
            let w = word("word(\{i})")
            seq([
              @tactics.mp_tac(at("val_add_nowrap", [p, w])),
              rw([@words.word_reduce_conv(tm("val(\{w})"))]),
              @int.asm_arith_tac,
            ])
          }),
        ),
      ),
    ]),
  )
}

///|
fn sd_output_limits() -> Unit raise {
  let k = word("k")
  let y = "(y : \{bs})"
  let dst = "(dst0 : \{bs})"
  let i = "word_add(\{word("off")},\{word("c4")})"
  let limits = sd_emit_limits(
    "(ring : \{bs})",
    sd_dst_image(y),
    i,
    word("c60"),
    k,
  )
  let pre = "val(\{word("p")})+40960 <= 4294967296 && val(\{word("dst")})+LENGTH(\{dst}) <= 4294967296 && " +
    "LENGTH(dst0) < 2147483648 && val(\{word("off")})+val(\{word("cap")}) <= LENGTH(dst0) && " +
    "val(\{word("c4")}) == LENGTH(\{y}) && 0 < val(\{k}) && val(c4)+val(k) <= val(cap) && val(\{word("c60")}) < 32768 && LENGTH((ring : \{bs})) == 32768"
  sd_all(
    "sd_output_limits",
    "\{pre} → \{limits}",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      sd_fact(
        "sd_dst_length",
        [dst, word("off"), word("cap"), y],
        @int.asm_arith_tac,
      ),
      sd_fact("val_add_nowrap", [word("off"), word("c4")], @int.asm_arith_tac),
      @tactics.mp_tac(at("val_add_nowrap", [word("p"), word("word(8192)")])),
      rw([@words.word_reduce_conv(tm("val(\{word("word(8192)")})"))]),
      @int.asm_arith_tac,
    ]),
  )
}

///|
fn sd_payload_frame(
  omit : Array[Int32],
  other : Array[Int32],
  keep : Array[String],
) -> String {
  let args = sd_parts32()
  let offsets = Array::makei(30, i => 4 * i) + [120, 8192, 40960]
  let frame = []
  for j, k in offsets {
    let bytes = if j < 30 { "serialise_i32(\{args[j]})" } else { args[j] }
    if !omit.contains(k) {
      frame.push("pts(val(\{word("p")})+\{k},\{bytes})")
    }
  }
  for j, cell in sd_live_cells(sd_xs, "(y : \{bs})") {
    if !other.contains(j) {
      frame.push(cell)
    }
  }
  region(frame + keep)
}

///|
fn sd_split_payload(
  args : Array[String],
  facts : Array[@kernel.Thm],
) -> @kernel.Thm raise {
  let env = sd_parts32().mapi((i, v) => (v, args[i])) +
    [("(addr : Num)", "val(\{word("p")})")]
  sd_apply(sd_instance("sd_payload_heap", env), facts)
}

// Header helpers can change the two alphabets and their scratch cells.
// The output history, in contrast, is carried unchanged to the next point.

///|
fn sd_header_regs() -> Array[String] {
  sd_hdr_offsets.map(i => word("new\{i}"))
}

///|
fn sd_header_image_args() -> Array[String] {
  ["(view : \{bs})", "(next : \{bs})", word("rc")] + sd_header_regs()
}

///|
fn sd_header_image() -> Unit raise {
  let args = sd_header_image_args()
  let s = args[0]
  let next = args[1]
  let keep = sd_preserved_header(s, next, sd_hdr_offsets + [12])
  let cells = sd_hdr_offsets.mapi((i, j) => {
    "sd_at(\{next},\{j}) == val(\{args[i+3]})"
  })
  def(
    "sd_header_image",
    "sd_header_image(\{args.join(",")}) == (LENGTH(\{next}) == LENGTH(\{s}) && drop(40960,next) == drop(40960,view) && " +
    "sd_ring(next) == sd_ring(view) && \{keep} && sd_at(next,12) == (if \{word("rc")} == word(0) { sd_at(view,12) } else { val(rc) }) && " +
    cells.join(" && ") +
    ")",
  )
}

///|
fn sd_header_common() -> Unit raise {
  let view = "(view : \{bs})"
  let next = "(next : \{bs})"
  let get = (i : Int32) => "sd_at(\{next},\{i})"
  let keep = sd_preserved_header(view, next, sd_hdr_offsets + [12])
  let bounds = "2 <= \{get(12)} && \{get(12)} <= 11 && \{get(16)} <= 1 && \{get(52)} < 8 && \{get(48)} < EXP(2,\{get(52)}) && " +
    "\{get(68)} <= 15 && \{get(64)} < EXP(2,\{get(68)}) && \{get(76)} <= 14 && \{get(72)} < EXP(2,\{get(76)}) && (\{get(68)} == 0 || \{get(76)} == 0) && " +
    "(0 < \{get(68)}+\{get(76)} → \{get(52)} == 0) && \{get(108)} <= 1 && \{get(80)} <= 65535 && " +
    "\{get(88)} <= 286 && \{get(92)} <= 32 && \{get(96)} <= 19 && \{get(100)} <= 318"
  let pre = tm("sd_running(\{view}) && \{keep} && \{bounds}")
  let f = sd_fields(@kernel.assume_rule(pre))
  let run = sd_unfold("sd_running", f[0])
  let laws = sd_unfold("sd_common", run[2]) + sd_unfold("sd_private", run[3])
  let goal = tm("sd_common(\{next}) && sd_private(\{next})")
  let eq = @simp.pure_rewrite_conv(ths([thm("sd_common"), thm("sd_private")]))(
    goal,
  )
  let proof = sd_fill(@equal.rhs(@kernel.concl(eq)), f + laws, g => {
    sd_under(g, sd_numbers(f), seq([rw(f + laws), @int.asm_arith_tac]))
  })
  let result = @bool.gen_all(
    @bool.disch(pre, @kernel.eq_mp(@equal.sym(eq), proof)),
  )
  sd_closed("sd_header_common", @kernel.concl(result), result)
}

///|
fn sd_header_new_cells(scratch : String) -> Array[String] {
  let cells = sd_parts32()
  for i, k in sd_hdr_offsets {
    cells[k / 4] = sd_header_regs()[i]
  }
  cells[30] = scratch
  cells
}

///|
fn sd_header_payload_image() -> Unit raise {
  let old = sd_bytes32(sd_phase_cells(word("r10"), sd_parts32()))
  let rc = word("rc")
  let fresh = "(fresh : \{bs})"
  let next = sd_bytes32(
    sd_phase_cells(
      "(if \{rc} == word(0) { \{word("r10")} } else { rc })",
      sd_header_new_cells(fresh),
    ),
  )
  let s = sd_parts32()[30]
  let r = sd_parts32()[31]
  let image = "sd_header_image(\{old},\{next},\{rc},\{sd_header_regs().join(",")})"
  sd_all(
    "sd_header_payload_image",
    "LENGTH(\{s}) == 8072 && LENGTH(\{r}) == 32768 && LENGTH(\{fresh}) == 8072 → \{image}",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      @class.asm_cases_tac(tm("\{rc} == word(0)")),
      @simp.asm_simp_tac(
        ths([
          thm("sd_header_image"),
          thm("sd_payload_cells"),
          thm("sd_payload_ranges"),
          thm("sd_payload_ring"),
        ]),
      ),
    ]),
  )
}

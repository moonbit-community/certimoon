// The phase lives in local 10. A zero return preserves this register
// and sends control directly to the common input-starvation suffix.

///|
fn sd_token_regs() -> Array[String] {
  sd_tok_offsets.map(i => word("new\{i}"))
}

///|
fn sd_token_image_args() -> Array[String] {
  ["(view : \{bs})", "(next : \{bs})", word("rc")] + sd_token_regs()
}

///|
fn sd_token_image() -> Unit raise {
  let args = sd_token_image_args()
  let s = args[0]
  let next = args[1]
  let keep = sd_preserved_header(s, next, sd_tok_offsets + [12])
  let cells = sd_tok_offsets.mapi((i, j) => {
    "sd_at(\{next},\{j}) == val(\{args[i+3]})"
  })
  def(
    "sd_token_image",
    "sd_token_image(\{args.join(",")}) == (LENGTH(\{next}) == LENGTH(\{s}) && drop(40960,next) == drop(40960,view) && " +
    "take(8072,drop(120,view)) == take(8072,drop(120,next)) && sd_ring(next) == sd_ring(view) && " +
    "\{keep} && sd_at(next,12) == (if \{word("rc")} == word(0) { sd_at(view,12) } else { val(rc) }) && " +
    cells.join(" && ") +
    ")",
  )
}

///|
fn sd_token_view_words() -> Array[String] {
  sd_tok_offsets.map(i => word("word(sd_at((view : \{bs}),\{i}))"))
}

///|
fn sd_token_env() -> Array[(String, String)] {
  let offsets = sd_token_view_words()
  sd_tok_initial.mapi((i, w) => (w, offsets[i])) +
  [
    (word("off"), word("i")),
    (word("len"), word("n")),
    ("(input : \{bs})", "(chunk : \{bs})"),
    (sd_lrows, "take(768,drop(4096,(view : \{bs})))"),
    (sd_drows, "take(256,drop(5120,(view : \{bs})))"),
  ]
}

///|
fn sd_token_goal() -> @kernel.Term raise {
  let image = sd_token_image_args()
  let memory = region(sd_tok_cells(sd_token_regs()))
  let env = @list.List(sd_token_env().map(v => (tm(v.1), tm(v.0))))
  let eq = @kernel.vsubst(
    env,
    tm("\{sd_tok_output} == (\{word("rc")},\{memory})"),
  )
  let point = tm(
    "∀ next : \{bs}, sd_token_image(\{image.join(",")}) → sd_read_move(\{sd_move_args().join(",")})",
  )
  @bool.list_mk_exists(
    @list.List(image[2:].to_owned().map(tm)),
    @bool.mk_conj(eq, point),
  )
}

///|
fn sd_token_common() -> Unit raise {
  let view = "(view : \{bs})"
  let next = "(next : \{bs})"
  let old = (i : Int32) => "sd_at(\{view},\{i})"
  let get = (i : Int32) => "sd_at(\{next},\{i})"
  let keep = sd_preserved_header(view, next, [
    0, 12, 48, 52, 64, 68, 72, 76, 80, 84, 108, 112, 116,
  ])
  let mode = "\{get(12)} == 11 || \{get(12)} == 10 || \{get(12)} == 2 || \{get(12)} == 8 || \{get(12)} == 9"
  let bounds = "\{get(52)} < 8 && \{get(48)} < EXP(2,\{get(52)}) && \{get(68)} <= 15 && \{get(64)} < EXP(2,\{get(68)}) && " +
    "\{get(76)} <= 14 && \{get(72)} < EXP(2,\{get(76)}) && (\{get(68)} == 0 || \{get(76)} == 0) && " +
    "(0 < \{get(68)}+\{get(76)} → \{get(52)} == 0) && \{get(108)} <= 4 && \{get(116)} <= 13 && \{get(80)} <= 65535 && \{get(84)} <= 32768"
  let pre = tm(
    "sd_running(\{view}) && \{old(12)} == 8 && \{keep} && (\{mode}) && \{bounds}",
  )
  let f = sd_fields(@kernel.assume_rule(pre))
  let run = sd_unfold("sd_running", f[0])
  let laws = sd_unfold("sd_common", run[2]) + sd_unfold("sd_private", run[3])
  let goal = tm("sd_common(\{next}) && sd_private(\{next})")
  let eq = @simp.pure_rewrite_conv(ths([thm("sd_common"), thm("sd_private")]))(
    goal,
  )
  let proof = sd_fill(@equal.rhs(@kernel.concl(eq)), f + laws, g => {
    sd_under(
      g,
      f.filter(u => @basics.is_disj(@kernel.concl(u))),
      seq([rw(f + laws), @int.asm_arith_tac]),
    )
  })
  let result = @bool.gen_all(
    @bool.disch(pre, @kernel.eq_mp(@equal.sym(eq), proof)),
  )
  assert_true(@kernel.hyp(result).is_empty())
  @logic.record("sd_token_common", result, kind="theorem")
}

///|
fn sd_token_running() -> Unit raise {
  let s = sd_state
  let get = (i : Int32) => "sd_at(\{s},\{i})"
  let _ = lemma(
    "sd_token_running",
    "∀ state : \{bs}, sd_common(state) && sd_private(state) && (" +
    "(\{get(12)} == 2 && \{get(108)} == 0 && \{get(68)} == 0) || " +
    "(\{get(12)} == 8 && (!(\{get(108)} == 1) || \{get(112)} <= 255) && (\{get(108)} < 3 || (3 <= \{get(80)} && \{get(80)} <= 258))) || " +
    "(\{get(12)} == 9 && 0 < \{get(80)} && \{get(80)} <= 258 && 0 < \{get(84)} && \{get(84)} <= \{get(56)} && \{get(84)} <= \{get(44)})) → sd_running(state)",
    seq([
      gen,
      @tactics.disch_tac,
      @logic.split_conjs(),
      arw([thm("sd_running")]),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      arw([]),
      @int.asm_arith_tac,
    ]),
  )
}

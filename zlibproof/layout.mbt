// Whole-memory representation. The three length headers precede their
// buffers. Gaps include RC words, padding and any other framed bytes.

///|
let byte_list : String = "List[\{w8}]"

///|
let mem_type : String = "(Limit_t,\{byte_list})"

///|
let gaps : Array[String] = ["before", "between1", "between2", "after"]

///|
fn gap_vars() -> String {
  gaps.map(g => "∀ \{g} : \{byte_list}, ").join("")
}

///|
fn gap_terms() -> Array[String] {
  gaps.map(g => "(\{g} : \{byte_list})")
}

///|
fn image_of(data : Array[String]) -> String {
  let args = ["(input : \{bs})", data[0], as_word("nw"), data[1], data[2]] +
    gap_terms()
  "zlib_image(\{args.join(",")})"
}

///|
fn image_bytes() -> String {
  let parts = [
    "before", "serialise_i32(word(LENGTH(input)))", "input", "between1", "serialise_i32(word(LENGTH(buf)))",
    "buf", "between2", "serialise_i32(nw)",
  ]
  let rest = "if val(nw) < 16 { after } else { APPEND(serialise_i32(m0),APPEND(serialise_i32(m1),after)) }"
  parts.rev_fold(init=rest, (tail, head) => "APPEND(\{head},\{tail})")
}

///|
fn owned_end(p : String) -> String {
  let count = match p {
    "src" => "LENGTH((input : \{bs}))"
    "dst" => "LENGTH((buf : \{bs}))"
    _ => "(if val((nw : Word[32])) < 16 { 0 } else { 8 })"
  }
  "val(\{as_word(p)}) + \{count}"
}

///|
fn gap_frame() -> String {
  let g = gap_terms()
  stars(
    [
      "pts(0,\{g[0]})",
      "pts(\{owned_end("src")},\{g[1]})",
      "pts(\{owned_end("dst")},\{g[2]})",
    ],
    "pts(\{owned_end("work")},\{g[3]})",
  )
}

///|
fn offsets() -> Array[String] {
  let g = gap_terms()
  [
    "LENGTH(\{g[0]})",
    "\{owned_end("src")} + LENGTH(\{g[1]})",
    "\{owned_end("dst")} + LENGTH(\{g[2]})",
  ]
}

///|
fn geometry() -> String {
  offsets()
  .mapi((k, a) => "\{a} + 4 == val(\{as_word(reg_vars[k*2])})")
  .join(" && ")
}

///|
fn prove_layout() -> @kernel.Thm raise {
  def(
    "zlib_image",
    "\{image_of(original)} == \{image_bytes()}",
    doc="All bytes in address order. For a short workspace the entire payload is framed. Otherwise only the first eight bytes may change.",
  )
  let empty = lemma(
    "zempty",
    "∀ p : \{hprop}, star(emp,p) == p",
    seq([
      gen(),
      rw([@class.thm("FUN_EQ_THM")]),
      gen(),
      @simp.once_rewrite_tac(ths([thm("star_comm")])),
      rw([thm("star_emp_r")]),
    ]),
  )
  let hdr = lemma(
    "zlib_header_address",
    "∀ p : \{w32}, ∀ a : Num, a + 4 == val(p) → val(word_sub(p,word(4))) == a",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      have("4 <= val((p : \{w32}))", @int.asm_arith_tac),
      @simp.rewrite_tac(
        ths([
          @words.thm("VAL_WORD_SUB_CASES"),
          @words.thm("VAL_WORD"),
          @words.thm("DIMINDEX_32"),
        ]),
      ),
      @tactics.conv_tac(@calc_num.num_reduce_conv),
      @simp.asm_rewrite_tac(ths([])),
      @int.asm_arith_tac,
    ]),
  )
  let data = ["(dest : " + bs + ")", original[1], original[2]]
  let mem = memory(data, gap_frame())
  let bytes = image_of(data)
  let addresses = offsets().mapi((k, a) => {
    let p = as_word(reg_vars[2 * k])
    have(
      "val(word_sub(\{p},word(4))) == \{a}",
      seq([@tactics.match_mp_tac(hdr), @simp.asm_rewrite_tac(ths([]))]),
    )
  })
  let layout = seq([
    @simp.rewrite_tac(ths([thm("zlib_image"), thm("zmeta")])),
    @class.bool_cases_tac(tm("val((nw : Word[32])) < 16")),
    @simp.rewrite_tac(ths([@arith.thm("ADD_CLAUSES"), empty])),
    @tactics.repeat_tac(@tactics.strip_tac),
    @simp.rewrite_tac(
      ths([
        thm("pts_split"),
        @arith.thm("ADD_CLAUSES"),
        thm("serialise_i32_length"),
      ]),
    ),
    @simp.asm_rewrite_tac(
      ths([
        @int.arith_rule(tm("∀ p : Word[32], val(p) + 4 + 4 == val(p) + 8")),
        @int.arith_rule(tm("∀ p : Word[32], val(p) + 8 + 4 == val(p) + 12")),
      ]),
    ),
    @simp.rewrite_tac(ths(star_rules())),
  ])
  let same = lemma(
    "zlib_cells",
    "\{abi_all}∀ dest : \{bs}, \{gap_vars()}LENGTH(dest) == LENGTH(buf) && \{geometry()} → \{mem} == pts(0,\{bytes})",
    seq(
      [
        @tactics.repeat_tac(@tactics.gen_tac),
        @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      ] +
      addresses +
      [
        @tactics.repeat_tac(@tactics.first_x_assum(th => @tactics.mp_tac(th))),
        layout,
      ],
    ),
  )
  lemma(
    "zlib_mem_layout",
    "\{abi_all}∀ dest : \{bs}, \{gap_vars()}∀ m : \{mem_type}, LENGTH(dest) == LENGTH(buf) && \{geometry()} → (\{mem}(heap_of(m)) == (SND(m) == \{bytes}))",
    seq([
      @tactics.repeat_tac(@tactics.strip_tac),
      @simp.asm_simp_tac(ths([same])),
      @simp.rewrite_tac(
        ths([thm("pts"), thm("heap_of_pts_heap"), thm("pts_heap_eq")]),
      ),
    ]),
  )
}

///|
/// Carry pure facts about the store alongside the framed bytes, in both
/// the early failure and fully owned cases.
fn prove_frame() -> @kernel.Thm raise {
  let fr = "(fr : \{hprop})"
  let pure = "(h1 : \{heap}) => (c : Bool) && \{fr}(h1)"
  lemma(
    "zlib_frame",
    "\{abi_all}∀ dest : \{bs}, ∀ c : Bool, ∀ fr : \{hprop}, ∀ h : \{heap}, \{memory(["(dest : "+bs+")",original[1],original[2]],pure)}(h) == (c && \{memory(["(dest : "+bs+")",original[1],original[2]],fr)}(h))",
    seq([
      @tactics.repeat_tac(@tactics.gen_tac),
      @simp.rewrite_tac(
        ths([
          @equal.gsym(thm("star_assoc")),
          thm("star_pure_r"),
          @class.thm("ETA_AX"),
        ]),
      ),
    ]),
  )
}

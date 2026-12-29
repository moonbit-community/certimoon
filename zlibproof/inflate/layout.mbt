// Whole-memory representation. The three length headers precede their
// buffers. Gaps include RC words, padding and any other framed bytes.

///|
let byte_list : String = "List[\{w8}]"

///|
pub let mem_type : String = "(Limit_t,\{byte_list})"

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
fn image_of(
  data : Array[String],
  scratch~ : String = "(ws : \{ws_ty})",
) -> String {
  let args = [
      "(input : \{bs})",
      data[0],
      as_word("nw"),
      data[1],
      data[2],
      scratch,
    ] +
    gap_terms()
  "zlib_image(\{args.join(",")})"
}

///|
fn image_matches(data : Array[String], m : String) -> String {
  let args = ["(input : \{bs})", data[0], as_word("nw"), data[1], data[2]] +
    gap_terms() +
    [m]
  "zlib_whole(\{args.join(",")})"
}

///|
fn image_bytes() -> String {
  let parts = [
    "before", "serialise_i32(word(LENGTH(input)))", "input", "between1", "serialise_i32(word(LENGTH(buf)))",
    "buf", "between2", "serialise_i32(nw)",
  ]
  let rest = "if val(nw) < 4096 { after } else { APPEND(serialise_i32(m0),APPEND(serialise_i32(m1),APPEND(words_bytes(ws),after))) }"
  parts.rev_fold(init=rest, (tail, head) => "APPEND(\{head},\{tail})")
}

///|
fn owned_end(p : String) -> String {
  let count = match p {
    "src" => "LENGTH((input : \{bs}))"
    "dst" => "LENGTH((buf : \{bs}))"
    _ => "(if val((nw : Word[32])) < 4096 { 0 } else { 4096 })"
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
    doc="All bytes in address order. For a short workspace the entire payload is framed. Otherwise the first two words are metadata and the next 1022 words are private scratch.",
  )
  let m = "(m : \{mem_type})"
  let short = "val((nw : Word[32])) < 4096"
  def(
    "zlib_whole",
    "\{image_matches(original,m)} == (if \{short} { SND(m) == \{image_of(original,scratch="NIL")} } else { ∃ ws : \{ws_ty}, LENGTH(ws) == 1022 && SND(m) == \{image_of(original)} })",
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
  let meta = "zmeta((nw : Word[32]),(work : Word[32]),\{data[1]},\{data[2]})"
  let explicit = mem.replace_all(
    old=meta,
    new="(if \{short} { emp } else { star(\{cell("work",0,data[1])},star(\{cell("work",4,data[2])},arr(val(work)+8,\{ws}))) })",
  )
  let addresses = offsets().mapi((k, a) => {
    let p = as_word(reg_vars[2 * k])
    have(
      "val(word_sub(\{p},word(4))) == \{a}",
      seq([@tactics.match_mp_tac(hdr), @simp.asm_rewrite_tac(ths([]))]),
    )
  })
  let distinct = [(0,1), (0,2), (1,2)].map(pair => {
    let os = offsets()
    have("!(\{os[pair.0]} == \{os[pair.1]})", @int.asm_arith_tac)
  })
  let separate = lemma(
    "zlib_ordered_headers",
    "\{abi_all}\{gap_vars()}\{geometry()} → \{headers()[0]} == star(\{header("src",reg_vars[1])},star(\{header("dst",reg_vars[3])},\{header("work","nw")}))",
    seq([strip()] + addresses + distinct + [
      arw([thm("zheaders"), thm("zheader_regions"), thm("region_cons"),
        @pair.thm("PAIR_EQ"), @pair.thm("FST"), @pair.thm("SND"), thm("zstar_emp")]),
    ]),
  )
  let layout = seq([
    @simp.rewrite_tac(ths([thm("zlib_image"), thm("arr")])),
    @class.bool_cases_tac(tm("val((nw : Word[32])) < 4096")),
    @simp.rewrite_tac(ths([@arith.thm("ADD_CLAUSES"), empty])),
    @tactics.repeat_tac(@tactics.strip_tac),
    @simp.rewrite_tac(
      ths([
        thm("pts_split"),
        thm("length_words_bytes"),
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
    calc(),
    rw([arith("∀ p : Num, p+8+4088 == p+4096")]),
    @simp.rewrite_tac(ths(star_rules())),
  ])
  let same = lemma(
    "zlib_cells",
    "\{abi_all}∀ dest : \{bs}, \{gap_vars()}∀ ws : \{ws_ty}, LENGTH(dest) == LENGTH(buf) && \{geometry()} && (\{short} || LENGTH(ws) == 1022) → \{explicit} == pts(0,\{bytes})",
    seq(
      [
        @tactics.repeat_tac(@tactics.gen_tac),
        @tactics.disch_then(th => @tactics.strip_assume_tac(th)),
      ] +
      addresses +
      [
        @tactics.mp_tac(@bool.spec_all(separate)),
        @tactics.thenl(@tactics.ants_tac, @list.List([
          arw([]), @tactics.disch_then(t => rw([t])),
        ])),
        @tactics.repeat_tac(@tactics.first_x_assum(th => @tactics.mp_tac(th))),
        layout,
      ],
    ),
  )
  let applied = "\{abi_all}∀ dest : \{bs}, \{gap_vars()}∀ m : \{mem_type}, "
  let _ = lemma(
    "zlib_cells_heap",
    applied +
    "∀ ws : \{ws_ty}, LENGTH(dest) == LENGTH(buf) && \{geometry()} && (\{short} || LENGTH(ws) == 1022) → (\{explicit}(heap_of(m)) == (SND(m) == \{bytes}))",
    seq([
      gen(),
      @tactics.disch_then(t => @tactics.assume_tac(t)),
      @logic.split_conjs(),
      asimp([same]),
      rw([thm("pts"), thm("heap_of_pts_heap"), thm("pts_heap_eq")]),
    ]),
  )
  let at_ws = at(
    "zlib_cells_heap",
    abi_vars.map(v => "(" + typed(v) + ")") + [data[0]] + gap_terms() + [m],
  )
  lemma(
    "zlib_mem_layout",
    "\{applied}LENGTH(dest) == LENGTH(buf) && \{geometry()} → (\{mem}(heap_of(m)) == \{image_matches(data,m)})",
    seq([
      gen(),
      @tactics.disch_then(t => @tactics.strip_assume_tac(t)),
      rw([thm("zlib_whole"), thm("zmeta")]),
      @tactics.thenl(
        @class.asm_cases_tac(tm(short)),
        @list.List([
          seq([
            @tactics.mp_tac(@bool.spec(tm("(NIL : \{ws_ty})"), at_ws)),
            arw([]),
            @tactics.try_tac(@class.cond_cases_tac),
            arw([]),
          ]),
          seq([
            arw([thm("star_assoc"), thm("zroom_open")]),
            @tactics.ap_term_tac,
            @tactics.abs_tac,
            @tactics.mp_tac(@bool.spec(tm(ws), at_ws)),
            arw([thm("star_assoc")]),
            @class.asm_cases_tac(tm("LENGTH(\{ws}) == 1022")),
            arw([]),
            @tactics.disch_tac,
            arw([]),
          ]),
        ]),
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

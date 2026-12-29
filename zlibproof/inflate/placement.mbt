// A complete image in logical argument order, with an arbitrary, exact
// remainder heap. Only scratch words are hidden at the two endpoints.

///|
let outside_frame : String = "zoutside((outside : \{heap}))"

///|
fn placement_args(data : Array[String]) -> String {
  [as_word("src"), as_word("dst"), as_word("work"), "(input : \{bs})",
    data[0], as_word("nw"), data[1], data[2]].join(",")
}

///|
fn placed(data : Array[String], m : String) -> String {
  "zlib_placed(\{placement_args(data)},(outside : \{heap}),\{m})"
}

///|
fn prove_placement() -> @kernel.Thm raise {
  def("zoutside", "\{outside_frame} == ((h : \{heap}) => h == outside)")
  let short = "val((nw : Word[32])) < 4096"
  let args = placement_args(original)
  let work_bytes = "APPEND(serialise_i32(m0),APPEND(serialise_i32(m1),words_bytes(ws)))"
  let work_region = "(val(work),if \{short} { NIL } else { \{work_bytes} })"
  def(
    "zlib_regions",
    "zlib_regions(\{args},\{ws}) == CONS((val(src),input),CONS((val(dst),buf),CONS(\{work_region},zheader_regions(\{header_args()}))))",
    doc="Logical source, destination, first 4096 workspace bytes and distinct length headers. A short workspace contributes no writable bytes.",
  )
  let m = "(m : \{mem_type})"
  let image = (scratch : String) => {
    "region_image(zlib_regions(\{args},\{scratch}),outside,m)"
  }
  def(
    "zlib_placed",
    "\{placed(original,m)} == (if \{short} { \{image("NIL")} } else { ∃ ws : \{ws_ty}, LENGTH(ws) == 1022 && \{image("ws")} })",
    doc="Disjoint regions and one concrete outside heap reconstruct the entire memory. The same outside heap is required at return, including every gap and any workspace tail.",
  )
  def(
    "zdict_placed",
    "zdict_placed(\{args},(dp : Word[32]),(seed : \{bs}),(outside : \{heap}),\{m}) == \{memory(original,dict_frame(outside_frame))}(heap_of(m))",
    doc="The four byte regions, one copy of each distinct header and the exact remaining heap, in any order. A short workspace contributes only its header.",
  )
  let _ = lemma(
    "zdict_mem_placement",
    "\{abi_all}∀ dp : Word[32], ∀ seed : \{bs}, ∀ dest : \{bs}, ∀ outside : \{heap}, ∀ m : \{mem_type}, LENGTH(dest) == LENGTH(buf) → (\{memory(["(dest : "+bs+")", original[1],original[2]],dict_frame(outside_frame))}(heap_of(m)) == \{dict_placed(["(dest : "+bs+")", original[1],original[2]],m)})",
    seq([strip(),arw([thm("zdict_placed")])]),
  )
  let data = ["(dest : \{bs})", original[1], original[2]]
  let mem = memory(data, outside_frame)
  lemma(
    "zlib_mem_placement",
    "\{abi_all}∀ dest : \{bs}, ∀ outside : \{heap}, ∀ m : \{mem_type}, LENGTH(dest) == LENGTH(buf) → (\{mem}(heap_of(m)) == \{placed(data,m)})",
    seq([
      gen(),
      @tactics.disch_tac,
      rw([thm("zoutside"), thm("zlib_placed"), @equal.gsym(thm("region_whole")), thm("zlib_regions"),
        thm("region_cons"), thm("zheaders_frame"), @pair.thm("FST"), @pair.thm("SND"),
        thm("zmeta")]),
      @class.asm_cases_tac(tm(short)),
      arw([thm("pts_nil"), thm("star_emp_l"), thm("pts_split"), thm("serialise_i32_length"),
        thm("star_assoc"), thm("zroom_open"), thm("arr"),
        arith("∀ p : Num, p+4+4 == p+8")]),
    ]),
  )
}

///|
fn dict_placed(data : Array[String], m : String) -> String {
  if data.length() == 4 {
    return "zlib_dict_placed(\{placement_args(data)},(dp : Word[32]),(seed : \{bs}),\{data[3]},(outside : \{heap}),\{m})"
  }
  "zdict_placed(\{placement_args(data)},(dp : Word[32]),(seed : \{bs}),(outside : \{heap}),\{m})"
}

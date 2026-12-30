// An active call is specified in continuation-passing form. It must
// establish every postcondition entailed by the local transition. This
// permits the driver induction to choose its postcondition before the
// placement of any of the five borrowed buffers is known.

///|
let sd_rep = "(\{bs},StreamDecState) -> Bool"

///|
let sd_cont = "(Num,\{bs},\{bs},\{bs}) -> Bool"

///|
let sd_queue = "List[\{bs}]"

///|
let sd_borrowed : Array[(String, String)] = [
  ("p", "state"),
  ("src", "input"),
  ("dst", "dst0"),
  ("dict", "data"),
  ("table", "crc"),
]

///|
let sd_buf_vars : String = sd_borrowed
  .map(pair => "∀ \{pair.1} : \{bs}, ")
  .join("")

///|
fn sd_allocation(ptr : String, buf : String) -> String {
  "4 <= val(\{ptr}) && LENGTH(\{buf}) < 2147483648 && val(\{ptr})+LENGTH(\{buf}) <= 4294967296"
}

///|
fn sd_array(ptr : String, data : String, rest : String) -> String {
  "CONS((val(\{ptr}),\{data}),CONS((val(word_sub(\{ptr},word(4))),serialise_i32(word(LENGTH(\{data})))),\{rest}))"
}

///|
fn sd_buffers(state : String, dst : String) -> String {
  let last = sd_array("table", "crc", "rest")
  sd_array(
    "p",
    state,
    sd_array(
      "src",
      "input",
      sd_array("dst", dst, sd_array("dict", "data", last)),
    ),
  )
}

///|
fn sd_protocol() -> Unit raise {
  let state = "(state : \{bs})"
  let v = "(v : StreamDecState)"
  let rep = "(rep : \{sd_rep})"
  let seed = "(seed : \{bs})"
  let chunk = "(chunk : \{bs})"
  let size = "(size : Num)"
  let final_ = "(last : Bool)"
  let post = "(post : \{sd_cont})"
  let value = "(rc : Num)"
  let next = "(next : \{bs})"
  let x = "(x : \{bs})"
  let y = "(y : \{bs})"
  def("sd_at", "sd_at(\{state},(i : Num)) == le_bits(state,8*i,32)")
  def(
    "sd_frame_same",
    "sd_frame_same(\{state},\{next}) == (sd_at(next,8) == sd_at(state,8) && sd_at(next,24) == sd_at(state,24) && sd_at(next,28) == sd_at(state,28) && sd_at(next,36) == sd_at(state,36) && sd_at(next,44) == sd_at(state,44))",
  )
  def(
    "sd_common",
    "sd_common(\{state}) == (1 <= sd_at(state,12) && sd_at(state,12) <= 22 && " +
    "sd_at(state,24) <= 2 && sd_at(state,28) == 0 && " +
    "sd_at(state,16) <= 1 && sd_at(state,20) <= 1 && " +
    "1 <= sd_at(state,44) && sd_at(state,44) <= 32768 && " +
    "(!(sd_at(state,24) == 1) → sd_at(state,44) == 32768) && " +
    "(sd_at(state,24) == 0 → sd_at(state,8) == 0 && sd_at(state,36) == 0) && " +
    "sd_at(state,52) < 8 && sd_at(state,48) < EXP(2,sd_at(state,52)) && " +
    "sd_at(state,56) <= 32768 && sd_at(state,60) < 32768 && " +
    "(sd_at(state,56) < 32768 → sd_at(state,60) == sd_at(state,56)))",
  )
  def(
    "sd_private",
    "sd_private(\{state}) == (sd_at(state,68) <= 15 && sd_at(state,64) < EXP(2,sd_at(state,68)) && " +
    "sd_at(state,76) <= 14 && sd_at(state,72) < EXP(2,sd_at(state,76)) && " +
    "(0 < sd_at(state,68)+sd_at(state,76) → sd_at(state,52) == 0) && (sd_at(state,68) == 0 || sd_at(state,76) == 0) && " +
    "sd_at(state,108) <= 4 && sd_at(state,116) <= 13 && sd_at(state,88) <= 286 && sd_at(state,92) <= 32 && " +
    "sd_at(state,96) <= 19 && sd_at(state,100) <= 318 && sd_at(state,80) <= 65535 && sd_at(state,84) <= 32768)",
  )
  let w = (k : Int32) => "sd_at(state,\{k})"
  let ph = w(12)
  let fmt = w(24)
  let sub = w(108)
  let count = w(80)
  let idx = w(100)
  let rle = w(104)
  let width = w(68)
  let cl = w(96)
  let nl = w(88)
  let nd = w(92)
  let dist = w(84)
  let win = w(44)
  let status = w(32)
  let csum = w(36)
  let fflags = w(120)
  let fcnt = w(124)
  let facc = w(128)
  let faux = w(132)
  let fresh = "\{fmt} == 0 && " +
    [56, 52, 68, 76, 32, 16, 20, 40, 108]
    .map(i => w(i) + " == 0")
    .join(" && ")
  let clean_raw = [56, 52, 68, 76, 16, 40, 108]
    .map(i => w(i) + " == 0")
    .join(" && ")
  let dynamic_header = "257 <= \{nl} && 1 <= \{nd} && 4 <= \{cl} && (if \{ph} == 6 { \{idx} < \{cl} && \{width} < 3 } " +
    "else { \{idx} < \{nl}+\{nd} && (\{rle} == 0 || (\{rle} == 16 && !(\{idx} == 0)) || \{rle} == 17 || \{rle} == 18) })"
  let checks = "if \{ph} == 6 || \{ph} == 7 { \{dynamic_header} } " +
    "else if \{ph} == 9 { 0 < \{count} && \{count} <= 258 && 0 < \{dist} && \{dist} <= \{w(56)} && \{dist} <= \{win} } " +
    "else if \{ph} == 4 { 0 < \{count} && \{w(52)} == 0 && \{width} == 0 } " +
    "else if \{ph} == 3 { \{sub} <= 1 && \{w(52)} == 0 } " +
    "else if \{ph} == 8 { (!(\{sub} == 1) || \{w(112)} <= 255) && (\{sub} < 3 || (3 <= \{count} && \{count} <= 258)) } " +
    "else { \{sub} == 0 && \{width} < (if \{ph} == 2 { 3 } else { 14 }) }"
  let framed_checks = "if \{ph} == 21 { \{fmt} == 1 && \{status} == 1 && \{fcnt} <= 3 } " +
    "else if \{ph} == 22 { \{fmt} == 2 && \{status} == 1 && \{fcnt} <= 7 } " +
    "else { \{clean_raw} && (if \{ph} <= 14 { \{fmt} == 1 && \{csum} == 1 && " +
    "(if \{ph} == 12 { \{fcnt} <= 1 && \{facc} <= 255 && (if \{fcnt} == 0 { \{status} == 0 || \{status} == 1 } else { \{status} == 1 }) } " +
    "else if \{ph} == 13 { \{fcnt} <= 3 && \{status} == 1 } " +
    "else { \{status} == 3 || \{status} == 4294967290 }) } " +
    "else { \{fmt} == 2 && \{csum} == 0 && \{fflags} <= 31 && " +
    "(if \{ph} == 15 { \{fcnt} <= 9 && (if \{fcnt} == 0 { \{status} == 0 || \{status} == 1 } else { \{status} == 1 }) } " +
    "else { \{status} == 1 && (if \{ph} == 16 || \{ph} == 20 { \{fcnt} <= 1 && \{facc} <= 255 } " +
    "else if \{ph} == 17 { 0 < \{faux} && \{faux} <= 65535 } else { true }) }) }) }"
  def(
    "sd_valid",
    "sd_valid(\{state}) == (sd_common(state) && sd_private(state) && " +
    "(if \{ph} == 1 { \{fresh} } else if \{ph} == 10 { \{status} == 0 } " +
    "else if \{ph} == 11 { \{status} == 4294967295 || (!(\{fmt} == 0) && \{status} == 4294967289) } " +
    "else if \{ph} <= 9 { (\{status} == 1 || \{status} == 2) && (\{checks}) } " +
    "else { \{framed_checks} }))",
  )
  // At the head of the loop the saved status is still the status of
  // the preceding call. Report writes the new status only on return.
  def(
    "sd_running",
    "sd_running(\{state}) == (2 <= \{ph} && \{ph} <= 9 && sd_common(state) && sd_private(state) && (\{checks}))",
  )
  let hdr = "sd_valid(state)"
  def(
    "sd_live",
    "sd_live(\{rep},\{state},\{seed},\{v}) == " +
    "((∃ tail : \{bs}, 40704 <= LENGTH(tail) && state == APPEND(sd_initial,tail) && v == dec_start(seed)) || " +
    "(40960 <= LENGTH(state) && \{hdr} && 2 <= sd_at(state,12) && sd_at(state,12) <= 9 && " +
    "dec_hold(v) == sd_at(state,48) && dec_width(v) == sd_at(state,52) && rep(state,v)))",
    doc="Initialization is included for every dictionary and every scratch image. Only a resumed continuation depends on the representation relation.",
  )
  let new_state = "sd_valid(next) && 2 <= sd_at(next,12) && sd_at(next,32) == rc && " +
    "sd_at(next,0) == LENGTH(x) && sd_at(next,4) == LENGTH(y) && sd_at(next,20) == (if last { 1 } else { 0 }) && " +
    "sd_at(next,40) == MOD(sd_at(state,40)+LENGTH(y),4294967296) && " +
    "LENGTH(next) == LENGTH(state) && drop(40960,next) == drop(40960,state)"
  def(
    "sd_answer",
    "sd_answer(\{rep},\{state},\{seed},\{v},\{chunk},\{size},\{final_},\{value},\{next},\{x},\{y}) == " +
    "(\{new_state} && (∃ t : StreamDecState, dec_step(v,chunk,size,last,rc,x,y,t) && " +
    "dec_hold(t) == sd_at(next,48) && dec_width(t) == sd_at(next,52) && " +
    "(rc == 0 → sd_at(next,12) == 10) && (rc == 4294967295 → sd_at(next,12) == 11) && " +
    "((rc == 1 || rc == 2) → sd_live(rep,next,seed,t))))",
  )
  def(
    "sd_raw_answer",
    "sd_raw_answer(\{rep},\{state},\{v},\{chunk},\{size},\{final_},\{value},\{next},\{x},\{y}) == " +
    "(sd_valid(next) && 2 <= sd_at(next,12) && sd_at(next,12) <= 11 && sd_at(next,32) == rc && " +
    "sd_at(next,0) == LENGTH(x) && sd_at(next,4) == LENGTH(y) && sd_at(next,20) == (if last { 1 } else { 0 }) && " +
    "LENGTH(x) <= LENGTH(chunk) && x == take(LENGTH(x),chunk) && LENGTH(y) <= size && " +
    "sd_at(next,40) == MOD(sd_at(state,40)+LENGTH(y),4294967296) && " +
    "LENGTH(next) == LENGTH(state) && drop(40960,next) == drop(40960,state) && sd_frame_same(state,next) && " +
    "(∃ t : StreamDecState, dec_step(v,chunk,size,last,rc,x,y,t) && " +
    "dec_hold(t) == sd_at(next,48) && dec_width(t) == sd_at(next,52) && " +
    "(rc == 0 → sd_at(next,12) == 10) && (rc == 4294967295 → sd_at(next,12) == 11) && " +
    "((rc == 1 || rc == 2) → rep(next,t))))",
  )
  let allocations = sd_borrowed
    .map(pair => sd_allocation(pair.0, pair.1))
    .join(" && ")
  let slices = "val(i)+val(n) <= LENGTH(input) && val(off)+val(cap) <= LENGTH(dst0) && val(eof) <= 1"
  // The active call receives the state already related to v by sd_live.
  // Only the controls theorem ranges over an independent state buffer.
  let ready = "\{sd_established} && \{allocations} && region_image(\{sd_buffers("state","dst0")},outside,\{sd_memory}) && "
  let args = values(sd_regs)
  let run = "sd_execution(16,fs,inst,s,f,j,outside,vs0,\{args},"
  let result = "(status : Word[32]) => (rs : \{regions}) => "
  let pick = "chunk == take(val(n),drop(val(i),input)) && size == val(cap) && (last == (val(eof) == 1)) && " +
    "(sd_at(state,12) == 1 → seed == (if has == word(0) { NIL } else { data }))"
  let out = "APPEND(take(val(off),dst0),APPEND(y,drop(val(off)+LENGTH(y),dst0)))"
  let payload = "∃ next : \{bs}, ∃ x : \{bs}, ∃ y : \{bs}, post(val(status),next,x,y) && " +
    "sd_at(next,0) == LENGTH(x) && sd_at(next,4) == LENGTH(y) && LENGTH(x) <= val(n) && x == take(LENGTH(x),chunk) && LENGTH(y) <= val(cap) && " +
    "LENGTH(next) == LENGTH(state) && rs == \{sd_buffers("next",out)}"
  def(
    "sd_call",
    "sd_call(\{state},\{seed},\{chunk},\{size},\{final_},\{post}) == (" +
    sd_env +
    sd_registers +
    sd_borrowed[1:].to_owned().map(pair => "∀ \{pair.1} : \{bs}, ").join("") +
    ready +
    slices +
    " && " +
    pick +
    " → (∃ b : Num, " +
    run +
    result +
    payload +
    ",b)))",
    doc="Universal over disjoint placements, stores, frames and stacks. Counted slices may begin at any offset. Length cells, immutable inputs, the output complement and outside heap are preserved.",
  )
  let live = "sd_live(rep,state,seed,v)"
  let step = "sd_answer(rep,state,seed,v,chunk,size,last,rc,next,x,y)"
  def(
    "sd_active",
    "sd_active(\{rep}) == (∀ state : \{bs}, ∀ seed : \{bs}, ∀ v : StreamDecState, " +
    "∀ chunk : \{bs}, ∀ size : Num, ∀ last : Bool, ∀ post : \{sd_cont}, " +
    "\{live} && (∀ rc : Num, ∀ next : \{bs}, ∀ x : \{bs}, ∀ y : \{bs}, \{step} → post(rc,next,x,y)) → " +
    "sd_call(state,seed,chunk,size,last,post))",
  )
  let bad_hdr = "!(\{hdr})"
  let short_crc = "sd_at(state,24) == 2 && LENGTH(crc) < 8192"
  let bad_slices = "!(\{slices})"
  let terminal = "(sd_at(state,12) == 10 && sd_at(state,32) == 0) || (sd_at(state,12) == 11 && (sd_at(state,32) == 4294967295 || (!(sd_at(state,24) == 0) && sd_at(state,32) == 4294967289)))"
  let zeroed = "APPEND(REPLICATE(8,(word(0) : Word[8])),drop(8,state))"
  let same = sd_buffers("state", "dst0")
  let unchanged = "rs == \{same}"
  let reply = "if LENGTH(state) < 40960 { status == word(4294967288) && \{unchanged} } " +
    "else if \{bad_hdr} { status == word(4294967295) && \{unchanged} } " +
    "else if \{short_crc} { status == word(4294967292) && \{unchanged} } " +
    "else if \{bad_slices} { status == word(4294967295) && \{unchanged} } else " +
    "{ val(status) == sd_at(state,32) && rs == \{sd_buffers(zeroed,"dst0")} }"
  def(
    "sd_controls",
    "sd_controls == (" +
    sd_env +
    sd_registers +
    sd_buf_vars +
    ready +
    "(LENGTH(state) < 40960 || \{bad_hdr} || \{short_crc} || \{bad_slices} || \{terminal}) → " +
    "(∃ b : Num, " +
    run +
    result +
    reply +
    ",b)))",
    doc="Size takes priority, then state validation, then Gzip CRC table length (-4, zero writes), then slice/EOF validation. Terminal calls (Done, Invalid, or ChecksumMismatch) latch their status and only clear the two counters.",
  )
}
